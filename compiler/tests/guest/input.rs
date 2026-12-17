// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Resolve boot source and its compile units through QEMU's x86 fw_cfg device.
extern crate alloc;

use self::alloc::{collections::BTreeMap, string::ToString, vec::Vec};
use crate::{exit, write};
use core::arch::asm;
use sigmal::{Checked, Compiler, Diagnostic, Lookup, ProviderError, Target};

// The only CPU runs with interrupts disabled throughout each transfer.
// https://www.qemu.org/docs/master/specs/fw_cfg.html
fn select(key: u16) {
    unsafe { asm!("out dx, ax", in("dx") 0x510u16, in("ax") key) };
}

fn read(bytes: &mut [u8]) {
    for byte in bytes {
        unsafe { asm!("in al, dx", in("dx") 0x511u16, out("al") *byte) };
    }
}

fn fail(message: &str) -> ! {
    write(0xe9, message.as_bytes());
    write(0xe9, b"\n");
    exit(1)
}

const LIMIT: usize = 4096;

struct Item {
    selector: u16,
    size: usize,
}

impl Item {
    // Only read the key now. An unused dependency can have any payload.
    fn key<'a>(&self, buf: &'a mut [u8; LIMIT + 1]) -> &'a str {
        select(self.selector);
        for i in 0..self.size.min(buf.len()) {
            read(&mut buf[i..=i]);
            if buf[i] == 0 {
                return match core::str::from_utf8(&buf[..i]) {
                    Ok("std" | "machine") => fail("reserved resolver key"),
                    Ok(key) if !key.is_empty() => key,
                    _ => fail("invalid boot unit key"),
                };
            }
        }
        fail("unterminated boot unit key or key exceeds 4096 bytes")
    }

    fn source<'a>(&self, key: Option<&str>, buf: &'a mut [u8; LIMIT + 1]) -> &'a [u8] {
        let skip = key.map_or(0, |key| key.len() + 1);
        let size = self.size - skip;
        if size > LIMIT {
            if let Some(key) = key {
                write(0xe9, key.as_bytes());
                write(0xe9, b": ");
            }
            fail("boot source exceeds 4096 bytes");
        }
        // Selecting an item resets its cursor. Skip the validated key.
        select(self.selector);
        read(&mut buf[..skip]);
        read(&mut buf[..size]);
        &buf[..size]
    }
}

type Link = fn(&Checked, Target) -> Result<Vec<u8>, Diagnostic>;

// With no request, let the kernel run its built-in tests.
pub fn run(link: Option<Link>) -> bool {
    select(0);
    let mut word = [0; 4];
    read(&mut word);
    if &word != b"QEMU" {
        return false;
    }
    select(0x19);
    read(&mut word);
    let entries = u32::from_be_bytes(word);
    if entries > 0x8000 {
        fail("invalid fw_cfg directory");
    }
    // Finish reading the directory before selecting any individual item.
    let mut request = None;
    let mut units = Vec::new();
    for _ in 0..entries {
        let mut entry = [0; 64];
        read(&mut entry);
        let item = Item {
            selector: u16::from_be_bytes([entry[4], entry[5]]),
            size: u32::from_be_bytes(entry[..4].try_into().unwrap()) as usize,
        };
        let name = &entry[8..];
        let target = if name.starts_with(b"opt/sigmal/ir\0") {
            None
        } else if name.starts_with(b"opt/sigmal/wasm32\0") {
            Some(Target::Wasm32)
        } else if name.starts_with(b"opt/sigmal/x86_64\0") {
            Some(Target::X86_64)
        } else {
            if name.starts_with(b"opt/sigmal/unit/") {
                units.push(item);
            }
            continue;
        };
        if request.replace((item, target)).is_some() {
            fail("multiple boot entries");
        }
    }
    let Some((entry, target)) = request else {
        return false;
    };
    let mut buf = [0; LIMIT + 1];
    let mut index = BTreeMap::new();
    for item in units {
        let key = item.key(&mut buf);
        if index.insert(key.to_string(), item).is_some() {
            fail("duplicate resolver key");
        }
    }
    let mut root = [0; LIMIT + 1];
    let source = entry.source(None, &mut root);
    let result = Compiler::new()
        .check_with(source, None, |query, offer| match query {
            Lookup::Text(key) if index.contains_key(key) => offer(key.as_bytes()),
            Lookup::Read(id) => offer(index[id].source(Some(id), &mut buf)),
            _ => Err(ProviderError::Missing),
        })
        .and_then(|unit| match target {
            None => unit.llvm_ir("apply", 1).map(|s| s.into_bytes()),
            Some(t) => link.unwrap_or_else(|| fail("this kernel only emits IR"))(&unit, t),
        });
    match result {
        Ok(bytes) => write(0x580, &bytes),
        Err(error) => fail(&error.to_string()),
    }
    true
}
