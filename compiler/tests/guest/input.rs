// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Resolve boot source and its compile units through QEMU's x86 fw_cfg device.
extern crate alloc;

use self::alloc::{
    collections::BTreeMap,
    string::{String, ToString},
    vec::Vec,
};
use crate::{exit, write};
use core::arch::asm;
use sigmal::{
    BoundExport, Checked, Compiler, Diagnostic, Export, Lookup, ProviderError, ProviderResult,
    Target,
};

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

pub struct Item {
    selector: u16,
    skip: usize,
    size: usize,
}

impl Item {
    fn load<'a>(&self, buf: &'a mut [u8; LIMIT], error: &str) -> &'a [u8] {
        let dst = buf.get_mut(..self.size).unwrap_or_else(|| fail(error));
        select(self.selector);
        read(dst);
        dst
    }

    // Only read the key now. An unused dependency can have any payload.
    fn named(mut self) -> (String, Self) {
        let mut buf = [0; LIMIT + 1];
        select(self.selector);
        for i in 0..self.size.min(buf.len()) {
            read(&mut buf[i..=i]);
            if buf[i] == 0 {
                self.skip = i + 1;
                self.size -= self.skip;
                let key = match core::str::from_utf8(&buf[..i]) {
                    Ok(key) if !key.is_empty() => key.to_string(),
                    _ => fail("invalid boot input key"),
                };
                return (key, self);
            }
        }
        fail("unterminated boot input key or key exceeds 4096 bytes")
    }

    // Selecting an item resets its cursor. Skip its validated key. Each
    // offer borrows a chunk until it returns, so we can reuse the buffer.
    pub fn send(&self, offer: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
        let mut buf = [0; LIMIT + 1];
        select(self.selector);
        read(&mut buf[..self.skip]);
        let mut left = self.size;
        while left != 0 {
            let chunk = &mut buf[..left.min(LIMIT)];
            read(chunk);
            offer(chunk)?;
            left -= chunk.len();
        }
        Ok(())
    }
}

fn binding(bytes: &[u8]) -> BoundExport<'_> {
    let mut fields = core::str::from_utf8(bytes)
        .unwrap_or_else(|_| fail("invalid boot export binding"))
        .split('\0');
    let name = fields.next().unwrap();
    let arity = fields
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| fail("invalid export arity"));
    let import_u32 = match (fields.next(), fields.next()) {
        (Some(""), None) => None,
        (Some(name), None) => Some(name),
        _ => fail("invalid boot export binding"),
    };
    Export {
        name,
        arity,
        import_u32,
    }
    .with_calls(&[])
    .unwrap_or_else(|error| fail(&error.to_string()))
}

pub enum Output {
    Object,
    Link,
}

pub type Objects = Vec<(String, Item)>;
type Backend =
    fn(&Checked, &BoundExport<'_>, Target, Output, Objects) -> Result<Vec<u8>, Diagnostic>;

// With no request, let the kernel run its built-in tests.
pub fn run(backend: Option<Backend>) -> bool {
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
    let mut settings = None;
    let mut units = Vec::new();
    let mut objects = BTreeMap::new();
    for _ in 0..entries {
        let mut entry = [0; 64];
        read(&mut entry);
        let item = Item {
            selector: u16::from_be_bytes([entry[4], entry[5]]),
            skip: 0,
            size: u32::from_be_bytes(entry[..4].try_into().unwrap()) as usize,
        };
        let name = entry[8..].split(|&b| b == 0).next().unwrap();
        let Some(name) = name.strip_prefix(b"opt/sigmal/") else {
            continue;
        };
        let target = match name {
            b"ir" => None,
            b"wasm32" => Some((Target::Wasm32, Output::Link)),
            b"x86_64" => Some((Target::X86_64, Output::Link)),
            b"wasm32-object" => Some((Target::Wasm32, Output::Object)),
            b"x86_64-object" => Some((Target::X86_64, Output::Object)),
            b"binding" => {
                settings = Some(item);
                continue;
            }
            _ => {
                if name.starts_with(b"unit/") {
                    units.push(item);
                } else if let Some(slot) = name.strip_prefix(b"object/") {
                    // The firmware directory need not follow link order.
                    let slot = core::str::from_utf8(slot)
                        .ok()
                        .and_then(|n| n.parse::<usize>().ok())
                        .unwrap_or_else(|| fail("invalid object slot"));
                    if objects.insert(slot, item).is_some() {
                        fail("duplicate object slot");
                    }
                }
                continue;
            }
        };
        if request.replace((item, target)).is_some() {
            fail("multiple boot entries");
        }
    }
    let Some((entry, target)) = request else {
        return false;
    };
    if let Some((t, _)) = &target {
        t.require_backend()
            .unwrap_or_else(|error| fail(&error.to_string()));
    }
    if !objects.is_empty() && !matches!(target, Some((_, Output::Link))) {
        fail("object inputs require a final link");
    }
    let mut args = [0; LIMIT];
    let export = match settings {
        Some(item) => binding(item.load(&mut args, "boot binding exceeds 4096 bytes")),
        None => Export::new("apply", 1).with_calls(&[]).unwrap(),
    };
    let mut index = BTreeMap::new();
    for item in units {
        let (key, item) = item.named();
        if matches!(key.as_str(), "std" | "machine") {
            fail("reserved resolver key");
        }
        if index.insert(key, item).is_some() {
            fail("duplicate resolver key");
        }
    }
    let mut root = [0; LIMIT];
    let source = entry.load(&mut root, "boot source exceeds 4096 bytes");
    let result = Compiler::new()
        .check_with(source, None, |query, offer| match query {
            Lookup::Text(key) if index.contains_key(key) => offer(key.as_bytes()),
            Lookup::Read(id) => {
                let item = &index[id];
                if item.size > LIMIT {
                    write(0xe9, id.as_bytes());
                    fail(": boot source exceeds 4096 bytes");
                }
                item.send(offer)
            }
            _ => Err(ProviderError::Missing),
        })
        .and_then(|unit| match target {
            None => export.llvm_ir(&unit).map(|s| s.into_bytes()),
            Some((t, mode)) => {
                let emit = backend.unwrap_or_else(|| fail("this kernel only emits IR"));
                let inputs = objects.into_values().map(Item::named).collect();
                emit(&unit, &export, t, mode, inputs)
            }
        });
    match result {
        Ok(bytes) => write(0x580, &bytes),
        Err(error) => fail(&error.to_string()),
    }
    true
}
