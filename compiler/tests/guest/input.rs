// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Read one optional source unit through QEMU's x86 fw_cfg device.
extern crate alloc;

use self::alloc::{string::ToString, vec::Vec};
use crate::{exit, write};
use core::arch::asm;
use sigmal::{Checked, Compiler, Diagnostic, Target};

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
    for _ in 0..entries {
        let mut entry = [0; 64];
        read(&mut entry);
        let name = &entry[8..];
        let target = if name.starts_with(b"opt/sigmal/ir\0") {
            None
        } else if name.starts_with(b"opt/sigmal/wasm32\0") {
            Some(Target::Wasm32)
        } else if name.starts_with(b"opt/sigmal/x86_64\0") {
            Some(Target::X86_64)
        } else {
            continue;
        };
        let size = u32::from_be_bytes(entry[..4].try_into().unwrap()) as usize;
        let mut buffer = [0; 4096];
        let Some(source) = buffer.get_mut(..size) else {
            fail("boot source exceeds 4096 bytes");
        };
        select(u16::from_be_bytes([entry[4], entry[5]]));
        read(source);
        let result = Compiler::new().check(source).and_then(|unit| match target {
            None => unit.llvm_ir("apply", 1).map(|s| s.into_bytes()),
            Some(t) => link.unwrap_or_else(|| fail("this kernel only emits IR"))(&unit, t),
        });
        match result {
            Ok(bytes) => write(0x580, &bytes),
            Err(error) => fail(&error.to_string()),
        }
        return true;
    }
    false
}
