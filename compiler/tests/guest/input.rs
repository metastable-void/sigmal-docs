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
#[path = "../../driver.rs"]
mod driver;
use driver::{Build, Format, digest};
use sigmal::{Compiler, Lookup, ProviderError, ProviderResult};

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

enum Request {
    Check,
    Prove,
    Library,
    Interface,
    Reference,
    Replay,
    Emit(Format),
}

enum EvidenceKind {
    Claim,
    Interface,
    Portable,
}

impl Request {
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "check" => Self::Check,
            "prove" => Self::Prove,
            "prove-library" => Self::Library,
            "interface" => Self::Interface,
            "proof-reference" => Self::Reference,
            "replay" => Self::Replay,
            _ => Self::Emit(Format::parse(name)?),
        })
    }
}

struct Item {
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

    // The checker borrows the whole entry or proof. Check the directory
    // size before allocating a buffer or reading the device.
    fn root(&self, limit: usize, oversized: &str) -> Vec<u8> {
        if self.size > limit {
            fail(oversized);
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(self.size)
            .unwrap_or_else(|_| fail("cannot allocate boot input"));
        bytes.resize(self.size, 0);
        select(self.selector);
        read(&mut [0; LIMIT + 1][..self.skip]);
        read(&mut bytes);
        bytes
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
    fn send(&self, offer: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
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

fn binding(format: Format, bytes: &[u8], objects: bool) -> Build<'_> {
    const INVALID: &str = "invalid boot export binding";
    let mut fields = core::str::from_utf8(bytes)
        .unwrap_or_else(|_| fail(INVALID))
        .split('\0');
    let name = fields.next().unwrap();
    let spec = fields.next().unwrap_or_else(|| fail(INVALID));
    // The original header has a third field for a single nullary import.
    let mut options = Vec::new();
    match fields.next() {
        Some("") => {}
        Some(symbol) => options.push(("--import-u32", symbol)),
        None => fail(INVALID),
    }
    while let Some(option) = fields.next() {
        options.push((option, fields.next().unwrap_or_else(|| fail(INVALID))));
    }
    Build::parse(format, name, spec, &options, objects, INVALID)
        .unwrap_or_else(|error| fail(&error.to_string()))
}

// With no request, let the kernel run its built-in tests.
pub fn run() -> bool {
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
    let mut proof = None;
    let mut packages = Vec::new();
    let mut units = Vec::new();
    let mut evidence = Vec::new();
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
        match name {
            b"binding" => {
                if settings.replace(item).is_some() {
                    fail("duplicate boot binding");
                }
            }
            b"proof" => {
                if proof.replace(item).is_some() {
                    fail("duplicate boot proof");
                }
            }
            _ => {
                if let Some(command) = core::str::from_utf8(name).ok().and_then(Request::parse) {
                    if request.replace((item, command)).is_some() {
                        fail("multiple boot entries");
                    }
                } else if name.starts_with(b"unit/") {
                    units.push(item);
                } else if name.starts_with(b"evidence/") {
                    evidence.push((item, EvidenceKind::Claim));
                } else if name.starts_with(b"interface/") {
                    evidence.push((item, EvidenceKind::Interface));
                } else if name.starts_with(b"portable/") {
                    evidence.push((item, EvidenceKind::Portable));
                } else if name.starts_with(b"package/") {
                    packages.push(item);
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
            }
        }
    }
    let Some((entry, command)) = request else {
        if settings.is_some()
            || proof.is_some()
            || !packages.is_empty()
            || !objects.is_empty()
            || !units.is_empty()
            || !evidence.is_empty()
        {
            fail("missing boot entry");
        }
        return false;
    };
    if (proof.is_some() && !matches!(command, Request::Replay | Request::Reference))
        || (!matches!(command, Request::Replay)
            && !packages.is_empty()
            && !evidence
                .iter()
                .any(|(_, kind)| !matches!(kind, EvidenceKind::Interface)))
    {
        fail("unexpected proof input");
    }
    // Reject unavailable targets and invalid bindings before reading the source.
    let mut args = [0; LIMIT];
    let build = match command {
        Request::Emit(format) => Some(match settings {
            Some(item) => binding(
                format,
                item.load(&mut args, "boot binding exceeds 4096 bytes"),
                !objects.is_empty(),
            ),
            None => Build::parse(
                format,
                "apply",
                "1",
                &[],
                !objects.is_empty(),
                "invalid boot export binding",
            )
            .unwrap_or_else(|error| fail(&error.to_string())),
        }),
        _ if settings.is_some() || !objects.is_empty() => fail("unexpected export input"),
        _ => None,
    };
    if let Some(build) = build.as_ref().filter(|b| b.objects_only()) {
        if entry.size != 0 || !units.is_empty() || !evidence.is_empty() {
            fail("a saved link takes no source units");
        }
        let inputs: Vec<_> = objects.into_values().map(Item::named).collect();
        // The boot host selects trusted objects, including the entry.
        let bytes = unsafe { build.emit(None, &inputs, |item, offer| item.send(offer)) }
            .unwrap_or_else(|error| fail(&error.to_string()));
        write(0x580, &bytes);
        return true;
    }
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
    let mut compiler = Compiler::new();
    let limit = compiler.limits.source_bytes;
    for (item, kind) in evidence {
        let (id, item) = item.named();
        match kind {
            EvidenceKind::Claim if !index.contains_key(&id) => {
                fail("unit evidence requires a claim source")
            }
            EvidenceKind::Interface if !index.contains_key(&id) => {
                fail("unit interface requires producer source")
            }
            EvidenceKind::Portable if index.contains_key(&id) => {
                fail("portable package cannot also have producer source")
            }
            _ => {}
        }
        let data = item.root(limit, "package byte limit exceeded");
        match kind {
            EvidenceKind::Claim => compiler.add_evidence(&id, data),
            EvidenceKind::Interface => compiler.add_interface(&id, data),
            EvidenceKind::Portable => compiler.add_portable_package(&id, data),
        }
        .unwrap_or_else(|error| fail(&error.to_string()));
    }
    let source = entry.root(limit, "source byte limit exceeded");
    let resolve = |query: Lookup<'_>, offer: &mut dyn FnMut(&[u8]) -> ProviderResult| match query {
        Lookup::Text(key) if index.contains_key(key) => offer(key.as_bytes()),
        Lookup::Read(id) => {
            let item = &index[id];
            if item.size > limit {
                write(0xe9, id.as_bytes());
                fail(": source byte limit exceeded");
            }
            item.send(offer)
        }
        _ => Err(ProviderError::Missing),
    };
    let mut imports = BTreeMap::new();
    for package in packages {
        let (key, item) = package.named();
        let hash = digest(&key).unwrap_or_else(|error| fail(error));
        if imports.insert(hash, item).is_some() {
            fail("duplicate proof package digest");
        }
    }
    let read_package = |hash: &[u8; 32], offer: &mut dyn FnMut(&[u8]) -> ProviderResult| {
        imports.get(hash).ok_or(ProviderError::Missing)?.send(offer)
    };
    if matches!(command, Request::Replay) {
        let proof = proof.unwrap_or_else(|| fail("missing boot proof"));
        let bytes = proof.root(limit, "package byte limit exceeded");
        compiler
            .replay_resolved(&bytes, &source, None, resolve, read_package)
            .unwrap_or_else(|error| fail(&error.to_string()));
        write(0x580, b"ok");
        return true;
    }

    let unit = compiler
        .check_resolved(&source, None, resolve, read_package)
        .unwrap_or_else(|error| fail(&error.to_string()));
    drop(source);
    if let Some(build) = build {
        let inputs: Vec<_> = objects.into_values().map(Item::named).collect();
        // The boot host selects trusted toolchain outputs for the link.
        let bytes = unsafe { build.emit(Some(&unit), &inputs, |item, offer| item.send(offer)) }
            .unwrap_or_else(|error| fail(&error.to_string()));
        write(0x580, &bytes);
    } else {
        let result = match command {
            Request::Prove => unit.into_proof_package(),
            Request::Library => unit.into_proof_library(),
            Request::Interface => unit.into_interface(),
            Request::Reference => {
                let library = proof.unwrap_or_else(|| fail("missing boot proof"));
                unit.into_proof_reference(&library.root(limit, "package byte limit exceeded"))
            }
            Request::Check => {
                write(0x580, b"ok");
                return true;
            }
            _ => unreachable!(),
        };
        write(
            0x580,
            &result.unwrap_or_else(|error| fail(&error.to_string())),
        );
    }
    true
}
