// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![cfg(any(
    all(feature = "llvm-wasm", feature = "llvm-x86"),
    feature = "llvm-coff"
))]

#[path = "../driver.rs"]
#[allow(dead_code)]
mod driver;

use driver::{Build, Format};
use sigmal::{Compiler, LinkInput, LinkOptions, Target};

fn build(format: Format, name: &str, spec: &str, source: &[u8]) -> Vec<u8> {
    let unit = Compiler::new().check(source).unwrap();
    let request = Build::parse(format, name, spec, &[], false, "invalid build").unwrap();
    let objects: [(&str, &[u8]); 0] = [];
    unsafe { request.emit(Some(&unit), &objects, |_, _| unreachable!()) }.unwrap()
}

#[cfg(all(feature = "llvm-wasm", feature = "llvm-x86"))]
#[test]
fn buffered_source_links_match_saved_object_links() {
    for (name, spec, source) in [
        (
            "copyBytes",
            "list",
            &include_bytes!("../../book/src/examples/list-byte-identity.sigmal")[..],
        ),
        (
            "runtimePlus1",
            "Nat->Nat",
            &include_bytes!("../../book/src/examples/runtime-nat-plus1.sigmal")[..],
        ),
        (
            "runtimeAdd",
            "Nat,Nat->Nat",
            &include_bytes!("../../book/src/examples/runtime-nat-add.sigmal")[..],
        ),
        (
            "parity",
            "Nat->Nat@program",
            &include_bytes!("../../book/src/examples/program-nat-parity.sigmal")[..],
        ),
        (
            "negate",
            "Int->Int@program",
            &include_bytes!("../../book/src/examples/program-int-negate.sigmal")[..],
        ),
        (
            "secondInt",
            "Int,Int->Int@program",
            &include_bytes!("../../book/src/examples/program-int-second.sigmal")[..],
        ),
        (
            "keyed",
            "list/2",
            &include_bytes!("../../book/src/examples/list-byte-keyed.sigmal")[..],
        ),
        (
            "reverseBytes",
            "program",
            &include_bytes!("../../book/src/examples/program-reverse.sigmal")[..],
        ),
        (
            "order",
            "program/2",
            &include_bytes!("../../book/src/examples/program-two-words.sigmal")[..],
        ),
        (
            "checkedFilter",
            "program",
            &include_bytes!("../../book/src/examples/program-result.sigmal")[..],
        ),
    ] {
        for (target, magic) in [
            (Target::Wasm32, &b"\0asm"[..]),
            (Target::X86_64, &b"\x7fELF"[..]),
        ] {
            let direct = build(Format::Link(target), name, spec, source);
            assert!(direct.starts_with(magic), "{name} on {target:?}");
            let object = build(Format::Object(target), name, spec, source);
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            let saved =
                unsafe { LinkOptions::default().link_objects(target, name, &inputs) }.unwrap();
            assert_eq!(direct, saved.as_bytes(), "{name} on {target:?}");
        }
    }
}

#[cfg(feature = "llvm-coff")]
#[test]
fn buffered_exports_link_directly_to_windows_dlls() {
    let target = Target::WindowsX86_64;
    for (name, spec, source) in [
        (
            "copyBytes",
            "list",
            &include_bytes!("../../book/src/examples/list-byte-identity.sigmal")[..],
        ),
        (
            "runtimePlus1",
            "Nat->Nat",
            &include_bytes!("../../book/src/examples/runtime-nat-plus1.sigmal")[..],
        ),
        (
            "weightedPair",
            "Nat,Nat->Nat@program",
            &include_bytes!("../../book/src/examples/program-nat-pair.sigmal")[..],
        ),
        (
            "negate",
            "Int->Int@program",
            &include_bytes!("../../book/src/examples/program-int-negate.sigmal")[..],
        ),
        (
            "secondInt",
            "Int,Int->Int@program",
            &include_bytes!("../../book/src/examples/program-int-second.sigmal")[..],
        ),
        (
            "reverseBytes",
            "program",
            &include_bytes!("../../book/src/examples/program-reverse.sigmal")[..],
        ),
    ] {
        let direct = build(Format::Link(target), name, spec, source);
        assert!(direct.starts_with(b"MZ"), "{name}");
        let object = build(Format::Object(target), name, spec, source);
        let inputs = [LinkInput {
            key: "entry",
            bytes: Some(&object),
        }];
        let saved = unsafe { LinkOptions::default().link_objects(target, name, &inputs) }.unwrap();
        assert_eq!(direct, saved.as_bytes(), "{name}");
        let pe = u32::from_le_bytes(direct[60..64].try_into().unwrap()) as usize;
        let header = &direct[pe + 24..];
        assert_ne!(&header[112..120], &[0; 8]);
        assert_eq!(&header[120..128], &[0; 8]);
    }
}

#[cfg(all(feature = "llvm-wasm", feature = "llvm-x86"))]
#[test]
fn direct_links_enforce_output_limit_and_session_boundary() {
    let source = include_bytes!("../../book/src/examples/runtime-nat-plus1.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let objects: [(&str, &[u8]); 0] = [];
    let full = build(
        Format::Link(Target::Wasm32),
        "runtimePlus1",
        "Nat->Nat",
        source,
    );
    for (limit, succeeds) in [(full.len(), true), (full.len() - 1, false)] {
        let value = limit.to_string();
        let request = Build::parse(
            Format::Link(Target::Wasm32),
            "runtimePlus1",
            "Nat->Nat",
            &[("--max-link-bytes", &value)],
            false,
            "invalid build",
        )
        .unwrap();
        let result = unsafe { request.emit(Some(&unit), &objects, |_, _| unreachable!()) };
        if succeeds {
            assert_eq!(result.unwrap(), full);
        } else {
            assert!(result.unwrap_err().message.contains("limit"));
        }
    }
    assert!(
        Build::parse(
            Format::Link(Target::Wasm32),
            "run",
            "session",
            &[],
            false,
            "invalid build",
        )
        .is_err()
    );
}
