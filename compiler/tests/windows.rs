// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![cfg(feature = "llvm-coff")]

use sigmal::{Compiler, ErrorKind, Export, LinkInput, LinkOptions, Scalar, Target, VariantField};

#[test]
fn buffered_nat_plan_at_windows_limit_links_without_imports() {
    let mut source = String::from(
        r"Nat = .std.core.Nat; pred = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => k; }; \ (n : Nat) -> Nat = { p0 = n; ",
    );
    for i in 1..=64 {
        source.push_str(&format!("p{i} = pred p{}; ", i - 1));
    }
    source.push_str("p64 }");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let object = Export::new("manyPred", 1)
        .nat_object(&unit, Target::WindowsX86_64)
        .unwrap();
    let inputs = [LinkInput {
        key: "entry",
        bytes: Some(&object),
    }];
    let image = unsafe {
        LinkOptions::default().link_object_exports(Target::WindowsX86_64, &["manyPred"], &inputs)
    }
    .unwrap();
    assert!(image.as_bytes().starts_with(b"MZ"));
}

#[test]
fn two_input_nat_program_links_a_windows_dll_without_imports() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-pair.sigmal"
        ))
        .unwrap();
    let object = Export::new("weightedPair", 2)
        .nat_program_object(&unit, Target::WindowsX86_64)
        .unwrap();
    assert_eq!(&object[..2], &[0x64, 0x86]);
    let inputs = [LinkInput {
        key: "entry",
        bytes: Some(&object),
    }];
    let image = unsafe {
        LinkOptions::default().link_object_exports(
            Target::WindowsX86_64,
            &["weightedPair"],
            &inputs,
        )
    }
    .unwrap();
    let bytes = image.as_bytes();
    assert!(bytes.starts_with(b"MZ"));
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    assert_eq!(&bytes[pe..pe + 6], b"PE\0\0\x64\x86");
    let header = &bytes[pe + 24..];
    assert_eq!(&header[..2], &[0x0b, 2]);
    assert_ne!(&header[112..120], &[0; 8]);
    assert_eq!(&header[120..128], &[0; 8]);
    assert!(bytes.windows(13).any(|name| name == b"weightedPair\0"));
}

#[test]
fn checked_source_links_a_code_only_windows_dll_from_two_objects() {
    let target = Target::WindowsX86_64;
    let entry = Compiler::new()
        .check(include_bytes!("../../book/src/examples/return-word.sigmal"))
        .unwrap();
    let helper = Compiler::new()
        .check(b"answer : .machine.U32 = 42; answer")
        .unwrap();
    let export = Export {
        name: "answer",
        arity: 0,
        import_u32: Some("other"),
    };
    let entry_object = export.object(&entry, target).unwrap();
    let helper_object = helper.object("other", 0, target).unwrap();
    assert_eq!(&entry_object[..2], &[0x64, 0x86]); // AMD64 COFF
    let inputs = [
        LinkInput {
            key: "entry",
            bytes: Some(&entry_object),
        },
        LinkInput {
            key: "helper",
            bytes: Some(&helper_object),
        },
    ];
    // Both objects came from this compiler.
    let image = unsafe { LinkOptions::default().link_object_exports(target, &["answer"], &inputs) }
        .unwrap();
    let bytes = image.as_bytes();
    assert!(bytes.starts_with(b"MZ"));
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    assert_eq!(&bytes[pe..pe + 6], b"PE\0\0\x64\x86");
    assert_eq!(&bytes[pe + 8..pe + 12], &[0; 4]); // Reproducible timestamp
    let flags = u16::from_le_bytes(bytes[pe + 22..pe + 24].try_into().unwrap());
    assert_ne!(flags & 0x2000, 0); // DLL
    let header = &bytes[pe + 24..];
    assert_eq!(&header[..2], &[0x0b, 2]); // PE32+
    assert_eq!(&header[16..20], &[0; 4]); // No entry point
    assert_ne!(&header[112..120], &[0; 8]); // Export directory
    assert_eq!(&header[120..128], &[0; 8]); // No imports
    let again = unsafe { LinkOptions::default().link_object_exports(target, &["answer"], &inputs) }
        .unwrap();
    assert_eq!(bytes, again.as_bytes());

    let missing =
        unsafe { LinkOptions::default().link_object_exports(target, &["answer"], &inputs[..1]) }
            .unwrap_err();
    assert_eq!(missing.kind, ErrorKind::Backend);
    assert!(missing.message.contains("other"), "{missing}");

    let elf = helper.object("other", 0, Target::X86_64).unwrap();
    let wrong = [
        inputs[0],
        LinkInput {
            key: "elf",
            bytes: Some(&elf),
        },
    ];
    let mismatch =
        unsafe { LinkOptions::default().link_object_exports(target, &["answer"], &wrong) }
            .unwrap_err();
    assert_eq!(mismatch.kind, ErrorKind::Backend);
    assert!(
        mismatch.message.contains("relocatable object"),
        "{mismatch}"
    );
}

#[test]
fn floating_point_export_needs_no_external_runtime() {
    let target = Target::WindowsX86_64;
    let unit = Compiler::new()
        .check(b"\\ (x : .machine.Float32) -> .machine.Float32 = x")
        .unwrap();
    let object = Export::new("id", 1)
        .with_scalars(&[Scalar::Float32], Scalar::Float32)
        .unwrap()
        .object(&unit, target)
        .unwrap();
    let inputs = [LinkInput {
        key: "entry",
        bytes: Some(&object),
    }];
    let image =
        unsafe { LinkOptions::default().link_object_exports(target, &["id"], &inputs) }.unwrap();
    let bytes = image.as_bytes();
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    let header = &bytes[pe + 24..];
    assert_ne!(&header[112..120], &[0; 8]);
    assert_eq!(&header[120..128], &[0; 8]);
}

#[test]
fn checked_variant_folds_link_into_a_code_only_windows_dll() {
    let target = Target::WindowsX86_64;
    let score = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-score.sigmal"
        ))
        .unwrap();
    let tree = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-expr.sigmal"
        ))
        .unwrap();
    let scalar = VariantField::Scalar;
    let score_object = Export::new("variantScore", 0)
        .variant_object(
            &score,
            &[
                ("Red", &[]),
                ("Green", &[scalar(Scalar::U8)]),
                ("Blue", &[scalar(Scalar::U32), scalar(Scalar::Bool)]),
                ("Float", &[scalar(Scalar::Float32)]),
            ],
            target,
        )
        .unwrap();
    let tree_object = Export::new("evalExpr", 0)
        .variant_object(
            &tree,
            &[
                ("Lit", &[scalar(Scalar::U32)]),
                ("Sub", &[VariantField::Child, VariantField::Child]),
                (
                    "Pick",
                    &[
                        scalar(Scalar::Bool),
                        VariantField::Child,
                        scalar(Scalar::U32),
                        VariantField::Child,
                    ],
                ),
            ],
            target,
        )
        .unwrap();
    assert_eq!(&score_object[..2], &[0x64, 0x86]);
    assert_eq!(&tree_object[..2], &[0x64, 0x86]);
    for (name, object) in [("variantScore", &score_object), ("evalExpr", &tree_object)] {
        let input = [LinkInput {
            key: "entry",
            bytes: Some(object),
        }];
        let image =
            unsafe { LinkOptions::default().link_object_exports(target, &[name], &input) }.unwrap();
        let bytes = image.as_bytes();
        let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
        assert_eq!(&bytes[pe..pe + 6], b"PE\0\0\x64\x86");
        let header = &bytes[pe + 24..];
        assert_ne!(&header[112..120], &[0; 8]); // Exports
        assert_eq!(&header[120..128], &[0; 8]); // No imports
        assert_ne!(&header[136..144], &[0; 8]); // Win64 unwind table
    }
}
