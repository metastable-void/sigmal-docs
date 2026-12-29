// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

#[cfg(feature = "llvm-aarch64")]
use sigmal::ErrorKind;
use sigmal::{Compiler, Export, Scalar, Target};

#[test]
fn narrow_scalar_abi_matches_aarch64_c() {
    for (name, scalar, width) in [
        ("U8", Scalar::U8, "i8"),
        ("I8", Scalar::I8, "i8"),
        ("U16", Scalar::U16, "i16"),
        ("I16", Scalar::I16, "i16"),
    ] {
        let source = format!("\\ (x : .machine.{name}) -> .machine.{name} = x");
        let checked = Compiler::new().check(source.as_bytes()).unwrap();
        let export = Export::new("identity", 1)
            .with_scalars(&[scalar], scalar)
            .unwrap();
        let ir = export.llvm_ir_for(&checked, Target::AArch64).unwrap();
        assert!(
            ir.contains(&format!("define {width} @identity({width} %arg0)")),
            "{ir}"
        );
        assert!(!ir.contains("zeroext") && !ir.contains("signext"), "{ir}");
        let x86 = export.llvm_ir_for(&checked, Target::X86_64).unwrap();
        assert!(x86.contains(if name.starts_with('U') {
            "zeroext"
        } else {
            "signext"
        }));
    }
}

#[cfg(feature = "llvm-aarch64")]
#[test]
fn aarch64_objects_link_without_an_implicit_runtime() {
    let checked = Compiler::new()
        .check(b"answer : .machine.U32 = 42; answer")
        .unwrap();
    let export = Export::new("answer", 0);
    let object = export.object(&checked, Target::AArch64).unwrap();
    assert_eq!(&object[..4], b"\x7fELF");
    assert_eq!(object[4], 2); // ELF64
    assert_eq!(&object[16..20], &[1, 0, 0xb7, 0]); // ET_REL, EM_AARCH64

    let linked = unsafe { export.link(&checked, Target::AArch64, &[]) }.unwrap();
    assert_eq!(&linked[..4], b"\x7fELF");
    assert_eq!(&linked[16..20], &[3, 0, 0xb7, 0]); // ET_DYN, EM_AARCH64

    let needs_end = Compiler::new()
        .check(include_bytes!("../../book/src/examples/return-word.sigmal"))
        .unwrap();
    let end = Export {
        name: "answer",
        arity: 0,
        import_u32: Some("end"),
    };
    let error = unsafe { end.link(&needs_end, Target::AArch64, &[]) }.unwrap_err();
    assert_eq!(error.kind, ErrorKind::Backend);
    assert!(
        error.message.contains("function definition for end"),
        "{error}"
    );
}

#[cfg(all(feature = "llvm-aarch64", feature = "llvm-x86", feature = "llvm-wasm"))]
#[test]
fn switching_to_aarch64_does_not_change_other_objects() {
    let checked = Compiler::new()
        .check(b"answer : .machine.U32 = 42; answer")
        .unwrap();
    let export = Export::new("answer", 0);
    for target in [Target::X86_64, Target::Wasm32] {
        let before = export.object(&checked, target).unwrap();
        export.object(&checked, Target::AArch64).unwrap();
        assert_eq!(export.object(&checked, target).unwrap(), before);
    }
}
