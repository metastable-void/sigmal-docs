// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Target};

#[test]
fn target_selection_does_not_limit_ir() {
    let fold = Compiler::new()
        .check(br"&{ ... } = .machine; foldBytes (\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0")
        .unwrap();
    for (target, present, width) in [
        (Target::Wasm32, cfg!(feature = "llvm-wasm"), 32),
        (Target::X86_64, cfg!(feature = "llvm-x86"), 64),
        (Target::WindowsX86_64, cfg!(feature = "llvm-coff"), 64),
    ] {
        let ir = fold.byte_fold_ir("sum", target).unwrap();
        assert!(ir.contains(&format!("ptr %data, i{width} %len")));
        assert_eq!(
            target.require_backend().map_err(|d| d.kind),
            if present {
                Ok(())
            } else {
                Err(ErrorKind::Unsupported)
            }
        );
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        if present {
            assert!(!fold.link_byte_fold("sum", target).unwrap().is_empty());
        } else {
            assert_eq!(
                fold.byte_fold_object("sum", target).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
    }
}

#[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
#[test]
fn unavailable_linker_cannot_request_objects() {
    use sigmal::{LinkInput, LinkOptions};
    let checked = Compiler::new()
        .check(include_bytes!("../../book/src/examples/answer.sigmal"))
        .unwrap();
    for (target, magic) in [(Target::Wasm32, b"\0asm"), (Target::X86_64, b"\x7fELF")] {
        let inputs = [LinkInput {
            key: "entry",
            bytes: None,
        }];
        let link = |target| {
            let mut supply = |_: &str, send: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
                let object = checked
                    .object("answer", 0, target)
                    .expect("provider called for missing target");
                send(&object)
            };
            let options = LinkOptions {
                provider: Some(&mut supply),
                ..Default::default()
            };
            // The only input comes directly from this compiler.
            unsafe { options.link_objects(target, "answer", &inputs) }
        };
        if target.require_backend().is_ok() {
            let image = link(target).unwrap();
            assert!(image.as_bytes().starts_with(magic));
            assert_eq!(image.as_bytes(), checked.link("answer", 0, target).unwrap());
        } else {
            assert_eq!(link(target).unwrap_err().kind, ErrorKind::Unsupported);
            assert_eq!(
                checked.link("answer", 0, target).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
    }
}

#[test]
fn uefi_startup_takes_the_system_table_signature_and_optional_console() {
    use sigmal::{Export, Scalar, Startup};
    let run = Export::new("run", 1);
    let status = run.with_scalars(&[Scalar::U64], Scalar::U64).unwrap();
    assert_eq!(
        Startup::Uefi.validate(&status).map_err(|e| e.kind),
        if cfg!(feature = "llvm-uefi") {
            Ok(())
        } else {
            Err(ErrorKind::Unsupported)
        }
    );
    let callback = |name, ty| {
        run.with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_callback(name, &[ty], Scalar::U64)
            .unwrap()
    };
    let console = callback("outputChar", Scalar::U32);
    assert_eq!(
        Startup::Uefi.validate(&console).is_ok(),
        cfg!(feature = "llvm-uefi")
    );
    for bad in [
        run.with_scalars(&[Scalar::I64], Scalar::U64).unwrap(),
        run.with_scalars(&[Scalar::U64], Scalar::I64).unwrap(),
        Export::new("other", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap(),
        Export::new("run", 0).with_calls(&[]).unwrap(),
    ] {
        let err = Startup::Uefi.validate(&bad).unwrap_err();
        assert!(err.message.contains("U64->U64"), "{err}");
    }
    for bad in [
        callback("other", Scalar::U32),
        callback("outputChar", Scalar::I32),
        run.with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_callback("outputChar", &[Scalar::U32], Scalar::U32)
            .unwrap(),
        run.with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_call("outputChar", &[Scalar::U32], Scalar::U64)
            .unwrap(),
        console.with_call("extra", &[], Scalar::U64).unwrap(),
    ] {
        let err = Startup::Uefi.validate(&bad).unwrap_err();
        assert!(err.message.contains("outputChar"), "{err}");
    }
}

#[cfg(feature = "llvm-uefi")]
#[test]
fn the_same_driver_can_link_efi_after_an_undersized_request() {
    use sigmal::{Export, LinkOptions, Scalar, Startup};
    let source = include_bytes!("../../book/src/examples/firmware-status.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let status = Export::new("run", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap();
    let link = |unit: &sigmal::Checked, output_bytes| {
        LinkOptions {
            provider: Some(&mut |_, _| panic!("EFI startup requested an object")),
            output_bytes,
            ..Default::default()
        }
        .link_program(Startup::Uefi, &status, unit)
    };
    let image = link(&unit, usize::MAX).unwrap();
    let bytes = image.as_bytes();
    assert!(bytes.starts_with(b"MZ"));
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    assert_eq!(&bytes[pe..pe + 6], b"PE\0\0\x64\x86");
    assert_eq!(&bytes[pe + 8..pe + 12], &[0; 4]); // Timestamp
    let header = &bytes[pe + 24..];
    assert_eq!(&header[..2], &[0x0b, 2]); // PE32+
    assert_ne!(&header[16..20], &[0; 4]); // Entry RVA
    assert_eq!(&header[68..70], &[10, 0]); // EFI application
    assert_eq!(&header[120..128], &[0; 8]); // No imports
    for limit in [0, bytes.len() - 1] {
        let err = link(&unit, limit).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Backend);
        assert!(err.message.contains("output byte limit"), "{err}");
        assert_eq!(bytes, link(&unit, bytes.len()).unwrap().as_bytes());
    }
    let wrong = Compiler::new().check(b".machine.wrapAdd 1").unwrap();
    assert!(link(&wrong, usize::MAX).is_err());
    let other = Compiler::new()
        .check(br"\ (x : .machine.U64) -> .machine.U64 = x")
        .unwrap();
    assert_ne!(bytes, link(&other, usize::MAX).unwrap().as_bytes());
    assert!(unit.link("ignored", 1, Target::X86_64).is_err());
    let elf = status.object(&unit, Target::X86_64).unwrap();
    assert!(elf.starts_with(b"\x7fELF"));
    assert_eq!(bytes, link(&unit, bytes.len()).unwrap().as_bytes());
}

#[cfg(feature = "llvm-uefi")]
#[test]
fn efi_console_links_only_when_explicitly_requested() {
    use sigmal::{Export, LinkOptions, Scalar, Startup};
    let console = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/firmware-console.sigmal"
        ))
        .unwrap();
    let pure = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/firmware-status.sigmal"
        ))
        .unwrap();
    let signature = Export::new("run", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap();
    let link = |binding: &sigmal::BoundExport<'_>, unit: &sigmal::Checked| {
        LinkOptions::default().link_program(Startup::Uefi, binding, unit)
    };
    assert!(link(&signature, &console).is_err());
    let writer = signature
        .with_callback("outputChar", &[Scalar::U32], Scalar::U64)
        .unwrap();
    assert!(link(&writer, &pure).is_err());
    let image = link(&writer, &console).unwrap();
    let bytes = image.as_bytes();
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    assert_eq!(&bytes[pe + 24 + 120..pe + 24 + 128], &[0; 8]); // No imports
    assert_eq!(bytes, link(&writer, &console).unwrap().as_bytes());
}
