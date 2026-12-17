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
