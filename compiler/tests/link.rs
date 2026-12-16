// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export};

const CONTINUATION: &[u8] = include_bytes!("../../book/src/examples/return-word.sigmal");
const ANSWER: Export<'static> = Export {
    name: "answer",
    arity: 0,
    import_u32: Some("other"),
};

#[test]
fn bind_the_result_of_one_call_before_the_export_arguments() {
    for body in ["7", "word", "wrapAdd word word"] {
        let src = format!("&{{ ... }} = .machine; \\ (word : U32) -> U32 = {body}");
        let checked = Compiler::new().check(src.as_bytes()).unwrap();
        let ir = ANSWER.llvm_ir(&checked).unwrap();
        assert_eq!(ir.matches("call i32 @other()").count(), 1);
        assert!(ir.contains("define i32 @answer()"));
        if body.starts_with("wrapAdd") {
            assert!(ir.contains("add i32 %import, %import"));
        }
        assert!(!checked.llvm_ir("answer", 1).unwrap().contains("@other"));
    }
    let sub = Compiler::new().check(b".machine.wrapSub").unwrap();
    let ir = Export { arity: 1, ..ANSWER }.llvm_ir(&sub).unwrap();
    assert!(ir.contains("define i32 @answer(i32 %arg0)"));
    assert!(ir.contains("sub i32 %import, %arg0"));
}

#[test]
fn reject_bad_bindings_before_emission() {
    for name in [
        "",
        "answer",
        "memory",
        "main",
        "x()\ndeclare void @bad",
        "x\0",
    ] {
        let export = Export {
            import_u32: Some(name),
            ..ANSWER
        };
        assert_eq!(export.validate().unwrap_err().kind, ErrorKind::Unsupported);
    }
    for source in [
        "42",
        "\\ (x : .std.core.Nat) -> .std.core.Nat = x",
        ".machine.wrapSub",
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(ANSWER.llvm_ir(&unit).is_err());
    }
    let unit = Compiler::new().check(CONTINUATION).unwrap();
    assert!(unit.llvm_ir("answer", 0).is_err());
    assert!(ANSWER.llvm_ir(&unit).unwrap().contains("ret i32 %import"));
}

#[cfg(feature = "llvm")]
mod native {
    use super::*;
    use sigmal::{LinkInput, Target, link_objects};

    fn object(target: Target, name: &str, n: u32) -> Vec<u8> {
        Compiler::new()
            .check(format!("x : .machine.U32 = {n}; x").as_bytes())
            .unwrap()
            .object(name, 0, target)
            .unwrap()
    }

    #[test]
    fn link_from_ordered_buffers_and_recover_after_every_failure() {
        let unit = Compiler::new().check(CONTINUATION).unwrap();
        for (target, wrong) in [
            (Target::Wasm32, Target::X86_64),
            (Target::X86_64, Target::Wasm32),
        ] {
            let entry = ANSWER.object(&unit, target).unwrap();
            let other = object(target, "other", 42);
            let key = "@never-a-response-file";
            let link = |bytes: Option<&[u8]>| {
                // Compiler-generated objects and known format mismatches only.
                unsafe { ANSWER.link(&unit, target, &[LinkInput { key, bytes }]) }
            };
            let first = link(Some(&other)).unwrap();
            let missing = link(None).unwrap_err();
            assert_eq!(missing.kind, ErrorKind::InputMissing);
            assert_eq!(missing.unit.as_deref(), Some(key));
            for bytes in [
                &[][..],
                b"INPUT(unwanted)",
                &first,
                &object(wrong, "other", 42),
            ] {
                let error = link(Some(bytes)).unwrap_err();
                assert_eq!(error.kind, ErrorKind::Backend);
                assert_eq!(error.unit.as_deref(), Some(key));
            }
            let unrelated = object(target, "unrelated", 42);
            let error = link(Some(&unrelated)).unwrap_err();
            assert_eq!(error.kind, ErrorKind::Backend);
            assert!(error.message.contains("other"), "{error}");
            assert_ne!(first, link(Some(&object(target, "other", 7))).unwrap());
            let inputs = [
                LinkInput {
                    key: "entry",
                    bytes: Some(&entry),
                },
                LinkInput {
                    key: "-o",
                    bytes: Some(&other),
                },
            ];
            // All objects below were produced by the compiler in this test.
            unsafe {
                assert_eq!(first, link_objects(target, "answer", &inputs).unwrap());
                assert!(link_objects(target, "other", &inputs).is_err());
                assert!(link_objects(target, "answer", &[]).is_err());
                assert!(ANSWER.link(&unit, target, &inputs[0..1]).is_err());
                let extra = LinkInput {
                    key: "extra",
                    bytes: Some(&unrelated),
                };
                assert!(link_objects(target, "answer", &[inputs[0], extra, inputs[1]]).is_ok());
            }
            assert_eq!(first, link(Some(&other)).unwrap());
        }
    }

    #[test]
    fn linker_boundary_symbols_cannot_supply_a_missing_function() {
        let target = Target::X86_64;
        let unit = Compiler::new().check(CONTINUATION).unwrap();
        for name in ["end", "etext", "edata"] {
            let source = format!(
                r"&{{ U32; }} = .machine;
                  \ (R : $ {{ 0 }}) (done : U32 -> R)
                    (ops : &{{ {name} : (U32 -> R) -> R; }}) -> R = ops.{name} done"
            );
            let program = Compiler::new().check(source.as_bytes()).unwrap();
            let export = Export::new("probe", 0);
            let binding = export.with_calls(&[(name, 0)]).unwrap();
            let legacy = Export {
                import_u32: Some(name),
                ..export
            };
            let entry = binding.object(&program, target).unwrap();
            let provider = object(target, name, 42);
            let inputs = [
                LinkInput {
                    key: "entry",
                    bytes: Some(&entry),
                },
                LinkInput {
                    key: "provider",
                    bytes: Some(&provider),
                },
            ];
            // Both inputs were emitted by this compiler for the same target.
            unsafe {
                for result in [
                    binding.link(&program, target, &[]),
                    legacy.link(&unit, target, &[]),
                    link_objects(target, "probe", &inputs[..1]),
                ] {
                    let e = result.expect_err("linker address used as a function");
                    assert_eq!(e.kind, ErrorKind::Backend);
                    assert_eq!(
                        e.message,
                        format!("expected a function definition for {name}")
                    );
                }
                let image = link_objects(target, "probe", &inputs).unwrap();
                assert_eq!(image, binding.link(&program, target, &inputs[1..]).unwrap());
                assert_eq!(image, legacy.link(&unit, target, &inputs[1..]).unwrap());
            }
        }
    }

    #[test]
    fn wasm_rejects_a_wrong_signature_and_an_ignored_unresolved_result() {
        let target = Target::Wasm32;
        let unit = Compiler::new().check(CONTINUATION).unwrap();
        let wrong = unit.object("other", 1, target).unwrap();
        let constant = Compiler::new()
            .check(b"&{ U32; } = .machine; \\ (x : U32) -> U32 = 7")
            .unwrap();
        unsafe {
            let input = LinkInput {
                key: "wrong",
                bytes: Some(&wrong),
            };
            let mismatch = ANSWER.link(&unit, target, &[input]).unwrap_err();
            assert!(mismatch.message.contains("other"), "{mismatch}");
            let missing = ANSWER.link(&constant, target, &[]).unwrap_err();
            assert!(missing.message.contains("other"), "{missing}");
        }
    }
}
