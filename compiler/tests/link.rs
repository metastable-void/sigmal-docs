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
    use sigmal::{LinkInput, LinkOptions, ProviderError, ProviderResult, Target, link_objects};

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

    include!("../../book/src/examples/package-digest.rs");

    #[test]
    fn a_pending_build_keeps_its_member_when_the_live_snapshot_changes() {
        use sigmal::Lookup;

        let compiler = Compiler::new();
        let resolve = |bias: &[u8]| {
            compiler
                .check_with(
                    include_bytes!("../../book/src/examples/revision-answer.sigmal"),
                    None,
                    |query, offer| match query {
                        Lookup::Text("api") => offer(b"Api"),
                        Lookup::Text("entry") => offer(b"Entry"),
                        Lookup::Text("bias") => offer(b"Bias"),
                        Lookup::Read("Api") => offer(include_bytes!(
                            "../../book/src/examples/revision-api.sigmal"
                        )),
                        Lookup::Read("Entry") => offer(include_bytes!(
                            "../../book/src/examples/revision-entry.sigmal"
                        )),
                        Lookup::Read("Bias") => offer(bias),
                        _ => Err(ProviderError::Missing),
                    },
                )
                .unwrap()
        };
        let answer = Export::new("answer", 0)
            .with_calls(&[("other", 0)])
            .unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            let seven = object(target, "other", 7);
            let nine = object(target, "other", 9);
            let a = (b"n : .api.U32 = 100; n", seven.as_slice());
            let b = (b"n : .api.U32 = 200; n", nine.as_slice());
            let mut live = a;
            let pending = resolve(live.0);
            let pin = sha256(live.1);
            let member = LinkInput {
                key: "member.o",
                bytes: None,
            };
            let direct = |unit: &sigmal::Checked, bytes: &[u8]| {
                // Every version of member.o was emitted by this compiler.
                unsafe {
                    answer.link(
                        unit,
                        target,
                        &[LinkInput {
                            bytes: Some(bytes),
                            ..member
                        }],
                    )
                }
                .unwrap()
            };
            let baseline = direct(&pending, a.1);
            let mut completed = None;
            let mut finish = |cached: Option<&[u8]>| {
                let mut provide = |key: &str, offer: &mut dyn FnMut(&[u8]) -> ProviderResult| {
                    assert_eq!(key, "member.o");
                    // The entry is now compiled. Complete B before resuming A.
                    if completed.is_none() {
                        live = b;
                        completed = Some(direct(&resolve(live.0), live.1));
                    }
                    let bytes = cached.unwrap_or(live.1);
                    for chunk in bytes.chunks(127) {
                        offer(chunk)?;
                    }
                    // A streaming provider may discover the mismatch only at EOF.
                    if sha256(bytes) != pin {
                        return Err(ProviderError::Failed);
                    }
                    Ok(())
                };
                let options = LinkOptions {
                    provider: Some(&mut provide),
                    ..Default::default()
                };
                unsafe { options.link(&answer, &pending, target, &[member]) }
            };
            let err = finish(None).unwrap_err();
            assert_eq!(err.kind, ErrorKind::ProviderFailed);
            assert_eq!(err.unit.as_deref(), Some("member.o"));
            assert_eq!(finish(Some(a.1)).unwrap().as_bytes(), baseline);
            assert_eq!(live, b);
            assert_eq!(completed.unwrap(), direct(&resolve(b.0), b.1));

            // C intentionally combines A's emitted entry with B's member.
            let entry = answer.object(&pending, target).unwrap();
            let inputs = [
                LinkInput {
                    key: "entry",
                    bytes: Some(&entry),
                },
                LinkInput {
                    bytes: Some(b.1),
                    ..member
                },
            ];
            let c = unsafe { link_objects(target, "answer", &inputs) }.unwrap();
            assert_eq!(c, direct(&resolve(a.0), b.1));
            assert_ne!(c, baseline);
        }
    }

    #[test]
    fn provider_runs_in_plan_order_outside_the_linker_and_can_reuse_one_chunk() {
        let unit = Compiler::new().check(CONTINUATION).unwrap();
        let binding = ANSWER.with_calls(&[]).unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            let entry = binding.object(&unit, target).unwrap();
            let other = object(target, "other", 42);
            let extra = object(target, "unused", 7);
            let saved = [
                LinkInput {
                    key: "entry",
                    bytes: Some(&entry),
                },
                LinkInput {
                    key: "inline",
                    bytes: Some(&extra),
                },
                LinkInput {
                    key: "provider\0v1",
                    bytes: Some(&other),
                },
            ];
            // All objects here and in the callback come from the compiler.
            let expected = unsafe { link_objects(target, "answer", &saved) }.unwrap();
            let plan = [
                LinkInput {
                    bytes: None,
                    ..saved[0]
                },
                saved[1],
                LinkInput {
                    bytes: None,
                    ..saved[2]
                },
            ];
            let mut reads = Vec::new();
            let mut run = |provider_bytes, output_bytes| {
                let mut provider = |key: &str, offer: &mut dyn FnMut(&[u8]) -> ProviderResult| {
                    reads.push(key.to_owned());
                    let data = match key {
                        "entry" => &entry,
                        "provider\0v1" => {
                            // A provider can run a nested link without disturbing the pending one.
                            assert_eq!(
                                unsafe { link_objects(target, "answer", &saved) }.unwrap(),
                                expected
                            );
                            &other
                        }
                        _ => panic!("unexpected object read: {key}"),
                    };
                    let mut scratch = [0; 13];
                    for part in data.chunks(13) {
                        scratch[..part.len()].copy_from_slice(part);
                        offer(&scratch[..part.len()])?;
                        scratch.fill(0);
                    }
                    Ok(())
                };
                let opts = LinkOptions {
                    provider: Some(&mut provider),
                    provider_bytes,
                    output_bytes,
                };
                unsafe { opts.link_objects(target, "answer", &plan) }
            };
            let input = entry.len() + other.len();
            let output = expected.len();
            assert_eq!(run(input, output).unwrap().as_bytes(), expected);
            let e = run(input - 1, output).unwrap_err();
            assert_eq!(e.kind, ErrorKind::Backend);
            assert_eq!(e.unit.as_deref(), Some("provider\0v1"));
            assert!(e.message.contains("provider byte limit"));
            for n in [0, output - 1] {
                let e = run(input, n).unwrap_err();
                assert_eq!(e.kind, ErrorKind::Backend);
                assert_eq!(e.unit, None);
                assert!(e.message.contains("output byte limit"));
            }
            assert_eq!(run(input, output).unwrap().as_bytes(), expected);
            assert_eq!(reads, ["entry", "provider\0v1"].repeat(5));
        }
    }

    #[test]
    fn object_failures_stop_before_later_reads_and_never_link_a_prefix() {
        let unit = Compiler::new().check(CONTINUATION).unwrap();
        let binding = ANSWER.with_calls(&[]).unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            let other = object(target, "other", 42);
            let fetch = LinkInput {
                key: "first",
                bytes: None,
            };
            let later = LinkInput {
                key: "second",
                bytes: None,
            };
            for (mode, expected) in [
                ("absent", ErrorKind::InputMissing),
                ("failed", ErrorKind::ProviderFailed),
                ("empty then missing", ErrorKind::ProviderFailed),
                ("full then missing", ErrorKind::ProviderFailed),
                ("full then failed", ErrorKind::ProviderFailed),
                ("ignored refusal", ErrorKind::Backend),
                ("present empty", ErrorKind::Backend),
            ] {
                let mut provider = |key: &str, offer: &mut dyn FnMut(&[u8]) -> ProviderResult| {
                    assert_eq!(key, fetch.key);
                    match mode {
                        "absent" => Err(ProviderError::Missing),
                        "failed" => Err(ProviderError::Failed),
                        "empty then missing" => {
                            offer(&[])?;
                            Err(ProviderError::Missing)
                        }
                        "full then missing" => {
                            offer(&other)?;
                            Err(ProviderError::Missing)
                        }
                        "full then failed" => {
                            offer(&other)?;
                            Err(ProviderError::Failed)
                        }
                        "ignored refusal" => {
                            assert!(offer(&other).is_err());
                            assert!(offer(&[]).is_err());
                            Ok(())
                        }
                        _ => Ok(()),
                    }
                };
                let link = LinkOptions {
                    provider: Some(&mut provider),
                    provider_bytes: if mode == "ignored refusal" {
                        0
                    } else {
                        other.len()
                    },
                    ..Default::default()
                };
                let plan = [fetch, later];
                let count = if mode == "present empty" { 1 } else { 2 };
                // Only compiler-generated bytes or a known empty buffer can reach LLD.
                let error =
                    unsafe { link.link(&binding, &unit, target, &plan[..count]) }.unwrap_err();
                assert_eq!(error.kind, expected, "{mode}");
                assert_eq!(error.unit.as_deref(), Some(fetch.key), "{mode}");
            }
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
