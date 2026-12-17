// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export};

const SOURCE: &str = include_str!("../../book/src/examples/port-transfer.sigmal");
const PROOF: &str = include_str!("../../book/src/examples/port-proof.sigmal");
const IMPORTS: [(&str, usize); 3] = [("samplePort", 1), ("sendWord", 2), ("finishTransfer", 0)];

#[test]
fn the_same_program_accepts_a_pure_model_and_a_foreign_handler() {
    let mut c = Compiler::new();
    c.add_unit("transfer", SOURCE.as_bytes()).unwrap();
    c.check(PROOF.as_bytes()).unwrap();
    let bad = PROOF.replace("k 0 v", "k 0 1");
    assert_eq!(
        c.check(bad.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );

    let program = c.check(b".transfer").unwrap();
    let export = Export::new("transfer", 2);
    let ir = export
        .with_calls(&IMPORTS)
        .unwrap()
        .llvm_ir(&program)
        .unwrap();
    let (before, after) = ir.split_once("br i1").unwrap();
    assert!(before.contains("call i32 @samplePort(i32 %arg0)"));
    assert_eq!(before.matches("call i32").count(), 1);
    assert_eq!(
        after.matches("call i32 @sendWord(i32 %arg0, i32 ").count(),
        1
    );
    assert_eq!(after.matches("call i32 @finishTransfer()").count(), 1);
    assert_eq!(after.matches("ret i32").count(), 1);
    let (branches, tail) = after.split_once("\njoin1:").unwrap();
    assert!(branches.contains("call i32 @sendWord("));
    assert!(!branches.contains("@finishTransfer"));
    assert!(tail.contains("call i32 @finishTransfer()"));
    assert!(!tail.contains("phi "));
    let mut reversed = IMPORTS;
    reversed.reverse();
    assert_eq!(
        ir,
        export
            .with_calls(&reversed)
            .unwrap()
            .llvm_ir(&program)
            .unwrap()
    );
    assert!(export.llvm_ir(&program).is_err());
}

#[test]
fn bindings_must_match_the_entire_checked_record() {
    let e = Export::new("transfer", 2);
    let mut c = Compiler::new();
    c.add_unit("transfer", SOURCE.as_bytes()).unwrap();
    let program = c.check(b".transfer").unwrap();
    for name in ["transfer", "main", "memory", "", "x.y", "x()", "x\n"] {
        assert!(e.with_calls(&[(name, 1)]).is_err());
    }
    for bad in [
        &[("a", 0), ("a", 1)][..],
        &[("a", 0), ("a", 0)],
        &[("a", 65)],
    ] {
        assert!(e.with_calls(bad).is_err());
    }
    assert!(
        Export {
            import_u32: Some("f"),
            ..e
        }
        .with_calls(&IMPORTS)
        .is_err()
    );
    // The operation is still part of the interface when a constant arm drops it.
    let fixed = c
        .check(SOURCE.replace("eqWord v 0", "eqWord 0 0").as_bytes())
        .unwrap();
    for imports in [
        &IMPORTS[..2],
        &[("sendWord", 2), ("finishTransfer", 0), ("samplePort", 2)],
        &[("sendWord", 2), ("finishTransfer", 0), ("other", 1)],
    ] {
        let binding = e.with_calls(imports).unwrap();
        for p in [&program, &fixed] {
            assert_eq!(binding.llvm_ir(p).unwrap_err().kind, ErrorKind::Unsupported);
        }
    }
    let binding = e.with_calls(&IMPORTS).unwrap();
    for wrong in [".transfer (.machine.M (.machine.U32))", ".machine.wrapAdd"] {
        let unit = c.check(wrong.as_bytes()).unwrap();
        assert!(binding.llvm_ir(&unit).is_err());
    }
    assert!(
        Export::new("transfer", 1)
            .with_calls(&IMPORTS)
            .unwrap()
            .llvm_ir(&program)
            .is_err()
    );
}

const PREFIX: &str = r"&{ U32; eqWord; wrapAdd; } = .machine;
\ (R : $ { 0 }) (done : U32 -> R) (ops : &{
    read : (U32 -> R) -> R;
    mix : U32 -> U32 -> (U32 -> R) -> R;
}) (x : U32) -> R = ";
const PAIR: [(&str, usize); 2] = [("read", 0), ("mix", 2)];

#[test]
fn operations_and_continuations_can_be_chosen_at_runtime() {
    let binding = Export::new("probe", 1).with_calls(&PAIR).unwrap();
    for (body, reads, mixes) in [
        (
            r"(^ (eqWord x 0) { True => ops.read; False => ops.mix x 2; }) done",
            1,
            1,
        ),
        (
            r"ops.read (^ (eqWord x 0) { True => done; False => \ (a : U32) -> R = ops.mix a x done; })",
            1,
            1,
        ),
        (
            r"ops.read \ (v : U32) -> R = { t = wrapAdd v x; ^ (eqWord x 0) {True => ops.mix v t done; False => ops.mix t v done;} }",
            1,
            2,
        ),
        (r"ops.read \ (_ : U32) -> R = ops.read done", 2, 0),
    ] {
        let unit = Compiler::new()
            .check(format!("{PREFIX}{body}").as_bytes())
            .unwrap();
        let ir = binding.llvm_ir(&unit).unwrap();
        assert_eq!(ir.matches("call i32 @read(").count(), reads);
        assert_eq!(ir.matches("call i32 @mix(").count(), mixes);
        #[cfg(feature = "llvm")]
        for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
            assert!(!binding.object(&unit, target).unwrap().is_empty());
        }
    }
}

#[test]
fn a_single_request_and_the_nullary_adapter_agree() {
    let f = Compiler::new()
        .check(
            br"&{ ... } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (ops : &{ other : (U32 -> R) -> R; })
          (n : U32) -> R = ops.other \ (v : U32) -> R = done (wrapSub v n)",
        )
        .unwrap();
    let plain = Compiler::new().check(b".machine.wrapSub").unwrap();
    let export = Export::new("diff", 1);
    let ir = export
        .with_calls(&[("other", 0)])
        .unwrap()
        .llvm_ir(&f)
        .unwrap();
    assert_eq!(
        ir,
        Export {
            import_u32: Some("other"),
            ..export
        }
        .llvm_ir(&plain)
        .unwrap()
    );
}

#[test]
fn a_common_continuation_is_emitted_once() {
    let source = include_str!("../../book/src/examples/word-steps.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let binding = Export::new("probe", 1)
        .with_calls(&[("nextWord", 0), ("mix", 2)])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches(" = phi i32 ").count(), 24);
    assert_eq!(ir.matches("call i32").count(), 48);
    assert_eq!(ir.matches("ret i32").count(), 1);
    let distinct = source
        .replace(
            "ops.mix x n k",
            r"ops.mix x n \ (w : U32) -> R = k (wrapAdd w 1)",
        )
        .replace("eqWord;", "eqWord; wrapAdd;");
    let unit = Compiler::new().check(distinct.as_bytes()).unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    // Two different ways to enter a step can rejoin at a later request.
    assert!(ir.contains("add i32"));
    assert!(ir.matches("call i32").count() <= 4 * 24);
    let mut limited = Compiler::new();
    limited.limits.steps = ir.len();
    let checked = limited.check(distinct.as_bytes()).unwrap();
    assert_eq!(
        binding.llvm_ir(&checked).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn nested_decisions_keep_only_the_assumptions_shared_by_all_paths() {
    let body = r"{
        k = \ (n : U32) -> R = ^ eqWord x 99 {
            True => done 101;
            False => ^ eqWord x 0 {
                True => ops.read done;
                False => ops.mix n x done;
            };
        };
        ^ eqWord x 99 {
            True => done 99;
            False => ^ eqWord x 0 {
                True => ops.read k;
                False => ^ eqWord x 1 {
                    True => ops.mix x 1 k;
                    False => ops.mix x 2 k;
                };
            };
        }
    }";
    let binding = Export::new("probe", 1).with_calls(&PAIR).unwrap();
    let unit = Compiler::new()
        .check(format!("{PREFIX}{body}").as_bytes())
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    // All three paths exclude 99. Only one of them knows that x is zero.
    assert_eq!(ir.matches("icmp eq i32 %arg0, 99").count(), 1);
    assert!(!ir.contains("ret i32 101"));
    let (_, tail) = ir.split_once(" = phi i32 ").unwrap();
    assert_eq!(tail.lines().next().unwrap().matches("[ ").count(), 3);
    assert!(tail.contains("icmp eq i32 %arg0, 0"));
    assert!(tail.contains("call i32 @read("));
    assert!(tail.contains("call i32 @mix("));
}

#[test]
fn nested_steps_can_skip_the_second_request() {
    let source = include_str!("../../book/src/examples/saturating-countdown.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let binding = Export::new("countdown", 1)
        .with_calls(&[("nextWord", 0), ("mix", 2)])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("br i1").count(), 3 * 24);
    assert!(
        ir.lines()
            .any(|l| l.contains("phi i32") && l.matches("[ ").count() == 4)
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn unequally_long_call_sequences_share_the_rest_of_the_program() {
    let source = include_str!("../../book/src/examples/countdown.sigmal");
    let binding = Export::new("countdown", 1)
        .with_calls(&[("nextWord", 0), ("mix", 2)])
        .unwrap();
    for (a, b) in [("True", "False"), ("False", "True")] {
        let src = source
            .replace("True =>", &format!("{a} =>"))
            .replace("False => ops.mix", &format!("{b} => ops.mix"));
        let unit = Compiler::new().check(src.as_bytes()).unwrap();
        let ir = binding.llvm_ir(&unit).unwrap();
        assert_eq!(ir.matches("call i32 @nextWord(").count(), 24);
        assert_eq!(ir.matches("call i32 @mix(").count(), 48);
        assert_eq!(ir.matches(" = phi i32 ").count(), 24);
        assert_eq!(ir.matches("ret i32").count(), 1);
        #[cfg(feature = "llvm")]
        for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
            binding.object(&unit, target).unwrap();
        }
    }
}

#[test]
fn a_reused_lambda_does_not_make_its_replies_interchangeable() {
    let binding = Export::new("probe", 1).with_calls(&PAIR).unwrap();
    let template = r"{
        sequence = \ (v : U32) (a : U32) -> R =
            ops.mix v a \ (b : U32) -> R = LAST;
        ^ eqWord x 0 { True => ops.read (sequence 1); False => ops.read (sequence 2); }
    }";
    // Both specializations use the same source binder for a. The first
    // tail captures it, the second can run after either path.
    for (tail, mixes, returns) in [("ops.mix a x done", 4, 2), ("ops.mix x x done", 3, 1)] {
        let body = template.replace("LAST", tail);
        let unit = Compiler::new()
            .check(format!("{PREFIX}{body}").as_bytes())
            .unwrap();
        let ir = binding.llvm_ir(&unit).unwrap();
        assert_eq!(ir.matches("call i32 @read(").count(), 2);
        assert_eq!(ir.matches("call i32 @mix(").count(), mixes);
        assert_eq!(ir.matches("ret i32").count(), returns);
        #[cfg(feature = "llvm")]
        for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
            binding.object(&unit, target).unwrap();
        }
    }
}

#[test]
fn a_foreign_symbol_is_not_a_libc_intrinsic() {
    let unit = Compiler::new()
        .check(
            br"&{ U32; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (ops : &{ abs : U32 -> (U32 -> R) -> R; })
          (n : U32) -> R = ops.abs n \ (_ : U32) -> R = done 7",
        )
        .unwrap();
    let binding = Export::new("absolute", 1)
        .with_calls(&[("abs", 1)])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("declare hidden i32 @abs(i32) nobuiltin"));
    assert!(ir.contains("call i32 @abs(i32 %arg0) nobuiltin"));
}
