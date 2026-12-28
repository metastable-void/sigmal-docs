// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind, Export, Operation, Scalar};

fn check(source: &str) -> Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}\n{source}"))
}

fn error(source: &str, kind: ErrorKind) {
    let err = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(err.kind, kind, "{err}\n{source}");
}

const NAT: &str = "&{ Nat; Bool; } = .std.core.prelude;";

#[test]
fn a_word_fold_with_a_trailing_argument_keeps_recursive_calls_at_that_argument() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; U64; wrapAdd64; } = .machine;
        walk = \ (n : Nat) (m : U64) -> U64 = ^ n {
            Zero => m;
            S k => wrapAdd64 (walk k m) 1;
        };
        \ (n : U32) (m : U64) -> U64 = walk (.std.low.convert.u32.nat n) m";
    let bound = Export::new("fixedTrailing", 2)
        .with_scalars(&[Scalar::U32, Scalar::U64], Scalar::U64)
        .unwrap();
    let checked = check(source);
    assert!(
        bound
            .llvm_ir(&checked)
            .unwrap()
            .contains("%nat_acc0 = phi i64 [ %arg1, %entry ]")
    );
    let package = checked.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U32 -> .machine.U64 -> .machine.U64")
        .unwrap();
    assert!(bound.llvm_ir(&replayed).unwrap().contains("nat_test0:"));

    let nonrecursive = source.replace("S k => wrapAdd64 (walk k m) 1;", "S k => wrapAdd64 m 1;");
    assert!(
        bound
            .llvm_ir(&check(&nonrecursive))
            .unwrap()
            .contains("icmp ne i64")
    );
    let tail = source.replace(
        "S k => wrapAdd64 (walk k m) 1;",
        "S k => walk k (wrapAdd64 m 1);",
    );
    let tail_checked = check(&tail);
    assert!(
        bound
            .llvm_ir(&tail_checked)
            .unwrap()
            .contains("%nat_acc0 = phi i64 [ %arg1, %entry ]")
    );
    let tail_package = tail_checked.into_proof_package().unwrap();
    let tail_replayed = Compiler::new()
        .replay(
            &tail_package,
            b".machine.U32 -> .machine.U64 -> .machine.U64",
        )
        .unwrap();
    assert!(
        bound
            .llvm_ir(&tail_replayed)
            .unwrap()
            .contains("nat_latch0:")
    );
    let changed_zero = tail.replace("Zero => m;", "Zero => wrapAdd64 m 7;");
    assert_ne!(changed_zero, tail);
    assert!(
        bound
            .llvm_ir(&check(&changed_zero))
            .unwrap()
            .contains("nat_test")
    );
    let duplicate = source.replace(
        "S k => wrapAdd64 (walk k m) 1;",
        "S k => wrapAdd64 (walk k m) (walk k (wrapAdd64 m 1));",
    );
    assert!(bound.llvm_ir(&check(&duplicate)).is_err());
}

#[test]
fn a_word_fold_with_two_fixed_arguments_uses_the_same_call_at_each_step() {
    let source = include_str!("../../book/src/examples/word-nat-fixed-pair.sigmal");
    let bound = Export::new("fixedPair", 3)
        .with_scalars(&[Scalar::U32, Scalar::U32, Scalar::U32], Scalar::U32)
        .unwrap();
    let checked = check(source);
    let ir = bound.llvm_ir(&checked).unwrap();
    assert!(ir.contains("%nat_acc0 = phi i32"));
    let replayed = Compiler::new()
        .replay(
            &checked.into_proof_package().unwrap(),
            b".machine.U32 -> .machine.U32 -> .machine.U32 -> .machine.U32",
        )
        .unwrap();
    assert!(bound.llvm_ir(&replayed).unwrap().contains("nat_test0:"));

    let swapped = source.replace("walk k a b", "walk k b a");
    assert_ne!(swapped, source);
    assert!(bound.llvm_ir(&check(&swapped)).is_err());

    let nonrecursive = source.replace(
        "S k => wrapAdd (wrapMul (walk k a b) 10) (wrapAdd b (low k));",
        "S k => wrapAdd a b;",
    );
    assert_ne!(nonrecursive, source);
    assert!(
        bound
            .llvm_ir(&check(&nonrecursive))
            .unwrap()
            .contains("icmp ne i64")
    );

    let three = r"Nat = .std.core.Nat; &{ U32; wrapAdd; } = .machine;
        walk = \ (n : Nat) (a : U32) (b : U32) (c : U32) -> U32 = ^ n {
            Zero => a;
            S k => wrapAdd (walk k a b c) (wrapAdd b c);
        };
        \ (n : U32) (a : U32) (b : U32) (c : U32) -> U32 =
            walk (.std.low.convert.u32.nat n) a b c";
    assert!(
        check(three)
            .llvm_ir("fixedTriple", 4)
            .unwrap()
            .contains("nat_test")
    );
}

#[test]
fn fixed_argument_detection_leaves_open_tail_state_and_function_arguments_intact() {
    let closed = r"Nat = .std.core.Nat; &{ U32; wrapAdd; wrapMul; } = .machine;
        pow = \ (x : U32) (n : Nat) -> U32 = ^ n {
            Zero => 1;
            S k => wrapMul x (pow x k);
        };
        walk = \ (n : Nat) (a : U32) (b : U32) -> U32 = ^ n {
            Zero => a;
            S k => walk k (wrapAdd a (pow a (.std.low.convert.u32.nat b))) b;
        };
        \ (n : U32) -> U32 = walk (.std.low.convert.u32.nat n) 3 4294967295";
    let ir = check(closed).llvm_ir("closedTail", 1).unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        2
    );

    let function = r"Nat = .std.core.Nat; &{ U32; wrapAdd; } = .machine;
        walk = \ (n : Nat) (f : U32 -> U32) (b : U32) -> U32 = ^ n {
            Zero => f b;
            S k => walk k f b;
        };
        \ (n : U32) (b : U32) -> U32 =
            walk (.std.low.convert.u32.nat n) (\ (x : U32) -> U32 = wrapAdd x 1) b";
    let ir = check(function).llvm_ir("fixedFunction", 2).unwrap();
    assert!(!ir.contains("nat_test"));
    assert!(ir.contains("add i32 %arg1, 1"));
}

#[test]
fn a_tail_call_with_two_scalar_arguments_uses_one_record_state_loop() {
    let source = include_str!("../../book/src/examples/word-nat-tail-fib.sigmal");
    let bound = Export::new("tailFib", 3)
        .with_scalars(&[Scalar::U32, Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap();
    let checked = check(source);
    let ir = bound.llvm_ir(&checked).unwrap();
    assert!(ir.contains("%nat_acc0_0 = phi i64 [ %arg1, %entry ]"));
    assert!(ir.contains("%nat_acc0_1 = phi i64 [ %arg2, %entry ]"));
    assert!(ir.contains("%nat_fold_step0_0 = phi i64 [ %nat_acc0_1"));
    let replayed = Compiler::new()
        .replay(
            &checked.into_proof_package().unwrap(),
            b".machine.U32 -> .machine.U64 -> .machine.U64 -> .machine.U64",
        )
        .unwrap();
    assert!(bound.llvm_ir(&replayed).unwrap().contains("nat_test0:"));

    let three = r"Nat = .std.core.Nat; &{ U32; wrapAdd; } = .machine;
        walk = \ (n : Nat) (a : U32) (b : U32) (c : U32) -> U32 = ^ n {
            Zero => a;
            S k => walk k b c (wrapAdd a b);
        };
        \ (n : U32) (a : U32) (b : U32) (c : U32) -> U32 =
            walk (.std.low.convert.u32.nat n) a b c";
    let ir = check(three).llvm_ir("threeState", 4).unwrap();
    assert!(ir.contains("%nat_acc0_2 = phi i32 [ %arg3, %entry ]"));

    let nested = r"Nat = .std.core.Nat; &{ U32; U64; wrapAdd64; } = .machine;
        fib = \ (n : Nat) (a : U64) (b : U64) -> U64 = ^ n {
            Zero => a;
            S k => fib k b (wrapAdd64 a b);
        };
        \ (n : U32) -> U64 = {
            c = .std.low.convert.u32.nat n;
            p = fib c 0 1;
            fib c p p
        }";
    let ir = Export::new("nestedTail", 1)
        .with_scalars(&[Scalar::U32], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(nested))
        .unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        2
    );

    let non_tail = source.replace(
        "S k => fib k b (wrapAdd64 a b);",
        "S k => wrapAdd64 (fib k a b) 1;",
    );
    assert_ne!(non_tail, source);
    assert!(
        bound
            .llvm_ir(&check(&non_tail))
            .unwrap()
            .contains("nat_test")
    );
    let changed_argument = non_tail.replace("fib k a b", "fib k b a");
    assert!(bound.llvm_ir(&check(&changed_argument)).is_err());

    let index = check(include_str!(
        "../../book/src/examples/word-nat-tail-index.sigmal"
    ));
    let ir = bound.llvm_ir(&index).unwrap();
    assert!(ir.contains("nat_remaining"));
}

#[test]
fn a_tail_call_applies_its_zero_arm_after_an_independent_state_step() {
    let source = include_str!("../../book/src/examples/word-nat-tail-constant.sigmal");
    let ir = Export::new("tailConstant", 3)
        .with_scalars(&[Scalar::U32, Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(source))
        .unwrap();
    assert!(ir.contains("icmp ne i64"));
    assert!(!ir.contains("nat_test"));

    let identity = r"Nat = .std.core.Nat; &{ U64; wrapAdd64; } = .machine;
        keep = \ (n : Nat) (a : U64) (b : U64) -> U64 = ^ n {
            Zero => wrapAdd64 a b;
            S k => keep k a b;
        };
        \ (n : U64) (a : U64) (b : U64) -> U64 =
            keep (.std.low.convert.u64.nat n) a b";
    let bound = Export::new("identityTail", 3)
        .with_scalars(&[Scalar::U64, Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap();
    let ir = bound.llvm_ir(&check(identity)).unwrap();
    assert!(!ir.contains("nat_test"));
    let dead = identity
        .replace("Zero => wrapAdd64 a b;", "Zero => 7;")
        .replace("S k => keep k a b;", "S k => keep k (wrapAdd64 a 1) b;");
    let ir = bound.llvm_ir(&check(&dead)).unwrap();
    assert!(!ir.contains("nat_test"));
}

#[test]
fn a_tail_state_slot_must_keep_one_scalar_type() {
    let source = r"Nat = .std.core.Nat; Bool = .std.core.Bool;
        &{ U32; U64; } = .machine;
        choose = \ (b : Bool) -> $ { 0 } = ^ b { False => U64; True => U32; };
        walk = \ (n : Nat) (b : Bool) (x : choose b) -> U64 = ^ n {
            Zero => 0;
            S k => walk k Bool.False 4294967296;
        };
        \ (n : U32) -> U64 = walk (.std.low.convert.u32.nat n) Bool.True 1";
    assert!(check(source).llvm_ir("changingType", 1).is_err());
}

#[test]
fn a_tail_recursive_record_updates_its_fields_from_the_same_old_state() {
    let checked = check(include_str!(
        "../../book/src/examples/word-nat-record-accumulator.sigmal"
    ));
    let ir = Export::new("recordAcc", 2)
        .with_scalars(&[Scalar::U32, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&checked)
        .unwrap();
    assert!(ir.contains("%nat_acc0_0 = phi i64 [ %arg1, %entry ]"));
    assert!(ir.contains("%nat_acc0_1 = phi i64 [ 1, %entry ]"));
    assert!(ir.contains("%nat_fold_step0_0 = phi i64 [ %nat_acc0_1, %nat_step0 ]"));
    assert!(ir.contains("add i64 %nat_acc0_0, %nat_acc0_1"));
}

#[test]
fn word_backed_nat_steps_read_the_correct_predecessor() {
    let bound = Export::new("wordIndex", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U32)
        .unwrap();
    let checked = check(include_str!(
        "../../book/src/examples/word-nat-index.sigmal"
    ));
    let ir = bound.llvm_ir(&checked).unwrap();
    assert!(ir.contains("%nat_more1 = icmp ult i64 %nat_i1, %nat_i0"));
    assert!(ir.contains("%nat_remaining2 = sub i64 %v4, %nat_i2"));
    let package = checked.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U32 -> .machine.U32 -> .machine.U32")
        .unwrap();
    assert!(bound.llvm_ir(&replayed).unwrap().contains("%nat_pred2"));

    let last = check(include_str!("../../book/src/examples/word-nat-last.sigmal"));
    let ir = Export::new("wordLast", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U32)
        .unwrap()
        .llvm_ir(&last)
        .unwrap();
    assert!(ir.contains("%nat_pred0 = sub i64 %v0, 1"));
    assert!(ir.contains("%nat_more3 = icmp ult i64 %nat_i3, 0"));
}

#[test]
fn word_backed_nat_folds_keep_bool_and_byte_state() {
    let parity = check(include_str!(
        "../../book/src/examples/word-nat-bool-result.sigmal"
    ));
    let ir = Export::new("wordParity", 1)
        .with_scalars(&[Scalar::U32], Scalar::Bool)
        .unwrap()
        .llvm_ir(&parity)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i1 [ false, %entry ]"));
    assert!(ir.contains("select i1 %nat_acc0"));
    let package = parity.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U32 -> .std.core.Bool")
        .unwrap();
    assert!(
        Export::new("replayedParity", 1)
            .with_scalars(&[Scalar::U32], Scalar::Bool)
            .unwrap()
            .llvm_ir(&replayed)
            .unwrap()
            .contains("%nat_acc0 = phi i1")
    );
    let source = include_str!("../../book/src/examples/word-nat-bool-result.sigmal");
    let condition = source.replace(
        "\\ (n : U32) -> Bool = flip (.std.low.convert.u32.nat n)",
        "\\ (n : U32) -> U32 = ^ (flip (.std.low.convert.u32.nat n)) { False => 3; True => 5; }",
    );
    assert_ne!(condition, source);
    let ir = check(&condition).llvm_ir("parityChoice", 1).unwrap();
    assert!(ir.contains("nat_test0:"));
    assert!(ir.contains("select i1 %nat_acc0"));

    let tail = r"Nat = .std.core.Nat; Bool = .std.core.Bool; U32 = .machine.U32;
        walk = \ (n : Nat) (b : Bool) -> Bool = ^ n {
            Zero => b;
            S k => walk k (^ b { False => Bool.True; True => Bool.False; });
        };
        \ (n : U32) (b : Bool) -> Bool = walk (.std.low.convert.u32.nat n) b";
    let bound = Export::new("tailParity", 2)
        .with_scalars(&[Scalar::U32, Scalar::Bool], Scalar::Bool)
        .unwrap();
    let ir = bound.llvm_ir(&check(tail)).unwrap();
    assert!(ir.contains("%nat_acc0 = phi i1 [ %arg1, %entry ]"));
    let changed_zero = tail.replace("Zero => b;", "Zero => Bool.False;");
    assert!(
        !bound
            .llvm_ir(&check(&changed_zero))
            .unwrap()
            .contains("nat_test")
    );

    let byte = check(include_str!(
        "../../book/src/examples/word-nat-byte-result.sigmal"
    ));
    let ir = Export::new("wordByte", 1)
        .with_scalars(&[Scalar::U32], Scalar::U8)
        .unwrap()
        .llvm_ir(&byte)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i8 [ 0, %entry ]"));
    assert!(ir.contains("trunc i32"));

    let signed = check(
        r"Nat = .std.core.Nat; &{ U32; I8; fromBitsI8; } = .machine;
          walk = \ (n : Nat) -> I8 = ^ n { Zero => 0; S _ => fromBitsI8 255; };
          \ (n : U32) -> I8 = walk (.std.low.convert.u32.nat n)",
    );
    let ir = Export::new("wordSigned", 1)
        .with_scalars(&[Scalar::U32], Scalar::I8)
        .unwrap()
        .llvm_ir(&signed)
        .unwrap();
    assert!(ir.contains("define signext i8"));
    assert!(ir.contains("%nat_acc0 = phi i8"));

    let float = check(
        r"Nat = .std.core.Nat; &{ U32; Float32; } = .machine;
          walk = \ (n : Nat) -> Float32 = ^ n { Zero => 1.5; S _ => 2.5; };
          \ (n : U32) -> Float32 = walk (.std.low.convert.u32.nat n)",
    );
    let ir = Export::new("wordFloat", 1)
        .with_scalars(&[Scalar::U32], Scalar::Float32)
        .unwrap()
        .llvm_ir(&float)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i32"));
    assert!(ir.contains("bitcast i32 %nat_acc0 to float"));
}

#[test]
fn fixed_argument_and_record_tail_steps_keep_their_predecessor_order() {
    let fixed = r"Nat = .std.core.Nat; &{ U32; wrapAdd; wrapMul; } = .machine;
        low = \ (n : Nat) -> U32 = ^ n { Zero => 0; S k => wrapAdd (low k) 1; };
        walk = \ (n : Nat) (m : U32) -> U32 = ^ n {
            Zero => m;
            S k => wrapAdd (wrapMul (walk k m) 10) (low k);
        };
        \ (n : U32) (m : U32) -> U32 = walk (.std.low.convert.u32.nat n) m";
    let ir = check(fixed).llvm_ir("fixedIndex", 2).unwrap();
    assert!(ir.contains("icmp ult i64 %nat_i1, %nat_i0"));
    assert!(!ir.contains("nat_remaining"));

    let record = r"Nat = .std.core.Nat; &{ U32; wrapAdd; } = .machine;
        low = \ (n : Nat) -> U32 = ^ n { Zero => 0; S k => wrapAdd (low k) 1; };
        State = &{ a : U32; b : U32; };
        walk = \ (n : Nat) (s : State) -> State = ^ n {
            Zero => s;
            S k => walk k (&{ a = s.b; b = wrapAdd s.a (low k); });
        };
        \ (n : U32) (seed : U32) -> U32 =
            (walk (.std.low.convert.u32.nat n) (&{ a = seed; b = 1; })).a";
    let ir = check(record).llvm_ir("recordIndex", 2).unwrap();
    assert!(ir.contains("nat_remaining"));
    assert!(ir.contains("%nat_acc0_0 = phi i32 [ %arg1, %entry ]"));
}

#[test]
fn a_scalar_nat_step_can_run_nested_scalar_and_record_folds() {
    let checked = check(include_str!(
        "../../book/src/examples/word-nat-scalar-nested-step.sigmal"
    ));
    let ir = Export::new("scalarNestedStep", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U64)
        .unwrap()
        .llvm_ir(&checked)
        .unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        4
    );
    assert!(ir.contains("nat_latch0:\n  %nat_fold_step0 = phi i64"));
}

#[test]
fn a_word_backed_record_fold_shares_its_state_and_accepts_nested_steps() {
    let bound = Export::new("recordFold", 1)
        .with_scalars(&[Scalar::U32], Scalar::U64)
        .unwrap();
    for source in [
        include_str!("../../book/src/examples/word-nat-record-fib.sigmal"),
        include_str!("../../book/src/examples/word-nat-record-swap.sigmal"),
    ] {
        let checked = check(source);
        let ir = bound.llvm_ir(&checked).unwrap();
        assert_eq!(
            ir.lines()
                .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
                .count(),
            1
        );
        assert!(ir.contains("%nat_acc0_0 = phi i64"));
        assert!(ir.contains("%nat_acc0_1 = phi i64"));
        let package = checked.into_proof_package().unwrap();
        let replayed = Compiler::new()
            .replay(&package, b".machine.U32 -> .machine.U64")
            .unwrap();
        assert!(bound.llvm_ir(&replayed).unwrap().contains("nat_test0:"));
    }
    let nested = bound
        .llvm_ir(&check(include_str!(
            "../../book/src/examples/word-nat-record-nested.sigmal"
        )))
        .unwrap();
    assert_eq!(
        nested
            .lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        2
    );
    assert!(nested.contains("%nat_fold_step0_1 = phi i64 [ %v3, %nat_done1 ]"));

    let mixed = bound
        .llvm_ir(&check(include_str!(
            "../../book/src/examples/word-nat-record-mixed.sigmal"
        )))
        .unwrap();
    assert!(mixed.contains("%nat_acc0_0 = phi i32"));
    assert!(mixed.contains("%nat_acc0_2 = phi i1"));

    let constant = Export::new("recordConstant", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(include_str!(
            "../../book/src/examples/word-nat-record-constant.sigmal"
        )))
        .unwrap();
    assert!(!constant.contains("nat_test"));
    assert!(constant.contains("icmp ne i64 %arg0, 0"));
}

#[test]
fn a_record_fold_with_a_fixed_trailing_argument_shares_its_applied_state() {
    let source = include_str!("../../book/src/examples/word-nat-record-trailing.sigmal");
    let checked = check(source);
    let bound = Export::new("trailingRecord", 2)
        .with_scalars(&[Scalar::U32, Scalar::U64], Scalar::U64)
        .unwrap();
    let ir = bound.llvm_ir(&checked).unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        1
    );
    assert!(ir.contains("%nat_acc0_0 = phi i64 [ %arg1, %entry ]"));
    assert!(ir.contains("%nat_acc0_1 = phi i64 [ 1, %entry ]"));
    let package = checked.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U32 -> .machine.U64 -> .machine.U64")
        .unwrap();
    assert!(bound.llvm_ir(&replayed).unwrap().contains("nat_test0:"));

    let changed = source.replace(
        "b = wrapAdd64 old.a old.b;",
        "b = (walk k (wrapAdd64 m 1)).b;",
    );
    assert!(bound.llvm_ir(&check(&changed)).is_err());
}

#[test]
fn record_fold_lowering_keeps_its_flat_state_limits() {
    let bound = Export::new("unsupportedRecord", 1)
        .with_scalars(&[Scalar::U32], Scalar::U64)
        .unwrap();
    for source in [
        r"Nat = .std.core.Nat; &{ U32; U64; wrapAdd64; } = .machine;
          State = &{ a : U64; b : Nat; };
          walk = \ (n : Nat) -> State = ^ n {
              Zero => &{ a = 0; b = 0; };
              S k => { s = walk k; &{ a = wrapAdd64 s.a 1; b = Nat.S s.b; } };
          };
          \ (n : U32) -> U64 = (walk (.std.low.convert.u32.nat n)).a",
        r"Nat = .std.core.Nat; &{ U32; U64; wrapAdd64; } = .machine;
          State = &@{} { a : U64; b : U64; };
          walk = \ (n : Nat) -> State = ^ n {
              Zero => &{ a = 0; b = 1; };
              S k => { s = walk k; &{ a = s.b; b = wrapAdd64 s.a s.b; } };
          };
          \ (n : U32) -> U64 = (walk (.std.low.convert.u32.nat n)).a",
    ] {
        assert!(bound.llvm_ir(&check(source)).is_err(), "{source}");
    }
    let predecessor = r"Nat = .std.core.Nat; &{ U32; U64; wrapAdd64; } = .machine;
          State = &{ a : U64; b : U64; };
          walk = \ (n : Nat) -> State = ^ n {
              Zero => &{ a = 0; b = 1; };
              S k => ^ k {
                  Zero => &{ a = 1; b = 1; };
                  S j => { s = walk k; &{ a = s.b; b = wrapAdd64 s.a s.b; } };
              };
          };
          \ (n : U32) -> U64 = (walk (.std.low.convert.u32.nat n)).a";
    let ir = bound.llvm_ir(&check(predecessor)).unwrap();
    assert!(ir.contains("%nat_i0"));
    assert!(ir.contains("icmp ne i64 %nat_i0, 0"));
}

#[test]
fn a_word_backed_natural_recursor_uses_a_finite_loop() {
    let ir = check(include_str!(
        "../../book/src/examples/word-nat-power.sigmal"
    ))
    .llvm_ir("wordPower", 2)
    .unwrap();
    assert!(ir.contains("icmp ult i64"));
    assert!(ir.contains("phi i64"));
    assert!(ir.contains("mul i32 %arg0"));

    let wide = check(include_str!(
        "../../book/src/examples/word-nat-power64.sigmal"
    ));
    let bound = Export::new("wordPower64", 2);
    let ir = bound
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&wide)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i64"));
    assert!(ir.contains("mul i64 %arg0"));
    let package = wide.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U64 -> .machine.U64 -> .machine.U64")
        .unwrap();
    let ir = bound
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&replayed)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i64"));

    let constant = check(include_str!(
        "../../book/src/examples/word-nat-constant64.sigmal"
    ));
    let ir = Export::new("wordConstant64", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&constant)
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i64 [ 1, %nat_zero0 ], [ 2, %nat_step0 ]"));

    let walk = check(include_str!(
        "../../book/src/examples/word-nat-walk64.sigmal"
    ));
    let ir = bound
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&walk)
        .unwrap();
    assert!(ir.contains("phi i64 [ %v0, %entry ]"));
    assert!(ir.contains("select i1"));

    let predecessor = r"Nat = .std.core.Nat;
        &{ U64; wrapAdd64; } = .machine;
        inspect = \ (n : Nat) -> U64 = ^ n {
            Zero => 0;
            S k => ^ k { Zero => 1; S _ => wrapAdd64 (inspect k) 1; };
        };
        \ (n : U64) -> U64 = inspect (.std.low.convert.u64.nat n)";
    let ir = Export::new("inspectWord64", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(predecessor))
        .unwrap();
    assert!(ir.contains("icmp ne i64 %nat_i0, 0"));

    let direct = r"Nat = .std.core.Nat;
        &{ U64; U32; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1;
            S k => wrapMul 257 (power k);
        };
        \ (w : U64) -> U32 = power (.std.low.convert.u64.nat w)";
    let ir = Export::new("powerWord64", 1)
        .with_scalars(&[Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&check(direct))
        .unwrap();
    assert!(ir.contains("icmp ult i64 %nat_i0, %arg0"));
    assert!(ir.contains("add i64 %nat_i0, 1"));

    let ir = Export::new("constantWord64", 1)
        .with_scalars(&[Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&check(include_str!(
            "../../book/src/examples/word-nat-constant.sigmal"
        )))
        .unwrap();
    assert!(ir.contains("icmp ne i64 %arg0, 0"));
    assert!(!ir.contains("nat_test"));

    let plain = r"&{ U32; U64; } = .machine;
        \ (n : U64) -> U32 = ^ (.std.low.convert.u64.nat n) {
            Zero => 1;
            S _ => 2;
        }";
    let ir = Export::new("plainWord64", 1)
        .with_scalars(&[Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&check(plain))
        .unwrap();
    assert!(ir.contains("icmp ne i64 %arg0, 0"));
    assert!(!ir.contains("nat_test"));

    let identity = r"Nat = .std.core.Nat;
        &{ U32; U64; } = .machine;
        keep = \ (x : U32) (n : Nat) -> U32 = ^ n {
            Zero => x;
            S k => keep x k;
        };
        \ (x : U32) (n : U64) -> U32 =
            keep x (.std.low.convert.u64.nat n)";
    let ir = Export::new("identityWord64", 2)
        .with_scalars(&[Scalar::U32, Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&check(identity))
        .unwrap();
    assert!(ir.contains("ret i32 %arg0"));
    assert!(!ir.contains("nat_test"));

    let branched = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapMul; } = .machine;
        power = \ (base : U32) (n : Nat) -> U32 = ^ n {
            Zero => 1;
            S k => wrapMul base (power base k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (io : &{ read : (U32 -> R) -> R; }) (n : U32) -> R =
            io.read (\ (x : U32) -> R = ^ eqWord x 0 {
                True => done (power 3 (.std.low.convert.u32.nat n));
                False => done (power x (.std.low.convert.u32.nat x));
            })";
    let ir = Export::new("twoWordLoops", 1)
        .with_operations(&[("read", Operation::CallbackU32(0))])
        .unwrap()
        .llvm_ir(&check(branched))
        .unwrap();
    assert!(ir.contains("phi i64 [ 0, %b1 ]"));
    assert!(ir.contains("phi i64 [ 0, %b0 ]"));

    let branch = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapMul; } = .machine;
        factor = \ (n : Nat) -> U32 = ^ n {
            Zero => 1;
            S k => wrapMul 257 (factor k);
        };
        \ (n : U32) -> U32 = factor (^ eqWord n 0 {
            True => .std.low.convert.u32.nat 2;
            False => .std.low.convert.u32.nat 3;
        })";
    let ir = check(branch).llvm_ir("branchWordNat", 1).unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("nat_test"));

    let fake = r"Nat = .std.core.Nat;
        &{ U64; eqWord64; U32; wrapMul; } = .machine;
        fake = \ (w : U64) -> Nat = ^ eqWord64 w 0 {
            True => 0;
            False => 1;
        };
        factor = \ (n : Nat) -> U32 = ^ n {
            Zero => 1;
            S k => wrapMul 257 (factor k);
        };
        \ (w : U64) -> U32 = factor (fake w)";
    let ir = Export::new("fakeWordNat", 1)
        .with_scalars(&[Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&check(fake))
        .unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("nat_test"));
    let package = check(fake).into_proof_package().unwrap();
    let mut tight = Compiler::new();
    tight.limits.steps = 100_000;
    let replayed = tight
        .replay(&package, b".machine.U64 -> .machine.U32")
        .unwrap();
    let ir = Export::new("replayedFakeWordNat", 1)
        .with_scalars(&[Scalar::U64], Scalar::U32)
        .unwrap()
        .llvm_ir(&replayed)
        .unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("nat_test"));

    let predecessor = r"Nat = .std.core.Nat;
        &{ U32; wrapAdd; } = .machine;
        inspect = \ (n : Nat) -> U32 = ^ n {
            Zero => 0;
            S k => ^ k { Zero => 1; S _ => wrapAdd (inspect k) 1; };
        };
        \ (n : U32) -> U32 = inspect (.std.low.convert.u32.nat n)";
    let ir = check(predecessor).llvm_ir("inspectWord", 1).unwrap();
    assert!(ir.contains("icmp ne i64 %nat_i0, 0"));

    let package = check(include_str!(
        "../../book/src/examples/word-nat-power.sigmal"
    ))
    .into_proof_package()
    .unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U32 -> .machine.U32 -> .machine.U32")
        .unwrap();
    let ir = replayed.llvm_ir("replayedWordPower", 2).unwrap();
    assert!(ir.contains("icmp ult i64"));
    assert!(ir.contains("mul i32 %arg0"));
}

#[test]
fn a_word_backed_fold_can_feed_strict_scalar_arithmetic() {
    let source = include_str!("../../book/src/examples/word-nat-after.sigmal");
    let ir = check(source).llvm_ir("wordAfter", 2).unwrap();
    assert!(ir.contains("%nat_acc0 = phi i32"));
    assert!(ir.contains("mul i32 %nat_acc0, 3"));
    assert!(ir.contains("add i32"));
    assert_eq!(ir.matches("%nat_acc0 = phi").count(), 1);

    let source = include_str!("../../book/src/examples/word-nat-after-choice64.sigmal");
    let ir = Export::new("choiceAfter64", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(source))
        .unwrap();
    assert_eq!(ir.matches(" = phi i64").count(), 6);
    assert_eq!(ir.matches("ret i64").count(), 2);

    let nested = include_str!("../../book/src/examples/word-nat-nested.sigmal");
    let ir = check(nested).llvm_ir("wordNested", 1).unwrap();
    assert!(ir.contains("%nat_acc0 = phi i64"));
    assert!(ir.contains("%nat_acc1 = phi i32"));

    let ignored = r"Nat = .std.core.Nat;
        &{ U32; U64; wrapMul64; } = .machine;
        count = \ (n : Nat) -> U64 = ^ n {
            Zero => 1; S k => wrapMul64 2 (count k);
        };
        keep = \ (n : Nat) -> U32 = ^ n {
            Zero => 7; S k => keep k;
        };
        \ (n : U32) -> U32 = keep (.std.low.convert.u64.nat
            (count (.std.low.convert.u32.nat n)))";
    let ir = check(ignored).llvm_ir("ignoredWordCount", 1).unwrap();
    assert!(!ir.contains("nat_test"));
    assert!(ir.contains("ret i32 7"));

    let tested = include_str!("../../book/src/examples/word-nat-test.sigmal");
    let ir = check(tested).llvm_ir("testWordFold", 2).unwrap();
    assert!(ir.contains("%nat_acc0 = phi i32"));
    assert!(ir.contains("%nat_acc1 = phi i32"));

    let bool_arm = include_str!("../../book/src/examples/word-nat-bool.sigmal");
    let ir = Export::new("boolWordFold", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::Bool)
        .unwrap()
        .llvm_ir(&check(bool_arm))
        .unwrap();
    assert!(ir.contains("%nat_acc0 = phi i32"));
    assert_eq!(ir.matches("ret i1").count(), 2);
}

#[test]
fn a_match_operand_runs_only_the_selected_fold() {
    let source = include_str!("../../book/src/examples/word-nat-match-operand.sigmal");
    let ir = Export::new("matchOperand", 3)
        .with_scalars(&[Scalar::U64, Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(source))
        .unwrap();
    assert!(ir.find("br i1 %v0").unwrap() < ir.find("br i1 %v1").unwrap());
    assert!(ir.find("ret i64 9").unwrap() < ir.find("br i1 %v1").unwrap());
    assert!(ir.find("br i1 %v1").unwrap() < ir.find("nat_test0:").unwrap());
    assert!(ir.contains("ret i64 8"));
    assert_eq!(ir.matches("%nat_acc0 = phi").count(), 1);

    let shared = r"Nat = .std.core.Nat;
        &{ U64; eqWord64; wrapAdd64; wrapMul64; } = .machine;
        power = \ (n : Nat) -> U64 = ^ n {
            Zero => 1; S k => wrapMul64 3 (power k);
        };
        \ (n : U64) -> U64 = {
            p = power (.std.low.convert.u64.nat n);
            wrapAdd64 p (^ eqWord64 p 1 { True => p; False => 7; })
        }";
    let ir = Export::new("sharedFold", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(shared))
        .unwrap();
    assert_eq!(ir.matches("%nat_acc0 = phi").count(), 1);
    assert!(ir.contains("select i1"));

    let conditional_test = r"Nat = .std.core.Nat;
        &{ U64; eqWord64; wrapMul64; } = .machine;
        power = \ (n : Nat) -> U64 = ^ n {
            Zero => 1; S k => wrapMul64 3 (power k);
        };
        \ (flag : U64) (n : U64) -> U64 =
            ^ (^ eqWord64 flag 0 {
                True => eqWord64 (power (.std.low.convert.u64.nat n)) 1;
                False => eqWord64 flag 0;
            }) {
                True => power (.std.low.convert.u64.nat n);
                False => 7;
            }";
    let ir = Export::new("conditionalTest", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&check(conditional_test))
        .unwrap();
    assert!(ir.contains("ret i64 7"));
    assert!(ir.contains("nat_test"));
}

#[test]
fn a_projected_choice_runs_only_the_selected_fold() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapAdd; } = .machine;
        twice = \ (n : Nat) -> U32 = ^ n {
            Zero => 0; S k => wrapAdd (twice k) 2;
        };
        \ (flag : U32) (n : U32) -> U32 =
            (^ eqWord flag 0 {
                True => &{ value = twice (.std.low.convert.u32.nat n); };
                False => &{ value = (7 : U32); };
            }).value";
    let unit = check(source);
    let binding = Export::new("projectedFold", 2);
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("nat_test"));
    assert!(ir.find("br i1").unwrap() < ir.find("nat_test").unwrap());
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn a_projected_enum_choice_runs_only_the_selected_fold() {
    let source = include_str!("../../book/src/examples/word-nat-projected-enum.sigmal");
    let unit = check(source);
    let binding = Export::new("projectedEnum", 2);
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("nat_test"));
    assert!(ir.find("br i1").unwrap() < ir.find("nat_test").unwrap());
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn a_fold_shared_with_an_enum_arm_runs_once() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapAdd; } = .machine;
        Mode = #{ Run; Skip; };
        twice = \ (n : Nat) -> U32 = ^ n {
            Zero => 0;
            S k => wrapAdd (twice k) 2;
        };
        \ (flag : U32) (n : U32) -> U32 = {
            p = twice (.std.low.convert.u32.nat n);
            mode = ^ eqWord flag 0 { True => Mode.Run; False => Mode.Skip; };
            wrapAdd ((^ mode {
                Run => &{ value = p; };
                Skip => &{ value = (7 : U32); };
            }).value) p
        }";
    let unit = check(source);
    let binding = Export::new("sharedEnumFold", 2);
    let ir = binding.llvm_ir(&unit).unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test"))
            .count(),
        1
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn two_selected_enum_fields_share_their_fold() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapAdd; } = .machine;
        Mode = #{ Run; Skip; };
        twice = \ (n : Nat) -> U32 = ^ n {
            Zero => 0;
            S k => wrapAdd (twice k) 2;
        };
        \ (flag : U32) (m : U32) (n : U32) -> U32 = {
            r = twice (.std.low.convert.u32.nat m);
            p = twice (.std.low.convert.u32.nat n);
            mode = ^ eqWord flag 0 { True => Mode.Run; False => Mode.Skip; };
            a = (^ mode {
                Run => &{ value = p; };
                Skip => &{ value = (7 : U32); };
            }).value;
            b = (^ mode {
                Run => &{ value = wrapAdd p 1; };
                Skip => &{ value = (9 : U32); };
            }).value;
            wrapAdd r (wrapAdd a b)
        }";
    let unit = check(source);
    let ir = Export::new("selectedEnumFields", 3).llvm_ir(&unit).unwrap();
    assert!(!ir.contains("choice_value"));
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test"))
            .count(),
        3
    );
}

#[test]
fn a_nat_selected_enum_fold_remains_outside_this_lowering() {
    let source = include_str!("../../book/src/examples/word-nat-projected-enum.sigmal").replace(
        "^ eqWord flag 0 {\n        True => Mode.Run;\n        False => Mode.Skip;",
        "^ (.std.low.convert.u32.nat flag) {\n        Zero => Mode.Run;\n        S k => Mode.Skip;",
    );
    let unit = check(&source);
    assert!(Export::new("natSelectedEnum", 2).llvm_ir(&unit).is_err());
}

#[test]
fn correlated_enum_choices_without_folds_keep_their_budget() {
    let mut mode = String::from("Mode.Run");
    for _ in 0..16 {
        mode = format!("step ({mode}) w");
    }
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; } = .machine;
        Mode = #{ Run; Skip; };
        step = \ (m : Mode) (w : U32) -> Mode = ^ m {
            Run => ^ eqWord w 0 { True => Mode.Skip; False => Mode.Run; };
            Skip => ^ eqWord w 0 { True => Mode.Run; False => Mode.Skip; };
        };
        \ (w : U32) -> U32 = {
            mode = MODE_CHAIN;
            (^ mode {
                Run => &{ value = (1 : U32); size = (0 : Nat); };
                Skip => &{ value = (2 : U32); size = (1 : Nat); };
            }).value
        }"
    .replace("MODE_CHAIN", &mode);
    let unit = check(&source);
    let ir = Export::new("enumChain", 1).llvm_ir(&unit).unwrap();
    assert!(!ir.contains("nat_test"));
}

#[test]
fn correlated_boolean_arms_under_an_enum_keep_their_budget() {
    let mut chain = String::from("a0 = Mode.Run; b0 = Mode.Skip;");
    for i in 1..16 {
        chain.push_str(&format!(
            "a{i} = ^ eqWord w 0 {{ True => a{}; False => b{}; }}; \
             b{i} = ^ eqWord w 0 {{ True => b{}; False => a{}; }};",
            i - 1,
            i - 1,
            i - 1,
            i - 1
        ));
    }
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; } = .machine;
        Mode = #{ Run; Skip; };
        \ (w : U32) -> U32 = {
            CHAINS
            (^ a15 {
                Run => &{ value = (1 : U32); size = (0 : Nat); };
                Skip => &{ value = (2 : U32); size = (1 : Nat); };
            }).value
        }"
    .replace("CHAINS", &chain);
    let ir = Export::new("boolEnumChain", 1)
        .llvm_ir(&check(&source))
        .unwrap();
    assert!(!ir.contains("nat_test"));
}

#[test]
fn nested_record_choices_under_an_enum_keep_their_budget() {
    let mut chain = String::from(
        "a0 = &{ value = (1 : U32); size = (0 : Nat); }; \
         b0 = &{ value = (2 : U32); size = (1 : Nat); };",
    );
    for i in 1..16 {
        chain.push_str(&format!(
            "a{i} = ^ eqWord w 0 {{ True => a{}; False => b{}; }}; \
             b{i} = ^ eqWord w 0 {{ True => b{}; False => a{}; }};",
            i - 1,
            i - 1,
            i - 1,
            i - 1
        ));
    }
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; } = .machine;
        Mode = #{ Run; Skip; };
        \ (w : U32) -> U32 = {
            CHAINS
            mode = ^ eqWord w 0 { True => Mode.Run; False => Mode.Skip; };
            (^ mode {
                Run => &{ value = a15.value; size = (0 : Nat); };
                Skip => &{ value = b15.value; size = (1 : Nat); };
            }).value
        }"
    .replace("CHAINS", &chain);
    let ir = Export::new("recordEnumChain", 1)
        .llvm_ir(&check(&source))
        .unwrap();
    assert!(!ir.contains("nat_test"));
}

#[test]
fn a_projected_choice_joins_before_one_foreign_call() {
    let source = include_str!("../../book/src/examples/word-nat-projected-call.sigmal");
    let unit = check(source);
    let binding = Export::new("projectedCall", 2)
        .with_operations(&[("sendWord", Operation::CallU32(1))])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("nat_test"));
    assert!(ir.contains("choice_value"));
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
    let mixed = source
        .replace(
            "True => &{ value = twice (.std.low.convert.u32.nat n); };",
            "True => &{ value = \\ (x : U32) -> U32 = twice (.std.low.convert.u32.nat x); };",
        )
        .replace(
            "False => &{ value = (7 : U32); };",
            "False => &{ value = \\ (_ : U32) -> U32 = 7; };",
        )
        .replace("}).value) done", "}).value n) done");
    assert_ne!(mixed, source);
    let unit = check(&mixed);
    assert_eq!(
        binding
            .llvm_ir(&unit)
            .unwrap()
            .matches("= call i32 @sendWord")
            .count(),
        1
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn a_shared_fold_across_projected_selectors_lowers_once() {
    let source = include_str!("../../book/src/examples/word-nat-shared-projected.sigmal");
    let unit = check(source);
    let binding = Export::new("sharedProjected", 2);
    let ir = binding.llvm_ir(&unit).unwrap();
    assert_eq!(
        ir.lines()
            .filter(|line| line.starts_with("nat_test") && line.ends_with(':'))
            .count(),
        1
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn a_foreign_call_receives_a_completed_word_backed_fold() {
    let source = include_str!("../../book/src/examples/word-nat-call-argument.sigmal");
    let ir = Export::new("foldArg", 1)
        .with_operations(&[("sendWord", Operation::CallU32(1))])
        .unwrap()
        .llvm_ir(&check(source))
        .unwrap();
    assert!(ir.find("nat_done1:").unwrap() < ir.find("= call i32 @sendWord").unwrap());
    assert!(ir.contains("@sendWord(i32 %nat_acc1)"));
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);

    let load = r"Nat = .std.core.Nat;
        &{ U8; U32; wrapAdd; } = .machine;
        count = \ (n : Nat) -> U32 = ^ n {
            Zero => 0; S k => wrapAdd (count k) 1;
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ load : U32 -> (U8 -> R) -> R; })
          (n : U32) -> R =
            ops.load (count (.std.low.convert.u32.nat n))
                (\ (_ : U8) -> R = done 42)";
    let ir = Export::new("foldLoad", 1)
        .with_operations(&[("load", Operation::LoadU8)])
        .unwrap()
        .llvm_ir(&check(load))
        .unwrap();
    assert!(ir.find("nat_done1:").unwrap() < ir.find("load i8").unwrap());
    assert!(ir.contains("getelementptr i8, ptr %ptr0"));

    let branch = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ sendWord : U32 -> (U32 -> R) -> R; })
          (n : U32) -> R = ^ eqWord n 0 {
            True => ops.sendWord 7 done;
            False => ops.sendWord (power (.std.low.convert.u32.nat n)) done;
        }";
    let binding = Export::new("branchFoldArg", 1)
        .with_operations(&[("sendWord", Operation::CallU32(1))])
        .unwrap();
    let checked = check(branch);
    let ir = binding.llvm_ir(&checked).unwrap();
    assert!(ir.contains("%result0 = phi i32 [ %import, %yes0 ], [ %import1, %nat_done2 ]"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }

    let hidden = branch.replace(
        "^ eqWord n 0 {\n            True => ops.sendWord 7 done;\n            False => ops.sendWord (power (.std.low.convert.u32.nat n)) done;\n        }",
        "ops.sendWord (^ eqWord n 0 { True => 7; False => power (.std.low.convert.u32.nat n); }) done",
    );
    assert_ne!(hidden, branch);
    let ir = binding.llvm_ir(&check(&hidden)).unwrap();
    assert!(ir.contains("%choice_value1 = phi i32 [ 7, %choice_yes1 ], [ %nat_acc2, %nat_done2 ]"));
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
}

#[test]
fn a_foreign_argument_joins_the_selected_word_fold_before_one_call() {
    let source = include_str!("../../book/src/examples/word-nat-choice-call-argument.sigmal");
    let checked = check(source);
    let binding = Export::new("foldChoiceArg", 2)
        .with_scalars(&[Scalar::U32, Scalar::U64], Scalar::U32)
        .unwrap()
        .with_operation("sendWord", Operation::CallU32(1))
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    assert!(ir.contains(" = phi i32 [ 7, %choice_yes1 ], [ %nat_acc2, %nat_done2 ]"));
    assert!(ir.find("choice_join1:").unwrap() < ir.find("= call i32 @sendWord").unwrap());
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }

    let after_read = r"Nat = .std.core.Nat;
        &{ U8; U32; eqWord; widen; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{
              load : U32 -> (U8 -> R) -> R;
              sendWord : U32 -> (U32 -> R) -> R;
          }) (n : U32) -> R =
            ops.load 0 (\ (flag : U8) -> R =
                ops.sendWord (^ eqWord (widen flag) 0 {
                    True => 7;
                    False => power (.std.low.convert.u32.nat n);
                }) done)";
    let checked = check(after_read);
    let binding = Export::new("readThenChoice", 1)
        .with_operations(&[
            ("load", Operation::LoadU8),
            ("sendWord", Operation::CallU32(1)),
        ])
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert!(ir.find("load i8").unwrap() < ir.find("choice_yes").unwrap());
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }

    let nested = r"Nat = .std.core.Nat;
        &{ U32; U64; eqWord; wrapAdd; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ sendWord : U32 -> (U32 -> R) -> R; })
          (a : U32) (b : U32) (c : U32) (n : U64) -> R =
            ops.sendWord (wrapAdd
                (^ eqWord a 0 {
                    True => 7;
                    False => ^ eqWord b 0 {
                        True => 9;
                        False => power (.std.low.convert.u64.nat n);
                    };
                })
                (^ eqWord c 0 {
                    True => 11;
                    False => power (.std.low.convert.u64.nat n);
                })) done";
    let checked = check(nested);
    let binding = Export::new("nestedFoldChoices", 4)
        .with_scalars(
            &[Scalar::U32, Scalar::U32, Scalar::U32, Scalar::U64],
            Scalar::U32,
        )
        .unwrap()
        .with_operation("sendWord", Operation::CallU32(1))
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    assert_eq!(
        ir.lines()
            .filter(|line| line.contains("%choice_value") && line.contains(" = phi "))
            .count(),
        3
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }

    let projected = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapAdd; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ sendWord : U32 -> (U32 -> R) -> R; })
          (flag : U32) (n : U32) -> R = {
            x = ^ eqWord flag 0 {
                True => 0;
                False => power (.std.low.convert.u32.nat n);
            };
            row : &{ v : U32; } = ^ eqWord x 0 {
                True => &{ v = 1; };
                False => &{ v = 2; };
            };
            y = ^ eqWord flag 1 {
                True => power (.std.low.convert.u32.nat n);
                False => row.v;
            };
            ops.sendWord (wrapAdd x y) done
        }";
    let checked = check(projected);
    let binding = Export::new("projectedAfterChoice", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U32)
        .unwrap()
        .with_operation("sendWord", Operation::CallU32(1))
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }

    let store = r"Nat = .std.core.Nat;
        Unit = .std.core.Unit;
        &{ U8; U32; eqWord; wrapAdd; } = .machine;
        count = \ (n : Nat) -> U32 = ^ n {
            Zero => 0; S k => wrapAdd (count k) 1;
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ store : U32 -> U8 -> (Unit -> R) -> R; })
          (flag : U32) (n : U32) -> R =
            ops.store (^ eqWord flag 0 {
                True => 0;
                False => count (.std.low.convert.u32.nat n);
            }) 42 (\ (_ : Unit) -> R = done 0)";
    let checked = check(store);
    let binding = Export::new("storeChoice", 2)
        .with_operations(&[("store", Operation::StoreU8)])
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert!(ir.contains("store i8 42, ptr %addr0"));
    assert!(ir.contains("%choice_value1 = phi i32"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }
}

#[test]
fn a_fold_count_can_choose_a_later_shared_fold() {
    let source = r"Nat = .std.core.Nat;
        &{ U64; eqWord64; wrapAdd64; wrapMul64; } = .machine;
        power = \ (n : Nat) -> U64 = ^ n {
            Zero => 1; S k => wrapMul64 3 (power k);
        };
        \ (flag : U64) (n : U64) -> U64 = {
            q = power (.std.low.convert.u64.nat n);
            wrapAdd64
                (power (.std.low.convert.u64.nat (^ eqWord64 flag 0 {
                    True => 7; False => q;
                }))) q
        }";
    let checked = check(source);
    let ir = Export::new("foldCountChoice", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&checked)
        .unwrap();
    assert!(ir.contains("choice_join"));
}

#[test]
fn an_installed_choice_remains_available_inside_later_arms() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; eqWord; wrapAdd; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        \ (R : $ { 0 }) (done : U32 -> R)
          (ops : &{ sendWord : U32 -> (U32 -> R) -> R; })
          (flag : U32) (n : U32) -> R = {
            x = ^ eqWord flag 0 {
                True => power (.std.low.convert.u32.nat n);
                False => 0;
            };
            ops.sendWord (wrapAdd x (^ eqWord flag 0 {
                True => wrapAdd x 1;
                False => x;
            })) done
        }";
    let checked = check(source);
    let binding = Export::new("sharedChoice", 2)
        .with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U32)
        .unwrap()
        .with_operation("sendWord", Operation::CallU32(1))
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert_eq!(ir.matches("= call i32 @sendWord").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }
}

#[test]
fn a_nonrecursive_nat_arm_can_run_another_fold() {
    let source = r"Nat = .std.core.Nat;
        &{ U32; wrapMul; } = .machine;
        power = \ (n : Nat) -> U32 = ^ n {
            Zero => 1; S k => wrapMul 3 (power k);
        };
        choose = \ (n : Nat) (m : Nat) -> U32 = ^ n {
            Zero => 1; S _ => power m;
        };
        \ (n : U32) (m : U32) -> U32 = choose
            (.std.low.convert.u32.nat n) (.std.low.convert.u32.nat m)";
    let checked = check(source);
    let ir = checked.llvm_ir("nestedWordFoldStep", 2).unwrap();
    assert!(ir.contains("nat_nonzero"));
    assert!(ir.contains("nat_test"));
}

#[test]
fn a_nonrecursive_nat_match_skips_the_inactive_zero_fold() {
    let source = include_str!("../../book/src/examples/word-nat-zero-arm-fold.sigmal");
    let checked = check(source);
    let binding = Export::new("inactiveZeroFold", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U32)
        .unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert!(ir.find("nat_nonzero").unwrap() < ir.find("nat_test").unwrap());
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&checked, target).unwrap();
    }
}

#[test]
fn a_pure_choice_can_return_either_word_backed_fold() {
    let source = include_str!("../../book/src/examples/word-nat-choice64.sigmal");
    let choice = check(source);
    let bound = Export::new("choicePower64", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap();
    let ir = bound.llvm_ir(&choice).unwrap();
    assert!(ir.contains("br i1"));
    assert!(ir.contains("%nat_acc0 = phi i64"));
    assert!(ir.contains("%nat_acc1 = phi i64"));
    assert_eq!(ir.matches("ret i64").count(), 2);
    let package = choice.into_proof_package().unwrap();
    let replayed = Compiler::new()
        .replay(&package, b".machine.U64 -> .machine.U64 -> .machine.U64")
        .unwrap();
    assert!(
        bound
            .llvm_ir(&replayed)
            .unwrap()
            .contains("%nat_acc1 = phi i64")
    );

    for (before, after) in [
        (
            "True => power 3 (.std.low.convert.u64.nat n);",
            "True => 0;",
        ),
        (
            "False => power base (.std.low.convert.u64.nat n);",
            "False => 0;",
        ),
    ] {
        let ir = bound
            .llvm_ir(&check(&source.replace(before, after)))
            .unwrap();
        assert_eq!(ir.matches(" = phi i64").count(), 3);
        assert_eq!(ir.matches("ret i64").count(), 2);
    }
    let nested = source
        .replace("True => power 3 (.std.low.convert.u64.nat n);", "True => 0;")
        .replace(
            "False => power base (.std.low.convert.u64.nat n);",
            "False => ^ eqWord64 base 1 { True => 2; False => power base (.std.low.convert.u64.nat n); };",
        );
    let ir = bound.llvm_ir(&check(&nested)).unwrap();
    assert_eq!(ir.matches(" = phi i64").count(), 3);
    assert_eq!(ir.matches("ret i64").count(), 3);

    let scalar = check(
        r"\ (n : .machine.U64) -> .machine.U64 =
        ^ .machine.eqWord64 n 0 { True => 1; False => 2; }",
    );
    let ir = Export::new("scalarChoice", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&scalar)
        .unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("label %b"));

    let compound = check(
        r"\ (a : .machine.U64) (b : .machine.U64) -> .machine.U64 =
        ^ (^ .machine.eqWord64 a 0 {
            True => .machine.eqWord64 b 0;
            False => .std.core.Bool.False;
        }) { True => 1; False => 2; }",
    );
    let ir = Export::new("compoundChoice", 2)
        .with_scalars(&[Scalar::U64, Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&compound)
        .unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("label %b"));

    let fake = check(
        r"Nat = .std.core.Nat;
        &{ U64; eqWord64; } = .machine;
        fake = \ (w : U64) -> Nat = ^ eqWord64 w 0 {
            True => 0; False => 1;
        };
        value = \ (w : U64) -> U64 = ^ fake w { Zero => 0; S _ => 1; };
        \ (w : U64) -> U64 = ^ eqWord64 w 1 {
            True => value w; False => 2;
        }",
    );
    let ir = Export::new("fakeChoice", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .llvm_ir(&fake)
        .unwrap();
    assert!(ir.contains("select i1"));
    assert!(!ir.contains("label %b"));
}

#[test]
fn standard_constructors_and_literals_are_interchangeable() {
    let src = format!(
        r"{NAT}
        Alias = Nat;
        succ = Alias.S;
        pred = \ (n : Nat) -> Nat = ^ n {{ Zero => Nat.Zero; S p => p; }};
        Eq = \ (x : Nat) (y : Nat) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
        atZero : Eq 0 Alias.Zero = Eq.Refl Nat.Zero;
        atTwo : Eq (succ (succ Nat.Zero)) 2 = Eq.Refl 2;
        openProof = \ (n : Nat) -> Eq (pred (succ n)) n = Eq.Refl n;"
    );
    for (expr, expected) in [
        ("pred 0", 0),
        ("pred Alias.Zero", 0),
        ("succ 41", 42),
        ("pred (succ 42)", 42),
        ("pred 43", 42),
        ("^ 43 { S k => k; Zero => 7; }", 42),
        ("^ Nat.Zero { S k => k; Zero => 7; }", 7),
    ] {
        assert_eq!(check(&format!("{src} {expr}")).as_nat(), Some(expected));
    }
    error(&src.replace("Eq.Refl 2", "Eq.Refl 1"), ErrorKind::Invalid);
    error(&src.replace("pred (succ n)", "pred n"), ErrorKind::Invalid);
}

#[test]
fn constructors_check_both_arms_and_preserve_the_standard_brand() {
    for source in [
        "Copy = #{ S(prev : Copy); Zero; }; x : Nat = Copy.Zero; x",
        "Copy = #{ S(prev : Copy); Zero; }; x : Copy = 0; x",
        "^ 0 { Zero => 7; S n => Bool.False; }",
        "^ 0 { S => 7; Zero => 7; }",
        "^ 1 { S k => k; }",
        "Nat.S Bool.True",
        "Nat.Zero 7",
    ] {
        error(&format!("{NAT} {source}"), ErrorKind::Invalid);
    }
    let mut compiler = Compiler::new();
    compiler.add_unit("next", b".std.core.Nat.S").unwrap();
    assert_eq!(compiler.check(b".next 6").unwrap().as_nat(), Some(7));
}

#[test]
fn a_match_sees_one_constructor_across_the_inline_boundary() {
    let max = u128::MAX;
    let src = format!("^ {max} {{ S k => k; Zero => 0; }}");
    assert_eq!(check(&src).as_nat(), Some(max - 1));
    let large = format!("{NAT} Nat.S {max}");
    let above = check(&large);
    assert_eq!(above.as_nat(), None);
    assert_eq!(
        above.nat_le_bytes().unwrap(),
        [vec![0; 16], vec![1]].concat()
    );
    let back = format!("^ ({{ {large} }}) {{ Zero => 0; S k => k; }}");
    assert_eq!(check(&back).as_nat(), Some(max));
    let skip = format!(
        r"{NAT}
        f = \ (n : Nat) -> Nat = ^ n {{ S k => k; Zero => Nat.S n; }};
        f {max}"
    );
    assert_eq!(check(&skip).as_nat(), Some(max - 1));
}

#[test]
fn a_later_field_can_skip_an_expensive_step_in_an_earlier_field() {
    let read = r"&{ Nat; Bool; } = .std.core.prelude;
        advance = \ (n : Nat) (m : Nat) -> Nat = ^ n { Zero => m; S k => advance k (Nat.S m); };
        Pair = #{ Mk(n : Nat)(b : Bool); };
        read = \ (p : Pair) -> Nat = ^ p {
            Mk n b => ^ b { True => 0; False => advance n 1; };
        };";
    let max = u128::MAX;
    let src = format!("{read} read (Pair.Mk {max} Bool.True)");
    assert_eq!(check(&src).as_nat(), Some(0));
    error(&src.replace("Bool.True", "Bool.False"), ErrorKind::Limit);
    assert_eq!(
        check(&format!("{read} read (Pair.Mk 41 Bool.False)")).as_nat(),
        Some(42)
    );
    let immediate = format!(
        r"&{{ Nat; Bool; }} = .std.core.prelude;
        advance = \ (n : Nat) (m : Nat) -> Nat = ^ n {{ Zero => m; S k => advance k (Nat.S m); }};
        Pair = #{{ Mk(n : Nat)(b : Bool); }};
        ^ Pair.Mk {max} Bool.True {{
            Mk n b => ^ b {{ True => 0; False => advance n 1; }};
        }}"
    );
    assert_eq!(check(&immediate).as_nat(), Some(0));
}

#[test]
fn curried_arguments_can_select_a_branch_before_recursing() {
    let src = include_str!("../../book/src/examples/guarded-call.sigmal");
    let (prefix, _) = src.split_once("_ (Bool)").unwrap();
    let max = u128::MAX;
    let call = format!("choose {max} Bool.True");
    for f in [
        prefix.to_owned(),
        prefix.replace(
            "(n : Nat) (skip : Bool) -> Nat",
            r"(n : Nat) -> Bool -> Nat = \ (skip : Bool) -> Nat",
        ),
    ] {
        assert_eq!(check(&format!("{f} {call}")).as_nat(), Some(0));
        assert_eq!(
            check(&format!("{f} partial = choose {max}; partial Bool.True")).as_nat(),
            Some(0)
        );
        assert_eq!(
            check(&format!("{f} choose 41 Bool.False")).as_nat(),
            Some(42)
        );
        error(&format!("{f} choose {max} Bool.False"), ErrorKind::Limit);
        error(&format!("{f} choose {max} 1"), ErrorKind::Invalid);
        error(
            &format!("{f} choose Bool.False Bool.True"),
            ErrorKind::Invalid,
        );
        error(&format!("{f} choose {max} _"), ErrorKind::Invalid);
    }
    let expected = check(".machine.wrapAdd 2").llvm_ir("apply", 1).unwrap();
    assert_eq!(check(src).llvm_ir("apply", 1).unwrap(), expected);
    error(&src.replace("Bool.True", "Bool.False"), ErrorKind::Limit);
    error(
        &src.replace("advance n", "advance skip"),
        ErrorKind::Invalid,
    );

    // A leading pair of closed arguments can leave an open suffix.
    let open = format!(
        r"{prefix}
        pass = \ (n : Nat) (skip : Bool) (x : Nat) -> Nat =
            ^ skip {{ True => x; False => advance n 1; }};
        run = \ (x : Nat) -> Nat = pass {max} Bool.True x;
        run 42"
    );
    assert_eq!(check(&open).as_nat(), Some(42));
}

#[test]
fn a_flag_can_arrive_after_two_separate_applications() {
    let source = include_str!("../../book/src/examples/partial-call.sigmal");
    let last = "wrapAdd (either Bool.True)";
    let max = u128::MAX.to_string();
    let small = source.replace(&max, "41");
    let swapped = source
        .replace("select 2", &format!("select {max}"))
        .replace(&format!("left {max}"), "left 2")
        .replace("Bool.True", "Bool.False");
    let together = source.replace("left = select 2;\neither = left", "either = select 2");
    let direct = check(".machine.wrapAdd 2").llvm_ir("apply", 1).unwrap();
    for program in [source, &swapped, &together] {
        assert_eq!(check(program).llvm_ir("apply", 1).unwrap(), direct);
    }
    error(&source.replace("Bool.True", "Bool.False"), ErrorKind::Limit);
    error(
        &source.replace("count b", "count first"),
        ErrorKind::Invalid,
    );
    assert_eq!(
        check(&small.replace(last, "either Bool.False")).as_u32(),
        Some(41)
    );

    // A consumer can select the inexpensive arm after a resolver boundary.
    let mut c = Compiler::new();
    c.add_unit("pick", source.replace(last, "either").as_bytes())
        .unwrap();
    let result = c.check(b"flag = .std.core.Bool.True; .pick flag").unwrap();
    assert_eq!(result.as_u32(), Some(2));
}

#[test]
fn comparing_or_emitting_an_open_choice_needs_both_delayed_values() {
    let source = include_str!("../../book/src/examples/partial-call.sigmal");
    let last = "wrapAdd (either Bool.True)";
    let small = source.replace(&u128::MAX.to_string(), "41");
    let proof = r"Eq = \ (x : Bool -> U32) (y : Bool -> U32) -> $ { 0 } = #{ Refl : Eq x x; };
        direct = \ (flag : Bool) -> U32 = ^ flag { True => 2; False => 41; };
        witness : Eq either direct = Eq.Refl either;
        either Bool.True";
    assert_eq!(check(&small.replace(last, proof)).as_u32(), Some(2));
    let wrong = proof.replace("False => 41", "False => 42");
    error(&small.replace(last, &wrong), ErrorKind::Invalid);
    error(&source.replace(last, proof), ErrorKind::Limit);

    let runtime = r"\ (x : U32) -> U32 = either (.machine.eqWord x 0)";
    let ir = check(&small.replace(last, runtime))
        .llvm_ir("apply", 1)
        .unwrap();
    assert!(ir.contains("i32 2, i32 41"));
    let big = check(&source.replace(last, runtime));
    assert_eq!(big.llvm_ir("apply", 1).unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn nested_constructor_fields_and_induction_hypotheses_select_the_live_arm() {
    let wrapped = r"&{ Nat; Bool; } = .std.core.prelude;
        advance = \ (n : Nat) (m : Nat) -> Nat = ^ n { Zero => m; S k => advance k (Nat.S m); };
        Wrap = #{ W(b : Bool); };
        Row = #{ Mk(n : Nat)(w : Wrap)(base : Nat); };
        read = \ (row : Row) -> Nat = ^ row {
            Mk n w base => ^ w { W b => ^ b { True => base; False => advance n 1; }; };
        };";
    let src = format!(
        "{wrapped} read (Row.Mk {} (Wrap.W Bool.True) 42)",
        u128::MAX
    );
    assert_eq!(check(&src).as_nat(), Some(42));
    error(&src.replace("Bool.True", "Bool.False"), ErrorKind::Limit);

    let tree = r"Nat = .std.core.Nat;
        advance = \ (n : Nat) (m : Nat) -> Nat = ^ n { Zero => m; S k => advance k (Nat.S m); };
        Tree = #{ Leaf; Node(n : Nat)(child : Tree); };
        fold = \ (t : Tree) -> Nat = ^ t {
            Leaf => 0;
            Node n child => ^ fold child { Zero => 0; S _ => advance n 1; };
        };";
    let src = format!("{tree} fold (Tree.Node {} Tree.Leaf)", u128::MAX);
    assert_eq!(check(&src).as_nat(), Some(0));
    error(&src.replace("Leaf => 0", "Leaf => 1"), ErrorKind::Limit);
}

#[test]
fn a_successor_in_a_level_uses_the_same_constructor() {
    let src = r"&{ Nat; } = .std.core.prelude;
        S = Nat.S;
        universe = \ (u : Nat) -> $ { S u } = $ { u };
        x : $ { S Nat.Zero } = $ { 0 };
        D = \ (u : Nat) -> $ { S u } = #{ K(T : $ { 0 })(A : $ { u }); };
        D.K 1 Nat ($ { 0 })";
    check(src);
    error(
        &src.replace("$ { S u } = #", "$ { u } = #"),
        ErrorKind::Invalid,
    );
    error(
        &src.replace("$ { S u } = $", "$ { u } = $"),
        ErrorKind::Invalid,
    );
    error(&src.replace("S Nat.Zero", "Nat.Zero"), ErrorKind::Invalid);
}

#[test]
fn the_natural_motive_can_distinguish_zero_and_successor() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
        P = \ (n : Nat) -> $ { 0 } = ^ n { Zero => Bool; S _ => Nat; };
        pick = \ (n : Nat) -> P n = ^ n : P { S k => k; Zero => Bool.True; };
        ^ pick 0 { True => pick 43; False => 0; }";
    assert_eq!(check(src).as_nat(), Some(42));
    error(
        &src.replace("Zero => Bool.True", "Zero => 0"),
        ErrorKind::Invalid,
    );
    let successor = check(".std.core.Nat.S");
    assert_eq!(
        successor.llvm_ir("succ", 1).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let higher = r"N = .std.core.Nat;
        use = \ (s : N -> N) -> N = s (s 3);
        use N.S";
    assert_eq!(check(higher).as_nat(), Some(5));
    let at_fn = r"N = .std.core.Nat;
        Eq = \ (x : N -> N) (y : N -> N) -> $ { 0 } = #{ Refl : Eq x x; };
        p : Eq N.S (\ (k : N) -> N = N.S k) = Eq.Refl N.S; p";
    error(at_fn, ErrorKind::Invalid);
}

#[test]
fn book_telescope_and_vector_indices() {
    let tele = include_str!("../../book/src/examples/level-telescope.sigmal");
    check(tele);
    error(
        &tele.replace("$ { S u }", "$ { S len }"),
        ErrorKind::Invalid,
    );
    error(&tele.replace("$ { S u }", "$ { u }"), ErrorKind::Invalid);
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "vector",
            include_bytes!("../../book/src/examples/vector-family.sigmal"),
        )
        .unwrap();
    let pre = "Nat = .std.core.Nat; Vec = .vector;";
    let proofs = include_str!("../../book/src/examples/record-rebuild.sigmal");
    compiler
        .check(format!("{pre} {proofs}").as_bytes())
        .unwrap();
    let value = r"xs : Vec Nat 1 = Vec.Cons Nat 0 42 (Vec.Nil Nat);
        ^ xs { Cons _ x _ => x; Nil => 0; }";
    assert_eq!(
        compiler
            .check(format!("{pre} {value}").as_bytes())
            .unwrap()
            .as_nat(),
        Some(42)
    );
    let bad = value.replace("Vec Nat 1", "Vec Nat 2");
    assert_eq!(
        compiler
            .check(format!("{pre} {bad}").as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_recursive_family_stores_a_dependent_function_at_a_uniform_level() {
    let rows = include_str!("../../book/src/examples/level-rows.sigmal");
    assert_eq!(check(rows).as_nat(), Some(42));
    let storage = rows.replace("-> $ { u } = #{", "-> $ { 0 } = #{");
    let err = Compiler::new().check(storage.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(
        err.message
            .contains("stored field exceeds the family universe"),
        "{err}"
    );
    error(
        &rows.replace("firstAt 0 P 1 Bool.False xs", "firstAt 0 P 1 0 xs"),
        ErrorKind::Invalid,
    );
}

const ADVANCE: &str = r"N = .std.core.Nat;
add = \ (n : N) (i : N) -> N = ^ i {
    Zero => n;
    S k => N.S (add n k);
};
Eq = \ (x : N) (y : N) -> $ { 0 } = #{ Refl : Eq x x; };
offset = \ (n : N) -> N = add n 256;
";

#[test]
fn a_closed_sum_can_supply_a_level_and_a_symbol() {
    let src = format!(
        r"{ADVANCE}
        key = .std.core.NatSym;
        high = 0x1_0000_0000_0000_0000_0000_0000_0000_0000;
        sum = add 17 high;
        below : $ {{ sum }} = $ {{ add high 16 }};
        row = &{{ @{{ key sum }} = 42; }};
        row.@{{ key 340282366920938463463374607431768211473 }}"
    );
    assert_eq!(check(&src).as_nat(), Some(42));
    error(
        &src.replace("add high 16", "add high 17"),
        ErrorKind::Invalid,
    );
    error(&src.replace("11473", "11474"), ErrorKind::Invalid);
    // Equality at every closed input does not justify rewriting a neutral call.
    error(
        &format!(r"{ADVANCE} \ (n : N) -> Eq (add 0 n) n = Eq.Refl n"),
        ErrorKind::Invalid,
    );
}

#[test]
fn fixed_increments_agree_with_a_changing_accumulator() {
    let step = |n| (0..n).fold("x".to_owned(), |t, _| format!("N.S ({t})"));
    for stride in [1, 2, 3, 7, 16] {
        let inc = step(stride);
        let definitions = format!(
            r"N = .std.core.Nat;
            inc = \ (x : N) -> N = {inc};
            fast = \ (base : N) (n : N) -> N = ^ n {{
                Zero => base; S k => inc (fast base k);
            }};
            slow = \ (n : N) (base : N) -> N = ^ n {{
                Zero => base; S k => slow k (inc base);
            }};
            Eq = \ (x : N) (y : N) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};"
        );
        // An unknown start keeps the entire successor chain. Compare
        // against a fold that changes its accumulator at every step.
        let law = format!(
            r"{definitions} \ (x : N) -> Eq (fast (N.S x) 31) (slow 31 (N.S x)) =
                Eq.Refl (fast (N.S x) 31)"
        );
        check(&law);
        error(&law.replace("slow 31", "slow 30"), ErrorKind::Invalid);
        for (base, n) in [(0, 0), (0, 31), (19, 11), (u128::MAX - 2, 5)] {
            let src = format!(
                "{definitions} a = fast {base} {n}; p : Eq a (slow {n} {base}) = Eq.Refl a; a"
            );
            assert_eq!(
                check(&src).nat_le_bytes(),
                check(&format!("{definitions} slow {n} {base}")).nat_le_bytes()
            );
        }
    }
}

#[test]
fn an_open_chain_of_successors_can_be_applied_and_compared() {
    let n = format!("{ADVANCE} offset 10");
    assert_eq!(check(&n).as_nat(), Some(266));
    let equal = format!(r"{ADVANCE} \ (n : N) -> Eq (offset n) (add n 256) = Eq.Refl (offset n)");
    check(&equal);
    error(
        &equal.replace("(add n 256)", "(add n 255)"),
        ErrorKind::Invalid,
    );
    let two =
        format!(r"{ADVANCE} \ (m : N) (n : N) -> Eq (offset n) (offset m) = Eq.Refl (offset n)");
    error(&two, ErrorKind::Invalid);
    let twice = format!(
        r"{ADVANCE}
        twice = \ (x : N) -> N = offset (offset x);
        ^ (twice 0) {{ Zero => 0; S k => k; }}"
    );
    assert_eq!(check(&twice).as_nat(), Some(511));
    let functions = format!(
        r"{ADVANCE}
        Same = \ (f : N -> N) (g : N -> N) -> $ {{ 0 }} = #{{ Refl : Same f f; }};
        p : Same offset (\ (k : N) -> N = add k 256) = Same.Refl offset; p"
    );
    check(&functions);
    error(
        &functions.replace("add k 256", "add k 255"),
        ErrorKind::Invalid,
    );
    let near = u128::MAX - 256;
    assert_eq!(
        check(&format!("{ADVANCE} offset {near}")).as_nat(),
        Some(u128::MAX)
    );
    let cross = format!("{ADVANCE} offset {}", near + 1);
    assert_eq!(
        check(&cross).nat_le_bytes().unwrap(),
        [vec![0; 16], vec![1]].concat()
    );
}

#[test]
fn an_open_universe_bound_counts_the_level_of_the_stored_type() {
    let family = |field| {
        format!(
            r"{ADVANCE} T = \ (n : N) (m : N) -> $ {{ offset n }} = #{{ Wrap : $ {{ {field} }} -> T n m; }}; T"
        )
    };
    for field in ["n", "255", "add n 255"] {
        check(&family(field));
    }
    for field in ["m", "256", "offset n", "add n 275"] {
        error(&family(field), ErrorKind::Invalid);
    }
}

#[test]
fn every_radix_preserves_all_bits_of_a_closed_natural() {
    for digits in [
        format!("0b1{}", "0".repeat(128)),
        format!("0o4{}", "0".repeat(42)),
        format!("0x1{}", "0".repeat(32)),
        "340282366920938463463374607431768211456".to_owned(),
    ] {
        let n = check(&digits);
        assert_eq!(n.as_nat(), None);
        assert_eq!(n.nat_le_bytes().unwrap(), [vec![0; 16], vec![1]].concat());
        assert_eq!(
            check(&format!("^ {digits} {{ Zero => 1; S p => p; }}")).as_nat(),
            Some(u128::MAX)
        );
    }
    assert_eq!(check("0").nat_le_bytes(), Some(vec![]));
    assert_eq!(check("0x0000_00ff").nat_le_bytes(), Some(vec![255]));
    assert_eq!(check("x : .machine.U32 = 42; x").nat_le_bytes(), None);
}

#[test]
fn large_levels_still_compare_exactly_and_recursion_stays_bounded() {
    let big = "340282366920938463463374607431768211456";
    let src = format!(
        r"{NAT}
        id = \ (u : Nat) (A : $ {{ u }}) (x : A) -> A = x;
        A : $ {{ {big} }} = $ {{ {} }};
        id (Nat.S {big}) ($ {{ {big} }}) A",
        u128::MAX
    );
    check(&src);
    error(
        &src.replace(&format!("id (Nat.S {big})"), &format!("id {big}")),
        ErrorKind::Invalid,
    );
    let infer = format!(
        r"{NAT}
        below = \ (u : Nat) (_ : $ {{ Nat.S u }}) -> Nat = u;
        below _ ($ {{ {} }})",
        u128::MAX
    );
    assert_eq!(check(&infer).as_nat(), Some(u128::MAX));
    let next = infer.replace(&u128::MAX.to_string(), big);
    assert_eq!(check(&next).nat_le_bytes(), check(big).nat_le_bytes());
    let fold = format!(
        r"{NAT} count = \ (n : Nat) -> Nat = ^ n {{ Zero => 0; S k => Nat.S (count k); }}; count {big}"
    );
    assert_eq!(check(&fold).nat_le_bytes(), check(big).nat_le_bytes());
    let expensive = fold.replace("Nat.S (count k)", "^ count k { Zero => 1; S _ => 0; }");
    error(&expensive, ErrorKind::Limit);
}
