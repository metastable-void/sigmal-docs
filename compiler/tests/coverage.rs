// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const LOOKUP: &str = concat!(
    "&{ Nat; Bool; } = .std.core; &{ Fin; } = {\n",
    "&{ distance; } = {\n",
    include_str!("../src/check/cases/coverage.sigmal"),
    "};\n",
    include_str!("../../book/src/examples/sequence-types.sigmal"),
    "};\n",
    include_str!("../../book/src/examples/vector-lookup.sigmal")
);
const PROOF: &str = include_str!("../../book/src/examples/vector-lookup-proof.sigmal");
const WORD: &[u8] = include_bytes!("../../book/src/examples/vector-lookup-word.sigmal");
const BINDINGS: &str = include_str!("../../book/src/examples/destructuring-bindings.sigmal");

fn compiler() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit(
        "vector",
        include_bytes!("../../book/src/examples/vector-family.sigmal"),
    )
    .unwrap();
    c.add_unit("stack", STACK.as_bytes()).unwrap();
    c
}

fn reject(source: &str) {
    let e = compiler()
        .check(source.as_bytes())
        .err()
        .unwrap_or_else(|| panic!("unexpected acceptance of {source}"));
    assert_eq!(e.kind, ErrorKind::Invalid, "{source}\n{e}");
    assert!(
        e.span.end > e.span.start && e.span.end <= source.len(),
        "{e}"
    );
}

fn reject_retyped_arm(source: &str) {
    let err = compiler().check(source.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.span.end > err.span.start && err.span.end <= source.len());
    assert!(
        err.message
            .contains("recursive arm substitutes a value of the wrong type"),
        "{err}"
    );
}

#[test]
fn both_lookup_equations_compute_for_open_elements() {
    compiler().check(PROOF.as_bytes()).unwrap();
    compiler().check(LOOKUP.as_bytes()).unwrap();
    reject(&PROOF.replace("Fin.Next k i", "Fin.First k"));
    reject(&LOOKUP.replace("lookup A k tail prev", "lookup A (S k) xs prev"));
    reject(&LOOKUP.replace("Fin 0", "Fin 1"));
    let ir = compiler()
        .check(WORD)
        .unwrap()
        .llvm_ir("lookupWord", 3)
        .unwrap();
    assert!(ir.contains("select i1") && !ir.contains("call "), "{ir}");
}

#[test]
fn bindings_use_the_index_and_check_the_selected_key() {
    let mut c = compiler();
    c.add_unit("bindings", BINDINGS.as_bytes()).unwrap();
    for (key, expected) in [("first", 3), ("second", 7), ("empty", 0)] {
        assert_eq!(
            c.check(format!(".bindings.{key}").as_bytes())
                .unwrap()
                .as_nat(),
            Some(expected)
        );
    }
    reject(&BINDINGS.replace("Off : Reading Bool.False", "Off : Reading Bool.True"));
    reject(&BINDINGS.replace("On n = r; n", "^ r { Off => 7; }"));
    reject(&BINDINGS.replace("On n = r; n", "On n = r; n = 1; n"));
    reject(&BINDINGS.replace("On n = r; n", "^ r { On => 7; }"));
}

const EVEN: &str = r"N = .std.core.Nat; S = N.S;
    E = \ (i : N) -> $ { 0 } = #{ Z : E 0; P : \ (k : N) -> E k -> E (S (S k)); };";

#[test]
fn nested_successors_need_a_visible_clash() {
    let src = format!(
        r"{EVEN}
        absurd = \ (x : E 1) -> $ {{ 0 }} = ^ x {{}};
        down = \ (n : N) (x : E (S (S n))) -> E n = {{ P j prev = x; prev }};
        zero = \ (x : E 0) -> N = ^ x {{ Z => 42; }};
        zero (down 0 (E.P 0 E.Z))"
    );
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    for good in [
        r"\ (n : N) (x : E (S (S n))) -> E (S (S n)) = ^ x { P k prev => x; }",
        r"P k q = E.P 0 E.Z; q",
        r"plus = \ (n : N) (m : N) -> N = ^ m { Zero => n; S k => S (plus n k); };
          \ (x : E (plus 1 1)) -> N = ^ x { P k _ => k; }",
    ] {
        compiler()
            .check(format!("{EVEN} {good}").as_bytes())
            .unwrap();
    }
    for bad in [
        r"\ (n : N) (x : E (S n)) -> N = ^ x {}",
        r"\ (x : E 3) -> N = ^ x {}",
        r"\ (x : E 0) -> N = ^ x { Z => 0; P _ _ => {}; }",
        r"\ (x : E 2) -> N = { P j j = x; 0 }",
        r"\ (x : E 1) -> N = { P _ _ = x; 0 }",
        r"\ (f : N -> N) (x : E (f 0)) -> N = ^ x { Z => 1; }",
    ] {
        reject(&format!("{EVEN} {bad}"));
    }
}

#[test]
fn complete_match_does_not_walk_closed_literals() {
    compiler()
        .check(
            br"N = .std.core.Nat;
        C = \ (n : N) -> $ { 0 } = #{ A : C 1000; B : C 1001; };
        \ (c : C 1001) -> N = ^ c { A => 0; B => 1; }",
        )
        .unwrap();
}

#[test]
fn coverage_never_depends_on_which_value_the_scrutinee_reduces_to() {
    reject(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ A : D 0; B : D 0; C : D 1; };
        ^ D.A { A => 0; }",
    );
    reject(
        r"N = .std.core.Nat; V = .vector;
        \ (n : N) (x : V N n) -> N = { _ (N) = 0; ^ x { Nil => 0; } }",
    );
}

#[test]
fn explicit_motive_is_applied_at_each_constructor_index() {
    let src = r"N = .std.core.Nat; V = .vector;
        M = \ (n : N) (xs : V N n) -> $ { 0 } = V N n;
        rebuild = \ (x : V N 1) -> V N 1 = ^ x : M {
            Cons k h t => V.Cons N k h t;
        };
        Cons _ y _ = rebuild (V.Cons N 0 42 (V.Nil N));
        y";
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("V.Cons N k h t", "V.Cons N 0 h (V.Nil N)"));
}

#[test]
fn transport_preserves_the_prefix_and_all_later_dependencies() {
    let src = r"N = .std.core.Nat; V = .vector; S = N.S;
        C = \ (n : N) -> $ { 0 } = #{
            End : C 0;
            More : \ (p : N) (k : N) (m : N) (xs : V N k) (ys : V N m) -> C (S k);
        };
        get = \ (n : N) (c : C (S n)) -> V N (S n) = ^ c {
            More p k m xs ys => V.Cons N k p xs;
        };
        nil = V.Nil N;
        Cons _ result _ = get 0 (C.More 42 0 1 nil (V.Cons N 0 7 nil));
        result";
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("V.Cons N k p xs", "V.Cons N k p ys"));
    reject(&src.replace("V.Cons N k p xs", "V.Cons N m p ys"));
}

const FIN_EQ: &str = r"N = .std.core.Nat; S = N.S; Fin = .std.core.Fin;
Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";

#[test]
fn transported_fields_can_include_evidence_about_a_previous_field() {
    compiler().check(format!(r"{FIN_EQ}
    Dep = \ (n : N) -> $ {{ 0 }} = #{{ Mk : \ (k : N) (i : Fin k) (p : Eq (Fin k) i i) -> Dep (S k); }};
    get = \ (k : N) (d : Dep (S k)) -> Fin k = ^ d {{ Mk _ i _ => i; }};
    \ (k : N) (i : Fin k) (p : Eq (Fin k) i i) -> Eq (Fin k) (get k (Dep.Mk k i p)) i = Eq.Refl (Fin k) i").as_bytes()).unwrap();
}

#[test]
fn disagreement_is_proved_in_both_directions_and_in_a_fresh_scope() {
    for body in [
        r"\ (p : Eq N 2 1) -> N = ^ p {}",
        r"\ (p : Eq N 1 2) -> N = ^ p {}",
        r"B = .std.core.Bool;
          F = \ (n : B) -> $ { 0 } = #{ Mk : \ (b : B) -> Eq B b b -> F b; No : F B.False; };
          \ (x : F B.True) -> Eq B B.True B.True = ^ x { Mk _ p => p; }",
        r"B = .std.core.Bool; D = \ (b : B) -> $ { 0 } = #{ Yes : D B.True; }; \ (x : D B.False) -> N = ^ x {}",
        r"\ (x : .vector N 1) -> $ { 0 } = ^ x { Cons _ _ _ => N; }",
        r"\ (x : .vector N 0) -> N = { Eq = 0; Empty = 0; pred = 0; Nat = 0; ^ x { Nil => 42; } }",
        r"\ (x : .vector N 0) -> N = ^ x { Nil => 42; Cons _ _ _ => 0; }",
    ] {
        compiler()
            .check(format!("{FIN_EQ} {body}").as_bytes())
            .unwrap();
    }
    compiler()
        .check(format!(r"{FIN_EQ} \ (p : Eq N 100000000 100000001) -> N = ^ p {{}}").as_bytes())
        .unwrap();
}

#[test]
fn coverage_respects_the_carrier_the_expected_type_and_field_scope() {
    for body in [
        r"B = .std.core.Bool;
          D = \ (n : N) (b : B) -> $ { 0 } = #{ Left : D 0 B.True; Right : D 0 B.True; };
          \ (x : D 0 B.True) -> N = ^ x { Left => 1; }",
        r"W = \ (n : .machine.U32) -> $ { 0 } = #{ A : W 0; B : W 1; }; \ (x : W 0) -> N = ^ x { A => 0; }",
        r"\ (f : N -> N) (p : Eq N (S (f 0)) (S (f 1))) -> N = ^ p {}",
        r"\ (i : Fin 0) -> N = { y = ^ i {}; y }",
        r"D = \ (n : N) -> $ { 1 } = #{ One : \ (A : $ { 0 }) -> A -> D 1; Two : D 2; }; One A v = D.One N 42; v",
        r"\ (n : N) (i : Fin n) -> N = ^ i {}",
        r"\ (n : N) (i : Fin (S n)) -> N = { First j = i; j }",
    ] {
        reject(&format!("{FIN_EQ} {body}"));
    }
}

#[test]
fn a_closed_index_fold_checks_direct_children() {
    let source = include_str!("../../book/src/examples/fixed-index-fold.sigmal");
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(2)
    );
    assert!(
        compiler()
            .check(source.as_bytes())
            .unwrap()
            .llvm_ir("depth", 0)
            .unwrap()
            .contains("ret i32 2")
    );
    let complete = source.replace("Done => 0;", "Done => 0; Leaf => 0;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_u32(),
        Some(2)
    );
    reject(&source.replace("depth t", "depth x"));
    assert_eq!(
        compiler()
            .check(
                source
                    .replace(".machine.wrapAdd (depth t) 1", "0")
                    .as_bytes()
            )
            .unwrap()
            .as_u32(),
        Some(0)
    );
    let wrong_child = source
        .replace(
            "Node : T B.True -> T B.True;",
            "Node : T B.True -> T B.True; Flip : T B.False -> T B.True;",
        )
        .replace(
            "Node t => .machine.wrapAdd (depth t) 1;",
            "Node t => .machine.wrapAdd (depth t) 1; Flip t => depth t;",
        );
    reject(&wrong_child);
}

#[test]
fn a_fixed_index_can_omit_an_unreachable_arm_in_a_recursive_fold() {
    let src = br"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{ Leaf : T B.False; Node : T B.True -> T B.True; };
        depth = \ (x : T B.True) -> N = ^ x { Node t => depth t; };
        depth";
    let package = compiler().check(src).unwrap().into_proof_package().unwrap();
    let prefix = core::str::from_utf8(src)
        .unwrap()
        .split("depth =")
        .next()
        .unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> N").as_bytes())
        .unwrap();
}

#[test]
fn a_closed_natural_index_does_not_replace_unrelated_zeroes() {
    let source = r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ Stop : D 0; Go : D 0 -> D 0; Off : D 1; };
        depth = \ (x : D 0) -> N = ^ x {
            Stop => 0; Go t => N.S (depth t);
        };
        depth (D.Go D.Stop)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let open = source.replace("depth (D.Go D.Stop)", "depth");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}D 0 -> N").as_bytes())
        .unwrap();
    reject(&source.replace("depth t", "depth x"));
}

#[test]
fn a_closed_index_alias_keeps_its_identity_in_recursive_arms() {
    let source = r"B = .std.core.Bool; yes = B.True;
        Eq = \ (x : B) (y : B) -> $ { 0 } = #{ Refl : Eq x x; };
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True; Leaf : T B.False; Node : T B.True -> T B.True;
        };
        f = \ (x : T yes) -> Eq yes yes = ^ x {
            Done => Eq.Refl yes; Leaf => Eq.Refl yes; Node t => f t;
        };
        f";
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("f =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T yes -> Eq yes yes").as_bytes())
        .unwrap();
}

#[test]
fn a_written_motive_supports_a_recursive_fold_at_a_closed_index() {
    let source = r"B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True; Leaf : T B.False; Node : T B.True -> T B.True;
        };
        M = \ (b : B) (_ : T b) -> $ { 0 } = .std.core.Nat;
        depth = \ (x : T B.True) -> .std.core.Nat = ^ x : M {
            Done => 0; Node t => .std.core.Nat.S (depth t);
        };
        depth (T.Node T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let complete = source.replace("Done => 0; Node", "Done => 0; Leaf => 0; Node");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    reject(&source.replace("depth t", "depth x"));
}

#[test]
fn a_written_motive_supports_a_closed_index_fold_with_an_accumulator() {
    let source = include_str!("../../book/src/examples/closed-index-accumulator-motive.sigmal");
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    let open = source.replace("sum (T.Node (T.Node T.Done)) 5", "sum");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("sum =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> N -> N").as_bytes())
        .unwrap();
    let complete = source.replace("Done => acc;", "Done => acc; Leaf => acc;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    let indexed = source.replace(
        "M = \\ (b : B) (_ : T b) -> $ { 0 } = N;",
        "M = \\ (b : B) (_ : T b) -> $ { 0 } = ^ b { True => N; False => B; };",
    );
    let indexed_open = indexed.replace("sum (T.Node (T.Node T.Done)) 5", "sum");
    let package = compiler()
        .check(indexed_open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = indexed.split("sum =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> N -> N").as_bytes())
        .unwrap();
    let indexed_complete = indexed.replace("Done => acc;", "Done => acc; Leaf => B.True;");
    assert_eq!(
        compiler()
            .check(indexed_complete.as_bytes())
            .unwrap()
            .as_nat(),
        Some(7)
    );
    let type_acc = source
        .replace("(acc : N) -> N", "(acc : $ { 0 }) -> N")
        .replace("Done => acc;", "Done => 0;")
        .replace("sum (T.Node (T.Node T.Done)) 5", "sum (T.Node T.Done) N");
    assert_eq!(
        compiler().check(type_acc.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let type_acc_open = type_acc.replace("sum (T.Node T.Done) N", "sum");
    let package = compiler()
        .check(type_acc_open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = type_acc.split("sum =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}T B.True -> $ {{ 0 }} -> N").as_bytes(),
        )
        .unwrap();
    reject(&source.replace(
        "M = \\ (b : B) (_ : T b) -> $ { 0 } = N;",
        "M = \\ (b : B) (_ : T b) -> $ { 0 } = B;",
    ));
    let scoped = source
        .replace(
            "M = \\ (b : B)",
            "count = \\ (x : T B.True) -> N = ^ x { Done => 0; Node t => N.S (count t); };\nM = \\ (b : B)",
        )
        .replace(
            "Node t => N.S (sum t acc);",
            "Node t => N.S (sum t (count x));",
        );
    assert_eq!(
        compiler().check(scoped.as_bytes()).unwrap().as_nat(),
        Some(3)
    );
    let scoped_open = scoped.replace("sum (T.Node (T.Node T.Done)) 5", "sum");
    let package = compiler()
        .check(scoped_open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = scoped.split("sum =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> N -> N").as_bytes())
        .unwrap();
    let definitions = source.split("M =").next().unwrap();
    let captured = format!(
        "{definitions}{}",
        r"keep = \ (x : T B.True) (A : $ { 0 }) (a : A) -> A =
            ^ x : (\ (b : B) (_ : T b) -> $ { 0 } = A) {
                Done => a; Node t => keep t A a;
            };
          keep (T.Node T.Done) N 7"
    );
    assert_eq!(
        compiler().check(captured.as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    let captured_open = captured.replace("keep (T.Node T.Done) N 7", "keep");
    let package = compiler()
        .check(captured_open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{definitions}T B.True -> \\ (A : $ {{ 0 }}) -> A -> A").as_bytes(),
        )
        .unwrap();
    let header = source.split("sum =").next().unwrap();
    let nonrecursive = format!(
        "{header}{}",
        r"f = \ (x : T B.True) (u : N) (A : $ { u }) (a : A) -> N = ^ x : M {
            Done => 0; Node t => 1;
        };
        f (T.Node T.Done) 0 N 7"
    );
    assert_eq!(
        compiler().check(nonrecursive.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn a_written_motive_rebinds_a_captured_accumulator_for_each_child() {
    let source = include_str!("../../book/src/examples/closed-index-accumulator-proof.sigmal");
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("f =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (x : T B.True) (acc : N) -> Eq acc acc").as_bytes(),
        )
        .unwrap();
    let closed = source.replace("\nf\n", "\nf (T.Node T.Done) 0\n");
    let package = compiler()
        .check(closed.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}Eq 0 0").as_bytes())
        .unwrap();
    reject(&source.replace("f t (N.S acc)", "f t acc"));
}

#[test]
fn a_written_motive_reindexes_an_accumulator_domain() {
    let source = include_str!("../../book/src/examples/closed-index-indexed-accumulator.sigmal");
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let prefix = source.split("sum =").next().unwrap();
    let call = "sum 1 (T.Step 0 T.Done) (T.Step 0 T.Done)";
    let open = source.replace(call, "sum");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (n : N) (x : T B.True n) (acc : T B.True n) -> N").as_bytes(),
        )
        .unwrap();
    let complete = source.replace("Done => 0;", "Done => 0; FalseDone => 0;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let complete = complete.replace(call, "sum");
    let package = compiler()
        .check(complete.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (n : N) (x : T B.True n) (acc : T B.True n) -> N").as_bytes(),
        )
        .unwrap();
    let captured = format!(
        "{prefix}{}",
        r"keep = \ (n : N) (x : T B.True n) (A : $ { 0 }) (a : A) (acc : T B.True n) -> A =
    ^ x : (\ (b : B) (k : N) (_ : T b k) -> $ { 0 } = A) {
        Done => a;
        Step m t => keep m t A a t;
    };
keep 1 (T.Step 0 T.Done) N 3 (T.Step 0 T.Done)"
    );
    assert_eq!(
        compiler().check(captured.as_bytes()).unwrap().as_nat(),
        Some(3)
    );
    let open = captured.replace("keep 1 (T.Step 0 T.Done) N 3 (T.Step 0 T.Done)", "keep");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!(
                "{prefix}\\ (n : N) (x : T B.True n) (A : $ {{ 0 }}) (a : A) (acc : T B.True n) -> A"
            )
            .as_bytes(),
        )
        .unwrap();
    reject(&source.replace("sum m t t", "sum m t acc"));
    let dependent_index = r"B = .std.core.Bool;
N = .std.core.Nat;
At = \ (b : B) -> $ { 0 } = ^ b { True => N; False => B; };
T = \ (b : B) (n : At b) -> $ { 0 } = #{
    Done : T B.True 0;
    FalseDone : T B.False B.False;
    Step : \ (n : N) -> T B.True n -> T B.True (N.S n);
};
M = \ (b : B) (n : At b) (_ : T b n) -> $ { 0 } = N;
sum = \ (n : N) (x : T B.True n) (acc : T B.True n) -> N =
    ^ x : M { Done => 0; Step m t => sum m t t; };
sum 0 T.Done T.Done";
    let error = compiler().check(dependent_index.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("recursive calls need"), "{error}");
}

#[test]
fn a_variable_index_fold_rebinds_a_subject_dependent_accumulator() {
    let source =
        include_str!("../../book/src/examples/variable-index-dependent-accumulator.sigmal");
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let call =
        "descend 2 (T.Step 1 (T.Step 0 T.Zero))\n    (Eq.Refl (T 2) (T.Step 1 (T.Step 0 T.Zero)))";
    let open = source.replace(call, "descend");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("descend =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (n : N) (x : T n) (a : Eq (T n) x x) -> N").as_bytes(),
        )
        .unwrap();
    reject(&source.replace("Eq.Refl (T k) t", "Eq.Refl (T (N.S k)) (T.Step k t)"));
}

#[test]
fn an_unrelated_dependent_index_does_not_block_a_written_motive() {
    let source = r"B = .std.core.Bool;
N = .std.core.Nat;
At = \ (b : B) -> $ { 0 } = #{ Zero : At B.True; Off : At B.False; };
T = \ (b : B) (i : At b) (n : N) -> $ { 0 } = #{
    Done : T B.True At.Zero 0;
    No : T B.False At.Off 0;
    Step : \ (m : N) -> T B.True At.Zero m -> T B.True At.Zero (N.S m);
};
M = \ (b : B) (i : At b) (n : N) (_ : T b i n) -> $ { 0 } = N;
sum = \ (i : At B.True) (n : N) (x : T B.True i n) (acc : T B.True At.Zero n) -> N =
    ^ x : M { Done => 0; Step m t => sum At.Zero m t t; };
sum At.Zero 1 (T.Step 0 T.Done) (T.Step 0 T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let prefix = source.split("sum =").next().unwrap();
    let open = source.replace("sum At.Zero 1 (T.Step 0 T.Done) (T.Step 0 T.Done)", "sum");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!(
                "{prefix}\\ (i : At B.True) (n : N) (x : T B.True i n) (acc : T B.True At.Zero n) -> N"
            )
            .as_bytes(),
        )
        .unwrap();
}

#[test]
fn a_written_motive_reindexes_two_dependent_indices_together() {
    let source = r"B = .std.core.Bool;
N = .std.core.Nat;
W = \ (n : N) -> $ { 0 } = #{
    Zero : W 0;
    Next : \ (m : N) -> W m -> W (N.S m);
};
T = \ (b : B) (n : N) (w : W n) -> $ { 0 } = #{
    Done : T B.True 0 W.Zero;
    Off : T B.False 0 W.Zero;
    Step : \ (m : N) (j : W m) -> T B.True m j -> T B.True (N.S m) (W.Next m j);
};
M = \ (b : B) (n : N) (w : W n) (_ : T b n w) -> $ { 0 } = N;
f = \ (n : N) (w : W n) (x : T B.True n w) (acc : T B.True n w) -> N =
    ^ x : M { Done => 0; Step m j t => f m j t t; };
f 1 (W.Next 0 W.Zero) (T.Step 0 W.Zero T.Done) (T.Step 0 W.Zero T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let prefix = source.split("f =").next().unwrap();
    let open = source.replace(
        "f 1 (W.Next 0 W.Zero) (T.Step 0 W.Zero T.Done) (T.Step 0 W.Zero T.Done)",
        "f",
    );
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (n : N) (w : W n) (x : T B.True n w) (acc : T B.True n w) -> N")
                .as_bytes(),
        )
        .unwrap();
}

#[test]
fn a_written_motive_inducts_at_a_closed_index() {
    let source = include_str!("../../book/src/examples/closed-index-induction.sigmal");
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("good =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (x : T B.True) -> Good B.True x").as_bytes(),
        )
        .unwrap();
    reject(&source.replace("good t", "good x"));
}

#[test]
fn a_recursive_arm_retypes_the_original_subject_only_with_checked_refinement() {
    let tagged = r"B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Tag : \ (b : B) -> T b; Node : T B.True -> T B.True;
        };
        M = \ (b : B) (_ : T b) -> $ { 0 } = T B.True;
        f = \ (x : T B.True) -> T B.True = ^ x : M {
            Tag b => x; Node t => f t;
        };
        f";
    let package = compiler()
        .check(tagged.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = tagged.split("f =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> T B.True").as_bytes())
        .unwrap();

    let leaf = r"B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True; Leaf : T B.False; Node : T B.True -> T B.True;
        };
        f = \ (x : T B.True) -> T B.True = ^ x {
            Done => x; Leaf => x; Node t => f t;
        };
        f";
    reject_retyped_arm(leaf);
}

#[test]
fn an_unreachable_recursive_constructor_still_has_a_complete_branch() {
    let source = include_str!("../../book/src/examples/fixed-index-fold.sigmal")
        .replace("Leaf : T B.False;", "Leaf : T B.False -> T B.False;")
        .replace("depth (T.Node (T.Node T.Done))", "depth");
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}T B.True -> .machine.U32").as_bytes(),
        )
        .unwrap();
}

#[test]
fn a_refined_nonrecursive_arm_can_share_a_fold() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{ Tag : \ (b : B) -> T b; Node : T B.True -> T B.True; };
        depth = \ (x : T B.True) -> N = ^ x {
            Tag b => 0;
            Node t => N.S (depth t);
        };
        depth (T.Node (T.Tag B.True))";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn a_refined_recursive_field_carries_its_hypothesis() {
    let source = include_str!("../../book/src/examples/refined-recursive-fold.sigmal");
    let result = compiler().check(source.as_bytes()).unwrap();
    assert_eq!(result.as_u32(), Some(1));
    assert!(result.llvm_ir("depth", 0).unwrap().contains("ret i32 1"));
    let open = source.replace("depth (T.Tag B.True T.Done)", "depth");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let header = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{header}T B.True -> .machine.U32").as_bytes(),
        )
        .unwrap();
    let written = source
        .replace(
            "depth =",
            "M = \\ (b : B) (_ : T b) -> $ { 0 } = .machine.U32;\ndepth =",
        )
        .replace("^ x {", "^ x : M {");
    let written_result = compiler().check(written.as_bytes()).unwrap();
    assert_eq!(written_result.as_u32(), Some(1));
    assert!(
        written_result
            .llvm_ir("depth", 0)
            .unwrap()
            .contains("ret i32 1")
    );
    let open = written.replace("depth (T.Tag B.True T.Done)", "depth");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let header = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{header}T B.True -> .machine.U32").as_bytes(),
        )
        .unwrap();
    let omitted = written.replace("Done : T B.True;", "Done : T B.True; Leaf : T B.False;");
    let complete = omitted.replace("Done => 0;", "Done => 0; Leaf => 0;");
    for variant in [&omitted, &complete] {
        assert_eq!(
            compiler().check(variant.as_bytes()).unwrap().as_u32(),
            Some(1)
        );
        let open = variant.replace("depth (T.Tag B.True T.Done)", "depth");
        let package = compiler()
            .check(open.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap();
        let header = open.split("depth =").next().unwrap();
        Compiler::new()
            .replay(
                &package,
                format!("{header}T B.True -> .machine.U32").as_bytes(),
            )
            .unwrap();
    }
    reject(&written.replace("depth t", "depth x"));
    assert_eq!(
        compiler()
            .check(source.replace("Tag b t =>", "Tag _ t =>").as_bytes())
            .unwrap()
            .as_u32(),
        Some(1)
    );
    reject(&source.replace("depth t", "depth x"));
    reject(&open.replace(
        "Tag : \\ (b : B) -> T b -> T b;",
        "Tag : \\ (b : B) -> T B.False -> T b;",
    ));
}

#[test]
fn a_written_subject_motive_refines_a_recursive_child() {
    let source = r"B = .std.core.Bool;
T = \ (b : B) -> $ { 0 } = #{
    Done : T B.True;
    Leaf : T B.False;
    Tag : \ (b : B) -> T b -> T b;
};
Good = \ (b : B) (x : T b) -> $ { 0 } = #{
    Base : Good B.True T.Done;
    Up : \ (b : B) (t : T b) -> Good b t -> Good b (T.Tag b t);
};
M = \ (b : B) (x : T b) -> $ { 0 } = Good b x;
good = \ (x : T B.True) -> Good B.True x = ^ x : M {
    Done => Good.Base;
    Tag b t => Good.Up b t (good t);
};
good";
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("good =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (x : T B.True) -> Good B.True x").as_bytes(),
        )
        .unwrap();
    reject(&source.replace("good t", "good x"));
}

#[test]
fn a_written_motive_refines_a_child_with_a_trailing_accumulator() {
    let source = include_str!("../../book/src/examples/refined-written-accumulator.sigmal");
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(2)
    );
    let call = "sum (T.Tag B.True (T.Tag B.True T.Done)) 0";
    let family = source.split("sum =").next().unwrap();
    for variant in [
        source.to_owned(),
        source.replace("Done => acc;", "Done => acc; Leaf => acc;"),
    ] {
        let open = variant.replace(call, "sum");
        let package = compiler()
            .check(open.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap();
        Compiler::new()
            .replay(&package, format!("{family}T B.True -> N -> N").as_bytes())
            .unwrap();
    }
    let equation = source.replace(
        call,
        r"Eq = \ (n : N) (m : N) -> $ { 0 } = #{
    Refl : \ (k : N) -> Eq k k;
};
step = \ (t : T B.True) (acc : N) ->
    Eq (sum (T.Tag B.True t) acc) (sum t (N.S acc)) =
    Eq.Refl (sum t (N.S acc));
step",
    );
    let package = compiler()
        .check(equation.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = equation.split("step =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!(
                "{prefix}\\ (t : T B.True) (acc : N) -> Eq (sum (T.Tag B.True t) acc) (sum t (N.S acc))"
            )
            .as_bytes(),
        )
        .unwrap();
    reject(&source.replace("sum t (N.S acc)", "sum x (N.S acc)"));
    reject(&source.replace("Done => acc;", "Done => acc; Leaf => missing acc;"));
    reject(&source.replace("Done => acc;", "Done => acc; Leaf => T.Done;"));
    let two = format!(
        "{family}{}",
        r"pair = \ (x : T B.True) (a : N) (b : N) -> N = ^ x : M {
    Done => b;
    Tag c t => pair t b (N.S a);
};
pair (T.Tag B.True (T.Tag B.True T.Done)) 1 4"
    );
    assert_eq!(compiler().check(two.as_bytes()).unwrap().as_nat(), Some(5));
    let equation = two.replace(
        "pair (T.Tag B.True (T.Tag B.True T.Done)) 1 4",
        r"Eq = \ (n : N) (m : N) -> $ { 0 } = #{
    Refl : \ (k : N) -> Eq k k;
};
step = \ (t : T B.True) (a : N) (b : N) ->
    Eq (pair (T.Tag B.True t) a b) (pair t b (N.S a)) =
    Eq.Refl (pair t b (N.S a));
step",
    );
    let package = compiler()
        .check(equation.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = equation.split("step =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!(
                "{prefix}\\ (t : T B.True) (a : N) (b : N) -> Eq (pair (T.Tag B.True t) a b) (pair t b (N.S a))"
            )
            .as_bytes(),
        )
        .unwrap();
    let flip = r"B = .std.core.Bool;
N = .std.core.Nat;
Not = \ (b : B) -> B = ^ b { False => B.True; True => B.False; };
T = \ (b : B) -> $ { 0 } = #{
    Done : T B.True;
    Only : T B.False;
    Flip : \ (b : B) -> T (Not b) -> T b;
};
M = \ (b : B) (_ : T b) -> $ { 0 } = N;
bad = \ (x : T B.True) (acc : N) -> N = ^ x : M {
    Done => acc;
    Flip b t => bad t acc;
};
bad";
    let error = compiler().check(flip.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(
        error
            .message
            .contains("expression does not have the expected type"),
        "{error}"
    );
}

#[test]
fn refined_arms_keep_both_recursive_answers() {
    let source = r"B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True;
            Pair : \ (b : B) -> T b -> T b -> T b;
        };
        depth = \ (x : T B.True) -> .machine.U32 = ^ x {
            Done => 0;
            Pair b l r =>
                .machine.wrapAdd
                    (.machine.wrapAdd (depth l) (depth l))
                    (.machine.wrapAdd (depth r) 1);
        };
        depth (T.Pair B.True (T.Pair B.True T.Done T.Done) T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(3)
    );
}

#[test]
fn a_recursive_field_before_the_refined_index_keeps_its_answer() {
    let source = r"B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True;
            Mixed : \ (first : T B.True) (b : B) (last : T b) -> T b;
        };
        depth = \ (x : T B.True) -> .machine.U32 = ^ x {
            Done => 0;
            Mixed first b last =>
                .machine.wrapAdd
                    (.machine.wrapAdd (depth first) (depth first))
                    (.machine.wrapAdd (depth last) 1);
        };
        step = T.Mixed T.Done B.True T.Done;
        depth (T.Mixed step B.True T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(3)
    );
}

#[test]
fn a_partly_refined_arm_calls_only_the_child_at_the_fixed_index() {
    let source = r"B = .std.core.Bool;
        T = \ (i : B) -> $ { 0 } = #{
            Done : T B.True;
            Leaf : T B.False;
            Two : \ (a : B) (b : B) -> T a -> T b -> T a;
        };
        depth = \ (x : T B.True) -> .machine.U32 = ^ x {
            Done => 0;
            Two a b l r => .machine.wrapAdd (depth l) 1;
        };
        depth (T.Two B.True B.False T.Done T.Leaf)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(1)
    );
    reject(&source.replace("depth l", "depth r"));
}

#[test]
fn a_refined_function_selected_child_keeps_its_answer() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True;
            Step : \ (b : B) -> (N -> T b) -> T b;
        };
        depth = \ (x : T B.True) -> .machine.U32 = ^ x {
            Done => 0;
            Step b f => .machine.wrapAdd (depth (f 0)) 1;
        };
        depth (T.Step B.True (\ (_ : N) -> T B.True = T.Done))";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(1)
    );
}

#[test]
fn fixed_index_coverage_keeps_function_selected_children() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) -> $ { 0 } = #{
            Done : T B.True;
            Leaf : (N -> T B.False) -> T B.False;
            Node : (N -> T B.True) -> T B.True;
        };
        depth = \ (x : T B.True) -> N = ^ x {
            Done => 0;
            Node g => N.S (depth (g 0));
        };
        depth (T.Node (\ (_ : N) -> T B.True = T.Done))";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let open = source.replace("depth (T.Node (\\ (_ : N) -> T B.True = T.Done))", "depth");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(&package, format!("{prefix}T B.True -> N").as_bytes())
        .unwrap();
}

#[test]
fn recursive_coverage_packs_two_closed_indices_together() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (a : B) (b : B) -> $ { 0 } = #{
            Done : T B.True B.True;
            Bad : T B.False B.True;
            Node : T B.True B.True -> T B.True B.True;
        };
        depth = \ (x : T B.True B.True) -> N = ^ x {
            Done => 0;
            Node t => N.S (depth t);
        };
        depth (T.Node T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn a_fixed_index_and_a_varying_index_share_one_recursive_motive() {
    let source = include_str!("../../book/src/examples/mixed-index-fold.sigmal");
    let family = source.split("depth =").next().unwrap();
    let same_type = format!(
        "{family}count = \\ (n : N) (x : T B.True n) -> N = ^ x {{
            Done => n; FalseDone => n;
            Step m t => count m t; Cross m t => n;
            Grow m t => count (N.S m) t;
        }}; count 0 T.Done"
    );
    assert_eq!(
        compiler().check(same_type.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let open_same_type = same_type.replace("count 0 T.Done", "count");
    let package = compiler()
        .check(open_same_type.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{family}\\ (n : N) -> T B.True n -> N").as_bytes(),
        )
        .unwrap();
    let result = compiler().check(source.as_bytes()).unwrap();
    assert_eq!(result.as_u32(), Some(2));
    assert!(result.llvm_ir("depth", 0).unwrap().contains("ret i32 2"));
    let written = source
        .replacen(
            "depth = ",
            "M = \\ (b : B) (n : N) (_ : T b n) -> $ { 0 } = .machine.U32;\ndepth = ",
            1,
        )
        .replacen("= ^ x {\n    Done => 0;", "= ^ x : M {\n    Done => 0;", 1);
    assert_eq!(
        compiler().check(written.as_bytes()).unwrap().as_u32(),
        Some(2)
    );
    let complete = source.replace("Done => 0;", "Done => 0; FalseDone => 0;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_u32(),
        Some(2)
    );
    let crossing = source.replace(
        "depth 0 (T.Grow 0 (T.Step 0 T.Done))",
        "depth 1 (T.Cross 0 T.FalseDone)",
    );
    assert_eq!(
        compiler().check(crossing.as_bytes()).unwrap().as_u32(),
        Some(0)
    );

    let open = source.replace("depth 0 (T.Grow 0 (T.Step 0 T.Done))", "depth");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let header = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{header}\\ (n : N) -> T B.True n -> .machine.U32").as_bytes(),
        )
        .unwrap();

    reject(&source.replace("Cross m t => 0;", "Cross m t => depth m t;"));
    reject(&source.replace("depth m t) 1", "depth (N.S m) t) 1"));
    reject(&source.replace(
        "Grow m t => .machine.wrapAdd (depth (N.S m) t) 1;",
        "Grow m t => depth m (T.Grow m t);",
    ));
    reject(&source.replace("Cross m t => 0;", ""));

    let last = format!(
        "{}last = \\ (n : N) (x : T B.True n) -> N = ^ x {{
            Done => n; Step m t => last m t;
            Cross m t => n; Grow m t => last (N.S m) t;
        }}; last 1 (T.Step 0 T.Done)",
        source.split("depth =").next().unwrap()
    );
    assert_eq!(compiler().check(last.as_bytes()).unwrap().as_nat(), Some(0));
    let complete_last = last.replace("Done => n;", "Done => n; FalseDone => 7;");
    assert_eq!(
        compiler().check(complete_last.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let captured = last.replace("Done => n;", "Done => (\\ (_ : N) -> N = n) 0;");
    assert_eq!(
        compiler().check(captured.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
}

#[test]
fn a_mixed_index_fold_can_carry_a_trailing_accumulator() {
    let source = include_str!("../../book/src/examples/mixed-index-fold.sigmal").replace(
        "depth 0 (T.Grow 0 (T.Step 0 T.Done))",
        "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 0",
    );
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(2)
    );
    let seeded = source.replace(
        "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 0",
        "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 5",
    );
    assert_eq!(
        compiler().check(seeded.as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    let complete = source.replace("Done => acc;", "Done => acc; FalseDone => acc;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_nat(),
        Some(2)
    );
    let shadowed = source.replace("Step m t => sum m t (N.S acc);", "Step acc t => acc;");
    assert_eq!(
        compiler().check(shadowed.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let shadowed_call = source.replace(
        "Step m t => sum m t (N.S acc);",
        "Step acc t => sum acc t (N.S acc);",
    );
    assert_eq!(
        compiler().check(shadowed_call.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let ordinary = source
        .replace("Step m t => sum m t (N.S acc);", "Step m t => acc;")
        .replace("Grow m t => sum (N.S m) t (N.S acc);", "Grow m t => acc;");
    assert_eq!(
        compiler().check(ordinary.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let ordinary_seeded = ordinary.replace(
        "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 0",
        "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 5",
    );
    assert_eq!(
        compiler()
            .check(ordinary_seeded.as_bytes())
            .unwrap()
            .as_nat(),
        Some(5)
    );
    let fixed = source
        .replace("sum = \\ (n : N)", "sum = \\ (k : N) (n : N)")
        .replace("Done => acc;", "Done => k;")
        .replace("Step m t => sum m t", "Step m t => sum k m t")
        .replace("Cross m t => acc;", "Cross m t => k;")
        .replace("Grow m t => sum (N.S m)", "Grow m t => sum k (N.S m)")
        .replace("\nsum 0 (T.Grow", "\nsum 7 0 (T.Grow");
    assert_eq!(
        compiler().check(fixed.as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    for invalid in [
        fixed.replace("sum k m t", "sum (N.S k) m t"),
        fixed.replace("Step m t => sum k m t", "Step k t => sum k k t"),
    ] {
        let error = compiler().check(invalid.as_bytes()).unwrap_err();
        assert!(
            error
                .message
                .contains("recursive call changes a fixed argument"),
            "{error}"
        );
    }
    let omitted_done = source.replace("Done => acc;", "");
    let error = compiler().check(omitted_done.as_bytes()).unwrap_err();
    assert!(
        error.message.contains("missing match arm for \"Done\""),
        "{error}"
    );
    let fixed_type = source
        .replace(
            "sum = \\ (n : N) (x : T B.True n) (acc : N) -> N",
            "sum = \\ (A : $ { 0 }) (n : N) (x : T B.True n) (acc : A) -> A",
        )
        .replace(
            "Step m t => sum m t (N.S acc);",
            "Step m t => sum A m t acc;",
        )
        .replace(
            "Grow m t => sum (N.S m) t (N.S acc);",
            "Grow m t => sum A (N.S m) t acc;",
        )
        .replace(
            "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 0",
            "sum N 0 (T.Grow 0 (T.Step 0 T.Done)) 5",
        );
    assert_eq!(
        compiler().check(fixed_type.as_bytes()).unwrap().as_nat(),
        Some(5)
    );
    let varying_type = source
        .replace("(acc : N) -> N", "(acc : T B.True n) -> N")
        .replace("Done => acc;", "Done => 0;")
        .replace("Step m t => sum m t (N.S acc);", "Step m t => sum m t t;")
        .replace("Cross m t => acc;", "Cross m t => 0;")
        .replace(
            "Grow m t => sum (N.S m) t (N.S acc);",
            "Grow m t => sum (N.S m) t t;",
        )
        .replace(
            "sum 0 (T.Grow 0 (T.Step 0 T.Done)) 0",
            "sum 0 T.Done T.Done",
        );
    assert_eq!(
        compiler().check(varying_type.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let open = varying_type.replace("sum 0 T.Done T.Done", "sum");
    let package = compiler()
        .check(open.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let family = open.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{family}\\ (n : N) (x : T B.True n) (acc : T B.True n) -> N").as_bytes(),
        )
        .unwrap();
}

#[test]
fn a_covered_mixed_fold_returns_a_type_at_the_child_index() {
    let source = include_str!("../../book/src/examples/mixed-index-fold.sigmal")
        .replace("depth 0 (T.Grow 0 (T.Step 0 T.Done))", "copy");
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let family = source.split("depth =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{family}\\ (n : N) (x : T B.True n) -> T B.True n").as_bytes(),
        )
        .unwrap();
    reject(&source.replace("copy (N.S m) t", "copy m t"));
    reject(&source.replace("Cross m t => T.Cross m t;", "Cross m t => copy m t;"));
    reject(&source.replace("Step m t => T.Step m (copy m t);", "Step m t => copy m t;"));
    let shadowed = source.replace(
        "Step m t => T.Step m (copy m t);",
        "Step n t => T.Step n (copy n t);",
    );
    compiler().check(shadowed.as_bytes()).unwrap();
}

#[test]
fn a_dependent_mixed_fold_rebinds_the_parent_index_in_each_arm() {
    let family = include_str!("../../book/src/examples/mixed-index-fold.sigmal")
        .split("depth =")
        .next()
        .unwrap();
    let source = format!(
        "{family}R = \\ (n : N) -> $ {{ 0 }} = &{{ seen : N; value : T B.True n; }};
        report = \\ (n : N) (x : T B.True n) -> R n = ^ x {{
            Done => &{{ seen = n; value = T.Done; }};
            Step m t => {{ child = report m t; &{{ seen = child.seen; value = T.Step m child.value; }} }};
            Cross m t => &{{ seen = n; value = T.Cross m t; }};
            Grow m t => {{ child = report (N.S m) t; &{{ seen = child.seen; value = T.Grow m child.value; }} }};
        }};
        (report 1 (T.Step 0 T.Done)).seen"
    );
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let grown = source.replace(
        "(report 1 (T.Step 0 T.Done)).seen",
        "(report 0 (T.Grow 0 (T.Step 0 T.Done))).seen",
    );
    assert_eq!(
        compiler().check(grown.as_bytes()).unwrap().as_nat(),
        Some(0)
    );
    let crossed = source.replace(
        "(report 1 (T.Step 0 T.Done)).seen",
        "(report 1 (T.Cross 0 T.FalseDone)).seen",
    );
    assert_eq!(
        compiler().check(crossed.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn mixed_index_fold_works_when_the_fixed_index_is_last() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (n : N) (b : B) -> $ { 0 } = #{
            Done : T 0 B.True;
            FalseDone : T 0 B.False;
            Step : \ (n : N) -> T n B.True -> T (N.S n) B.True;
        };
        depth = \ (n : N) (x : T n B.True) -> .machine.U32 = ^ x {
            Done => 0;
            Step m t => .machine.wrapAdd (depth m t) 1;
        };
        depth 1 (T.Step 0 T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(1)
    );
    let complete = source.replace("Done => 0;", "Done => 0; FalseDone => 0;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_u32(),
        Some(1)
    );
}

#[test]
fn mixed_index_fold_can_vary_two_indices() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) (n : N) (m : N) -> $ { 0 } = #{
            Done : T B.True 0 0;
            FalseDone : T B.False 0 0;
            StepN : \ (n : N) (m : N) -> T B.True n m -> T B.True (N.S n) m;
            StepM : \ (n : N) (m : N) -> T B.True n m -> T B.True n (N.S m);
        };
        depth = \ (n : N) (m : N) (x : T B.True n m) -> .machine.U32 = ^ x {
            Done => 0;
            StepN a b t => .machine.wrapAdd (depth a b t) 1;
            StepM a b t => .machine.wrapAdd (depth a b t) 2;
        };
        depth 1 1 (T.StepM 1 0 (T.StepN 0 0 T.Done))";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_u32(),
        Some(3)
    );
    let complete = source.replace("Done => 0;", "Done => 0; FalseDone => 0;");
    assert_eq!(
        compiler().check(complete.as_bytes()).unwrap().as_u32(),
        Some(3)
    );
}

#[test]
fn a_fixed_index_can_determine_a_recursive_child_field() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) (n : N) -> $ { 0 } = #{
            Done : T B.True 0;
            FalseDone : T B.False 0;
            Step : \ (b : B) (n : N) -> T b n -> T b (N.S n);
        };
        depth = \ (n : N) (x : T B.True n) -> N = ^ x {
            Done => 0;
            Step b m t => N.S (depth m t);
        };
        depth 1 (T.Step B.True 0 T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    reject(&source.replace("Step b m t => N.S (depth m t);", ""));
}

#[test]
fn a_refined_recursive_arm_replays_its_dependent_result() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (b : B) (n : N) -> $ { 0 } = #{
            Done : T B.True 0;
            FalseDone : T B.False 0;
            Step : \ (b : B) (n : N) -> T b n -> T b (N.S n);
        };
        copy = \ (n : N) (x : T B.True n) -> T B.True n = ^ x {
            Done => T.Done;
            Step b m t => T.Step b m (copy m t);
        };
        copy";
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("copy =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (n : N) -> T B.True n -> T B.True n").as_bytes(),
        )
        .unwrap();
    for complete in [
        source.replace("Done => T.Done;", "Done => T.Done; FalseDone => T.Done;"),
        source.replace("FalseDone : T B.False 0;", ""),
    ] {
        let package = compiler()
            .check(complete.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap();
        let prefix = complete.split("copy =").next().unwrap();
        Compiler::new()
            .replay(
                &package,
                format!("{prefix}\\ (n : N) -> T B.True n -> T B.True n").as_bytes(),
            )
            .unwrap();
    }
    reject(&source.replace(
        "Done => T.Done;",
        "Done => T.Done; FalseDone => T.FalseDone;",
    ));
}

#[test]
fn a_refined_last_field_transports_a_dependent_result() {
    let source = r"B = .std.core.Bool;
        T = \ (a : B) (c : B) -> $ { 0 } = #{
            Off : T B.False B.True;
            Step : \ (c : B) -> T B.True c -> T B.True c;
            Tag : \ (b : B) -> T b b;
        };
        copy = \ (c : B) (x : T B.True c) -> T B.True c = ^ x {
            Step d t => T.Step d (copy d t);
            Tag b => T.Tag b;
        };
        copy";
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let prefix = source.split("copy =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{prefix}\\ (c : B) -> T B.True c -> T B.True c").as_bytes(),
        )
        .unwrap();
    reject(&source.replace("Tag b => T.Tag b;", "Tag b => T.Tag B.False;"));
}

#[test]
fn a_parameter_does_not_shift_selected_index_positions() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        T = \ (A : $ { 0 }) (b : B) (n : N) -> $ { 0 } = #{
            Done : T A B.True 0;
            FalseDone : T A B.False 0;
            Step : \ (n : N) -> T A B.True n -> T A B.True (N.S n);
        };
        depth = \ (A : $ { 0 }) (n : N) (x : T A B.True n) -> N = ^ x {
            Done => 0;
            Step m t => N.S (depth A m t);
        };
        depth N 1 (T.Step N 0 (T.Done N))";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn a_varying_index_can_have_a_fixed_index_in_its_type() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        At = \ (b : B) -> $ { 0 } = #{
            Zero : At B.True;
            Next : At B.True -> At B.True;
            Off : At B.False;
        };
        T = \ (b : B) (i : At b) -> $ { 0 } = #{
            Done : T B.True At.Zero;
            FalseDone : T B.False At.Off;
            Step : \ (i : At B.True) -> T B.True i -> T B.True (At.Next i);
        };
        depth = \ (i : At B.True) (x : T B.True i) -> N = ^ x {
            Done => 0;
            Step j t => N.S (depth j t);
        };
        depth (At.Next At.Zero) (T.Step At.Zero T.Done)";
    assert_eq!(
        compiler().check(source.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    let family = source.split("depth =").next().unwrap();
    let changed_type = format!(
        "{family}f = \\ (i : At B.True) (x : T B.True i) -> At B.True = ^ x {{
            Done => i; FalseDone => i; Step j t => f j t;
        }}; f"
    );
    reject_retyped_arm(&changed_type);
    let dependent = format!(
        "{family}copy = \\ (i : At B.True) (x : T B.True i) -> T B.True i = ^ x {{
            Done => T.Done;
            Step j t => T.Step j (copy j t);
        }}; copy"
    );
    assert!(compiler().check(dependent.as_bytes()).is_err());
}

#[test]
fn an_unused_dependent_index_does_not_block_a_dependent_result() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        At = \ (b : B) -> $ { 0 } = #{ Zero : At B.True; Off : At B.False; };
        T = \ (b : B) (i : At b) (n : N) -> $ { 0 } = #{
            Done : T B.True At.Zero 0;
            No : T B.False At.Off 0;
            Step : \ (m : N) -> T B.True At.Zero m -> T B.True At.Zero (N.S m);
        };
        copy = \ (i : At B.True) (n : N) (x : T B.True i n)
            -> T B.True At.Zero n = ^ x {
            Done => T.Done;
            Step m t => T.Step m (copy At.Zero m t);
        };
        copy";
    let package = compiler()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let family = source.split("copy =").next().unwrap();
    Compiler::new()
        .replay(
            &package,
            format!("{family}\\ (i : At B.True) (n : N) (x : T B.True i n) -> T B.True At.Zero n")
                .as_bytes(),
        )
        .unwrap();
}

#[test]
fn a_fixed_argument_typed_at_the_parent_index_cannot_enter_the_child_motive() {
    let source = r"N = .std.core.Nat; B = .std.core.Bool;
        W = \ (n : N) -> $ { 0 } = #{ Z : W 0; S : \ (m : N) -> W m -> W (N.S m); };
        R = \ (n : N) (w : W n) -> $ { 0 } = N;
        F = \ (b : B) (n : N) -> $ { 0 } = #{
            Done : F B.True 0;
            No : F B.False 0;
            Step : \ (m : N) -> W m -> F B.True m -> F B.True (N.S m);
        };
        f = \ (n : N) (w : W n) (x : F B.True n) -> R n w = ^ x {
            Done => 0;
            Step m wchild t => N.S (f m wchild t);
        };
        f 1 (W.S 0 W.Z) (F.Step 0 W.Z F.Done)";
    let ordinary = source.replace("N.S (f m wchild t)", "1");
    assert_eq!(
        compiler().check(ordinary.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    assert!(compiler().check(source.as_bytes()).is_err());
}

const ENTRY: &str = include_str!("../../book/src/examples/indexed-entry.sigmal");
const REPEATED: &str = include_str!("../../book/src/examples/repeated-index.sigmal");

#[test]
fn inferred_transport_replays_when_the_second_index_depends_on_the_first() {
    let claim = r"Bit = #{ Zero; One; };
        At = \ (b : Bit) -> $ { 0 } = #{ Z : At Bit.Zero; O : At Bit.One; };
        Tag = \ (b : Bit) (i : At b) -> $ { 0 } = #{
            Here : Tag Bit.Zero At.Z;
            There : Tag Bit.One At.O;
        };
        \ (f : Tag Bit.Zero At.Z -> Bit) (g : Tag Bit.One At.O -> Bit)
          (b : Bit) (i : At b) (x : Tag b i) (t : Tag b i) -> Bit";
    let package = |body: &str| {
        Compiler::new()
            .check(format!("{claim} = {body}").as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let inferred = package("^ t { Here => f x; There => g x; }");
    let written = package(
        r"{
        P = \ (d : Bit) (j : At d) (_ : Tag d j) -> $ { 0 } = Tag d j -> Bit;
        (^ t : P {
            Here => \ (y : Tag Bit.Zero At.Z) -> Bit = f y;
            There => \ (y : Tag Bit.One At.O) -> Bit = g y;
        }) x
    }",
    );
    assert_eq!(inferred, written);
    Compiler::new().replay(&inferred, claim.as_bytes()).unwrap();
}

#[test]
fn dependent_indices_keep_the_payload_and_length() {
    let mut c = compiler();
    c.add_unit("entries", ENTRY.as_bytes()).unwrap();
    c.check(include_bytes!(
        "../../book/src/examples/indexed-entry-proof.sigmal"
    ))
    .unwrap();
    let ir = |source: &[u8]| c.check(source).unwrap().llvm_ir("readPacket", 1).unwrap();
    assert_eq!(
        ir(include_bytes!(
            "../../book/src/examples/indexed-packet.sigmal"
        )),
        ir(include_bytes!("../../book/src/examples/read-packet.sigmal")),
    );
    reject(&ENTRY.replace("Entry Bool.True (S n)", "Entry Bool.True n"));
    reject(&ENTRY.replace("Zero : Entry Bool.True 0;", "Zero : Entry Bool.True 1;"));
    reject(&ENTRY.replace("More k xs => xs", "Flag v => xs"));
}

#[test]
fn an_unknown_index_leaves_the_other_index_usable() {
    let src = ENTRY.split_once("readMore =").unwrap().0;
    let body = r"\ (n : Nat) (t : Entry Bool.True n) -> Nat = ^ t {
        Zero => 0; More k _ => S k;
    }";
    compiler().check(format!("{src}{body}").as_bytes()).unwrap();
    reject(&format!("{src}{}", body.replace("Zero => 0;", "")));
    reject(&format!("{src}{}", body.replace("More k _ => S k;", "")));
    let flag = r"\ (b : Bool) (t : Entry Bool.False b) -> Bool = { Flag v = t; v }";
    compiler().check(format!("{src}{flag}").as_bytes()).unwrap();
}

#[test]
fn both_equations_must_hold_for_one_field() {
    let mut c = compiler();
    c.add_unit("repeated", REPEATED.as_bytes()).unwrap();
    assert_eq!(
        c.check(b".repeated.read 4 (.repeated.Reading2.Stored 0 5 42)")
            .unwrap()
            .as_nat(),
        Some(42)
    );
    let prefix = REPEATED.split_once("read =").unwrap().0;
    let check = |indices: &str| {
        format!(
            r"{prefix}
        \ (n : Nat) (r : Reading2 {indices}) -> Nat = {{ Stored _ _ x = r; x }}"
        )
    };
    for pair in [
        "2 5",
        "5 2",
        "4096 4097",
        "257 256",
        "0 (S n)",
        "(S n) 0",
        "n (S n)",
        "(S (S n)) n",
        "(S n) (S (S n))",
    ] {
        compiler().check(check(pair).as_bytes()).unwrap();
    }
    for pair in ["0 0", "n n", "(S n) (S n)", "(S n) 1", "1 (S 0)"] {
        reject(&check(pair));
    }
    let shift = |pair| check(pair).replace("Reading2 k k", "Reading2 k (S k)");
    reject(&shift("0 1"));
    reject(&shift("n (S n)"));
    compiler().check(shift("1 1").as_bytes()).unwrap();
    let boolean = check("Bool.True Bool.False")
        .replace(
            "Nat = .std.core.Nat;",
            "&{ Nat; Bool; } = .std.core.prelude;",
        )
        .replace("(i : Nat) (j : Nat)", "(i : Bool) (j : Bool)")
        .replace("(k : Nat)", "(k : Bool)");
    compiler().check(boolean.as_bytes()).unwrap();
    reject(&boolean.replace("Bool.False", "Bool.True"));
}

#[test]
fn a_successor_clash_uses_conversion_and_both_orientations() {
    let prefix = r"N = .std.core.Nat; S = N.S;
        Equal = \ (x : N) (y : N) -> $ { 0 } = #@{} { Refl : N -> Equal x x; };
        id = \ (x : N) -> N = x;
        Eq = 0; pred = 1; advance = 2; Empty = 3; noLater = 4;";
    let program = |pair| {
        format!(
            r"{prefix}
        \ (n : N) (m : N) (f : N -> N) (e : Equal {pair}) -> N = ^ e {{}}"
        )
    };
    for pair in [
        "n (S n)",
        "(S n) n",
        "n (S (S n))",
        "(S (S n)) (S n)",
        "(f n) (S (f (id n)))",
        "(S (f n)) (f n)",
    ] {
        compiler().check(program(pair).as_bytes()).unwrap();
    }
    for pair in [
        "n (S m)",
        "(S m) n",
        "n n",
        "(f n) (S (f m))",
        "(f n) (f (S n))",
    ] {
        let err = compiler().check(program(pair).as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(err.message.contains("missing match arm"), "{pair}: {err}");
    }
    let selected = program("n (S n)").replace("^ e {}", "{ Refl _ = e; 0 }");
    assert!(
        compiler()
            .check(selected.as_bytes())
            .unwrap_err()
            .message
            .contains("impossible")
    );
    reject(&program("n (S n)").replace("^ e {}", "^ e { Refl _ => {}; }"));
}

#[test]
fn an_equality_field_still_requires_an_arm() {
    let src = include_str!("../../book/src/examples/no-next.sigmal");
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("Reading.Payload n n x", "Reading.Payload n n (S x)"));
    reject(&src.replacen("Step e => ^ (noNext n e) {};", "", 1));
    reject(&src.replace("(e : Eq Nat n (S n))", "(m : Nat) (e : Eq Nat n (S m))"));
}

#[test]
fn one_match_can_exclude_several_successor_distances() {
    let src = r"N = .std.core.Nat; S = N.S;
R = \ (i : N) (j : N) -> $ { 0 } = #@{} {
    A : \ (k : N) -> R k k;
    B : \ (k : N) -> R k k;
    C : \ (k : N) -> R k (S k);
    D : \ (k : N) -> R (S k) k;
    Store : \ (x : N) (y : N) (v : N) -> R x y;
};
M = \ (i : N) (j : N) (_ : R i j) -> $ { 0 } = N;
read = \ (n : N) (r : R (S n) (S (S (S n)))) -> N = ^ r : M {
    Store _ _ v => v;
};
read 40 (R.Store 41 43 42)";
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("R k (S k)", "R k (S (S k))"));
}

#[test]
fn a_repeated_neutral_is_not_an_independent_index() {
    let mut c = compiler();
    c.add_unit("repeated", REPEATED.as_bytes()).unwrap();
    let src = b".repeated.readNext 41 (.repeated.Reading2.Stored 41 42 42)";
    assert_eq!(c.check(src).unwrap().as_nat(), Some(42));
    reject(&REPEATED.replace("(r : Reading2 n (S n))", "(m : Nat) (r : Reading2 n (S m))"));
    reject(&REPEATED.replace("Reading2 k k", "Reading2 k (S k)"));
}

#[test]
fn a_dependent_index_can_itself_be_a_constructor_field() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
S = Nat.S;
Pick = \ (b : Bool) -> $ { 0 } = ^ b {
    True => Nat;
    False => Bool;
};
Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
F = \ (b : Bool) (i : Pick b) -> $ { 0 } = #{
    Any : \ (b : Bool) (i : Pick b) (p : Eq (Pick b) i i) -> F b i;
    Other : F Bool.False Bool.True;
};
get = \ (n : Nat) (t : F Bool.True (S n)) -> Eq Nat (S n) (S n) = ^ t { Any b i p => p; };
\ (n : Nat) (p : Eq Nat (S n) (S n)) -> Eq (Eq Nat (S n) (S n)) (get n (F.Any Bool.True (S n) p)) p = Eq.Refl (Eq Nat (S n) (S n)) p";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("Any b i p => p;", ""));
    reject(&src.replace("Other : F Bool.False Bool.True", "Other : F Bool.True 2"));
    reject(&src.replace("Any b i p => p", "Any b i p => Eq.Refl Nat n"));
}

#[test]
fn simultaneous_solutions_preserve_the_dependencies_of_unsolved_fields() {
    let body = r"N = .std.core.Nat; S = N.S; V = .vector;
        D = \ (n : N) (m : N) -> $ { 0 } = #{
            Make : \ (i : N) (xs : V N i) (j : N) (ys : V N j) -> D (S j) (S i);
            End : D 0 0;
        };
        get = \ (n : N) (m : N) (d : D (S n) (S m)) -> V N n = ^ d {
            Make _ xs _ ys => ys;
        };
        nil = V.Nil N;
        Cons _ answer _ = get 1 0 (D.Make 0 nil 1 (V.Cons N 0 42 nil));
        answer";
    assert_eq!(
        compiler().check(body.as_bytes()).unwrap().as_nat(),
        Some(42)
    );
    reject(&body.replace("=> ys", "=> xs"));
    reject(&body.replace("D (S j) (S i)", "D (S (S j)) (S i)"));
}

#[test]
fn the_motive_keeps_indices_outside_the_small_equality() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
        F = \ (A : $ { 0 }) (b : Bool) -> $ { 1 } = #@{} {
            X : F Nat Bool.True;
            Y : F Bool Bool.False;
        };
        M = \ (A : $ { 0 }) (b : Bool) (_ : F A b) -> $ { 0 } = A;
        read = \ (x : F Nat Bool.True) -> Nat = ^ x : M { X => 42; };
        read F.X";
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("Y : F Bool Bool.False", "Y : F Nat Bool.True"));
    reject(&src.replace("X => 42", "X => Bool.True"));
}

#[test]
fn a_neutral_first_equation_does_not_hide_a_later_clash() {
    let src = r"N = .std.core.Nat; S = N.S;
        Triple = \ (n : N) (m : N) (p : N) -> $ { 0 } = #{
            All : \ (k : N) -> Triple (S k) k k;
        };
        \ (n : N) (x : Triple (S n) 0 1) -> N = ^ x {}";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("0 1", "0 0"));
}

#[test]
fn repeated_dependent_projections_must_convert_at_the_same_carrier() {
    let prefix = ENTRY.split_once("Entry =").unwrap().0;
    let family = r"F = \ (b : Bool) (i : Pick b) (j : Pick b) -> $ { 0 } = #{
        Dup : \ (b : Bool) (i : Pick b) -> F b i i;
    };";
    let check = |indices: &str| {
        format!(
            r"{prefix}{family}
        \ (x : F {indices}) -> Nat = ^ x {{}}"
        )
    };
    for indices in [
        "Bool.True 0 1",
        "Bool.True 4 2",
        "Bool.False Bool.False Bool.True",
    ] {
        compiler().check(check(indices).as_bytes()).unwrap();
    }
    let at_three = format!(
        r"{prefix}{family}
        Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
        \ (x : F Bool.True 3 3) -> Eq Nat 3 3 = ^ x {{ Dup b i => Eq.Refl Nat i; }}"
    );
    compiler().check(at_three.as_bytes()).unwrap();
    reject(&check("Bool.True 1 1"));
    reject(&check("Bool.False Bool.True Bool.True"));
    reject(&check("Bool.True 0 1").replace("-> F b i i", "(j : Pick b) -> F b i j"));
}

#[test]
fn a_nested_type_choice_observes_the_index_in_the_selected_branch() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
        S = Nat.S;
        Pick = \ (b : Bool) (c : Bool) -> $ { 0 } = ^ b {
            True => ^ c { True => Nat; False => Bool; };
            False => Bool;
        };
        G = \ (b : Bool) (c : Bool) (n : Pick b c) -> $ { 0 } = #{
            Z : G Bool.True Bool.True 0;
            M : \ (k : Nat) -> G Bool.True Bool.True (S k);
        };
        get = \ (n : Nat) (s : G Bool.True Bool.True (S n)) -> Nat = ^ s { M k => k; };
        get 42 (G.M 42)";
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("Z : G Bool.True Bool.True 0", "Z : G Bool.True Bool.True 1"));
    let (_, family) = src.split_once("G =").unwrap();
    let curried = r"&{ Nat; Bool; } = .std.core.prelude;
        S = Nat.S;
        Pick = \ (b : Bool) -> Bool -> $ { 0 } = ^ b {
            True => \ (c : Bool) -> $ { 0 } = ^ c { True => Nat; False => Bool; };
            False => \ (_ : Bool) -> $ { 0 } = Bool;
        };";
    let applied = format!("{curried} G ={family}");
    assert_eq!(
        compiler().check(applied.as_bytes()).unwrap().as_nat(),
        Some(42)
    );
    reject(&applied.replace("Z : G Bool.True Bool.True 0", "Z : G Bool.True Bool.True 1"));
    let flags = r"G = \ (b : Bool) (c : Bool) (n : Pick b c) -> $ { 0 } = #{
        Off : G Bool.False Bool.True Bool.False;
        On : G Bool.False Bool.True Bool.True;
    };
    \ (x : G Bool.False Bool.True Bool.True) -> Nat = ^ x { On => 42; }";
    let src = format!("{curried} {flags}");
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("On => 42;", "Off => 0;"));
}

#[test]
fn a_type_argument_can_hide_a_reachable_constructor() {
    let family = r"&{ Nat; Bool; } = .std.core.prelude;
        Pick = \ (b : Bool) -> $ { 0 } -> $ { 0 } = ^ b {
            True => \ (A : $ { 0 }) -> $ { 0 } = A;
            False => \ (A : $ { 0 }) -> $ { 0 } = Bool;
        };
        G = \ (b : Bool) (A : $ { 0 }) (i : Pick b A) -> $ { 0 } = #{ M : G Bool.True Nat 1; };";
    for body in [
        r"\ (A : $ { 0 }) (a : A) (x : G Bool.True A a) -> Nat = ^ x {}",
        r"\ (b : Bool) (a : Pick b Nat) (x : G b Nat a) -> Nat = ^ x {}",
    ] {
        let src = format!("{family} {body}");
        reject(&src);
        compiler()
            .check(src.replace("^ x {}", "^ x { M => 42; }").as_bytes())
            .unwrap();
    }
}

#[test]
fn a_fixed_tag_preserves_an_argument_at_a_variable_index() {
    let prefix = ENTRY.split_once("readMore =").unwrap().0;
    let src = format!(
        r"{prefix}
        keep = \ (n : Nat) (v : Vec Nat n) (t : Entry Bool.True n) -> Vec Nat n = ^ t {{
            Zero => v;
            More _ _ => v;
        }};
        xs = Vec.Cons Nat 0 42 (Vec.Nil Nat);
        Cons _ answer _ = keep 1 xs (Entry.More 0 (Vec.Nil Nat));
        answer"
    );
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&src.replace("More _ _ => v", "More _ tail => tail"));
}

#[test]
fn the_argument_to_a_selected_type_function_can_depend_on_the_tag() {
    let prefix = ENTRY.split_once("Entry =").unwrap().0;
    let body = r"Motive = \ (b : Bool) -> $ { 1 } = Pick b -> $ { 0 };
        Cur = \ (b : Bool) -> Pick b -> $ { 0 } = ^ b : Motive {
            True => \ (_ : Nat) -> $ { 0 } = Nat;
            False => \ (_ : Bool) -> $ { 0 } = Bool;
        };
        G = \ (b : Bool) (x : Pick b) (i : Cur b x) -> $ { 0 } = #{
            Z : G Bool.True 0 0;
            M : \ (n : Nat) -> G Bool.True 0 (S n);
        };
        get = \ (x : G Bool.True 0 1) -> Nat = ^ x { M n => n; };
        get (G.M 0)";
    let src = format!("{prefix}{body}");
    assert_eq!(compiler().check(src.as_bytes()).unwrap().as_nat(), Some(0));
    reject(&src.replace("Z : G Bool.True 0 0", "Z : G Bool.True 0 1"));
}

const STACK: &str = include_str!("../../book/src/examples/typed-stack.sigmal");
const STACK_PROOF: &str = include_str!("../../book/src/examples/typed-stack-proof.sigmal");

#[test]
fn popping_a_byte_preserves_the_type_and_value_of_the_rest() {
    let c = compiler();
    c.check(STACK_PROOF.as_bytes()).unwrap();
    let ir = |source: &[u8]| c.check(source).unwrap().llvm_ir("addTwo", 1).unwrap();
    assert_eq!(
        ir(include_bytes!(
            "../../book/src/examples/stack-add-two.sigmal"
        )),
        ir(include_bytes!("../../book/src/examples/add-two.sigmal")),
    );
    reject(&STACK.replace(
        "Stack (Shape.Byte s)) -> Stack s",
        "Stack (Shape.Byte s)) -> Stack Shape.Empty",
    ));
    reject(&STACK.replace("PushByte _ _ rest = stack", "PushWord _ _ rest = stack"));
    reject(&STACK.replace("PushWord _ x _ => x;", ""));
    reject(r"&{ Shape; Stack; popByte; } = .stack; popByte Shape.Empty Stack.Nil");
    reject(&STACK_PROOF.replace("b = Eq.Refl U8 b", "b = Eq.Refl U8 0"));
}

#[test]
fn structural_indices_use_their_own_constructor_keys() {
    let src = r"N = .std.core.Nat; F = #{ Zero; S : F -> F; };
        D = \ (n : F) -> $ { 0 } = #{ A : D F.Zero; B : D (F.S F.Zero); };
        \ (d : D F.Zero) -> N = ^ d { A => 0; }";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("D (F.S F.Zero)", "D F.Zero"));
    reject(&src.replace("(d : D F.Zero)", "(i : F) (d : D i)"));
}

#[test]
fn repeated_variables_need_the_same_observer_on_both_paths() {
    let tree = r"N = .std.core.Nat; T = #@{} { Leaf; Node : T -> T -> T; };
l = T.Leaf; n = T.Node;
F = \ (i : T) (j : T) -> $ { 0 } = #{ Dup : \ (t : T) -> F t t; };
\ (t : T) (x : F (n t l) (n t (n l l))) -> N = ^ x {}";
    compiler().check(tree.as_bytes()).unwrap();
    reject(&tree.replace("(n t (n l l))", "(n t l)"));
    reject(&tree.replace("(n t l) (n t (n l l))", "t (n l l)"));
    reject(&tree.replace("-> F t t", "(u : T) -> F t u"));
    let tags = r"N = .std.core.Nat; T = #{ Tag : N -> T; Blank; };
F = \ (i : T) (j : T) -> $ { 0 } = #{ Dup : \ (t : T) -> F t t; };
\ (x : F (T.Tag 2) (T.Tag 3)) -> N = ^ x {}";
    compiler().check(tags.as_bytes()).unwrap();
    reject(&tags.replace("T.Tag 3", "T.Tag 2"));
}

#[test]
fn a_clash_can_be_inside_the_dependent_tail_of_a_vector_index() {
    let src = r"N = .std.core.Nat; V = .vector;
make = \ (n : N) -> V N 2 = V.Cons N 1 7 (V.Cons N 0 n (V.Nil N));
F = \ (xs : V N 2) -> $ { 0 } = #{ A : F (make 0); B : F (make 1); };
\ (x : F (make 0)) -> N = ^ x { A => 42; }";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("B : F (make 1)", "B : F (make 0)"));
    reject(&src.replace("(x : F (make 0))", "(n : N) (x : F (make n))"));
}

#[test]
fn a_neutral_tag_must_select_the_same_fallback_on_both_paths() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
T = #@{} { L; P : T -> T; Q : T -> T; };
Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => T; False => Nat; };
F = \ (b : Bool) (i : Pick b) (j : Pick b) -> $ { 0 } = #{
    Dup : \ (b : Bool) (i : Pick b) -> F b i i;
};
\ (x : F Bool.True T.L (T.P T.L)) -> Nat = ^ x {}";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("(T.P T.L)", "T.L"));
    reject(&src.replace("-> F b i i", "(j : Pick b) -> F b i j"));
}

#[test]
fn the_outer_constructor_can_decide_coverage_without_a_field_witness() {
    let sup = r"N = .std.core.Nat; W = #@{} { Zero; Sup : (N -> W) -> W; };
F = \ (w : W) -> $ { 0 } = #{ A : F W.Zero; B : \ (g : N -> W) -> F (W.Sup g); };
\ (g : N -> W) (x : F (W.Sup g)) -> N = ^ x { B _ => 1; }";
    compiler().check(sup.as_bytes()).unwrap();
    reject(&sup.replace("B _ => 1;", ""));
    let empty = r"N = .std.core.Nat; E = #{}; L = \ (A : $ { 0 }) -> $ { 0 } = #{ Nil; Cons : A -> L A -> L A; };
F = \ (i : L E) -> $ { 0 } = #{ Std : F (L.Nil E); Other : \ (e : E) -> F (L.Cons E e (L.Nil E)); };
\ (v : F (L.Nil E)) -> N = ^ v { Std => 1; }";
    compiler().check(empty.as_bytes()).unwrap();
    reject(&empty.replace("F (L.Cons E e (L.Nil E))", "F (L.Nil E)"));
}

#[test]
fn a_tree_cannot_equal_one_of_its_descendants() {
    let program = |pair| {
        format!(
            r"N = .std.core.Nat;
        T = #@{{}} {{ Leaf; Node : T -> T -> T; }};
        l = T.Leaf; n = T.Node;
        Eq = \ (x : T) (y : T) -> $ {{ 0 }} = #{{ Refl : N -> Eq x x; }};
        \ (t : T) (u : T) (f : T -> T) (e : Eq {pair}) -> N = ^ e {{}}"
        )
    };
    for pair in [
        "t (n t l)",
        "(n l t) t",
        "(n u t) (n u (n t u))",
        "(f t) (n (n u (f t)) l)",
        "(n l (n (n l (n u t)) u)) t",
    ] {
        compiler().check(program(pair).as_bytes()).unwrap();
    }
    for pair in [
        "t t",
        "t (n l u)",
        "(n u t) (n u (n u l))",
        "(f t) (n (n u (f u)) l)",
        "(f t) (f (n t t))",
        "t (f (n l t))",
    ] {
        let error = compiler().check(program(pair).as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(
            error.message.contains("missing match arm"),
            "{pair}: {error}"
        );
    }
    let impossible = program("t (n l t)").replace("^ e {}", "{ Refl _ = e; 1 }");
    assert!(
        compiler()
            .check(impossible.as_bytes())
            .unwrap_err()
            .message
            .contains("impossible")
    );
}

#[test]
fn tree_edit_coverage_checks_the_entire_path_and_erases_it() {
    let tree = include_str!("../../book/src/examples/tree-change.sigmal");
    let c = compiler();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("addTwo", 1).unwrap();
    assert_eq!(
        ir(tree),
        ir(include_str!("../../book/src/examples/add-two.sigmal"))
    );
    reject(&tree.replace("fork (fork leaf t) leaf", "fork (fork leaf leaf) leaf"));
    reject(&tree.replace("Change t t;", "Change t (grow t);"));
    reject(&tree.replace("Change t t;", "(u : Tree) -> Change t u;"));
}

#[test]
fn a_long_unary_path_uses_one_counter_and_respects_the_budget() {
    let source = r"N = .std.core.Nat;
        T = #@{} { End; Step : T -> T; };
        Eq = \ (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq x x; };
        long = \ (t : T) (n : N) -> T = ^ n {
            Zero => t;
            S i => T.Step (long t i);
        };
        \ (x : T) (y : T) (e : Eq x (long x 4096)) -> N = ^ e {}";
    let mut c = compiler();
    c.check(source.as_bytes()).unwrap();
    reject(&source.replace("long x 4096", "long y 4096"));
    c.limits.steps = 50_000;
    assert_eq!(
        c.check(source.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn an_index_path_can_change_indices_and_cross_nested_records() {
    let src = r"N = .std.core.Nat; B = .std.core.Bool;
        D = \ (A : $ { 0 }) (b : B) -> $ { 0 } = #@{} {
            Tip : A -> D A B.True;
            In : D A B.False -> D A B.True;
            Out : &{ tag : A; left : D A B.True; right : &{ child : D A B.True; }; } -> D A B.False;
        };
        T = D N B.True;
        Eq = \ (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq x x; };
        grow = \ (t : T) (u : T) -> T =
            D.In N (D.Out N (&{ tag = 0; left = u; right = &{ child = t; }; }));
        \ (t : T) (u : T) (e : Eq (grow t u) t) -> N = ^ e {}";
    compiler().check(src.as_bytes()).unwrap();
    compiler()
        .check(src.replace("t) -> N = ^ e", "u) -> N = ^ e").as_bytes())
        .unwrap();
    reject(&src.replace("child = t;", "child = u;"));
}

#[test]
fn an_uninhabited_function_domain_gives_no_child() {
    let src = r"N = .std.core.Nat; Void = #{};
        T = #{ Leaf; Branch : (Void -> T) -> T; };
        Eq = \ (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq x x; };
        wrap = \ (t : T) -> T = T.Branch (\ (_ : Void) -> T = t);
        \ (t : T) (e : Eq t (wrap t)) -> N = ^ e {}";
    reject(src);
    compiler()
        .check(src.replace("^ e {}", "^ e { Refl => 0; }").as_bytes())
        .unwrap();
}

#[test]
fn a_repeated_request_transports_reflexivity_to_the_constructor() {
    let step = r"N = .std.core.Nat; T = #{ Leaf; Node : T -> T; };
        F = \ (i : T) (j : T) -> $ { 0 } = #{ K : \ (k : T) -> F k (T.Node k); };
        \ (i : T) (v : F i i) -> N = ^ v {}";
    compiler().check(step.as_bytes()).unwrap();
    reject(&step.replace("v : F i i", "v : F i (T.Node i)"));
    reject(&step.replace("F k (T.Node k)", "(j : T) -> F k (T.Node j)"));
    let nat = step
        .replace("T = #{ Leaf; Node : T -> T; }", "T = N")
        .replace("T.Node", "N.S");
    compiler().check(nat.as_bytes()).unwrap();
    reject(&nat.replace("v : F i i", "v : F i (N.S i)"));
}

#[test]
fn a_missing_arm_needs_a_proof_at_the_right_level() {
    let large = r"N = .std.core.Nat; Big : $ { 1 } = #{ Num; Ty : $ { 0 } -> Big; };
F = \ (i : Big) -> $ { 1 } = #{ Std : F Big.Num; Other : F (Big.Ty N); };
\ (v : F Big.Num) -> N = ^ v { Std => 1; }";
    reject(large);
    compiler()
        .check(
            large
                .replace("Std => 1;", "Std => 1; Other => 0;")
                .as_bytes(),
        )
        .unwrap();
}

const NESTED: &str = r"N = .std.core.Nat; Bool = .std.core.Bool;
Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";

#[test]
fn a_field_inside_an_index_can_have_a_type_selected_by_a_tag() {
    let src = r"Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => N; False => Bool; };
S = #{ P : \ (b : Bool) -> Pick b -> S; };
p = S.P Bool.True;
F = \ (s : S) -> $ { 0 } = #{ A : F (p 0); B : F (p 1); };
\ (x : F (p 0)) -> N = ^ x { A => 0; }";
    let check = |body: &str| format!("{NESTED} {body}");
    compiler().check(check(src).as_bytes()).unwrap();
    compiler()
        .check(check(&src.replace("p 1", "p 2").replace("p 0", "p 1")).as_bytes())
        .unwrap();
    reject(&check(&src.replace("p 1", "p 0")));
    let read = r"Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => N; False => Bool; };
S = #{ P : \ (b : Bool) -> Pick b -> S; };
F = \ (s : S) -> $ { 0 } = #{
    Make : \ (b : Bool) (i : Pick b) (e : Eq (Pick b) i i) -> F (S.P b i);
};
\ (x : F (S.P Bool.True 1)) -> Eq N 1 1 = ^ x { Make _ _ e => e; }";
    compiler().check(check(read).as_bytes()).unwrap();
    reject(&check(&read.replace("-> Eq N 1 1", "-> Eq N 2 2")));
}

#[test]
fn a_dependent_proof_does_not_hide_an_independent_field() {
    let src = r"Tag = \ (n : N) -> $ { 0 } = #{ T : \ (e : Eq N n n) (p : Eq (Eq N n n) e e) -> N -> Tag n; };
t = Tag.T 0 (Eq.Refl N 0) (Eq.Refl (Eq N 0 0) (Eq.Refl N 0));
G = \ (n : N) (u : Tag n) -> $ { 0 } = #{ A : G 0 (t 0); B : G 0 (t 1); };
\ (x : G 0 (t 0)) -> N = ^ x { A => 0; }";
    let body = format!("{NESTED} {src}");
    compiler().check(body.as_bytes()).unwrap();
    reject(&body.replace("t 1", "t 0"));
}

#[test]
fn a_partially_applied_constructor_is_a_function_field() {
    let src = r"N = .std.core.Nat;
 T = #{ A; Wrap : (N -> N) -> T; };
 F = \ (t : T) -> $ { 0 } = #{ Z : F T.A; K : F (T.Wrap N.S); };
 \ (x : F (T.Wrap N.S)) -> N = ^ x { K => 1; }";
    compiler().check(src.as_bytes()).unwrap();
    reject(&src.replace("K => 1;", ""));
}

#[test]
fn large_literal_indices_still_need_a_proof() {
    let program = |left: u128, right: u128| {
        format!(
            r"N = .std.core.Nat;
            F = \ (i : N) -> $ {{ 0 }} = #{{ A : F {left}; B : F {right}; }};
            get = \ (x : F {left}) -> N = ^ x {{ A => 42; }};
            get F.A"
        )
    };
    let c = compiler();
    for (left, right) in [(100, 101), (101, 100), (4096, 4097)] {
        assert_eq!(
            c.check(program(left, right).as_bytes()).unwrap().as_nat(),
            Some(42)
        );
    }
    reject(&program(100, 100));
    reject(&program(4096, 4097).replace("4097", "(N.S 4095)"));
    let body = program(100, 101);
    reject(&body.replace("101", "(N.S 99)"));
    let mut small = compiler();
    small.limits.steps = 50_000;
    let body = program(4096, 4097);
    small.check(body.as_bytes()).unwrap();
    small
        .check(program(u128::MAX, u128::MAX - 1).as_bytes())
        .unwrap();
    let mut capped = compiler();
    capped.limits.steps = 5_000;
    let e = capped.check(body.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Limit);
    assert!(!e.span.is_empty());
    small
        .check(body.replace("A => 42;", "A => 42; B => 43;").as_bytes())
        .unwrap();
}

#[test]
fn two_paths_can_select_a_payload_using_different_tag_projections() {
    let base = r"&{ Nat; Bool; } = .std.core.prelude;
        T = #@{} { L; P : T -> T; };
        Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => T; False => Nat; };
        S = #@{} { Pair : \ (b : Bool) -> Pick b -> S; Other; };
        F = \ (i : S) (j : S) -> $ { 0 } = #{ Dup : \ (v : S) -> F v v; };";
    for (tag, a, b) in [("True", "T.L", "(T.P T.L)"), ("False", "1", "2")] {
        let check = |other| {
            format!(
                r"{base} p = S.Pair Bool.{tag}; \ (x : F (p {a}) (p {other})) -> Nat = ^ x {{}}"
            )
        };
        compiler().check(check(b).as_bytes()).unwrap();
        reject(&check(a));
        reject(&check(b).replace("-> F v v", "(w : S) -> F v w"));
    }
}

#[test]
fn distance_distinguishes_huge_indices_in_both_directions() {
    let big = 1u128 << 100;
    let c = compiler();
    let gap = |a: u128, b: u128| format!(r"{NESTED} \ (p : Eq N {a} {b}) -> N = ^ p {{}}");
    c.check(gap(big, big + 1).as_bytes()).unwrap();
    c.check(gap(big + 1, big).as_bytes()).unwrap();
    reject(&gap(big, big));
    c.check(gap(u128::MAX, 7).as_bytes()).unwrap();
    let wide = "340282366920938463463374607431768211458";
    let proof = |a: &str, b: &str| format!(r"{NESTED} \ (p : Eq N {a} {b}) -> N = ^ p {{}}");
    // The distance to the wide limit from 3 fits exactly in u128.
    c.check(proof(wide, "3").as_bytes()).unwrap();
    c.check(proof("3", wide).as_bytes()).unwrap();
    reject(&proof(wide, wide));
    let next = format!("(N.S {wide})");
    c.check(proof(wide, &next).as_bytes()).unwrap();
    c.check(proof(&next, wide).as_bytes()).unwrap();
    reject(&proof(&next, &next));
}

#[test]
fn an_unknown_start_still_places_the_end_beyond_byte_255() {
    let mut c = compiler();
    c.add_unit("repeated", REPEATED.as_bytes()).unwrap();
    let src = include_str!("../../book/src/examples/page-end.sigmal");
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    for bad in [
        src.replace("255", "256"),
        src.replace("advance n 128", "advance n 129"),
        src.replace("read 3840", "read 3841"),
    ] {
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn standard_indices_travel_between_units_and_keep_their_bound_and_brand() {
    let mut c = Compiler::new();
    c.add_unit(
        "second",
        br"&{ Fin; } = .std.core; Fin.Next 1 (Fin.First 0)",
    )
    .unwrap();
    c.add_unit(
        "table",
        br"&{ Vec; Nat; } = .std.core;
        Vec.Cons Nat 1 17 (Vec.Cons Nat 0 42 (Vec.Nil Nat))",
    )
    .unwrap();
    c.add_unit(
        "reader",
        br"core = .std.core;
        \ (i : core.Fin 2) -> core.Nat = core.lookup core.Nat 2 (.table) i",
    )
    .unwrap();
    c.add_unit("copy", LOOKUP.as_bytes()).unwrap();
    for (expr, n) in [
        (".reader (.second)", 42),
        (".reader (.std.core.Fin.First 1)", 17),
        (
            r#".reader (.std.core.@{ .std.core.TextSym "Fin" }.First 1)"#,
            17,
        ),
    ] {
        assert_eq!(c.check(expr.as_bytes()).unwrap().as_nat(), Some(n));
    }
    for expr in [
        ".reader (.std.core.Fin.First 2)",
        ".reader (.copy.Fin.First 1)",
        ".copy.lookup (.std.core.Nat) 2 (.table) (.copy.Fin.First 1)",
        "r : .std.core.Result (.std.core.Nat) (.std.core.BoundsError) =
            .copy.Result.Ok (.std.core.Nat) (.std.core.BoundsError) 42;",
        "e : .std.core.BoundsError = .copy.BoundsError.OutOfBounds;",
        "f : .std.core.Fin 2 = 1;",
        "Ok i = .std.core.checkIndex 2 1; i",
    ] {
        assert_eq!(
            c.check(expr.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid,
            "{expr}"
        );
    }
}

#[test]
fn check_index_distinguishes_positions_from_split_points() {
    let mut c = Compiler::new();
    c.add_unit("laws", PROOF.as_bytes()).unwrap();
    for (bound, requested) in [
        (0, 0),
        (0, u128::MAX),
        (1, 0),
        (1, 1),
        (2, 1),
        (2, 2),
        (2, u128::MAX),
        (3, 2),
        (256, 255),
        (256, 256),
        (2048, 2047),
        (2048, 2048),
    ] {
        let src = format!(
            "^ .std.core.checkIndex {bound} {requested} {{
                Ok i => .laws.rank {bound} i;
                Err e => ^ e {{ OutOfBounds => {bound}; }};
            }}"
        );
        let got = c.check(src.as_bytes()).unwrap().as_nat();
        assert_eq!(got, Some(requested.min(bound)), "{src}");
    }
    for (requested, valid) in [(4095, 1), (4096, 0)] {
        let src = format!("^ .std.core.checkIndex 4096 {requested} {{ Ok _ => 1; Err _ => 0; }}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(valid));
    }
    c.limits.nodes = 32_768;
    c.check(b".std.core.checkIndex 2048 2047").unwrap();
    // The independently checked copy still follows the ordinary recursor.
    let slow = format!("copy = {{ {LOOKUP} }}; copy.checkIndex 2048 2047");
    assert_eq!(c.check(slow.as_bytes()).unwrap_err().kind, ErrorKind::Limit);
    reject(&PROOF.replace("Fin.First n", "Fin.First (Nat.S n)"));
    reject(&PROOF.replace("Fin.Next n i", "Fin.First n"));
    reject(&PROOF.replace("(miss 0) =", "(miss 1) ="));
    reject(&PROOF.replace("S (rank k j)", "rank k j"));
    reject(&PROOF.replace("S (add extra k)", "add extra k"));
}

#[test]
fn only_a_valid_index_selects_an_element_in_the_word_adapter() {
    let src = include_str!("../../book/src/examples/vector-read-word.sigmal");
    let c = Compiler::new();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("readWordAt", 4)
        .unwrap();
    assert!(!ir.contains("call ") && !ir.contains("load "), "{ir}");
    for (index, expected) in [(0, 17), (1, 42), (2, 99), (u32::MAX, 99)] {
        let call = format!("({{ {src} }}) {index} 17 42 99");
        assert_eq!(c.check(call.as_bytes()).unwrap().as_u32(), Some(expected));
    }
    reject(&src.replace("checkIndex n requested", "checkIndex (Nat.S n) requested"));
    reject(&src.replace("Err _ => fallback;", ""));
}

#[test]
fn prelude_projections_can_skip_loading_unrelated_definitions() {
    let mut c = Compiler::new();
    c.limits.steps = 10_000;
    assert_eq!(
        c.check(b"&{ Nat; } = .std.core.prelude; n : Nat = 42; n")
            .unwrap()
            .as_nat(),
        Some(42)
    );

    let c = Compiler::new();
    for src in [
        "p = .std.core.prelude; c = .std.core; i : c.Int = p.Int.Nonnegative 0; i",
        "c = .std.core; p = .std.core.prelude; i : p.Int = c.Int.Nonnegative 0; i",
        r#"r = .std.@{ .std.core.TextSym "core" }; x : .std.core.Bool = r.Bool.True; x"#,
    ] {
        c.check(src.as_bytes()).unwrap();
    }
    let local = b"std = &{ core = &{ Nat = 17; }; }; std.core.Nat";
    assert_eq!(c.check(local).unwrap().as_nat(), Some(17));
    reject(".std.core.prelude.Fin");
    reject(".std.core.@{ 42 }");
}

#[test]
fn check_index_uses_the_whole_bound_after_specialization() {
    let source = r"
        &{ Nat; Fin; Result; BoundsError; checkIndex; } = .std.core;
        Eq = \ (T : $ { 0 }) (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq T x x; };
        Index = \ (n : Nat) -> $ { 0 } = Result (Fin n) BoundsError;
        n = 0x1_00000000_00000000_00000000_00000000;
        last = 0xffffffff_ffffffff_ffffffff_ffffffff;
        same = \ (i : Nat) -> Eq (Index n) (checkIndex n i) (checkIndex n i) =
            Eq.Refl _ (checkIndex n i);
        _ = same last;
        at = \ (j : Nat) -> Index n = checkIndex n j;
        read = \ (size : Nat) (i : Nat) -> Nat = ^ checkIndex size i {
            Ok p => .laws.rank size p;
            Err _ => size;
        };
        valid : Eq Nat (read n last) last = Eq.Refl Nat last;
        end : Eq Nat (read n n) n = Eq.Refl Nat n;
        larger : Eq Nat (read last n) last = Eq.Refl Nat last;
        ^ at last { Ok p => .laws.rank n p; Err _ => 0; }";
    let mut c = Compiler::new();
    c.add_unit("laws", PROOF.as_bytes()).unwrap();
    let result = c.check(source.as_bytes()).unwrap();
    assert_eq!(result.as_nat(), Some(u128::MAX));
    for bad in [
        source.replace("read n last", "read n n"),
        source.replace("read n n", "read n last"),
        source.replace("Eq.Refl _ (checkIndex n i)", "Eq.Refl _ (checkIndex n 0)"),
    ] {
        let error = c.check(bad.as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid, "{error}");
    }
}

#[test]
fn closed_index_check_matches_the_recursive_definition() {
    let c = Compiler::new();
    let mut src = format!(
        r"&{{ Nat; checkIndex; }} = .std.core;
        copy = {{ {LOOKUP} }};
        Eq = \ (x : Nat) (y : Nat) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
        slow = \ (n : Nat) (p : copy.Fin n) -> Nat = ^ p {{
            First _ => 0;
            Next k q => Nat.S (slow k q);
        }};
        fast = \ (n : Nat) (p : .std.core.Fin n) -> Nat = ^ p {{
            First _ => 0;
            Next k q => Nat.S (fast k q);
        }};"
    );
    for n in 0..=7 {
        for i in 0..=n + 1 {
            src.push_str(&format!(
                "a{n}_{i} = ^ checkIndex {n} {i} {{ Ok p => fast {n} p; Err _ => {n}; }};
                 b{n}_{i} = ^ copy.checkIndex {n} {i} {{ Ok p => slow {n} p; Err _ => {n}; }};
                 law{n}_{i} : Eq a{n}_{i} b{n}_{i} = Eq.Refl b{n}_{i};"
            ));
        }
    }
    c.check(src.as_bytes()).unwrap();
}

#[test]
fn a_fixed_offset_into_a_page_preserves_the_open_tail() {
    let mut c = Compiler::new();
    c.add_unit("laws", PROOF.as_bytes()).unwrap();
    let header = r"
        &{ Nat; checkIndex; } = .std.core;
        plus = \ (i : Nat) (count : Nat) -> Nat = ^ count {
            Zero => i; S k => Nat.S (plus i k);
        };
        after = \ (i : Nat) -> Nat = ^ checkIndex 65536 (plus i 24) {
            Ok p => .laws.rank 65536 p; Err _ => 0;
        };
        Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
        past = \ (i : Nat) -> Nat = ^ checkIndex 24 (plus i 24) { Ok _ => 1; Err _ => 0; };
        never : \ (i : Nat) -> Eq (past i) 0 = \ (i : Nat) -> Eq (past i) 0 = Eq.Refl 0;
    ";
    for (offset, expected) in [(0, 24), (65511, 65535), (65512, 0), (65536, 0)] {
        let source = format!("{header} after {offset}");
        assert_eq!(c.check(source.as_bytes()).unwrap().as_nat(), Some(expected));
    }
    // With one more position the unknown tail could still be zero.
    let bad = header.replace("checkIndex 24", "checkIndex 25");
    assert_eq!(
        c.check(bad.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}
