// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

fn nat(source: &str) -> u128 {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}\n{source}"))
        .as_nat()
        .unwrap()
}

fn reject(source: &str) {
    let e = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{source}\n{e}");
    assert!(
        e.span.end > e.span.start && e.span.end <= source.len(),
        "{e}"
    );
}

const PRE: &str = r"Nat = .std.core.Nat;
    tick = \ (k : Nat) (c : Nat) -> Nat = ^ c { Zero => k; S i => i; };
    count = \ (k : Nat) (a : Nat) -> Nat = ^ a {
        Zero => k;
        S i => tick k (count k i);
    };";

#[test]
fn child_answers_use_current_input_and_fixed_arguments() {
    assert_eq!(nat(&format!("{PRE} count 5 2")), 3);
    assert_eq!(nat(&format!("{PRE} count 5 6")), 5);
    let local = PRE.replace("count k i", "{ t = i; count k t }");
    assert_eq!(nat(&format!("{local} count 5 2")), 3);
    let src = r"N = .std.core.Nat;
        last = \ (n : N) -> N = ^ n { Zero => n; S i => last i; };
        last 5";
    assert_eq!(nat(src), 0);
    let nested = src.replace("last i", r"(\ (x : N) -> N = last i) n");
    assert_eq!(nat(&nested), 0);
    let shadow = src.replace("S i => last i", "S last => last");
    assert_eq!(nat(&shadow), 4);
}

#[test]
fn nested_lambda_spelling_keeps_the_defining_recursive_name() {
    let curried = r"Nat = .std.core.Nat;
        count = \ (k : Nat) -> (Nat -> Nat) =
            \ (n : Nat) -> Nat = ^ n {
                Zero => k;
                S i => count k i;
            };";
    assert_eq!(nat(&format!("{curried} count 5 2")), 5);
    let ascribed = r"Nat = .std.core.Nat;
        count = \ (k : Nat) -> (Nat -> Nat) =
            ((\ (n : Nat) -> Nat = ^ n {
                Zero => k;
                S i => count k i;
            }) : Nat -> Nat);
        count 5 2";
    assert_eq!(nat(ascribed), 5);
    let twice = ascribed
        .replace("((\\ (n : Nat)", "(((\\ (n : Nat)")
        .replace("}) : Nat -> Nat);", "}) : Nat -> Nat) : Nat -> Nat);");
    assert_eq!(nat(&twice), 5);
    reject(&ascribed.replace("}) : Nat -> Nat);", "}) : Nat -> $ { 0 });"));
    let match_ascribed = r"Nat = .std.core.Nat;
        count = \ (n : Nat) -> Nat = ((^ n {
            Zero => 0;
            S i => count i;
        }) : Nat);
        count 3";
    assert_eq!(nat(match_ascribed), 0);
    reject(&match_ascribed.replace("}) : Nat);", "}) : $ { 0 });"));
    let shadowed_match = r"Nat = .std.core.Nat;
        count = \ (count : Nat) -> Nat = ((^ count {
            Zero => 0;
            S i => i;
        }) : Nat);
        count 2";
    assert_eq!(nat(shadowed_match), 1);
    let shadowed = format!(
        "Nat = .std.core.Nat; count = \\ (_ : Nat) (_ : Nat) -> Nat = 99; {{ {} count 5 2 }}",
        curried.strip_prefix("Nat = .std.core.Nat;").unwrap()
    );
    assert_eq!(nat(&shadowed), 5);
    reject(&curried.replace("count k i", "count k n"));
    reject(&curried.replace("(Nat -> Nat)", "(Nat -> $ { 0 })"));
}

#[test]
fn no_self_value_or_nonchild_even_in_discarded_source() {
    for bad in [
        "count k a",
        "count k (Nat.S i)",
        "count 0 i",
        "{ k = 0; count k i }",
        "{ _ = count; i }",
        "{ f = count k; f i }",
        "{ _ = count k a; i }",
        r"(\ (_ : Nat) -> Nat = i) (count k a)",
        r"(\ (i : Nat) -> Nat = count k i) i",
        "^ i { Zero => 0; S j => count k j; }",
        "count k (count k i)",
        "count k {}",
    ] {
        reject(&PRE.replace("count k i", bad));
    }
    let source = PRE.replace("count k i", "{ _ (Nat -> Nat) = count k; i }");
    let error = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(
        error.message,
        "recursive call needs every parameter through the matched value"
    );
    reject(&PRE.replace("Zero => k;\n        S i", "Zero => count k a;\n        S i"));
    reject(&PRE.replace("count k i", "count k (tick k i)"));
}

#[test]
fn recursive_equations_hold_on_open_inputs_and_compare_all_arms() {
    let equations = format!(
        r"{PRE}
        Eq = \ (x : Nat) (y : Nat) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
        step = \ (k : Nat) (i : Nat) -> Eq (count k (Nat.S i)) (tick k (count k i)) =
            Eq.Refl (count k (Nat.S i));
        twice = \ (n : Nat) -> Eq (count 7 (Nat.S (Nat.S n))) (tick 7 (tick 7 (count 7 n))) =
            Eq.Refl (count 7 (Nat.S (Nat.S n)));
        other = \ (k : Nat) (a : Nat) -> Nat = ^ a {{
            S i => tick k (other k i); Zero => k;
        }};
        same = \ (k : Nat) (a : Nat) -> Eq (other k a) (count k a) = Eq.Refl (count k a);
        count 2 2"
    );
    assert_eq!(nat(&equations), 0);
    reject(&equations.replace("Zero => k;\n        };", "Zero => 0;\n        };"));
    reject(&equations.replace("tick k (other k i)", "tick 0 (other k i)"));
    reject(&equations.replace("tick 7 (tick 7", "tick 8 (tick 7"));
}

#[test]
fn repeated_field_patterns_share_the_comparison_with_the_other_arm() {
    let step = r"\ (n : N) (x : N) -> N = {
        f = \ (v : N) -> N = ^ n { S _ => v; Zero => v; };
        twice = \ (g : N -> N) (v : N) -> N = g (g v);
        twice (twice (twice (twice f))) x
    }";
    let source = format!(
        r"N = .std.core.Nat;
        Eq = \ (x : N) (y : N) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
        run = {step};
        copy = {step};
        \ (n : N) (x : N) -> Eq (run n x) (run n x) = Eq.Refl (copy n x)"
    );
    let mut compiler = Compiler::new();
    compiler.limits.steps = 50_000;
    compiler.check(source.as_bytes()).unwrap();
    let shared = source.replace("Refl (copy n x)", "Refl (run n x)");
    compiler.check(shared.as_bytes()).unwrap();
    let used = source.replace("S _ => v", "S k => k");
    compiler.check(used.as_bytes()).unwrap();
    let wrong_arm = used.replacen("S k => k", "S k => v", 1);
    assert_eq!(
        compiler.check(wrong_arm.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    let wrong = source.replace("Refl (copy n x)", "Refl (copy n n)");
    assert_eq!(
        compiler.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn multiple_children_use_their_positions_in_the_original_signature() {
    let src = r"N = .std.core.Nat;
        Tree = \ (A : $ { 0 }) -> $ { 0 } = #{
            Leaf(x : A);
            Node(l : Tree A)(key : N)(r : Tree A);
        };
        pick = \ (t : Tree N) -> N = ^ t {
            Leaf n => n;
            Node l k r => ^ k { Zero => pick l; S _ => pick r; };
        };
        leaf = (Tree N).Leaf;
        node = (Tree N).Node;
        pick (node (leaf 11) 0 (leaf 42))";
    assert_eq!(nat(src), 11);
    assert_eq!(nat(&src.replace("11) 0", "11) 1")), 42);
    reject(&src.replace("pick r", "pick t"));
    reject(&src.replace("pick r", "pick k"));
}

#[test]
fn bounded_euclid_agrees_with_integer_remainders() {
    let mut c = Compiler::new();
    c.add_unit(
        "naturals",
        include_bytes!("../../book/src/examples/naturals.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "gcd",
        include_bytes!("../../book/src/examples/bounded-euclid.sigmal"),
    )
    .unwrap();
    for a in 0..=10u128 {
        for b in 0..=10u128 {
            let (mut x, mut y) = (a, b);
            while y != 0 {
                (x, y) = (y, x % y);
            }
            let src = format!(".gcd {a} {b}");
            let checked = c
                .check(src.as_bytes())
                .unwrap_or_else(|err| panic!("{src}: {err}"));
            assert_eq!(checked.as_nat(), Some(x), "{src}");
        }
    }
    let add = c
        .check(include_bytes!("../../book/src/examples/counted-add.sigmal"))
        .unwrap();
    let direct = c
        .check(include_bytes!("../../book/src/examples/add-two.sigmal"))
        .unwrap();
    assert_eq!(
        add.llvm_ir("addTwo", 1).unwrap(),
        direct.llvm_ir("addTwo", 1).unwrap()
    );
    let huge = format!(".gcd 1 {}", u128::MAX);
    assert_eq!(c.check(huge.as_bytes()).unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn nested_recursion_keeps_the_two_sets_of_answers_separate() {
    let src = r"N = .std.core.Nat;
    f = \ (k : N) (n : N) -> N = ^ n {
        Zero => k;
        S p => {
            go = \ (m : N) -> N = ^ m { Zero => f k p; S j => go j; };
            go n
        };
    };
    f 42 3";
    assert_eq!(nat(src), 42);
    reject(&src.replace("go j", "f k j"));
    reject(&src.replace("go j", "go p"));
    reject(&src.replace("f k p", "f k n"));
}

#[test]
fn defining_name_shadows_an_outer_binding_even_in_unsupported_shapes() {
    let src = r"N = .std.core.Nat;
        P = \ (_ : N) -> $ { 0 } = N;
        f = \ (x : N) -> N = 99;
        { f = \ (n : N) -> N = ^ n : P { Zero => 0; S i => f i; }; f 1 }";
    assert_eq!(nat(src), 0);
    assert_eq!(nat(&src.replace("S i => f i", "S i => i")), 0);
    assert_eq!(nat(&src.replace("n : P", "n")), 0);
    reject(
        &src.replace("-> N = ^ n", "-> $ { 0 } = ^ n")
            .replace("S i => f i", "S i => i"),
    );
    let dependent = r"N = .std.core.Nat;
        Pick = \ (n : N) -> $ { 0 } = ^ n { Zero => N; S _ => .std.core.Bool; };
        f = \ (n : N) -> Pick n = ^ n : Pick { Zero => 0; S _ => .std.core.Bool.True; };
        { f = \ (n : N) -> Pick n = ^ n { Zero => f n; S _ => f n; }; f 0 }";
    reject(dependent);
}

#[test]
fn recursive_names_cannot_escape_through_records_or_inner_functions() {
    for body in [
        r"{ _ = &{ leak = count; }; i }",
        r"{ _ = \ (x : Nat) -> Nat -> Nat = count x; i }",
        r"{ t = count k {}; i }",
    ] {
        reject(&PRE.replace("count k i", body));
    }
}

#[test]
fn a_function_can_resume_a_recursive_match_inside_an_application() {
    let src = r"N = .std.core.Nat;
    O = #{ End; L(f : N -> O); };
    pick = \ (a : O) (i : N) -> O = ^ i { Zero => a; S _ => a; };
    tower = \ (n : N) -> O = ^ n { Zero => O.End; S k => O.L (pick (tower k)); };
    height = \ (t : O) -> N = ^ t { End => 0; L f => N.S (height (f 0)); };
    height (tower 200)";
    assert_eq!(nat(&src.replace("tower 200", "tower 4")), 4);
    assert_eq!(nat(src), 200);
}

#[test]
fn replies_select_a_child_before_the_next_recursive_step() {
    let batch = include_str!("../../book/src/examples/request-batch.sigmal");
    assert_eq!(nat(batch), 4096);
    assert_eq!(nat(&batch.replace("count 1", "count 0")), 1);
    assert_eq!(nat(&batch.replace("batch 4096", "batch 0")), 0);

    // Keep the choice neutral until the outer call supplies the reply.
    let delayed = batch.replace(
        "count 1 (batch 4096)",
        r"run = \ (code : Nat) -> Nat = count code (batch 512); run 1",
    );
    assert_eq!(nat(&delayed), 512);
    assert_eq!(nat(&delayed.replace("run 1", "run 0")), 1);

    for (steps, nodes, message) in [
        (5_000, 131_072, "step limit"),
        (1_000_000, 2_000, "term limit"),
    ] {
        let mut c = Compiler::new();
        c.limits.steps = steps;
        c.limits.nodes = nodes;
        let e = c.check(batch.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Limit);
        assert!(e.message.contains(message), "{e}");
        assert!(!e.span.is_empty());
    }
}

#[test]
fn a_resumed_call_can_compute_one_field_and_return_to_the_next() {
    let batch = include_str!("../../book/src/examples/request-batch.sigmal");
    let with_record = batch.replace(
        "count 1 (batch 4096)",
        r"Stats = &{ length : Nat; code : Nat; };
        stats = \ (code : Nat) (r : Request) -> Stats = ^ r {
            Done => &{ length = 0; code = code; };
            Ask next => &{ length = Nat.S (stats code (next code)).length; code = code; };
        };
        (stats 7 (batch 512)).length",
    );
    assert_eq!(nat(&with_record), 512);
    let field = with_record.replace("(batch 512)).length", "(batch 512)).code");
    assert_eq!(nat(&field), 7);
}

#[test]
fn shared_function_types_survive_substitution_and_conversion() {
    let source = include_str!("../../book/src/examples/shared-arrows.sigmal");
    Compiler::new().check(source.as_bytes()).unwrap();
    reject(&source.replace("Layer Nat 4096", "Layer Nat 4095"));
    reject(&source.replace("Layer Nat 4096", "Layer (.std.core.Bool) 4096"));
}

#[test]
fn repeated_substitution_does_not_rescan_each_function_result() {
    let source = br"N = .std.core.Nat;
        Chain = \ (n : N) -> $ { 0 } = ^ n {
            Zero => N; S k => N -> Chain k;
        };
        g = \ (z : N) (y : N) (f : Chain 4096) -> Chain 4096 = f;
        \ (c : Chain 4096) -> Chain 4096 = g 0 0 c";
    Compiler::new().check(source).unwrap();
}

#[test]
fn reordered_record_types_and_values_share_their_children() {
    let source = include_str!("../../book/src/examples/shared-records.sigmal");
    Compiler::new().check(source.as_bytes()).unwrap();
    reject(&source.replacen("Zero => 7;", "Zero => 6;", 1));
    reject(&source.replace("mirror 4096", "mirror 4095"));
    reject(&source.replace("Deep Nat", "Deep (.std.core.Bool)"));
    reject(&source.replace("right : Reordered k", "other : Reordered k"));
}

#[test]
fn a_dependent_field_can_precede_or_follow_an_independent_subtree() {
    let source = r"&{ Nat; } = .std.core.prelude;

        Tree = \ (P : Nat -> $ { 0 }) (n : Nat) -> $ { 0 } = ^ n {
            Zero => Nat;
            S k => &{ left : Tree P k; right : Tree P k; i : Nat; j : Nat; x : P i; };
        };

        Other = \ (Q : Nat -> $ { 0 }) (n : Nat) -> $ { 0 } = ^ n {
            Zero => Nat;
            S k => &{ j : Nat; i : Nat; x : Q i; right : Other Q k; left : Other Q k; };
        };

        Deep = \ (A : Nat -> $ { 0 }) -> $ { 0 } = Other A 4096;
        same = \ (P : Nat -> $ { 0 }) (x : Deep P) -> Tree P 4096 = x;
        same";
    Compiler::new().check(source.as_bytes()).unwrap();
    let reversed = source
        .replace("Other A 4096", "Tree A 4096")
        .replace("Tree P 4096", "Other P 4096");
    Compiler::new().check(reversed.as_bytes()).unwrap();
    reject(&source.replace("Q i", "Q j"));
    reject(&reversed.replace("Q i", "Q j"));
}

#[test]
fn a_subtree_shared_only_through_dependent_functions_is_compared_once() {
    let source = r"&{ Nat; } = .std.core.prelude;
        Tree = \ (P : Nat -> $ { 0 }) (n : Nat) -> $ { 0 } = ^ n {
            Zero => Nat;
            S k => &{ i : Nat; left : P i -> Tree P k; right : P i -> Tree P k; };
        };
        Other = \ (Q : Nat -> $ { 0 }) (n : Nat) -> $ { 0 } = ^ n {
            Zero => Nat;
            S k => &{ i : Nat; right : Q i -> Other Q k; left : Q i -> Other Q k; };
        };
        Deep = \ (A : Nat -> $ { 0 }) -> $ { 0 } = Tree A 4096;
        same = \ (P : Nat -> $ { 0 }) (x : Deep P) -> Other P 4096 = x;
        same";
    Compiler::new().check(source.as_bytes()).unwrap();
    reject(&source.replace("Other P 4096", "Other P 4095"));
}

#[test]
fn dependent_fields_and_function_results_can_share_their_input_type() {
    let source = r"&{ Nat; } = .std.core.prelude;
        Op = \ (A : $ { 0 }) -> A -> $ { 0 };
        Layer = \ (G : Op) (B : $ { 0 }) (n : Nat) -> $ { 0 } = ^ n {
            Zero => B;
            S k => STEP;
        };
        Deep = \ (G : Op) (A : $ { 0 }) -> $ { 0 } = Layer G A 4096;
        same = \ (G : Op) (H : Op) (x : Deep G Nat) -> Layer G Nat 4096 = x;
        same";
    for step in [
        "&{ left : Layer G B k; right : G (Layer G B k) left; }",
        r"\ (left : Layer G B k) -> G (Layer G B k) left",
    ] {
        let source = source.replace("STEP", step);
        Compiler::new().check(source.as_bytes()).unwrap();
        reject(&source.replace("Deep G Nat", "Deep H Nat"));
    }
}

#[test]
fn a_late_tail_substitutes_under_each_reply_function() {
    let source = r"N = .std.core.Nat;
        T = #{ Done; Ask(f : N -> T); };
        reply = \ (tail : T) (i : N) -> T = ^ i { Zero => T.Done; S _ => tail; };
        batch = \ (end : T) (n : N) -> T = ^ n {
            Zero => end;
            S k => T.Ask (reply (batch end k));
        };
        prefix = \ (end : T) -> T = batch end 200;
        Eq = \ (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq x x; };
        same : Eq (prefix T.Done) (batch T.Done 200) = Eq.Refl (prefix T.Done);
        count = \ (r : T) -> N = ^ r { Done => 0; Ask f => N.S (count (f 1)); };
        count (prefix T.Done)";
    assert_eq!(nat(source), 200);
    reject(&source.replace("batch T.Done 200", "batch T.Done 201"));
}

#[test]
fn a_nonrecursive_match_binds_the_operand_for_each_recursive_call() {
    let source = r"N = .std.core.Nat;
        sub = \ (n : N) -> N -> N = ^ n {
            Zero => \ (m : N) -> N = m;
            S k => \ (m : N) -> N = ^ m { Zero => 0; S p => sub k p; };
        };
        sub 200 300";
    assert_eq!(nat(source), 100);
    assert_eq!(nat(&source.replace("sub 200 300", "sub 200 17")), 0);
}

#[test]
fn a_resumed_arm_returns_to_its_siblings_in_order() {
    let source = r"N = .std.core.Nat;
        T = #{ Tip(n : N); Wait(f : N -> T); Pair(a : T)(b : T); };
        choose = \ (a : T) (i : N) -> T = ^ i { Zero => T.Tip 0; S _ => a; };
        chain = \ (n : N) -> T = ^ n {
            Zero => T.Tip 3; S k => T.Wait (choose (chain k));
        };
        add = \ (x : N) (y : N) -> N = ^ y {
            Zero => x; S k => N.S (add x k);
        };
        score = \ (t : T) -> N = ^ t {
            Tip n => n;
            Wait f => N.S (score (f 1));
            Pair a b => add (score a) (add (score b) (score b));
        };
        score (T.Wait (choose (T.Pair (chain 150) (chain 4))))";
    assert_eq!(nat(source), 1 + 153 + 2 * 7);
    let swapped = source.replace("(chain 150) (chain 4)", "(chain 4) (chain 150)");
    assert_eq!(nat(&swapped), 1 + 7 + 2 * 153);
}

#[test]
fn a_long_structural_recursion_uses_the_work_budget() {
    for (n, expected) in [(200, 1), (201, 0), (4096, 1)] {
        assert_eq!(nat(&format!("{PRE} count 1 {n}")), expected);
    }
    for (n, steps, nodes, message) in [
        (u128::MAX, 1_000_000, 131_072, "step limit"),
        (4096, 20_000, 131_072, "step limit"),
        (4096, 1_000_000, 2_000, "term limit"),
    ] {
        let mut c = Compiler::new();
        c.limits.steps = steps;
        c.limits.nodes = nodes;
        let src = format!("{PRE} count 1 {n}");
        let e = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Limit);
        assert!(e.message.contains(message), "{e}");
        assert!(!e.span.is_empty());
    }
}

#[test]
fn induction_proves_additive_identity_for_an_arbitrary_input() {
    let src = include_str!("../../book/src/examples/zero-left.sigmal");
    Compiler::new().check(src.as_bytes()).unwrap();
    reject(&src.replace("congS (add 0 k) k (zeroLeft k)", "Eq.Refl (Nat.S k)"));
    reject(&src.replace("Eq.Refl 0;", "Eq.Refl 1;"));
    reject(&src.replace("(zeroLeft k)", "(zeroLeft n)"));
    reject(&src.replace("Eq (add 0 n) n", "Eq (add 0 n) (Nat.S n)"));
    let instantiated = format!("^ ({{ {src} }} 7) {{ Refl => 42; }}");
    assert_eq!(nat(&instantiated), 42);
}

#[test]
fn an_inferred_induction_motive_agrees_with_the_explicit_proof() {
    let proof = include_str!("../../book/src/examples/zero-left.sigmal");
    let declarations = proof.strip_suffix("zeroLeft\n").unwrap();
    let (_, body) = declarations.split_once("zeroLeft = ").unwrap();
    let inferred = body
        .replace("^ n : Law", "^ n")
        .replace("zeroLeft k", "short k");
    let same = r"ProofEq = \ (n : Nat) (x : Law n) (y : Law n) -> $ { 0 } = #{ R : ProofEq n x x; };
        \ (n : Nat) -> ProofEq n (short n) (zeroLeft n) = ProofEq.R n (short n)";
    let src = [declarations, "short = ", &inferred, same].concat();
    Compiler::new().check(src.as_bytes()).unwrap();
    reject(&src.replace("short k", "short n"));
    reject(&src.replace("congS (add 0 k) k (short k)", "Eq.Refl (Nat.S k)"));
}

#[test]
fn only_a_call_to_the_defining_name_allows_an_implicit_induction_motive() {
    let src = r"N = .std.core.Nat;
        B = .std.core.Bool;
        Pick = \ (n : N) -> $ { 0 } = ^ n { Zero => N; S _ => B; };
        choose = \ (n : N) -> Pick n = ^ n {
            Zero => 7;
            S k => { _ = choose k; B.True };
        };
        choose 0";
    assert_eq!(nat(src), 7);
    reject(&src.replace("_ = choose k;", ""));
    reject(&src.replace(
        "_ = choose k;",
        r"choose = \ (i : N) -> N = i; _ = choose k;",
    ));
    reject(&src.replace("choose k", "choose n"));
}

#[test]
fn a_recursive_motive_must_be_valid_again_at_the_child() {
    let src = r"N = .std.core.Nat;
        Eq = \ (x : N) (y : N) -> $ { 0 } = #{ Refl : Eq x x; };
        f = \ (n : N) -> Eq n n = ^ n : (\ (_ : N) -> $ { 0 } = Eq n n) {
            Zero => Eq.Refl n; S k => f k;
        }; f";
    assert_eq!(
        Compiler::new().check(src.as_bytes()).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let plain = src.replace("S k => f k", "S k => Eq.Refl n");
    Compiler::new().check(plain.as_bytes()).unwrap();
    let fixed = plain.replace(r" : (\ (_ : N) -> $ { 0 } = Eq n n)", "");
    Compiler::new().check(fixed.as_bytes()).unwrap();
}

#[test]
fn the_induction_proof_computes_at_closed_and_open_successors() {
    let proof = include_str!("../../book/src/examples/zero-left.sigmal");
    let declarations = proof.strip_suffix("zeroLeft\n").unwrap();
    let test = r"ProofEq = \ (n : Nat) (x : Law n) (y : Law n) -> $ { 0 } = #{ R : ProofEq n x x; };
    atThree : ProofEq 3 (zeroLeft 3) (Eq.Refl 3) = ProofEq.R 3 (Eq.Refl 3);
    atStep = \ (i : Nat) ->
        ProofEq (Nat.S i) (zeroLeft (Nat.S i)) (congS (add 0 i) i (zeroLeft i))
        = ProofEq.R (Nat.S i) (zeroLeft (Nat.S i));
    atStep";
    let src = [declarations, test].concat();
    Compiler::new().check(src.as_bytes()).unwrap();
    reject(&src.replace("(zeroLeft 3)", "(zeroLeft 2)"));
    reject(&src.replace("(zeroLeft i)", "(zeroLeft (Nat.S i))"));
}

#[test]
fn a_typo_before_the_first_call_does_not_disappear_behind_the_base_case() {
    let source = r"N = .std.core.Nat;
        T = #{ Base; Loop(x : T); };
        P = \ (t : T) -> $ { 0 } = ^ t { Base => N; Loop _ => N; };
        step = \ (t : T) (_ : P t) -> P (T.Loop t) = 1;
        f = \ (t : T) -> P t = ^ t {
            Base => 0;
            Loop x => step x (f x);
        };
        f (T.Loop T.Base)";
    assert_eq!(nat(source), 1);
    let typo = source.replace("step x", "typo x");
    let mut c = Compiler::new();
    let err = c.check(typo.as_bytes()).unwrap_err();
    let start = typo.find("typo").unwrap();
    let base = typo.find("Base => 0").unwrap() + "Base => ".len();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert_eq!(err.span, base..base + 1);
    assert!(err.message.contains("unbound name \"typo\""), "{err}");
    assert!(
        err.message.contains(&format!("{start}..{}", start + 4)),
        "{err}"
    );
    let explicit = typo.replace("P t = ^ t {", "P t = ^ t : P {");
    let err = c.check(explicit.as_bytes()).unwrap_err();
    assert_eq!(&explicit[err.span.clone()], "typo");
    assert_eq!(err.message.lines().count(), 1);

    let same = source.replace("Base => 0", "Base => typo");
    let err = c.check(same.as_bytes()).unwrap_err();
    assert_eq!(err.span, base..base + 4);
    assert_eq!(err.message.lines().count(), 1);

    let huge = "1e9999999999999999999999";
    let limited = source.replace("step x (f x)", huge);
    let err = c.check(limited.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    assert_eq!(&limited[err.span], huge);

    c.add_unit("bad", b"typo").unwrap();
    let other = source.replace("step x", ".bad x");
    let err = c.check(other.as_bytes()).unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("bad"));
    assert_eq!(err.span, 0..4);
    assert!(err.message.contains("typo"));
    assert_eq!(err.message.lines().count(), 1);
}

#[test]
fn moving_a_parameter_into_the_answer_preserves_lexical_scope() {
    let src = r"N = .std.core.Nat;
        f = \ (n : N) (x : N) -> N = ^ n {
            Zero => x;
            S x => f x (N.S x);
        };
        f 4 99";
    // The pattern x shadows the accumulator. The final call is f 0 1.
    assert_eq!(nat(src), 1);
    let renamed = src.replace("S x => f x", "S k => f k");
    assert_eq!(nat(&renamed), 103);
    let alias = renamed.replace("f k (N.S x)", "{ k2 = k; g = f k2; g (N.S x) }");
    assert_eq!(nat(&alias), 103);
    reject(&renamed.replace("f k (N.S x)", "{ _ = f n x; f k (N.S x) }"));
    reject(&renamed.replace("f k (N.S x)", "{ _ = f; f k (N.S x) }"));
    assert_eq!(
        nat(&renamed.replace("f k (N.S x)", "{ f = \\ (x : N) -> N = x; f x }")),
        99
    );
}

#[test]
fn a_written_motive_must_agree_before_generalizing_the_accumulator() {
    let source = r"N = .std.core.Nat;
        f = \ (n : N) (x : N) -> N = ^ n : (\ (_ : N) -> $ { 0 } = N) {
            Zero => x;
            S k => { next = f k; next (N.S x) };
        };
        f 4 99";
    assert_eq!(nat(source), 103);
    reject(&source.replace("f k;", "f n;"));
    reject(&source.replace("= N) {", "= .std.core.Bool) {"));
    reject(&source.replace("= N) {", "= N -> N) {"));
    reject(&source.replace("(_ : N)", "(_ : .std.core.Bool)"));
    let shadow = source.replace("S k => { next = f k", "S x => { next = f x");
    assert_eq!(nat(&shadow), 1);

    // A nonrecursive match still uses the written family, even if a
    // locally bound function has the same name as the definition.
    let ordinary = r"N = .std.core.Nat; B = .std.core.Bool;
        Pick = \ (n : N) -> $ { 0 } = ^ n { Zero => N; S _ => B; };
        f = \ (n : N) (x : N) -> Pick n = ^ n : Pick {
            Zero => x;
            S k => { f = \ (_ : N) -> B = B.True; f k };
        };
        f 0 17";
    assert_eq!(nat(ordinary), 17);
    reject(&ordinary.replace("^ n : Pick", "^ n"));
}

#[test]
fn a_changing_accumulator_cannot_hide_a_captured_parent() {
    let source = r"N = .std.core.Nat;
        Eq = \ (x : N) (y : N) -> $ { 0 } = #{ Refl : Eq x x; };
        f = \ (n : N) (x : N) -> Eq n n = ^ n : (\ (_ : N) -> $ { 0 } = Eq n n) {
            Zero => Eq.Refl n;
            S k => { _ = f k (N.S x); Eq.Refl n };
        }; f";
    assert_eq!(
        Compiler::new().check(source.as_bytes()).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let plain = source.replace("_ = f k (N.S x);", "");
    Compiler::new().check(plain.as_bytes()).unwrap();
}

#[test]
fn the_motive_level_includes_every_trailing_domain() {
    let valid = r"N = .std.core.Nat;
        f = \ (n : N) (A : $ { 0 }) (x : A) -> N = ^ n {
            Zero => 42;
            S k => f k N k;
        }; f 2 N 7";
    assert_eq!(nat(valid), 42);
    let varying = valid.replace("$ { 0 }", "$ { n }").replace("f 2 N 7", "f");
    for header in ["^ n", r"^ n : (\ (_ : N) -> $ { 0 } = N)"] {
        let e = Compiler::new()
            .check(varying.replace("^ n", header).as_bytes())
            .unwrap_err();
        assert_eq!(e.kind, ErrorKind::Unsupported);
    }
    // Removing the self-call leaves an ordinary match at the original type.
    Compiler::new()
        .check(varying.replace("f k N k", "k").as_bytes())
        .unwrap();
}

#[test]
fn infer_a_length_after_a_long_run_of_successors() {
    let src = include_str!("../../book/src/examples/infer-offset.sigmal");
    assert_eq!(nat(src), 42);
    assert_eq!(nat(&src.replace("4138", "4096")), 0);
    reject(&src.replace("4138", "4095"));
    let wide = src.replace("4138", "340282366920938463463374607431768211456");
    assert_eq!(nat(&wide), u128::MAX - 4095);
    let doubled = src
        .replace("Nat.S m", "Nat.S (Nat.S m)")
        .replace("4138", "8234");
    assert_eq!(nat(&doubled), 42);
    let at = src.split_once("start _").unwrap().0;
    let open = r"Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ R : Eq x x; };
    \ (k : Nat) -> Eq (start _ (At.Mark (advance 4100 k))) (advance 4 k) =
        Eq.R (advance 4 k)";
    let proof = [at, open].concat();
    Compiler::new().check(proof.as_bytes()).unwrap();
    reject(&proof.replace("4100", "4099"));
    reject(&proof.replace("4100", "4095"));
    let mut limited = Compiler::new();
    limited.limits.nodes = 4096;
    assert_eq!(
        limited.check(src.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}
