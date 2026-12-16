// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

const SEVEN: &str = include_str!("../../book/src/examples/accessibility-clause.sigmal");
const PAIRS: &str = include_str!("../../book/src/examples/decrease-two.sigmal");

fn check(src: &str) -> Checked {
    Compiler::new()
        .check(src.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str) {
    let e = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{e}\n{src}");
    assert!(e.span.start < e.span.end && e.span.end <= src.len(), "{e}");
}

#[test]
fn the_clause_and_the_explicit_call_agree_at_an_unknown_certificate() {
    assert_eq!(check(SEVEN).as_nat(), Some(7));
    let header = SEVEN.strip_suffix("seven certify 0\n").unwrap();
    let comparison = r"Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
        explicit = \ (proof : \ (i : Nat) -> Accessible i) (x : Nat) -> Nat =
            .std.core.wfRec 0 0 0 Nat NoEdge (\ (_ : Nat) -> $ { 0 } = Nat)
                (\ (current : Nat) (down : \ (y : Nat) -> NoEdge y current -> Nat) -> Nat = 7)
                x (proof x);
        test = \ (p : \ (i : Nat) -> Accessible i) (n : Nat) ->
            Eq (seven p n) (explicit p n) = Eq.Refl (seven p n);
        test";
    let src = [header, comparison].concat();
    check(&src);
    reject(&src.replace("(explicit p n)", "7"));
    check(
        &src.replace("(explicit p n)", "7")
            .replace("seven p n", "seven certify n"),
    );
    reject(&src.replace("-> Nat = 7)\n", "-> Nat = 8)\n"));
}

#[test]
fn the_expansion_checks_with_three_independent_levels() {
    let src = include_str!("../../book/src/examples/decrease-equivalence.sigmal");
    check(src);
    reject(&src.replace("step current recur", "step x recur"));
    reject(&src.replace("R y current", "R current y"));
    reject(&src.replace("wfRec a r p", "wfRec a p r"));
}

#[test]
fn a_computed_predecessor_needs_the_right_proof() {
    let (header, _) = PAIRS.rsplit_once("count 4").unwrap();
    for n in 0u32..=8 {
        let source = format!("{header}count {n} 40");
        assert_eq!(check(&source).as_u32(), Some(40 + n.div_ceil(2)));
    }
    let direct = check(include_str!("../../book/src/examples/add-two.sigmal"));
    assert_eq!(
        check(PAIRS).llvm_ir("addTwo", 1).unwrap(),
        direct.llvm_ir("addTwo", 1).unwrap()
    );
    reject(&PAIRS.replace("go (pred k)", "go k"));
    reject(&PAIRS.replace("(Eq.Refl (pred k))", "(Eq.Refl k)"));
    reject(&PAIRS.replace("(certs n).here", "(certs n).previous"));
    reject(&PAIRS.replace("step n down", "count n"));
}

#[test]
fn the_profile_requires_the_standard_brand_and_exact_index() {
    for invalid in ["proof 0", "proof (Nat.S x)", "x", "down x", "proof"] {
        reject(&SEVEN.replace("down = proof x", &format!("down = {invalid}")));
    }
    let fake = r"Fake = \ (a : Nat) (r : Nat) (A : $ { 0 }) (R : A -> A -> $ { 0 })
                     (x : A) -> $ { 0 } = #@{} {
        Intro : \ (z : A) (children : \ (y : A) -> R y z -> Fake a r A R y) -> Fake a r A R z;
    };";
    let src = SEVEN.replace(
        "Accessible = .std.core.Acc",
        &format!("{fake} Accessible = Fake"),
    );
    check(src.split_once("seven =").unwrap().0);
    reject(&src);
    let shadow = SEVEN
        .replace("seven =", "wfRec = 0; Acc = 0; down = certify; seven =")
        .replace("down = proof x", "down = down x");
    assert_eq!(check(&shadow).as_nat(), Some(7));
}

#[test]
fn the_level_and_relation_are_fixed_but_the_result_can_vary() {
    let header = SEVEN.split_once("seven =").unwrap().0;
    let dep = r"Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
        f = \ (n : Nat) ^ (go = certify n) -> Eq n n = Eq.Refl n;
        f 1";
    check(&[header, dep].concat());
    let open = r"\ (l : Nat) (T : $ { l }) (a : T) (n : Nat) ^ (go = certify n) -> T = a";
    check(&[header, open].concat());
    let generic = r"\ (family : \ (j : Nat) -> $ { j }) (n : Nat) ^ (go = certify n) -> ";
    for body in ["$ { n } = family n", r"(\ (j : Nat) -> $ { j }) = family"] {
        let src = [header, generic, body].concat();
        check(&src.replace("^ (go = certify n) ", ""));
        reject(&src);
    }
    for bad in [
        r"\ (n : Nat) ^ (go = certify n) -> Nat = go n {}",
        r"\ (n : Nat) ^ (go = certify n) -> Nat = go n",
    ] {
        reject(&[header, bad].concat());
    }
    let varying = r"R = \ (i : Nat) (y : Nat) (x : Nat) -> $ { 0 } = ^ i {
        Zero => Empty; S(_) => Nat;
    };
    W = \ (n : Nat) -> $ { 0 } = .std.core.Acc 0 0 Nat (R n) n;
    \ (p : \ (n : Nat) -> W n) (n : Nat) ^ (go = p n) -> Nat = n";
    reject(&[header, varying].concat());
}

#[test]
fn carrier_and_edge_use_the_larger_universe() {
    let src = r"N = .std.core.Nat;
        Acc = .std.core.Acc;
        Big = \ (_ : N) (_ : N) -> $ { 1 } = $ { 0 };
        Tiny = \ (_ : $ { 0 }) (_ : $ { 0 }) -> $ { 0 } = #{};
        x : $ { 1 } = Acc 0 1 N Big 0;
        y : $ { 1 } = Acc 1 0 ($ { 0 }) Tiny N;
        y";
    check(src);
    reject(&src.replace("x : $ { 1 }", "x : $ { 0 }"));
    reject(&src.replace("y : $ { 1 }", "y : $ { 0 }"));
}

#[test]
fn a_clause_only_belongs_to_a_lambda_with_a_named_final_parameter() {
    for (from, to) in [
        ("down = proof x", "_ = proof x"),
        ("down = proof x", "down : proof x"),
        (
            "^ (down = proof x)",
            "^ (down = proof x) ^ (again = proof x)",
        ),
        (
            "(x : Nat) ^ (down = proof x)",
            "(_ : Nat) ^ (down = proof 0)",
        ),
        ("-> Nat = 7;", "-> Nat;"),
        (
            "(down = proof x) -> Nat",
            "(down = proof x) (z : Nat) -> Nat",
        ),
    ] {
        reject(&SEVEN.replace(from, to));
    }
    let clause = SEVEN.replace("down = proof x", "down = { t = proof x; t }");
    assert_eq!(check(&clause).as_nat(), Some(7));
}

#[test]
fn short_writes_keep_exactly_the_unconsumed_suffix() {
    let protocol = include_str!("../../book/src/examples/short-writes.sigmal");
    let src = include_str!("../../book/src/examples/write-suffix.sigmal");
    let load = |plan: &str| {
        let mut c = Compiler::new();
        c.add_unit(
            "io",
            include_bytes!("../../book/src/examples/write-types.sigmal"),
        )
        .unwrap();
        c.add_unit("writes", plan.as_bytes()).unwrap();
        c
    };
    let c = load(protocol);
    c.check(src.as_bytes()).unwrap();
    for (input, suffix) in [
        ("nil", "nil"),
        ("cons Byte.B17 nil", "(cons Byte.B17 nil)"),
        ("cons Byte.B0 (cons Byte.B42 nil)", "nil"),
    ] {
        let test = src
            .replace("cons Byte.B17 (cons Byte.B0 (cons Byte.B42 nil))", input)
            .replace(
                "remaining (cons Byte.B42 nil)",
                &format!("remaining {suffix}"),
            );
        c.check(test.as_bytes()).unwrap();
    }
    for bad in [
        src.replace("remaining (cons Byte.B42 nil)", "remaining nil"),
        src.replace(
            "remaining (cons Byte.B42 nil)",
            "remaining (cons Byte.B17 nil)",
        ),
        src.replace("Tail.First x xs", "Tail.First b xs"),
    ] {
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
    let broken = load(&protocol.replace("Plan.Stopped e offered", "Plan.Stopped e bs"));
    broken.check(b".writes").unwrap();
    assert_eq!(
        broken.check(src.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    let wrong = protocol.replace("again = access xs", "again = access (List.Nil Byte)");
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn euclid_recurses_on_a_proved_remainder() {
    let src = include_str!("../../book/src/examples/proved-euclid.sigmal");
    let (header, _) = src.split_once("result = gcd 21 15;").unwrap();
    assert_eq!(check(src).as_nat(), Some(3));
    for (a, b, result) in [
        (0, 0, 0),
        (21, 0, 21),
        (0, 15, 15),
        (15, 15, 15),
        (8, 4, 4),
        (1, 5, 1),
        (12, 18, 6),
        (34, 21, 1),
    ] {
        let src = format!("{header}gcd {a} {b}");
        assert_eq!(check(&src).as_nat(), Some(result), "{a}, {b}");
    }
    reject(&src.replace("3 = Eq.Refl 3", "6 = Eq.Refl 6"));
    reject(&src.replace("down r.value r.smaller", "down b r.smaller"));
    reject(&src.replace("down r.value r.smaller", "down (S r.value) r.smaller"));
}
