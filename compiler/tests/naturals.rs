// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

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
fn standard_constructors_and_literals_are_interchangeable() {
    let src = format!(
        r"{NAT}
        Alias = Nat;
        succ = Alias.S;
        pred = \ (n : Nat) -> Nat = ^ n {{ Zero => Nat.Zero; S(p) => p; }};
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
        ("^ 43 { S(k) => k; Zero => 7; }", 42),
        ("^ Nat.Zero { S(k) => k; Zero => 7; }", 7),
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
        "^ 0 { Zero => 7; S(n) => Bool.False; }",
        "^ 0 { S => 7; Zero => 7; }",
        "^ 1 { S(k) => k; }",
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
fn a_match_sees_one_constructor_even_at_the_numeric_limit() {
    let max = u128::MAX;
    let src = format!("^ {max} {{ S(k) => k; Zero => 0; }}");
    assert_eq!(check(&src).as_nat(), Some(max - 1));
    error(&format!("{NAT} Nat.S {max}"), ErrorKind::Limit);
    let skip = format!(
        r"{NAT}
        f = \ (n : Nat) -> Nat = ^ n {{ S(k) => k; Zero => Nat.S n; }};
        f {max}"
    );
    assert_eq!(check(&skip).as_nat(), Some(max - 1));
}

#[test]
fn a_later_field_can_rule_out_an_overflow_in_an_earlier_field() {
    let read = r"&{ Nat; Bool; } = .std.core.prelude;
        Pair = #{ Mk(n : Nat)(b : Bool); };
        read = \ (p : Pair) -> Nat = ^ p {
            Mk(n, b) => ^ b { True => 0; False => Nat.S n; };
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
        Pair = #{{ Mk(n : Nat)(b : Bool); }};
        ^ Pair.Mk {max} Bool.True {{
            Mk(n, b) => ^ b {{ True => 0; False => Nat.S n; }};
        }}"
    );
    assert_eq!(check(&immediate).as_nat(), Some(0));
}

#[test]
fn nested_constructor_fields_and_induction_hypotheses_select_the_live_arm() {
    let wrapped = r"&{ Nat; Bool; } = .std.core.prelude;
        Wrap = #{ W(b : Bool); };
        Row = #{ Mk(n : Nat)(w : Wrap)(base : Nat); };
        read = \ (row : Row) -> Nat = ^ row {
            Mk(n, w, base) => ^ w { W(b) => ^ b { True => base; False => Nat.S n; }; };
        };";
    let src = format!(
        "{wrapped} read (Row.Mk {} (Wrap.W Bool.True) 42)",
        u128::MAX
    );
    assert_eq!(check(&src).as_nat(), Some(42));
    error(&src.replace("Bool.True", "Bool.False"), ErrorKind::Limit);

    let tree = r"Nat = .std.core.Nat;
        Tree = #{ Leaf; Node(n : Nat)(child : Tree); };
        fold = \ (t : Tree) -> Nat = ^ t {
            Leaf => 0;
            Node(n, child) => ^ fold child { Zero => 0; S(_) => Nat.S n; };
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
        P = \ (n : Nat) -> $ { 0 } = ^ n { Zero => Bool; S(_) => Nat; };
        pick = \ (n : Nat) -> P n = ^ n : P { S(k) => k; Zero => Bool.True; };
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
        ^ xs { Cons(_, x, _) => x; Nil => 0; }";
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

const ADVANCE: &str = r"N = .std.core.Nat;
add = \ (n : N) (i : N) -> N = ^ i {
    Zero => n;
    S(k) => N.S (add n k);
};
Eq = \ (x : N) (y : N) -> $ { 0 } = #{ Refl : Eq x x; };
offset = \ (n : N) -> N = add n 256;
";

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
        ^ (twice 0) {{ Zero => 0; S(k) => k; }}"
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
    error(&format!("{ADVANCE} offset {}", near + 1), ErrorKind::Limit);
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
