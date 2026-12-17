// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const LAWS: &str = include_str!("../../book/src/examples/list-proof.sigmal");
const ADD: &str = include_str!("../../book/src/examples/list-add-two.sigmal");
const LISTS: &str = concat!(
    "&{ Nat; Bool; Vec; } = .std.core; &{ List; } = {\n",
    "&{ distance; } = {\n",
    include_str!("../src/check/cases/coverage.sigmal"),
    "};\n",
    include_str!("../../book/src/examples/sequence-types.sigmal"),
    "};\n",
    include_str!("../../book/src/examples/list.sigmal")
);

fn reject(c: &Compiler, source: &str) {
    let e = c.check(source.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{source}\n{e}");
    assert!(!e.span.is_empty() && e.span.end <= source.len(), "{e}");
}

#[test]
fn conversion_preserves_both_elements_and_the_index() {
    let c = Compiler::new();
    c.check(LAWS.as_bytes()).unwrap();
    for (old, new) in [
        (
            "(List.Cons A x)",
            "(\\ (_ : List A) -> List A = List.Nil A)",
        ),
        ("bundle A (Nat.S b.n) (Vec.Cons A b.n x b.items)", "b"),
        (
            "sameFold A B step tail (step seed x)",
            "sameFold A B step tail seed",
        ),
    ] {
        assert!(LAWS.contains(old));
        reject(&c, &LAWS.replace(old, new));
    }
    reject(&c, &ADD.replace("pair : Vec U32 2", "pair : Vec U32 3"));
    reject(&c, &ADD.replace("list.fromVec U32 2 pair", "pair"));
}

#[test]
fn list_and_option_brands_cross_units_but_a_copy_is_fresh() {
    let mut c = Compiler::new();
    c.add_unit("copy", LISTS.as_bytes()).unwrap();
    c.add_unit(
        "wire",
        include_bytes!("../../book/src/examples/option-inputs.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "digits",
        br"&{ List; Nat; } = .std.core;
        List.Cons Nat 4 (List.Cons Nat 2 (List.Nil Nat))",
    )
    .unwrap();
    c.add_unit(
        "pair",
        br"&{ list; Nat; Vec; } = .std.core;
        v : Vec Nat 2 = list.toVec Nat (.digits); v",
    )
    .unwrap();
    let src = r"&{ Nat; List; Option; list; lookup; Fin; } = .std.core;
        xs : List Nat = list.fromVec Nat _ (.pair);
        first : .wire.Option Nat = list.head Nat xs;
        second = lookup Nat 2 (.pair) (Fin.Next 1 (Fin.First 0));
        ^ first { None => 0; Some(_) => second; }";
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(2));
    for bad in [
        src.replace("xs : List", "xs : .copy.List"),
        src.replace(".wire.Option", ".copy.Option"),
        src.replace("list.head", ".copy.list.head"),
        "N = .std.core.Nat; L = \\ (A : $ { 0 }) -> $ { 0 } = #{ Nil; Cons(x : A)(xs : L A); };
         xs : L N = .digits; xs"
            .into(),
        ".std.core.prelude.List".into(),
        ".std.core.prelude.Option".into(),
        ".std.core.prelude.list".into(),
    ] {
        reject(&c, &bad);
    }
    // A copied list library still takes its vector family from the caller.
    c.check(
        br"&{ Nat; Vec; } = .std.core;
        xs = .copy.List.Nil Nat; ys : Vec Nat 0 = .copy.list.toVec Nat xs; ys",
    )
    .unwrap();
}

#[test]
fn the_left_fold_consumes_elements_in_order_and_preserves_an_empty_seed() {
    let c = Compiler::new();
    let pre = r"&{ List; list; } = .std.core;
        &{ U32; wrapMul; wrapAdd; } = .machine;
        step = \ (acc : U32) (x : U32) -> U32 = wrapAdd (wrapMul acc 10) x;
        nil = List.Nil U32;
        cons = List.Cons U32;
        run = list.foldLeft U32 U32 step 3;";
    for (xs, expected) in [
        ("nil", 3),
        ("(cons 4 (cons 2 nil))", 342),
        ("(cons 2 (cons 4 nil))", 324),
    ] {
        let src = format!("{pre} run {xs}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(expected));
    }
    let ir = |source: &str| {
        c.check(source.as_bytes())
            .unwrap()
            .llvm_ir("addTwo", 1)
            .unwrap()
    };
    assert_eq!(
        ir(ADD),
        ir(include_str!("../../book/src/examples/add-two.sigmal"))
    );
}

#[test]
fn a_long_list_reuses_the_length_inferred_from_the_vector() {
    let source = r"&{ Nat; List; list; } = .std.core;
fill = \ (k : Nat) -> List Nat = ^ k {
    Zero => List.Nil Nat;
    S(j) => List.Cons Nat j (fill j);
};
xs = fill 1024;
v = list.toVec Nat xs;
ys = list.fromVec Nat _ v;
^ list.head Nat ys { None => 0; Some(k) => Nat.S k; }";
    let mut c = Compiler::new();
    for n in [0, 1, 128, 4096] {
        let src = source.replace("1024", &n.to_string());
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(n));
    }
    c.limits.nodes = 8192;
    assert_eq!(
        c.check(source.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn a_failed_key_test_uses_the_standard_none() {
    let mut c = Compiler::new();
    c.add_unit(
        "find",
        include_bytes!("../../book/src/examples/keyed-list.sigmal"),
    )
    .unwrap();
    let src = r#"&{ Nat; Sym; TextSym; List; Option; } = .std.core;
Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
miss = \ (j : Sym) (k : Sym) -> Option (Eq Sym j k) = Option.None (Eq Sym j k);
P = \ (_ : Sym) -> $ { 0 } = Nat;
Row = &{ key : Sym; value : Nat; };
count = TextSym "count";
xs = List.Cons Row (&{ key = count; value = 17; }) (List.Nil Row);
^ .find P miss count xs { None => 42; Some(v) => v; }"#;
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&c, &src.replace("value = 17", "value = count"));
    reject(
        &c,
        &src.replace(
            "Option.None (Eq Sym j k)",
            "Option.Some (Eq Sym j k) (Eq.Refl Sym j)",
        ),
    );
}

#[test]
fn a_runtime_choice_keeps_its_length_until_the_fold_or_projection() {
    let c = Compiler::new();
    let src = include_str!("../../book/src/examples/list-choice.sigmal");
    let ir = |text: &str| {
        c.check(text.as_bytes())
            .unwrap()
            .llvm_ir("pick", 3)
            .unwrap()
    };
    let direct = ir(include_str!(
        "../../book/src/examples/vector-lookup-word.sigmal"
    ));
    assert_eq!(ir(src), direct);
    assert_eq!(
        ir(&src.replace("U32 _ v", "U32 (list.length U32 xs) v")),
        direct
    );
    assert_eq!(
        ir(&src.replace("copy =", "_ (.std.core.Nat) = 20; copy =")),
        direct
    );
    reject(&c, &src.replace("U32 _ v", "U32 1 v"));
    for (flag, answer) in [(0, 17), (1, 42), (u32::MAX, 42)] {
        let call = format!("({{ {src} }}) {flag} 17 42");
        assert_eq!(c.check(call.as_bytes()).unwrap().as_u32(), Some(answer));
    }
}

#[test]
fn an_index_can_come_from_a_match_with_a_dependent_result() {
    let c = Compiler::new();
    let src = r"&{ Nat; Vec; Fin; } = .std.core;
S = Nat.S;
slot = \ (n : Nat) (xs : Vec Nat n) -> Fin (S n) =
    ^ xs : (\ (k : Nat) (_ : Vec Nat k) -> $ { 0 } = Fin (S k)) {
    Nil => Fin.First 0;
    Cons(k, _, _) => Fin.Next (S k) (Fin.First k);
};
At = \ (n : Nat) (i : Fin (S n)) -> $ { 0 } = #{ Token; };
inspect = \ (n : Nat) (i : Fin (S n)) (_ : At n i) -> Fin (S n) = i;
read = \ (n : Nat) (xs : Vec Nat n) -> Fin (S n) =
    inspect n _ (At.Token n (slot n xs));
^ read 1 (Vec.Cons Nat 0 7 (Vec.Nil Nat)) { First(_) => 0; Next(_, _) => 42; }";
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&c, &src.replace("slot n xs", "slot 0 (Vec.Nil Nat)"));
}

#[test]
fn solving_an_index_does_not_capture_the_comparison_binder() {
    let c = Compiler::new();
    let escaping = r"&{ Nat; Bool; Vec; } = .std.core;
number = \ (b : Bool) -> Nat = ^ b { True => 0; False => 1; };
constant = \ (n : Nat) (f : \ (b : Bool) -> Vec Nat n) -> Nat = n;
\ (f : \ (b : Bool) -> Vec Nat (number b)) -> Nat = constant _ f";
    reject(&c, escaping);
    let outer = escaping.replace(
        r"\ (f : \ (b : Bool) -> Vec Nat (number b))",
        r"\ (a : Bool) (f : \ (b : Bool) -> Vec Nat (number a))",
    );
    c.check(outer.as_bytes()).unwrap();
}

#[test]
fn a_word_expression_can_index_a_family_without_a_default() {
    let c = Compiler::new();
    let src = r"&{ U32; wrapAdd; } = .machine;
Tag = \ (x : U32) -> $ { 0 } = #{ K; };
index = \ (x : U32) (_ : Tag x) -> U32 = x;
read = \ (n : U32) -> U32 = index _ (Tag.K (wrapAdd n 1));
read 41";
    assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(42));
    reject(&c, &src.replace("index _", "index n"));
}
