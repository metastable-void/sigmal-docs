// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

const PRELUDE: &str = "&{ ... } = .std.core.prelude;";
const EQ: &str = r"&{ ... } = .std.core.prelude;
    Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
    ok = Eq.Refl Bool Bool.True;";
const CLIENT: &str = include_str!("../../book/src/examples/core-prelude.sigmal");

fn check(src: &str) -> Checked {
    Compiler::new()
        .check(src.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str, kind: ErrorKind) {
    let e = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, kind, "{e}\n{src}");
}

#[test]
fn the_complete_prelude_exposes_the_declared_dependencies() {
    for (key, n) in [
        ("text", 11),
        ("natural", 17),
        ("bytes", 19),
        ("choice", 23),
        ("one", 31),
    ] {
        assert_eq!(check(&format!("({{ {CLIENT} }}).{key}")).as_nat(), Some(n));
    }
    let header = CLIENT.split_once(":: ANCHOR_END: interface").unwrap().0;
    let parametric = r"\ (p : Prelude) (n : p.Nat) -> p.Sym = p.NatSym n";
    check(&format!("{header} {parametric}"));
    reject(
        &format!(
            "{header} {}",
            parametric.replace("p.NatSym n", "p.TextSym n")
        ),
        ErrorKind::Invalid,
    );
    let mut c = Compiler::new();
    c.add_unit("Prelude", format!("{header} Prelude").as_bytes())
        .unwrap();
    c.add_unit(
        "swap",
        include_bytes!("../../book/src/examples/prelude-carrier-swap.sigmal"),
    )
    .unwrap();
    for (key, value) in [("bytes", 19), ("number", 17)] {
        assert_eq!(
            c.check(format!(".swap.{key}").as_bytes()).unwrap().as_nat(),
            Some(value)
        );
    }
}

#[test]
fn signed_constructors_keep_their_meaning_under_a_binder() {
    let src = r"magnitude = \ (x : Int) -> Nat = ^ x {
            Nonnegative(n) => n; NegativeStep(n) => Nat.S n;
        };
        step = \ (n : Nat) -> Eq Nat (magnitude (Int.NegativeStep n)) (Nat.S n) =
            Eq.Refl Nat (Nat.S n);
        Alias = Int;
        signed : Alias = 7.0;
        proof : Eq Int signed (Int.Nonnegative 7) = Eq.Refl Int 7;";
    for (call, value) in [
        ("magnitude 0", 0),
        ("magnitude signed", 7),
        ("magnitude (Int.NegativeStep 0)", 1),
        ("- = Int.NegativeStep; magnitude (-1)", 2),
    ] {
        assert_eq!(check(&format!("{EQ} {src} {call}")).as_nat(), Some(value));
    }
    let magnitude = check(&format!(
        "{EQ} {src} magnitude (Int.NegativeStep {})",
        u128::MAX
    ));
    assert_eq!(
        magnitude.nat_le_bytes().unwrap(),
        [vec![0; 16], vec![1]].concat()
    );
    reject(&format!("{PRELUDE} x : Int = 2.5;"), ErrorKind::Invalid);
    reject(&format!("{PRELUDE} -1"), ErrorKind::Invalid);
}

#[test]
fn rational_literals_check_against_an_ordinary_constructor_and_proof() {
    let client = include_str!("../../book/src/examples/rational-client.sigmal");
    let src = format!(
        r"{EQ}
        half = Rat.Make (Int.Nonnegative 1) 2 ok;
        proof : Eq Rat ({{ {client} }}) half = Eq.Refl Rat 0.50;
        viaAlias = \ (r : Rat) -> Rat = r;
        same : Eq Rat (viaAlias 5e-1) 0.5 = Eq.Refl Rat half;"
    );
    check(&src);
    reject(&src.replace("pass 0.5", "pass 0.6"), ErrorKind::Invalid);
    for pair in ["2 4", "0 7", "1 0", "(Int.NegativeStep 1) 4"] {
        let bad = format!("{EQ} _ = Rat.Make {pair} ok; 0");
        let e = Compiler::new().check(bad.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid, "{e}");
        assert_eq!(&bad[e.span], "ok");
    }
    check(&format!(r"{EQ} \ (p : Int) -> Rat = Rat.Make p 1 ok"));
    check(&format!(
        r"{EQ} \ (h : Eq Bool Bool.False Bool.True) -> Rat = Rat.Make 2 4 h"
    ));
    reject(
        &format!(r"{EQ} \ (p : Int) -> Rat = Rat.Make p 2 ok"),
        ErrorKind::Invalid,
    );
}

#[test]
fn spelling_selects_the_default_and_expectation_overrides_it() {
    for (text, expected) in [("0.0", 1), ("0.50", 2), ("1.25", 4), ("1e3", 1)] {
        let src = format!("^ {text} {{ Make(_p, q, _h) => q; }}");
        assert_eq!(check(&src).as_nat(), Some(expected));
    }
    for src in ["1", "0x1e", "0o77", "0b11"] {
        assert!(check(src).as_nat().is_some());
    }
    assert_eq!(check("x : .std.core.Nat = 1e3; x").as_nat(), Some(1000));
    assert_eq!(check("x : .machine.U32 = 4.20e1; x").as_u32(), Some(42));
    check("$ { 1e3 }");
    reject("$ { 2.5 }", ErrorKind::Invalid);
    reject("q = 2.0; n : .std.core.Nat = q;", ErrorKind::Invalid);
    reject("n = 2; q : .std.core.Rat = n;", ErrorKind::Invalid);
    reject(
        "r : .std.core.Int = 1.0; n : .std.core.Nat = r;",
        ErrorKind::Invalid,
    );
    check(&format!("{EQ} x : Eq Rat 0x1e 30.0 = Eq.Refl Rat 3e1;"));
}

#[test]
fn names_and_user_units_cannot_replace_the_checked_carriers() {
    let mut c = Compiler::new();
    c.add_unit("arithmetic", b"7").unwrap();
    c.add_unit("naturals", b"11").unwrap();
    c.add_unit("half", b"0.5").unwrap();
    let src = format!("{EQ} h : Eq Rat (.half) 0.50 = Eq.Refl Rat (.half);");
    c.check(src.as_bytes()).unwrap();
    for (name, n) in [("arithmetic", 7), ("naturals", 11)] {
        assert_eq!(
            c.check(format!("{src} .{name}").as_bytes())
                .unwrap()
                .as_nat(),
            Some(n)
        );
    }
    for name in ["arithmetic", "naturals"] {
        reject(&format!(".{name}"), ErrorKind::InputMissing);
    }
    reject("Rat = .std.core.Int; n : Rat = 0.5;", ErrorKind::Invalid);
    reject(
        "Int = #@{} { Nonnegative(n : .std.core.Nat); NegativeStep(n : .std.core.Nat); }; n : Int = 1;",
        ErrorKind::Invalid,
    );
    reject("Rat : $ { 0 } = &{}; n : Rat = 0.5;", ErrorKind::Invalid);
}

#[test]
fn large_and_small_decimals_validate_the_exact_reduced_pair() {
    for (literal, n, d) in [
        ("0.01", 1, 100),
        ("1.25e-2", 1, 80),
        ("1_2.3_4e-1", 617, 500),
        ("0.000000000000000000000000000000001", 1, 10u128.pow(33)),
        ("5e-39", 1, 2 * 10u128.pow(38)),
        ("1701411834604692317316873037158841057275e-1", u128::MAX, 2),
        ("340282366920938463463374607431768211455.0", u128::MAX, 1),
        ("0e-99999999999999999999", 0, 1),
    ] {
        let src =
            format!("{EQ} q = {literal}; h : Eq Rat q (Rat.Make {n} {d} ok) = Eq.Refl Rat q;");
        check(&src);
    }
    check(&format!("{EQ} Rat.Make (Int.NegativeStep 12346) 10000 ok"));
    reject(&format!("{EQ} Rat.Make 12345 10000 ok"), ErrorKind::Invalid);
    check(&format!(
        "{EQ} Rat.Make (Int.NegativeStep {}) 1 ok",
        u128::MAX
    ));
    reject(
        &format!("{EQ} Rat.Make (Int.NegativeStep {}) 2 ok", u128::MAX),
        ErrorKind::Invalid,
    );
    check("1e-39");
    check("1e39");
}

#[test]
fn a_checked_rational_can_determine_a_machine_function() {
    let src = include_str!("../../book/src/examples/rational-add.sigmal");
    let direct = include_str!("../../book/src/examples/add-two.sigmal");
    assert_eq!(
        check(src).llvm_ir("addTwo", 1).unwrap(),
        check(direct).llvm_ir("addTwo", 1).unwrap()
    );
    assert_eq!(check(&format!("({{ {src} }}) 40")).as_u32(), Some(42));
    let smaller = src.replace("0.016", "0.008");
    assert_eq!(check(&format!("({{ {smaller} }}) 40")).as_u32(), Some(41));
}

#[test]
fn a_unit_without_the_prelude_or_fractions_uses_only_its_own_budget() {
    let mut c = Compiler::new();
    c.limits.steps = 20;
    c.limits.nodes = 32;
    assert_eq!(c.check(b"17").unwrap().as_nat(), Some(17));
    assert_eq!(c.check(b"1.5").unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn first_loading_a_profile_under_a_binder_preserves_its_brands() {
    let src = r"carrier = \ (_ : .machine.U32) -> $ { 0 } = .std.core.Rat;
        input : carrier 1 = 0.01;
        pass = \ (x : carrier 2) -> .std.core.Rat = x;
        ^ pass input { Make(_, q, _) => q; }";
    assert_eq!(check(src).as_nat(), Some(100));
    check(
        r"carrier = \ (_ : .machine.U32) -> $ { 0 } = .std.core.Int;
        input : carrier 1 = 123;
        x : .std.core.Int = input;",
    );
}

#[test]
fn numeric_diagnostics_refer_to_the_request_source() {
    for (src, token) in [
        ("x : .machine.U32 = 4294967296;", "4294967296"),
        ("x : .std.core.Bool = 1;", "1"),
        ("x : .std.core.Int = 0.5;", "0.5"),
        (
            "x = 1e-9999999999999999999999;",
            "1e-9999999999999999999999",
        ),
    ] {
        let err = Compiler::new().check(src.as_bytes()).unwrap_err();
        assert_eq!(&src[err.span], token);
    }
    let mut c = Compiler::new();
    c.limits.nodes = 32;
    for (src, token) in [("x = 1.5;", "1.5"), ("x = .std;", "std")] {
        let err = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Limit);
        assert_eq!(&src[err.span], token);
        assert_eq!(err.unit, None);
    }
}

#[test]
fn large_keys_and_levels_compile_to_the_same_machine_word() {
    let wide = include_str!("../../book/src/examples/wide-naturals.sigmal");
    let direct = check("answer : .machine.U32 = 42; answer");
    assert_eq!(
        check(wide).llvm_ir("answer", 0).unwrap(),
        direct.llvm_ir("answer", 0).unwrap()
    );
    reject(&wide.replace("= 5e-40;", "= 5e-41;"), ErrorKind::Invalid);
    reject(
        &wide.replace("$ { level }", "$ { last }"),
        ErrorKind::Invalid,
    );
    let row = format!(
        "{PRELUDE} &{{ @{{ NatSym 0x1{} }} = 1; @{{ NatSym {} }} = 2; }}",
        "0".repeat(32),
        "340282366920938463463374607431768211456"
    );
    reject(&row, ErrorKind::Invalid);
}

#[test]
fn reduction_checks_large_numerators_denominators_and_coprimality() {
    for (literal, p, q) in [
        (
            "340282366920938463463374607431768211456e-1",
            "170141183460469231731687303715884105728",
            "5",
        ),
        ("1e-39", "1", "1000000000000000000000000000000000000000"),
        ("1e39", "1000000000000000000000000000000000000000", "1"),
        (
            "1.000000000000000000000000000000000000001",
            "1000000000000000000000000000000000000001",
            "1000000000000000000000000000000000000000",
        ),
    ] {
        check(&format!(
            "{EQ} h : Eq Rat {literal} (Rat.Make {p} {q} ok) = Eq.Refl Rat {literal};"
        ));
    }
    let power = "340282366920938463463374607431768211456";
    reject(
        &format!("{EQ} Rat.Make {power} {power} ok"),
        ErrorKind::Invalid,
    );
    reject(&format!("{EQ} Rat.Make 0 {power} ok"), ErrorKind::Invalid);
}

#[test]
fn bounds_distinguish_machine_overflow_from_resource_exhaustion() {
    for ty in ["U8", "U16", "U32", "U64"] {
        for value in [
            "1e9999999999999999999999",
            "0x1_0000_0000_0000_0000_0000_0000_0000_0000",
        ] {
            let src = format!("x : .machine.{ty} = {value};");
            let e = Compiler::new().check(src.as_bytes()).unwrap_err();
            assert_eq!(e.kind, ErrorKind::Invalid);
            assert!(e.message.contains(&format!("exceeds {ty}")));
        }
    }
    for src in [
        "1e-4294967296",
        "1e4294967296",
        "1e-9223372036854775808",
        "1e999999999999999999999999999",
    ] {
        reject(src, ErrorKind::Limit);
    }
    check("x : .machine.U8 = 0e9999999999999999999999;");
    let mut c = Compiler::new();
    c.limits.steps = 10_000;
    let source = b"x : .std.core.Nat = 1e4000; x";
    assert_eq!(c.check(source).unwrap_err().kind, ErrorKind::Limit);
    let big = check(core::str::from_utf8(source).unwrap())
        .nat_le_bytes()
        .unwrap();
    assert_eq!(big.len(), 1661);
    assert_ne!(big.last(), Some(&0));
}
