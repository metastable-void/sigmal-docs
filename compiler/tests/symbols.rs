// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const PROOF: &str = include_str!("../../book/src/examples/symbol-proof.sigmal");
const CHOICE: &str = include_str!("../../book/src/examples/symbol-choice.sigmal");
const PRE: &str = "&{ ... } = .std.core.prelude;";

fn reject(c: &Compiler, src: &str) {
    let Err(e) = c.check(src.as_bytes()) else {
        panic!("unexpected success: {src}");
    };
    assert_eq!(e.kind, ErrorKind::Invalid, "{src}\n{e}");
    assert!(!e.span.is_empty() && e.span.end <= src.len(), "{e}");
}

#[test]
fn tag_and_payload_separation_need_evidence() {
    let c = Compiler::new();
    c.check(PROOF.as_bytes()).unwrap();
    for (before, after) in [
        ("NatSym 0x41", "NatSym 66"),
        ("(TextSym s)", "(NatSym 0)"),
        (r"e\u{301}", r"\u{e9}"),
        (r"A\0", r"\x41"),
        ("Eq local (NatSym 0)", "Eq local local"),
        ("768211457", "768211456"),
    ] {
        assert!(PROOF.contains(before));
        reject(&c, &PROOF.replace(before, after));
    }
    let pre = PROOF.split_once("asText :").unwrap().0;
    for body in [
        r"j = @{}; x : Eq local j = Eq.Refl local; x",
        r"j = @{}; \ (p : Eq local j) -> Nat = ^ p {}",
        r"\ (k : Sym) (p : Eq k local) -> Nat = ^ p {}",
        r"\ (n : Nat) (p : Eq (NatSym n) (NatSym 1)) -> Nat = ^ p {}",
        r#"\ (s : Text) (p : Eq (TextSym s) (TextSym "")) -> Nat = ^ p {}"#,
        r#"\ (s : ByteString) (p : Eq (BytesSym b"A") (BytesSym s)) -> Nat = ^ p {}"#,
    ] {
        reject(&c, &format!("{pre} {body}"));
    }
}

#[test]
fn local_value_crosses_the_unit_boundary_but_private_constructors_do_not() {
    let mut c = Compiler::new();
    let source = b"k = @{}; &{ key = k; data = &{ @{ k } = 42; }; }";
    c.add_unit("one", source).unwrap();
    c.add_unit("two", source).unwrap();
    c.add_unit("forward", b".one.key").unwrap();
    assert_eq!(
        c.check(b".one.data.@{ .forward }").unwrap().as_nat(),
        Some(42)
    );
    reject(&c, ".one.data.@{ .two.key }");
    for body in [
        "Sym.T",
        "Sym.N",
        "Sym.B",
        "Sym.L",
        ".std.core.Site",
        ".std.core.Count",
        ".std.core.Codes",
        ".std.core.lower",
        "S = Sym; S.L",
        "^ (.forward) { T(_) => 0; N(_) => 1; B(_) => 2; L(_) => 3; }",
        "L(site) = .forward; site",
        "Fake = #{ T(s : Text); N(n : Nat); B(b : ByteString); L(n : Nat); }; x : Sym = Fake.N 0; x",
    ] {
        reject(&c, &format!("{PRE} {body}"));
    }
}

#[test]
fn a_match_on_symbol_indices_leaves_only_the_word_choice() {
    let c = Compiler::new();
    let ir = c
        .check(CHOICE.as_bytes())
        .unwrap()
        .llvm_ir("chooseByte", 1)
        .unwrap();
    let bytes = c
        .check(include_bytes!("../../book/src/examples/byte-choice.sigmal"))
        .unwrap();
    assert_eq!(ir, bytes.llvm_ir("chooseByte", 1).unwrap());
    for (arg, result) in [(0, 255), (1, 42), (u32::MAX, 42)] {
        let src = format!("({{ {CHOICE} }}) {arg}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(result));
    }
    reject(&c, &CHOICE.replace("NatSym 65", r#"TextSym "\u{41}""#));
}

#[test]
fn comparing_functions_unfolds_the_original_under_a_binder() {
    let c = Compiler::new();
    let src = r"&{ ... } = .std.core.prelude;
        F = Nat -> Sym;
        original = NatSym;
        selected = \ (n : Nat) -> Sym = original n;
        \ (P : F -> $ { 0 }) (w : P original) -> P selected = w";
    c.check(src.as_bytes()).unwrap();
    reject(
        &c,
        &src.replace(
            "original n;",
            "^ n { Zero => original 0; S(k) => original (Nat.S k); };",
        ),
    );
}

#[test]
fn substituting_a_string_agrees_with_direct_literal_encoding() {
    use std::fmt::Write;
    let c = Compiler::new();
    let compare = |ty: &str, encoder: &str, literal: &str| {
        let src = format!(
            r"{PRE}
            Eq = \ (x : Sym) (y : Sym) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
            go = \ (s : {ty}) -> Sym = {encoder} s;
            k = {encoder} {literal};
            proof : Eq k (go {literal}) = Eq.Refl k;
            proof"
        );
        c.check(src.as_bytes()).unwrap();
    };
    compare(
        "Text",
        "TextSym",
        r#""\0\u{d7ff}\u{e000}\u{feff}\u{10000}\u{10ffff}""#,
    );
    // Keep the recursive expansion of Fin 256 within one request's budget.
    for base in (0..256).step_by(8) {
        let mut literal = String::from("b\"");
        for b in base..base + 8 {
            write!(literal, "\\x{b:02x}").unwrap();
        }
        literal.push('"');
        compare("ByteString", "BytesSym", &literal);
    }
}
