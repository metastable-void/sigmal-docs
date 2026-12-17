// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const PROOF: &str = include_str!("../../book/src/examples/text-proof.sigmal");
const CHOICE: &str = include_str!("../../book/src/examples/text-choice.sigmal");
const PRE: &str = r"&{ Nat; Bool; Scalar; Holds; validScalar; Text; TextSym; List; } = .std.core;
    pack = \ (xs : List Scalar) -> Text = &{ scalars = xs; };
    put = List.Cons Scalar;
    nil = List.Nil Scalar;
    number = \ (s : Scalar) -> Nat = ^ s { Make(n, _) => n; };";

fn reject(c: &Compiler, src: &str) {
    let e = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{src}\n{e}");
    assert!(!e.span.is_empty() && e.span.end <= src.len(), "{e}");
}

#[test]
fn replay_checks_scalar_witnesses_and_order() {
    let c = Compiler::new();
    c.check(PROOF.as_bytes()).unwrap();
    for (before, after) in [
        (r"\0\u{10FFFF}", r"\u{10FFFF}\0"),
        ("Scalar.Make 0x10FFFF", "Scalar.Make 0x10FFFE"),
        (r"\u{10FFFE}", r"\u{10FFFF}"),
        ("Scalar.Make n h;", "Scalar.Make n Holds.Yes;"),
        ("Eq Text \"\"", "Eq Text \"x\""),
    ] {
        assert!(PROOF.contains(before));
        reject(&c, &PROOF.replace(before, after));
    }
    for n in [
        0,
        0x7f,
        0x80,
        0xd7ff,
        0xd800,
        0xdfff,
        0xe000,
        0xfeff,
        0xfffe,
        0xffff,
        0x10000,
        0x1f600,
        0x10ffff,
        0x110000,
        0x11_0041,
        u32::MAX,
    ] {
        let src = format!("{PRE} number (Scalar.Make {n} Holds.Yes)");
        if char::from_u32(n).is_some() {
            assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(n.into()));
        } else {
            reject(&c, &src);
        }
    }
    for s in [
        "Scalar.Make 0x100000041 Holds.Yes",
        "Scalar.Make 340282366920938463463374607431768211456 Holds.Yes",
        r"\ (n : Nat) -> Scalar = Scalar.Make n Holds.Yes",
        "other = &@{} { scalars : List Scalar; }; x : other = \"\"; x",
        "x : Text = &{ scalars = List.Nil Nat; }; x",
        "x : Text = b\"\"; x",
        ".std.core.prelude.Scalar",
    ] {
        reject(&c, &format!("{PRE} {s}"));
    }
}

#[test]
fn public_helper_families_preserve_their_brands() {
    let c = Compiler::new();
    let src = format!(
        r"{PRE}
        Evidence = Holds;
        Letter = Scalar;
        number (Letter.Make 65 Evidence.Yes)"
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(65));
    for marker in ["#", "#@{}"] {
        let holds =
            format!(r"\ (b : Bool) -> $ {{ 0 }} = {marker} {{ Yes : Evidence Bool.True; }}");
        let scalar =
            format!(r"{marker} {{ Make : \ (n : Nat) -> Holds (validScalar n) -> Letter; }}");
        for copy in [
            src.replace("= Holds;", &format!("= {holds};")),
            src.replace("= Scalar;", &format!("= {scalar};")),
        ] {
            c.check(
                copy.replace("number (Letter.Make 65 Evidence.Yes)", "Letter")
                    .as_bytes(),
            )
            .unwrap();
            reject(&c, &copy);
        }
    }
}

#[test]
fn constructors_survive_substitution_and_unit_boundaries() {
    let mut c = Compiler::new();
    c.add_unit("input", "\"\u{feff}\0\r\n😀\"".as_bytes())
        .unwrap();
    c.add_unit(
        "read",
        format!(
            r"{PRE}
        \ (s : Text) -> Nat = ^ s.scalars {{
            Nil => 0;
            Cons(x, _) => number x;
        }}"
        )
        .as_bytes(),
    )
    .unwrap();
    let src = format!(
        r#"{PRE}
        rebuild = \ (t : Text) -> Text = {{ Wrap(r) = t; pack r.scalars }};
        same = \ (n : Nat) (h : Holds (validScalar (Nat.S n))) -> Text =
            pack (put (Scalar.Make (Nat.S n) h) nil);
        row = &{{ `\u{{feff}}\0\r\n😀` = same 0x10FFFE Holds.Yes; }};
        .read row.@{{ TextSym (rebuild (.input)) }}"#
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(0x10ffff));
    reject(&c, &src.replace("0x10FFFE", "0xD7FF"));
    reject(&c, &src.replace(r"\r\n", r"\n"));
    let chose = format!(
        r#"{PRE}
        Key = \ (s : Text) -> $ {{ 0 }} = #{{ Here; }};
        choose = \ (s : Text) (_ : Key s) -> Nat = .read s;
        _ (Text) = "";
        choose _ (Key.Here "😀")"#
    );
    assert_eq!(c.check(chose.as_bytes()).unwrap().as_nat(), Some(0x1f600));
}

#[test]
fn text_keys_require_every_number_but_ignore_the_witness() {
    let c = Compiler::new();
    let src = format!(
        r#"{PRE}
        key = \ (s : Scalar) (xs : List Scalar) -> .std.core.Sym =
            TextSym (pack (put s xs));
        r = &{{ é = 42; `e\u{{301}}` = 17; }};
        get = \ (w : Holds Bool.True) -> Nat = r.@{{ key (Scalar.Make 233 w) nil }};
        get Holds.Yes"#
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    let open = src.split_once("get =").unwrap().0;
    for body in [
        r"\ (s : Scalar) -> Nat = r.@{ key s nil }",
        r"\ (n : Nat) (h : Holds (validScalar n)) -> Nat = r.@{ key (Scalar.Make n h) nil }",
        r"\ (t : List Scalar) -> Nat = r.@{ key (Scalar.Make 233 Holds.Yes) t }",
        r"\ (h : Holds Bool.False) -> Nat = r.@{ key (Scalar.Make 0x1000000e9 h) nil }",
    ] {
        let err = c.check(format!("{open} {body}").as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(err.message.contains("concrete symbol"), "{err}");
    }
}

#[test]
fn omitted_arms_need_distinct_sequences() {
    let c = Compiler::new();
    for (left, right) in [
        ("", r"\0"),
        ("é", r"e\u{301}"),
        (r"a\u{10fffe}", r"a\u{10ffff}"),
        (r"\u{10ffff}", r"\u{10fffe}"),
    ] {
        let src = format!(
            r#"{PRE}
            Tag = \ (s : Text) -> $ {{ 0 }} = #{{ A : Tag "{left}"; B : Tag "{right}"; }};
            get = \ (x : Tag "{left}") -> Nat = {{ A() = x; 42 }};
            get Tag.A"#
        );
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
        reject(
            &c,
            &src.replace(
                &format!("B : Tag \"{right}\""),
                &format!("B : Tag \"{left}\""),
            ),
        );
    }
}

#[test]
fn a_runtime_text_choice_leaves_only_word_operations() {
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
    for (arg, answer) in [(0, 255), (1, 42), (u32::MAX, 42)] {
        let src = format!("({{ {CHOICE} }}) {arg}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(answer));
    }
}

#[test]
fn literal_projection_and_user_recursion_respect_the_budget() {
    let mut c = Compiler::new();
    let src = format!(r#""{}".scalars"#, "😀".repeat(4096));
    c.check(src.as_bytes()).unwrap();
    c.limits.steps = 10_000;
    c.check(src.strip_suffix(".scalars").unwrap().as_bytes())
        .unwrap();
    assert_eq!(c.check(src.as_bytes()).unwrap_err().kind, ErrorKind::Limit);

    let c = Compiler::new();
    let user = format!(
        r"{PRE}
        distance = \ (limit : Nat) (n : Nat) -> Nat = ^ n {{
            Zero => limit;
            S(i) => Nat.S (distance limit i);
        }};
        distance 3 "
    );
    assert_eq!(
        c.check(format!("{user}4").as_bytes()).unwrap().as_nat(),
        Some(7)
    );
    let large = format!("{user}0x10ffff");
    assert_eq!(c.check(large.as_bytes()).unwrap().as_nat(), Some(0x110002));
    let countdown = large.replace(
        "Nat.S (distance limit i)",
        "^ distance limit i { Zero => 0; S(p) => p; }",
    );
    assert_eq!(
        c.check(countdown.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}
