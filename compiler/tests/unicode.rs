// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, validate_export};

#[test]
fn bare_quoted_and_computed_names_use_the_exact_scalars() {
    let mut c = Compiler::new();
    c.add_unit("é", b"11").unwrap();
    c.add_unit("e\u{301}", b"17").unwrap();
    let src = "&{ ... } = .std.core.prelude;
        r = &{ é = .é; e\u{301} = .e\u{301}; };
        &{ ... } = r;
        → = \\ (α : Nat) -> Nat = α;";
    for (key, n) in [
        ("é", 11),
        ("e\u{301}", 17),
        ("`\\u{e9}`", 11),
        ("r.@{ TextSym \"e\\u{301}\" }", 17),
    ] {
        let checked = c.check(format!("{src} → {key}").as_bytes()).unwrap();
        assert_eq!(checked.as_nat(), Some(n));
    }
    assert!(validate_export("é", 0).is_err());
    assert!(c.check(".std.core.Ｎat".as_bytes()).is_err());
}

#[test]
fn the_source_fixture_checks_with_and_without_the_initial_mark() {
    let source = include_str!("../../book/src/examples/chunked-input.sigmal");
    for prefix in ["", "\u{feff}"] {
        let mut c = Compiler::new();
        c.add_unit("例", format!("{prefix}{source}").as_bytes())
            .unwrap();
        c.check(
            r#"&{ ... } = .std.core.prelude;
            Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
            a : Eq Rat (.例.amount) 15.0 = Eq.Refl Rat 15.0;
            b : Eq ByteString (.例.payload) b"\x00" = Eq.Refl ByteString b"\x00";
            "#
            .as_bytes(),
        )
        .unwrap();
    }
}

#[test]
fn only_cr_and_lf_end_a_line_comment() {
    let src = "\u{feff}::\u{85}a\u{2028}b\u{2029}c\u{feff}\r\n\
               質問\u{a0}=\u{b}42;\u{2028}質問";
    assert_eq!(
        Compiler::new().check(src.as_bytes()).unwrap().as_nat(),
        Some(42)
    );
}

#[test]
fn lexical_diagnostics_cover_the_whole_bad_token_in_bytes() {
    let c = Compiler::new();
    for (prefix, bad) in [
        ("\u{feff}", "\u{feff}"),
        ("λ", "\u{feff}"),
        ("♥", "\u{fe0f}"),
        ("", "\u{301}"),
        ("", "٣"),
        ("π ", "42é"),
        ("π ", "0xFF℮"),
        ("π ", "1.0e2\u{301}"),
        ("π ", "1٣"),
    ] {
        let src = format!("{prefix}{bad} +");
        let e = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid, "{src}: {e}");
        assert_eq!(&src[e.span], bad);
    }
}

#[test]
fn the_token_budget_excludes_the_end_marker() {
    let compiler = Compiler::new();
    let mut source = "1 ".repeat(65_536);
    assert_ne!(
        compiler.check(source.as_bytes()).unwrap_err().message,
        "token limit exceeded"
    );
    let end = source.len();
    source.push('7');
    let error = compiler.check(source.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.span, end..end + 1);
    assert_eq!(error.message, "token limit exceeded");
}
