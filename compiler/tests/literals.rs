// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

fn agrees(ty: &str, left: &str, right: &str, same: bool) {
    let src = format!(
        r"&{{ ... }} = .std.core.prelude;
        Eq = \ (x : {ty}) (y : {ty}) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
        p : Eq ({left}) ({right}) = Eq.Refl ({left}); p"
    );
    let result = Compiler::new().check(src.as_bytes());
    if same {
        result.unwrap();
    } else {
        let err = result.unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{src}");
        assert!(err.message.contains("expected type"), "{err}");
    }
}

#[test]
fn compare_decoded_payloads_at_their_own_carrier() {
    agrees("Text", r#""A""#, r#""\u{000041}""#, true);
    agrees("Text", r#""é""#, r#""\u{e9}""#, true);
    agrees("Text", r#""é""#, r#""e\u{301}""#, false);
    agrees("Text", r#""\u{5c}n""#, r#""\\n""#, true);
    agrees("Text", "\"a\r\nb\"", r#""a\nb""#, false);
    agrees("CString", r#"c"é""#, r#"c"\xc3\xa9""#, true);
    agrees("CString", r#"c"é""#, r#"c"\xe9""#, false);
    agrees("ByteString", r#"b"A\0""#, r#"b"\x41\x00""#, true);
    agrees("ByteString", r#"b"A""#, r#"b"A\0""#, false);
}

#[test]
fn symbol_tags_and_contents_both_matter() {
    agrees("Sym", r#"TextSym "A""#, r#"TextSym "B""#, false);
    agrees("Sym", "NatSym 65", "NatSym 66", false);
    agrees("Sym", r#"BytesSym b"A""#, r#"BytesSym b"AB""#, false);
    agrees("Sym", r#"TextSym "\u{41}""#, r#"TextSym "A""#, true);
    agrees("Sym", "NatSym 65", "NatSym 0x41", true);
    agrees("Sym", r#"BytesSym b"\x41""#, r#"BytesSym b"A""#, true);
    agrees("Sym", r#"BytesSym b"A""#, r#"TextSym "A""#, false);
    agrees("Sym", "NatSym 65", r#"BytesSym b"A""#, false);
}

#[test]
fn standalone_and_annotated_strings_check_but_cannot_be_exported_as_words() {
    for src in [
        r#""A""#,
        r#"x : .std.core.Text = "A"; x"#,
        r#"x : .std.core.CString = c""; x"#,
        r#"x : .std.core.ByteString = b"\xff"; x"#,
    ] {
        let unit = Compiler::new().check(src.as_bytes()).unwrap();
        assert_eq!(
            unit.llvm_ir("word", 0).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn whitespace_and_comments_separate_prefixes() {
    for call in [r#"b "A""#, r#"b::[note]::"A""#, r#"c "A""#] {
        let src = format!(
            r"&{{ Text; Nat; }} = .std.core.prelude;
            b = \ (_ : Text) -> Nat = 7; c = b; {call}"
        );
        assert_eq!(
            Compiler::new().check(src.as_bytes()).unwrap().as_nat(),
            Some(7)
        );
    }
}

#[test]
fn reject_cross_carrier_assignments_and_bad_escapes() {
    for bad in [
        r#"x : Text = b"A"; x"#,
        r#"x : ByteString = c"A"; x"#,
        r#"x : CString = b"A\0"; x"#,
        r#"BytesSym c"A""#,
        r#"TextSym b"A""#,
        r#""\x41""#,
        r#""\u{0000041}""#,
        r#""\u{d800}""#,
        r#""\u{}""#,
        r#""\u{110000}""#,
        r#""\u{4_1}""#,
        r#""\u{d83d}\u{de00}""#,
        r#""\`""#,
        r#"`\"`"#,
        r#"`\x41`"#,
        r#"b"\u{41}""#,
        r#"b"é""#,
        r#"b"\x0""#,
        r#"c"\0""#,
        r#"c"\x00""#,
        r#"c"\u{0}""#,
        "c\"a\0b\"",
        "\"unfinished",
        "b\"\\",
        "c\"\\x1",
        "\"\\\n\"",
    ] {
        let src = format!("&{{ ... }} = .std.core.prelude; {bad}");
        let e = Compiler::new().check(src.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid, "{src}: {e}");
    }
}

#[test]
fn symbol_indices_need_conversion_or_transport() {
    let c = Compiler::new();
    let one = include_str!("../../book/src/examples/one-key.sigmal");
    assert_eq!(c.check(one.as_bytes()).unwrap().as_nat(), Some(17));
    let mixup = one.replace("At.Put size Nat 17", r#"At.Put (TextSym "count") Nat 17"#);
    let pointwise = include_str!("../../book/src/examples/pointwise-keys.sigmal");
    c.check(pointwise.as_bytes()).unwrap();
    let (prefix, _) = pointwise.split_once("^ (same n)").unwrap();
    let no_transport = format!("{prefix}w; byProof");
    for src in [mixup, no_transport] {
        let err = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{err}");
        assert!(err.message.contains("expected type"), "{err}");
    }
}
