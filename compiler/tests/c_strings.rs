// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};
use std::fmt::Write;

const CODEC: &[u8] = include_bytes!("../../book/src/examples/c-string.sigmal");
const PROOF: &str = include_str!("../../book/src/examples/c-string-proof.sigmal");
const CHOICE: &str = include_str!("../../book/src/examples/c-string-choice.sigmal");
const PRE: &str = r"&{ CString; ByteString; Fin; Option; Nat; } = .std.core;
    Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";

fn compiler() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("wire", CODEC).unwrap();
    c
}

fn reject(c: &Compiler, src: &str) {
    let err = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid, "{src}\n{err}");
    assert!(!err.span.is_empty() && err.span.end <= src.len(), "{err}");
}

#[test]
fn check_round_trips_reconstruction_and_the_terminator_boundary() {
    let c = compiler();
    c.check(PROOF.as_bytes()).unwrap();
    for (before, after) in [
        (r"\x02\x01", r"\x01\x02"),
        ("Fin.First 254", "Fin.First 255"),
        (r#"b"B\0""#, r#"b"\0B""#),
        (r#"replay b"A\0B\0""#, r#"replay b"A\0""#),
        ("(prepend i)", "(prepend (Fin.First 254))"),
        ("prefix p.rest p.value", "encode p.value"),
        ("extend i xs (scan (pack xs)) ih", "unit"),
    ] {
        assert!(PROOF.contains(before));
        reject(&c, &PROOF.replace(before, after));
    }
}

#[test]
fn literals_and_constructors_share_the_standard_brand_across_units() {
    let mut c = compiler();
    c.add_unit("one", br#"c"\x01""#).unwrap();
    c.add_unit("empty", b".std.core.prelude.CString.End")
        .unwrap();
    c.add_unit(
        "built",
        br"C = .std.core.CString; C.More (.std.core.Fin.First 254) (.empty)",
    )
    .unwrap();
    c.add_unit(
        "copy",
        br"Fin = .std.core.Fin; Copy = #@{} { End; More : Fin 255 -> Copy -> Copy; }; Copy",
    )
    .unwrap();
    let src = format!(
        r#"{PRE}
        a : Eq CString c"" (.empty) = Eq.Refl CString CString.End;
        b : Eq CString (.built) (.one) = Eq.Refl CString (.one);
        c : Eq CString (.one) (.built) = Eq.Refl CString (.built);
        length = \ (s : CString) -> Nat = ^ s {{
            End => 0;
            More(_, t) => Nat.S (length t);
        }};
        length (CString.More (Fin.First 254) (.one))"#
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(2));
    for expression in [
        "v : CString = .copy.End; v",
        r#"v : .copy = c""; v"#,
        "CString.More (Fin.First 255) CString.End",
        "CString.More (Fin.First 253) CString.End",
        r#"CString.More (Fin.First 254) b"\0""#,
        r#"More(i, t) = c"A"; t"#,
    ] {
        reject(&c, &format!("{PRE} {expression}"));
    }
}

#[test]
fn every_nonzero_byte_has_its_own_position() {
    let c = compiler();
    let mut payload = String::new();
    for b in 1..=255 {
        write!(payload, "\\x{b:02x}").unwrap();
    }
    let src = format!(
        r#"{PRE}
        &{{ encode; replay; }} = .wire;
        s = c"{payload}";
        bytes = b"{payload}\0";
        a : Eq ByteString (encode s) bytes = Eq.Refl ByteString bytes;
        b : Eq (Option CString) (replay bytes) (Option.Some CString s) =
            Eq.Refl (Option CString) (Option.Some CString s);
        b"#
    );
    c.check(src.as_bytes()).unwrap();
    reject(&c, &src.replacen(r"\xff", r"\xfe", 1));
}

#[test]
fn scan_and_exact_replay_disagree_only_on_trailing_bytes() {
    let c = compiler();
    for (input, first, rest) in [
        ("", None, ""),
        ("A", None, ""),
        (r"\0", Some(""), ""),
        (r"\0\0", Some(""), r"\0"),
        (r"A\0B\0", Some("A"), r"B\0"),
        (r"\xff\0", Some(r"\xff"), ""),
        (r"\xc3\xa9\0", Some(r"\u{e9}"), ""),
        (r"\xe9\0", Some(r"\xe9"), ""),
        (r"\r\n\0", Some("\r\n"), ""),
    ] {
        let scan = match first {
            None => "Option.None Split".to_owned(),
            Some(s) => format!(r#"found c"{s}" b"{rest}""#),
        };
        let exact = match first {
            Some(s) if rest.is_empty() => format!(r#"Option.Some CString c"{s}""#),
            _ => "Option.None CString".to_owned(),
        };
        let src = format!(
            r#"{PRE}
            &{{ Split; scan; found; replay; }} = .wire;
            xs = b"{input}";
            a : Eq (Option Split) (scan xs) ({scan}) = Eq.Refl (Option Split) ({scan});
            b : Eq (Option CString) (replay xs) ({exact}) = Eq.Refl (Option CString) ({exact});
            b"#
        );
        c.check(src.as_bytes())
            .unwrap_or_else(|e| panic!("{src}\n{e}"));
    }
}

#[test]
fn infer_the_payload_and_tail_from_a_literal_index_before_defaults() {
    let c = compiler();
    let src = format!(
        r#"{PRE}
        At = \ (s : CString) -> $ {{ 0 }} = #{{ Key; }};
        read = \ (i : Fin 255) (t : CString) (_ : At (CString.More i t)) -> CString = t;
        _ (CString) = c"wrong";
        _ (Fin 255) = Fin.First 254;
        tail = read _ _ (At.Key c"\xffA");
        p : Eq CString tail c"A" = Eq.Refl CString c"A"; p"#
    );
    c.check(src.as_bytes()).unwrap();
    reject(&c, &src.replace(r"\xffA", ""));
    reject(&c, &src.replace("read _ _", "read (Fin.First 254) _"));
    reject(&c, &src.replace(r"\xffA", "A"));
}

#[test]
fn indices_distinguish_the_empty_string_and_nonzero_positions() {
    let c = compiler();
    for (a, b) in [("", "A"), ("AB", "A"), (r"\xfe", r"\xff"), ("A", "B")] {
        let src = format!(
            r#"{PRE}
            Tag = \ (s : CString) -> $ {{ 0 }} = #{{ A : Tag c"{a}"; B : Tag c"{b}"; }};
            get = \ (x : Tag c"{a}") -> Nat = ^ x {{ A => 42; }};
            get Tag.A"#
        );
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
        reject(
            &c,
            &src.replace(&format!(r#"B : Tag c"{b}""#), &format!(r#"B : Tag c"{a}""#)),
        );
    }
}

#[test]
fn a_long_string_folds_iteratively_within_the_default_budget() {
    let mut c = Compiler::new();
    let src = format!(
        r#"{PRE}
        length = \ (s : CString) -> Nat = ^ s {{
            End => 0;
            More(_, t) => Nat.S (length t);
        }};
        length c"{}""#,
        "a".repeat(4096)
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(4096));
    c.limits.nodes = 8192;
    assert_eq!(c.check(src.as_bytes()).unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn replay_and_reencoding_leave_a_single_runtime_choice() {
    let c = compiler();
    let baseline = include_bytes!("../../book/src/examples/byte-choice.sigmal");
    let ir = |s: &[u8]| c.check(s).unwrap().llvm_ir("chooseByte", 1).unwrap();
    assert_eq!(ir(CHOICE.as_bytes()), ir(baseline));
    for (input, expected) in [(0, 255), (1, 42), (u32::MAX, 42)] {
        let src = format!("({{ {CHOICE} }}) {input}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(expected));
    }
    for (payload, expected) in [(r"\0", 0), ("A", 42), (r"A\0", 65), (r"\xff\0\0", 42)] {
        let src = format!("({{ {} }}) 0", CHOICE.replace(r"\xff\0", payload));
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(expected));
    }
}
