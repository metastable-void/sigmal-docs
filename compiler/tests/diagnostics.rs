// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

#[test]
fn a_lookup_cites_the_original_key_bytes() {
    let src = "\u{feff}U = #{ Z; };\r\n\u{2003}U.Bad";
    let c = Compiler::new();
    let e = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(e.span, 22..25);
    assert_eq!(&src[e.span], "Bad");

    for (src, key) in [
        ("U = #{ Z; }; (U . `B\\u{61}d`)", "`B\\u{61}d`"),
        ("(.`é`)", "`é`"),
        ("r = &{ a = 7; }; (r. ::[note]:: bad)", "bad"),
        ("&{ bad = b; } = &{ a = 7; }; b", "bad"),
        ("r = &{ a = 7; }; &{ a; a; } = r; 0", "a"),
        ("r = &{ a = 7; }; &{ a = b; a = `b`; } = r; 0", "`b`"),
        ("r = &{ a = 7; }; &{ missing = _; } = r; 0", "missing"),
        ("^ .std.core.Bool.True { True => 0; Other => 1; }", "Other"),
        ("^ .std.core.Bool.True { True => 0; True => 1; }", "True"),
        ("Wrong(x) = {}; x", "Wrong"),
        ("True() = .std.core.Bool.True; 7", ".std.core.Bool.True"),
        ("(.absent)(x)", "absent"),
        ("r = &{ a = 7; }; r.bad.c", "bad"),
        ("U = #{ Z; }; U.Bad(Z)", "Bad"),
    ] {
        let e = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(e.unit, None);
        assert_eq!(&src[e.span.clone()], key, "{src}: {e}");
        assert_eq!(e.span.start, src.rfind(key).unwrap(), "{src}: {e}");
    }
}

#[test]
fn unfinished_lookups_report_the_missing_key_or_open_delimiter() {
    let c = Compiler::new();
    for (src, span) in [("x.", 2..2), (".", 1..1), ("^ x {", 4..5), ("&{", 1..2)] {
        let e = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(e.span, span, "{src}: {e}");
    }
}

#[test]
fn errors_point_into_the_unit_that_performed_the_lookup() {
    for (source, kind) in [
        ("&{ id = .id; }", ErrorKind::InputMissing),
        ("&{ id=.x.no; }", ErrorKind::Invalid),
    ] {
        let mut c = Compiler::new();
        c.add_unit("api", source.as_bytes()).unwrap();
        c.add_unit("x", b"&{ id = 7; }").unwrap();
        let e = c.check(b"(.api).id").unwrap_err();
        assert_eq!(e.unit.as_deref(), Some("api"));
        assert_eq!(e.span, 9..11);
        assert_eq!(e.kind, kind);
    }
    for (src, key) in [
        (
            "^ .std.core.Bool.True { True => 0; `B\\u{61}d` => 1; }",
            "`B\\u{61}d`",
        ),
        (
            "^ .std.core.Bool.True : .std.core.`missing` { True => 0; False => 1; }",
            "`missing`",
        ),
    ] {
        let mut c = Compiler::new();
        c.add_unit("inner", src.as_bytes()).unwrap();
        c.add_unit("api", b"(.inner)").unwrap();
        let e = c.check(b".api").unwrap_err();
        assert_eq!(e.unit.as_deref(), Some("inner"));
        assert_eq!(&src[e.span], key);
    }
    let mut c = Compiler::new();
    c.add_unit("api", b"&{ id = .id; }").unwrap();
    c.add_unit("id", b"missing").unwrap();
    let e = c.check(b"(.api).id").unwrap_err();
    assert_eq!(e.unit.as_deref(), Some("id"));
    assert_eq!(e.span, 0..7);
}

#[test]
fn resolver_errors_identify_the_supplied_key() {
    let mut c = Compiler::new();
    c.add_unit("test", b"0").unwrap();
    for (key, reason) in [
        ("test", "duplicate"),
        ("std", "reserved"),
        ("machine", "reserved"),
    ] {
        let e = c.add_unit(key, b"1").unwrap_err();
        assert_eq!(e.unit.as_deref(), Some(key));
        assert!(e.message.contains(reason));
    }
    assert_eq!(c.check(b".test").unwrap().as_nat(), Some(0));
    c.limits.source_bytes = 1;
    let e = c.add_unit("large", b"42").unwrap_err();
    assert_eq!(e.unit.as_deref(), Some("large"));
    assert_eq!(e.kind, ErrorKind::Limit);
}
