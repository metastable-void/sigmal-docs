// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const PRELUDE: &str = "&{ ... } = .std.core.prelude;";
const EQUALITY: &str = r"Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";

fn check(src: &str) -> sigmal::Checked {
    Compiler::new()
        .check(format!("{PRELUDE} {src}").as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str) {
    let e = Compiler::new()
        .check(format!("{PRELUDE} {src}").as_bytes())
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{e}\n{src}");
}

#[test]
fn selects_each_field_in_the_book_examples() {
    let quoted = include_str!("../../book/src/examples/quoted-keys.sigmal");
    let packet = include_str!("../../book/src/examples/field-selection.sigmal");
    let record = include_str!("../../book/src/examples/selected-record.sigmal");
    let computed = format!(
        "{EQUALITY} {}",
        include_str!("../../book/src/examples/computed-record-key.sigmal")
    );
    for (program, field, value) in [
        (quoted, "crlf", 17),
        (quoted, "lf", 42),
        (packet, "count", 3),
        (packet, "item", 17),
        (record, "first", 7),
        (record, "second", 11),
        (&computed, "direct", 11),
        (&computed, "proved", 11),
    ] {
        assert_eq!(
            check(&format!("({{ {program} }}).{field}")).as_nat(),
            Some(value)
        );
    }
    assert_eq!(
        check(&format!(
            "^ ({{ {packet} }}).enabled {{ False => 0; True => 1; }}"
        ))
        .as_nat(),
        Some(1)
    );
    reject(&computed.replace("^ p { Refl => r.@{ k }; }", "r.@{ k }"));
    reject(&packet.replace("Select.Item Nat", "Select.Count Nat"));
}

#[test]
fn resolved_keys_keep_their_tags_and_payloads() {
    let row = r#"k = @{}; j = @{};
        r = &{ A = 1; @{ NatSym 65 } = 2; @{ BytesSym b"A" } = 3;
            @{ BytesSym b"A\0" } = 4; @{ k } = 5; @{ j } = 6; };"#;
    for (key, value) in [
        (r#"TextSym "A""#, 1),
        ("NatSym 0x41", 2),
        (r#"BytesSym b"\x41""#, 3),
        (r#"BytesSym b"A\x00""#, 4),
        ("k", 5),
        ("j", 6),
    ] {
        assert_eq!(
            check(&format!("{row} r.@ {{ {key} }}")).as_nat(),
            Some(value)
        );
    }
    reject(&format!("{row} &{{ ... }} = r; A"));
    reject(&format!("{row} &{{ @{{ k }}; }} = r;"));
    reject(&format!("{row} &{{ @{{ NatSym 3 }} = _; }} = r;"));
    assert_eq!(
        check(&format!("{row} &{{ @{{ k }} = x; @{{ j }} = _; }} = r; x")).as_nat(),
        Some(5)
    );
}

#[test]
fn record_labels_see_earlier_fields_but_selectors_see_the_enclosing_scope() {
    let header = r#"k = TextSym "outer";"#;
    let fields = r#"&{ k = TextSym "inner"; @{ k } = 7; copy = inner; }"#;
    for ty in ["", ": &{ copy : Nat; inner : Nat; k : Sym; }"] {
        let src = format!("{header} r {ty} = {fields};");
        assert_eq!(check(&format!("{src} r.inner")).as_nat(), Some(7));
        assert_eq!(check(&format!("{src} r.copy")).as_nat(), Some(7));
        reject(&format!("{src} r.outer"));
    }
    reject(&format!("{header} &{{ k : Sym; @{{ k }} : Nat; }}"));
    reject(&format!(
        "{header} &{{ inner = 5; k = TextSym \"inner\"; @{{ k }} = 9; }}"
    ));
    let src = r#"k = TextSym "outer"; r = &{ k = TextSym "inner"; inner = 3; outer = 7; };
        { &{ k; @{ k } = answer; } = r; answer }"#;
    assert_eq!(check(src).as_nat(), Some(7));
    assert_eq!(
        check(r#"&{ @{ TextSym "answer" }; } = &{ answer = 7; }; answer"#).as_nat(),
        Some(7)
    );
}

#[test]
fn a_label_can_use_a_symbol_while_its_declared_type_is_pending() {
    let header = r#"k = TextSym "outer";
        T = &{ A : $ { 0 }; k : A; inner : Nat; };"#;
    for fields in ["A = Sym; @{ k } = 7;", "@{ k } = 7; A = Sym;"] {
        let src = format!(r#"{header} t : T = &{{ k = TextSym "inner"; {fields} }}; t.inner"#);
        assert_eq!(check(&src).as_nat(), Some(7));
        reject(&src.replace("A = Sym", "A = Nat"));
    }
}

#[test]
fn deferred_fields_shadow_outer_names_even_when_the_key_is_computed() {
    let header = r#"x = 1; k = TextSym "outer";
        T = &{ A : $ { 0 }; x : A; k : Sym; inner : Nat; copy : A; };
        choose = \ (_ : Nat) -> $ { 0 } = Nat;"#;
    let src = format!(
        r#"{header} r : T = &{{
        @{{ TextSym "x" }} = 7; k = TextSym "inner"; @{{ k }} = 3;
        copy = x; @{{ TextSym "A" }} = choose x; }}; r.copy"#
    );
    assert_eq!(check(&src).as_nat(), Some(7));
    reject(&src.replace("inner : Nat", "outer : Nat"));
    let src = r#"const = \ (_ : Sym) -> Sym = TextSym "answer";
        R = &{ k : Sym; @{ const k } : Nat; };
        r : R = &{ k = NatSym 0; answer = 7; }; r.answer"#;
    assert_eq!(check(src).as_nat(), Some(7));
    assert_eq!(
        check("(&{ TextSym = 2; `value` = 7; }).value").as_nat(),
        Some(7)
    );
}

#[test]
fn computed_constructor_names_work_in_patterns_and_standalone_bindings() {
    let src = r#"k = BytesSym b"\xff";
        E = #@{} { @{ k } (x : Nat); Other; };
        read = \ (e : E) -> Nat = ^ e { Other => 0; @{ k }(n) => n; };
        read (E.@{ BytesSym b"\xff" } 19)"#;
    assert_eq!(check(src).as_nat(), Some(19));
    assert_eq!(
        check("k = @{}; E = #{ @{ k } (n : Nat); }; @{ k }(x) = E.@{ k } 7; x").as_nat(),
        Some(7)
    );
    reject(&src.replace("Other =>", "@{ k }(n) =>"));
    reject(&src.replace("Other;", "@{ k };"));
    reject(&src.replace(r#"E.@{ BytesSym b"\xff" }"#, "E.@{ NatSym 0 }"));
}

#[test]
fn labels_must_reduce_and_must_be_distinct() {
    for src in [
        r#"&{ x = 1; @{ TextSym "x" } = 2; }"#,
        "&{ @{ NatSym 16 } : Nat; @{ NatSym 0x10 } : Bool; }",
        r#"&{ @{ "x" } = 1; }"#,
        "&{ @{ Nat } = 1; }",
        "&{ @{ Sym } = 1; }",
        r#"f = \ (n : Nat) -> Sym = ^ n {
               Zero => NatSym 0;
               S(m) => { _ = &{ @{ f m } = 1; }; NatSym 1 };
           }; f"#,
        r#"\ (k : Sym) -> Nat = (&{ x = 1; }).@{ k }"#,
        r#"\ (n : Nat) -> $ { 0 } = &{ @{ NatSym n } : Nat; }"#,
        r#"\ (k : Sym) -> $ { 0 } = #{ @{ k }; }"#,
    ] {
        reject(src);
    }
    let src = r#"r = &{ x = 1; }; r.@ { .std.core.TextSym "no" }"#;
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(&src[err.span], r#"@ { .std.core.TextSym "no" }"#);
}

#[test]
fn imports_use_the_exported_site_and_preserve_key_identity() {
    let mut compiler = Compiler::new();
    let src = b"k = @{}; &{ key = k; table = &{ @{ k } = 23; }; }";
    compiler.add_unit("one", src).unwrap();
    compiler.add_unit("two", src).unwrap();
    compiler.add_unit("alias", b".one").unwrap();
    let good = r#".@{ .std.core.TextSym "one" }.table.@{ .alias.key }"#;
    assert_eq!(compiler.check(good.as_bytes()).unwrap().as_nat(), Some(23));
    let bad = compiler.check(b".one.table.@{ .two.key }").unwrap_err();
    assert_eq!(bad.kind, ErrorKind::Invalid);
    let unsupported = compiler.check(b".@{ .std.core.NatSym 1 }").unwrap_err();
    assert_eq!(unsupported.kind, ErrorKind::Unsupported);
}

#[test]
fn only_the_matching_index_variable_refines_inside_an_arm() {
    let src = r#"size = TextSym "size"; r = &{ size = 3; other = 8; };
        read = \ (k : Sym) (j : Sym) (p : Eq Sym size k) (q : Eq Sym k j) -> Nat =
            ^ p { Refl => ^ q { Refl => { alias = j; r.@{ alias } }; }; };
        read size size (Eq.Refl Sym size) (Eq.Refl Sym size)"#;
    let src = format!("{EQUALITY} {src}");
    assert_eq!(check(&src).as_nat(), Some(3));
    assert_eq!(
        check(&src.replace("alias = j", "j = TextSym \"other\"; alias = j")).as_nat(),
        Some(8)
    );
    reject(&src.replace("alias = j", "alias = @{}"));
    reject(&src.replace(
        "alias = j",
        "alias = { f = \\ (j : Sym) -> Nat = r.@{ j }; j }",
    ));
    reject(&src.replace("Eq Sym size k", "Eq Sym k k"));
    reject(&src.replace("Eq Sym size k", "Eq Sym k size"));
    reject(&src.replace(
        "^ p { Refl => ^ q { Refl => { alias = j; r.@{ alias } }; }; }",
        "{ _ = ^ p { Refl => 1; }; r.@{ k } }",
    ));
}

#[test]
fn constructor_bindings_refine_only_the_rest_of_the_block() {
    let src = format!(
        r#"{EQUALITY} a = TextSym "a"; r = &{{ a = 7; }};
        read = \ (k : Sym) (p : Eq Sym a k) -> Nat = {{ Refl() = p; r.@{{ k }} }};
        read a (Eq.Refl Sym a)"#
    );
    assert_eq!(check(&src).as_nat(), Some(7));
    reject(&src.replace("Refl() = p;", "_ = { Refl() = p; r.@{ k } };"));
    let contradiction = r#"b = TextSym "b"; f = \ (k : Sym) (p : Eq Sym a k) (q : Eq Sym b k) -> Nat =
        ^ p { Refl => ^ q { Refl => r.@{ k }; }; };"#;
    let src = format!(r#"{EQUALITY} a = TextSym "a"; r = &{{ a = 7; b = 8; }}; {contradiction}"#);
    let err = Compiler::new()
        .check(format!("{PRELUDE} {src}").as_bytes())
        .unwrap_err();
    assert!(err.message.contains("concrete symbol"), "{err}");
    check(&src.replace(
        "^ q { Refl => r.@{ k }; }",
        "{ _ = ^ q { Refl => 0; }; r.@{ k } }",
    ));
}

#[test]
fn diagnostics_use_source_names_and_hide_local_slots() {
    for (src, message) in [
        ("(&{ x = 1; }).y", r#"unknown field "y""#),
        (
            "^ Bool.True { False => 0; }",
            r#"missing match arm for "True""#,
        ),
        ("Bool.Maybe", r#"unknown constructor "Maybe""#),
        ("(&{}).@{ NatSym 5 }", "unknown field @{ NatSym 5 }"),
        (
            r#"(&{}).@{ BytesSym b"A" }"#,
            r#"unknown field @{ BytesSym b"\x41" }"#,
        ),
        ("k = @{}; (&{}).@{ k }", "unknown field (local symbol)"),
    ] {
        let err = Compiler::new()
            .check(format!("{PRELUDE} {src}").as_bytes())
            .unwrap_err();
        assert_eq!(err.message, message);
    }
}

#[test]
fn mixed_constructor_keys_match_by_identity() {
    let src = r#"a = NatSym 65; b = BytesSym b"A"; k = @{};
        E = #{ @{ k }; @{ b }; A; @{ a }; };
        index = \ (e : E) -> Nat = ^ e { @{ a } => 2; A => 1; @{ k } => 4; @{ b } => 3; };"#;
    for (key, value) in [("A", 1), ("@{ a }", 2), ("@{ b }", 3), ("@{ k }", 4)] {
        assert_eq!(check(&format!("{src} index E.{key}")).as_nat(), Some(value));
    }
    reject(&src.replace("@{ b } => 3;", ""));
}

#[test]
fn static_keys_disappear_before_lowering() {
    let generic = include_str!("../../book/src/examples/select-word.sigmal");
    let direct = r"&{ U32; ltWord; } = .machine;
        \ (flag : U32) (x : U32) (y : U32) -> U32 = ^ ltWord flag 1 { True => x; False => y; }";
    assert_eq!(
        Compiler::new()
            .check(generic.as_bytes())
            .unwrap()
            .llvm_ir("selectWord", 3)
            .unwrap(),
        check(direct).llvm_ir("selectWord", 3).unwrap()
    );
}
