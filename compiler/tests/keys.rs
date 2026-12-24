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
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"));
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
        read = \ (e : E) -> Nat = ^ e { Other => 0; @{ k } n => n; };
        read (E.@{ BytesSym b"\xff" } 19)"#;
    assert_eq!(check(src).as_nat(), Some(19));
    assert_eq!(
        check("k = @{}; E = #{ @{ k } (n : Nat); }; @{ k } x = E.@{ k } 7; x").as_nat(),
        Some(7)
    );
    reject(&src.replace("Other =>", "@{ k } n =>"));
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
               S m => { _ = &{ @{ f m } = 1; }; NatSym 1 };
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
fn one_open_record_key_remains_a_first_class_function_argument() {
    let definitions = r#"make = \ (K : Sym) -> &{ @{ K } : Nat; } = &{ @{ K } = 7; };
        read = \ (f : \ (J : Sym) -> &{ @{ J } : Nat; }) (K : Sym) -> Nat = (f K).@{ K };"#;
    for key in [r#"TextSym "answer""#, "NatSym 3", r#"BytesSym b"answer""#] {
        assert_eq!(
            check(&format!("{definitions} read make ({key})")).as_nat(),
            Some(7)
        );
    }
    assert_eq!(
        check(&format!(
            "{definitions} local = @{{}}; r = &{{ f = make; }}; read r.f local"
        ))
        .as_nat(),
        Some(7)
    );
    reject(
        r#"\ (K : Sym) -> &{ @{ K } : Nat; answer : Nat; } =
        &{ @{ K } = 1; answer = 2; }"#,
    );
    reject(r"\ (K : Sym) (J : Sym) -> Nat = (&{ @{ K } = 1; }).@{ J }");
}

#[test]
fn an_open_key_argument_must_reduce_before_specialization() {
    let src = r#"make = \ (K : Sym) -> &{ @{ K } : Nat; } = &{ @{ K } = 7; };
        pick = \ (b : Bool) -> Sym = ^ b {
            True => TextSym "answer"; False => TextSym "other";
        };"#;
    assert_eq!(
        check(&format!("{src} (make (pick Bool.True)).answer")).as_nat(),
        Some(7)
    );
    assert!(
        Compiler::new()
            .check(
                format!(r"{PRELUDE} {src} \ (b : Bool) -> Nat = {{ _ = make (pick b); 0 }}")
                    .as_bytes()
            )
            .is_err()
    );
}

#[test]
fn an_open_key_inside_a_recursive_record_field_specializes() {
    let src = r#"Tree = \ (K : Sym) -> $ { 0 } = #{
            End : Tree K;
            Branch : &{ @{ K } : Tree K; } -> Tree K;
        };
        score = \ (K : Sym) (t : Tree K) -> Nat = ^ t {
            End => 0;
            Branch r => Nat.S (score K r.@{ K });
        };
        k = TextSym "a";
        one = Tree.Branch k (&{ a = Tree.End k; });
        score k one"#;
    assert_eq!(check(src).as_nat(), Some(1));
}

#[test]
fn alpha_renaming_preserves_an_open_key() {
    let src = r#"get : \ (K : Sym) (r : &{ @{ K } : Nat; }) -> Nat =
        \ (J : Sym) (r : &{ @{ J } : Nat; }) -> Nat = r.@{ J };
        get (TextSym "a") (&{ a = 7; })"#;
    assert_eq!(check(src).as_nat(), Some(7));
}

#[test]
fn an_open_field_keeps_its_local_site_across_specializations() {
    let src = r#"make = \ (K : Sym) -> &{ @{ K } : Sym; } =
        &{ @{ K } = { site = @{}; site }; };
        a = make (TextSym "a"); b = make (TextSym "b");
        x : &@ @{ a.a } {} = &{};
        y : &@ @{ b.b } {} = x;
        y"#;
    check(src);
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
    let absent = compiler.check(b".@{ .std.core.NatSym 1 }").unwrap_err();
    assert_eq!(absent.kind, ErrorKind::InputMissing);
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
fn deferred_arguments_keep_only_their_own_key_refinements() {
    let src = r#"a = TextSym "a";
        r = &{ a = 42; };
        KeyEq = \ (a : Sym) (b : Sym) -> $ { 0 } = #{ Refl : Nat -> KeyEq a a; };
        id = \ (T : $ { 0 }) (x : T) -> T = x;
        carrier = \ (T : $ { 0 }) -> $ { 0 } = T;
        R = &{ A : $ { 0 }; z : A; x : A; y : A; };
        read = \ (k : Sym) (p : KeyEq a k) -> Nat = {
            packet : R = &{
                z = id _ 7;
                x = { Refl _ = p; id _ r.@{ k } };
                y = 1;
                A = { _ ($ { 0 }) = Nat; carrier _ };
            };
            packet.x
        };
        read a (KeyEq.Refl a 0)"#;
    let src = format!("{EQUALITY} {src}");
    assert_eq!(check(&src).as_nat(), Some(42));
    reject(&src.replace("y = 1;", "y = id _ r.@{ k };"));
    reject(&src.replace("Refl _ = p;", ""));
}

#[test]
fn constructor_bindings_refine_only_the_rest_of_the_block() {
    let src = format!(
        r#"{EQUALITY} a = TextSym "a"; r = &{{ a = 7; }};
        KeyEq = \ (a : Sym) (b : Sym) -> $ {{ 0 }} = #{{ Refl : Nat -> KeyEq a a; }};
        read = \ (k : Sym) (p : KeyEq a k) -> Nat = {{ Refl _ = p; r.@{{ k }} }};
        read a (KeyEq.Refl a 0)"#
    );
    assert_eq!(check(&src).as_nat(), Some(7));
    reject(&src.replace("Refl _ = p;", "_ = { Refl _ = p; r.@{ k } };"));
    let contradiction = r#"b = TextSym "b"; f = \ (k : Sym) (p : Eq Sym a k) (q : Eq Sym b k) -> Nat =
        ^ p { Refl => ^ q { Refl => r.@{ k }; }; };"#;
    let src = format!(r#"{EQUALITY} a = TextSym "a"; r = &{{ a = 7; b = 8; }}; {contradiction}"#);
    let err = Compiler::new()
        .check(format!("{PRELUDE} {src}").as_bytes())
        .unwrap_err();
    assert!(err.message.contains("unknown field"), "{err}");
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

#[test]
fn an_open_key_disappears_before_machine_lowering() {
    let src = r#"&{ U32; } = .machine;
        make = \ (K : Sym) (x : U32) -> &{ @{ K } : U32; } = &{ @{ K } = x; };
        read = \ (f : \ (K : Sym) (x : U32) -> &{ @{ K } : U32; }) (x : U32) -> U32 =
            (f (TextSym "answer") x).answer;
        \ (x : U32) -> U32 = read make x"#;
    let direct = r"&{ U32; } = .machine; \ (x : U32) -> U32 = x";
    let generic = check(src);
    let direct = check(direct);
    assert_eq!(
        generic.llvm_ir("openKey", 1).unwrap(),
        direct.llvm_ir("openKey", 1).unwrap()
    );
    reject(&src.replace("f (TextSym \"answer\") x", "f (TextSym \"other\") x"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        assert_eq!(
            generic.link("openKey", 1, target).unwrap(),
            direct.link("openKey", 1, target).unwrap()
        );
    }
}

#[test]
fn injected_names_are_lexical_and_do_not_reinterpret_their_spelling() {
    for (source, expected) in [
        (
            r#"@{ TextSym "->" } = 3; id = \ (n : Nat) -> Nat = n; id @{ TextSym "->" }"#,
            3,
        ),
        (r#"@{ TextSym "_" } = 7; _ = 9; `_`"#, 7),
        (r#"`` = 5; @{ TextSym "" }"#, 5),
        (r#"é = 3; é = 5; @{ TextSym "\u{e9}" }"#, 3),
        (r#"@{ TextSym "a\\n" } = 11; `a\\n`"#, 11),
        (r#"k = TextSym "x"; x = 40; { @{ k } = x; @{ k } }"#, 40),
        (
            r#"k = TextSym "outer"; { @{ TextSym "k" } = TextSym "inner"; @{ k } = 5; inner }"#,
            5,
        ),
        (
            r#"k = TextSym "x"; x = 42; { TextSym = 0; @{ .std.core.TextSym "x" } }"#,
            42,
        ),
        (
            r#"f = \ (k : Sym) -> Sym = TextSym "x"; @{ f (NatSym 1) } = 17; x"#,
            17,
        ),
        (r#"@{ { n = 1; TextSym "x" } } : Nat = 9; `x`"#, 9),
    ] {
        assert_eq!(check(source).as_nat(), Some(expected), "{source}");
    }
    for source in [
        r#"x = 1; @{ TextSym "x" } = 2; x"#,
        r#"@{ TextSym "x" } = 2; `x` = 1; x"#,
        r#"@{ Nat } = 7; 0"#,
        r#"@{ "x" } = 7; 0"#,
        r#"@{ TextSym "x" } = 0; @{ TextSym "y" }"#,
        r#"\ (k : Sym) -> Nat = { @{ k } = 1; 2 }"#,
        r#"\ (k : Sym) -> Nat = @{ k }"#,
        r#"@{ missing } = 3; missing = TextSym "x"; x"#,
    ] {
        reject(source);
    }
}

#[test]
fn lexical_keys_keep_their_symbol_kind_across_scopes_and_units() {
    let header = r#"k = @{}; other = @{};
        @{ k } = 1; @{ other } = 2; @{ NatSym 65 } = 3;
        @{ BytesSym b"A" } = 4; A = 5; @{ BytesSym b"A\0" } = 6;"#;
    for (key, value) in [
        ("k", 1),
        ("other", 2),
        ("NatSym 0x41", 3),
        (r#"BytesSym b"\x41""#, 4),
        (r#"TextSym "A""#, 5),
        (r#"BytesSym b"\x41\x00""#, 6),
    ] {
        assert_eq!(
            check(&format!("{header} @{{ {key} }}")).as_nat(),
            Some(value)
        );
    }
    reject(&format!("{header} @{{ NatSym 0x41 }} = 0; 0"));
    reject(&format!("{header} alias = k; @{{ alias }} = 0; 0"));
    let mut c = Compiler::new();
    c.add_unit("k", b"key = @{}; key").unwrap();
    c.add_unit("j", b"key = @{}; key").unwrap();
    assert_eq!(
        c.check(b"@{ .k } = 5; @{ .j } = 7; @{ .k }")
            .unwrap()
            .as_nat(),
        Some(5)
    );
    assert_eq!(
        c.check(b"@{ .k } = 5; @{ .j }").unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn injected_parameters_and_pattern_binders_use_the_surrounding_scope() {
    let identity = r#"k = TextSym "A"; x = TextSym "item";
        id : \ (@{ k } : $ { 0 }) -> A -> A =
            \ (A : $ { 0 }) (@{ x } : @{ k }) -> A = item;
        id _ 42"#;
    assert_eq!(check(identity).as_nat(), Some(42));
    let header = r#"key = TextSym "value";
        @{ TextSym "Box" } = #{ Pack(@{ TextSym "A" } : $ { 0 })(x : A); };"#;
    reject(header); // Storing a type requires a larger universe.
    let header = header.replace("\"Box\" } =", "\"Box\" } : $ { 1 } =");
    check(&format!(
        "{header} Pack T @{{ key }} = Box.Pack Nat 7; p : T = value; 42"
    ));
    let pattern = r#"k = TextSym "second"; Pair = #{ Pair(a : Nat)(b : Nat); };
        t = Pair.Pair 11 42; "#;
    for body in [
        "{ Pair k @{ k } = t; second }",
        "^ t { Pair k @{ k } => second; }",
        "{ &{ a = k; b = @{ k }; } = &{ a = 11; b = 42; }; second }",
    ] {
        assert_eq!(check(&format!("{pattern}{body}")).as_nat(), Some(42));
    }
    for bad in [
        "^ t { Pair second @{ k } => 1; }",
        "Pair second @{ k } = t; 1",
        "&{ a = second; b = @{ k }; } = &{ a = 1; b = 2; }; 1",
    ] {
        reject(&format!("{pattern}{bad}"));
    }
}

#[test]
fn record_fields_bind_explicit_keys_but_only_text_has_shorthand() {
    let source = r#"k = @{}; @{ k } = 0;
        r = &{ @{ k } = 42; copy = @{ k }; };
        &{ @{ k } = @{ NatSym 0 }; } = r;"#;
    assert_eq!(check(&format!("{source} r.copy")).as_nat(), Some(42));
    assert_eq!(
        check(&format!("{source} @{{ NatSym 0 }}")).as_nat(),
        Some(42)
    );
    assert_eq!(check(&format!("{source} @{{ k }}")).as_nat(), Some(0));
    reject(&format!("{source} &{{ ... }} = r; 0"));
    reject(&format!("{source} &{{ @{{ k }}; }} = r; 0"));
    let dependent = r#"k = BytesSym b"t"; T = &{ @{ k } : $ { 0 }; x : @{ k }; };
        r : T = &{ x = 42; @{ k } = Nat; }; r.x"#;
    assert_eq!(check(dependent).as_nat(), Some(42));
}

#[test]
fn injected_heads_obey_the_same_recursion_checks_as_bare_names() {
    let src = include_str!("../../book/src/examples/injected-name.sigmal");
    let check_ir = |s: &str| {
        Compiler::new()
            .check(s.as_bytes())
            .unwrap()
            .llvm_ir("addTwo", 1)
            .unwrap()
    };
    let ir = check_ir(include_str!("../../book/src/examples/add-two.sigmal"));
    for key in [
        "step",
        r#"TextSym "advance""#,
        r#".std.core.TextSym "advance""#,
    ] {
        assert_eq!(
            check_ir(&src.replace("@{ step }", &format!("@{{ {key} }}"))),
            ir
        );
    }
    for bad in [
        "@{ step } x n",
        "advance x n",
        "@{ step } 1 prev",
        "@{ step } x",
        "{ alias = @{ step }; alias x prev }",
    ] {
        let bad = src.replace("@{ step } x prev", bad);
        assert!(Compiler::new().check(bad.as_bytes()).is_err(), "{bad}");
    }
    let shadow = r#"key = TextSym "f";
        f = \ (n : Nat) -> Nat = ^ n { Zero => 0; S @{ key } => f; }; f 8"#;
    assert_eq!(check(shadow).as_nat(), Some(7));
    let indirect = r#"k = @{}; @{ k } = \ (n : Nat) -> Nat =
        ^ @{ TextSym "n" } { Zero => 0; S i => Nat.S (@{ k } i); }; @{ k } 7"#;
    assert_eq!(check(indirect).as_nat(), Some(7));
}

#[test]
fn deferred_fields_distinguish_a_missing_name_from_a_wrong_type() {
    let header = r#"earlier = Nat;
        r : &{ A : $ { 0 }; earlier : Nat; x : A; } =
            &{ earlier = 3; x = 7; A = "#;
    for name in ["earlier", r#"@{ TextSym "earlier" }"#] {
        let src = format!("{PRELUDE} {header}{name}; }}; r.x");
        let e = Compiler::new().check(src.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid, "{e}");
        assert_eq!(&src[e.span], name);
    }
    let src = r#"k = @{}; @{ k } = TextSym "outer";
        T = &{ A : $ { 0 }; @{ k } : A; inner : Nat; };
        r : T = &{ @{ k } = TextSym "inner"; @{ @{ k } } = 7; A = Sym; };
        r.inner"#;
    assert_eq!(check(src).as_nat(), Some(7));
    reject(&src.replace("inner : Nat", "outer : Nat"));
}

#[test]
fn injected_names_can_use_index_evidence_only_in_its_scope() {
    let source = format!(
        r#"{EQUALITY}
        sizeKey = TextSym "size";
        get = \ (key : Sym) (p : Eq Sym sizeKey key) -> Nat =
            ^ p {{ Refl => {{ @{{ key }} = 42; @{{ sizeKey }} }}; }};
        get sizeKey (Eq.Refl Sym sizeKey)"#
    );
    assert_eq!(check(&source).as_nat(), Some(42));
    reject(&source.replace("Eq Sym sizeKey key", "Eq Sym key key"));
    reject(&source.replace("@{ key } = 42", "size = 7; @{ key } = 42"));
    // Once n is known to be an index it cannot occur in the constructor
    // signature, even when T ignores it and an outer n has the same type.
    let source = r#"family = TextSym "One"; n = 42;
        T = \ (_ : Nat) -> $ { 0 } = Nat;
        @{ family } = \ (@{ TextSym "n" } : Nat) -> $ { 0 } = #{
            Mk : T 1 -> @{ family } 1;
        }; One.Mk"#;
    check(source);
    reject(&source.replace("T 1", r#"T @{ TextSym "n" }"#));
}

#[test]
fn decrease_callback_and_an_inferred_recursive_call_can_use_injected_names() {
    let src = include_str!("../../book/src/examples/decrease-two.sigmal");
    let injected = src.replace("down", r#"@{ .std.core.TextSym "again" }"#);
    let ir = |source: &str| {
        Compiler::new()
            .check(source.as_bytes())
            .unwrap()
            .llvm_ir("addTwo", 1)
            .unwrap()
    };
    assert_eq!(ir(src), ir(&injected));
    let source = r#"key = TextSym "loop";
        id = \ (T : $ { 0 }) (x : T) -> T = x;
        loop = \ (A : $ { 0 }) (x : A) (n : Nat) -> A = ^ n {
            Zero => x;
            S prev => id _ (@{ key } _ x prev);
        }; loop Nat 42 3"#;
    assert_eq!(check(source).as_nat(), Some(42));
    reject(&source.replace("_ x prev", "_ x n"));
}
