// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind, source_definitions, source_root_at};

const ANSWER: &[u8] = include_bytes!("../../book/src/examples/answer.sigmal");
const ADD_TWO: &[u8] = include_bytes!("../../book/src/examples/add-two.sigmal");

fn check(source: &str) -> Checked {
    Compiler::new().check(source.as_bytes()).unwrap()
}

fn rejects(source: &str) {
    let error = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid, "{source}: {error}");
    assert!(error.span.end <= source.len());
}

#[test]
fn source_outline_keeps_only_complete_leading_definitions() {
    for source in [
        "\u{feff}é = 1; b = (",
        "\u{feff}é = 1; b = { x = 1; x",
        "\u{feff}é = 1; b = \"c = 3;",
        "\u{feff}é = 1; b = `c = 3;",
        "\u{feff}é = 1; ::[ c = 3;",
        "\u{feff}é = 1; :: c = 3;\nb = (",
        "\u{feff}é = 1; a = (1 }; b = 2;",
        "\u{feff}é = 1; a = ; b = 2; c = \"oops",
        "\u{feff}é = 1; b = = 2; c = (}; d = 3; e = \"",
    ] {
        let names = source_definitions(source).unwrap();
        assert_eq!(names.len(), 1, "{source}");
        assert_eq!(names[0].name, "é", "{source}");
        assert_eq!(names[0].span, 3..5, "{source}");
    }
    let too_deep = format!("a = 1; b = {}1{};", "(".repeat(65), ")".repeat(65));
    assert_eq!(
        source_definitions(&too_deep).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn source_roots_distinguish_imports_from_projections_and_grouping() {
    let source = "x = (.math); y = f .size; z = f (.other); w = .  math; broken = (";
    assert_eq!(
        source_root_at(source, source.find(".math").unwrap()).unwrap(),
        Some("math".into())
    );
    assert_eq!(
        source_root_at(source, source.find("math").unwrap()).unwrap(),
        Some("math".into())
    );
    assert_eq!(
        source_root_at(source, source.find('(').unwrap()).unwrap(),
        None
    );
    assert_eq!(
        source_root_at(source, source.find("size").unwrap()).unwrap(),
        None
    );
    assert_eq!(
        source_root_at(source, source.find("other").unwrap()).unwrap(),
        Some("other".into())
    );
    assert_eq!(
        source_root_at(source, source.find(".  math").unwrap() + 1).unwrap(),
        None
    );
    assert_eq!(
        source_root_at(source, source.rfind("math").unwrap()).unwrap(),
        Some("math".into())
    );
    assert_eq!(
        source_root_at(source, source.find("broken").unwrap()).unwrap(),
        None
    );
}

#[test]
fn source_roots_follow_direct_text_symbol_literals() {
    let source = r#"a = .@{ .std.core.TextSym "math" }; b = .@{ .std.core.BytesSym b"math" }; k = .std.core.TextSym "math"; c = .@{ k }"#;
    let first = source.find(".@{").unwrap();
    let second = source[first + 1..].find(".@{").unwrap() + first + 1;
    let third = source[second + 1..].find(".@{").unwrap() + second + 1;
    assert_eq!(
        source_root_at(source, first).unwrap().as_deref(),
        Some("math")
    );
    assert_eq!(
        source_root_at(source, first + 1).unwrap().as_deref(),
        Some("math")
    );
    assert_eq!(
        source_root_at(source, source.find(".std").unwrap())
            .unwrap()
            .as_deref(),
        Some("std")
    );
    assert_eq!(
        source_root_at(source, source.find("TextSym").unwrap()).unwrap(),
        None
    );
    assert_eq!(
        source_root_at(source, source.find("\"math\"").unwrap()).unwrap(),
        None
    );
    assert_eq!(source_root_at(source, second).unwrap(), None);
    assert_eq!(source_root_at(source, third).unwrap(), None);
    for (literal, key) in [(r#""a b""#, "a b"), (r#""ma\u{74}h""#, "math")] {
        let source = format!(".@{{ .std.core.TextSym {literal} }}");
        assert_eq!(source_root_at(&source, 0).unwrap().as_deref(), Some(key));
    }
    for source in [".math", r#".@{ .std.core.TextSym "math" }"#] {
        let checked = Compiler::new()
            .check_with(source.as_bytes(), None, |lookup, offer| {
                let bytes: &[u8] = match lookup {
                    sigmal::Lookup::Text("math") => b"unit",
                    sigmal::Lookup::Read("unit") => b"7",
                    _ => panic!("{lookup:?}"),
                };
                offer(bytes)
            })
            .unwrap();
        assert_eq!(checked.as_nat(), Some(7));
    }
}

#[test]
fn book_units_supply_their_standard_names() {
    let carrier = include_str!("../../book/src/examples/carrier-transfer.sigmal");
    let report = include_str!("../../book/src/examples/level-report.sigmal");
    let membership = include_str!("../../book/src/examples/membership-evidence.sigmal");
    for (source, field, expected) in [
        (carrier, "carried", 0),
        (carrier, "rebuilt", 7),
        (carrier, "projected", 7),
        (report, "seed", 42),
        (membership, "left", 0),
        (membership, "right", 1),
    ] {
        assert_eq!(
            check(&format!("{source}.{field}")).as_nat(),
            Some(expected),
            "{field}"
        );
    }
    assert_eq!(
        check(include_str!(
            "../../book/src/examples/position-level.sigmal"
        ))
        .as_nat(),
        Some(7)
    );
    let mut compiler = Compiler::new();
    compiler.add_unit("reporter", report.as_bytes()).unwrap();
    for (field, expected) in [("seen", 0), ("item", 7)] {
        let source = format!("&{{ Nat; }} = .std.core.prelude; (.reporter.report 0 Nat 7).{field}");
        assert_eq!(
            compiler.check(source.as_bytes()).unwrap().as_nat(),
            Some(expected)
        );
    }
}

#[test]
fn level_identity_across_units() {
    let mut c = Compiler::new();
    c.add_unit(
        "id",
        include_bytes!("../../book/src/examples/level-identity.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "api",
        include_bytes!("../../book/src/examples/level-api.sigmal"),
    )
    .unwrap();
    let out = c
        .check(include_bytes!(
            "../../book/src/examples/level-client.sigmal"
        ))
        .unwrap();
    assert_eq!(out.as_nat(), Some(3));
    assert_eq!(
        c.check(b".api.id 0 (\\ (u : .std.core.Nat) (A : $ { u }) (x : A) -> A) (.id)")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
    let bad = c.check(b".api.id 1 (.std.core.prelude.Nat) 3").unwrap_err();
    assert_eq!(bad.kind, ErrorKind::Invalid);
    assert_eq!(
        c.check(b".api.id 0 (.machine.U32) 3").unwrap().as_u32(),
        Some(3)
    );
}

#[test]
fn resolution_is_lexical_and_diagnostics_identify_the_input() {
    let mut c = Compiler::new();
    c.add_unit("a", b".b").unwrap();
    c.add_unit("b", b".a").unwrap();
    c.add_unit("broken", b"f = missing; 2").unwrap();
    assert!(c.add_unit("a", b"42").is_err());
    assert!(c.add_unit("std", b"42").is_err());
    assert_eq!(
        c.check(b".absent").unwrap_err().kind,
        ErrorKind::InputMissing
    );
    assert!(c.check(b".a").unwrap_err().message.contains("a -> b -> a"));
    let err = c.check(b"missing = 42; .broken").unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("broken"));
    assert_eq!(err.span, 4..11);
    assert_eq!(c.check(b"9").unwrap().as_nat(), Some(9));
}

#[test]
fn owned_source_keeps_its_buffer_and_diagnostic_bytes() {
    let mut compiler = Compiler::new();
    let source = b"f = missing; 2".to_vec();
    let original = source.as_ptr();
    compiler.add_unit_owned("owned", source).unwrap();
    assert_eq!(compiler.unit_source("owned").unwrap().as_ptr(), original);
    assert!(compiler.add_unit_owned("owned", b"42".to_vec()).is_err());
    assert_eq!(compiler.unit_source("owned"), Some(&b"f = missing; 2"[..]));
    let error = compiler.check(b".owned").unwrap_err();
    assert_eq!(error.unit.as_deref(), Some("owned"));
    assert_eq!(error.span, 4..11);

    let mut limited = Compiler::new();
    limited.limits.source_bytes = 1;
    assert!(limited.add_unit_owned("retry", b"42".to_vec()).is_err());
    assert_eq!(limited.unit_source("retry"), None);
    limited.add_unit_owned("retry", b"4".to_vec()).unwrap();
    assert_eq!(limited.unit_source("retry"), Some(&b"4"[..]));
}

#[test]
fn discard_does_not_hide_errors_and_names_shadow_only_in_inner_scopes() {
    rejects("unused = unknown; 42");
    rejects("_ = missing; 42");
    rejects("x = 1; x = 2; x");
    rejects("x = x; x");
    rejects("Nat");
    assert_eq!(check("x = 3; _ = { x = 4; x }; x").as_nat(), Some(3));
    assert_eq!(
        check(
            r"&{ Nat; } = .std.core.prelude;
        x = 3; f = \ (y : Nat) -> Nat = x; { x = 4; f x }"
        )
        .as_nat(),
        Some(3)
    );
}

#[test]
fn expected_type_controls_numbers_without_an_implicit_cast() {
    assert_eq!(check("0xff_ff").as_nat(), Some(65535));
    assert_eq!(check("a : .machine.U32 = 4.20e1; a").as_u32(), Some(42));
    assert_eq!(check("a : .machine.U32 = 0b101_010; a").as_u32(), Some(42));
    assert_eq!(
        check("a : .std.core.prelude.Nat = 0o52; a").as_nat(),
        Some(42)
    );
    rejects("a : .machine.U32 = 2.5; a");
    rejects("a : .machine.U32 = 0x1_0000_0000; a");
    rejects("a = 42; b : .machine.U32 = a; b");
    rejects("a : $ { 1 } = .std.core.prelude.Nat; a");
    rejects("$ { .machine.wrapAdd 0 0 }");
    rejects("$ { 0 } 1");
    rejects("x : 1 = 1; x");
    rejects("42ms");
}

#[test]
fn values_and_types_share_substitution() {
    assert_eq!(
        check(
            r"&{ Nat; } = .std.core.prelude;
        P = &{ n : Nat; A : $ { n }; x : A; };
        read = \ (p : P) -> p.A = p.x;
        read (&{ n = 0; A = Nat; x = 42; })"
        )
        .as_nat(),
        Some(42)
    );
    rejects(
        r"&{ Nat; } = .std.core.prelude;
        f = \ (A : $ { 0 }) (x : A) -> Nat = x; f Nat 3",
    );
    rejects(
        r"&{ Nat; } = .std.core.prelude;
        f = \ (A : $ { 0 }) (x : A) -> A = 1; f Nat 3",
    );
    check("R : $ { 0 } = &{}; r : R = &{}; u : .std.core.prelude.Unit = {}; u");
    rejects("R : $ { 0 } = &{}; r : R = {}; r");
}

#[test]
fn records_bind_in_order_but_compare_by_key() {
    assert_eq!(
        check(
            r"&{ Nat; } = .std.core.prelude;
        read = \ (p : &{ x : Nat; y : Nat; }) -> Nat = p.y;
        p = &{ y = 42; x = y; }; read p"
        )
        .as_nat(),
        Some(42)
    );
    assert_eq!(
        check(r"&{ x = a; } = &{ y = 4; x = y; }; a").as_nat(),
        Some(4)
    );
    rejects("r = &{ x = 1; x = 2; }; r");
    rejects("r = &{ x = 1; }; r.y");
    rejects("r = &{ x = y; y = 1; }; r");
    rejects("r : &{ x : .std.core.prelude.Nat; } = &{ x = 1; y = 2; }; r");
    rejects("r : &{ A : $ { 0 }; x : A; } = &{ A = .machine.U32; x = {}; }; r");
}

#[test]
fn reordering_after_specialization_preserves_the_selected_word() {
    let f = check(
        r"&{ U32; U8; lowByte; widen; wrapSub; } = .machine;
        Row = \ (F : U8 -> $ { 0 }) -> $ { 0 } = &{ n : U8; item : F n; };
        fixed = \ (ignored : U8) -> $ { 0 } = U32;
        Pair = &{ item : U32; n : U8; };
        up = \ (x : Row fixed) -> Pair = x;
        down = \ (x : Pair) -> Row fixed = x;
        \ (a : U32) (b : U32) -> U32 = {
            p = up (&{ n = lowByte a; item = b; });
            wrapSub (widen p.n) (down p).item
        }",
    );
    let direct = check(
        r"&{ U32; lowByte; widen; wrapSub; } = .machine;
        \ (a : U32) (b : U32) -> U32 = wrapSub (widen (lowByte a)) b",
    );
    assert_eq!(
        f.llvm_ir("pick", 2).unwrap(),
        direct.llvm_ir("pick", 2).unwrap()
    );
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        assert_eq!(
            f.link("pick", 2, target).unwrap(),
            direct.link("pick", 2, target).unwrap()
        );
    }
}

#[test]
fn a_record_dependency_can_disappear_after_specialization() {
    let source = r"&{ Nat; } = .std.core.prelude;
        Row = \ (F : Nat -> $ { 0 }) -> $ { 0 } = &{ n : Nat; item : F n; };
        fixed = \ (ignored : Nat) -> $ { 0 } = Nat;
        Pair = &{ item : Nat; n : Nat; };
        up = \ (x : Row fixed) -> Pair = x;
        down = \ (x : Pair) -> Row fixed = x;
        (down (up (&{ n = 5; item = 7; }))).item";
    assert_eq!(check(source).as_nat(), Some(7));
}

#[test]
fn nested_applications_of_one_record_family_keep_their_binders_distinct() {
    let source = r"&{ Nat; } = .std.core.prelude;
        Pack = \ (T : $ { 0 }) (F : T -> $ { 0 }) -> $ { 0 } = &{ x : T; tag : Nat; y : F x; };
        Twin = \ (U : $ { 0 }) (H : U -> $ { 0 }) -> $ { 0 } = &{ tag : Nat; x : U; y : H x; };
        Op = Nat -> Nat -> $ { 0 };
        L = \ (G : Op) -> $ { 0 } = Pack Nat (\ (v : Nat) -> $ { 0 } = Pack Nat (\ (m : Nat) -> $ { 0 } = G v m));
        R = \ (G : Op) -> $ { 0 } = Twin Nat (\ (a : Nat) -> $ { 0 } = Twin Nat (\ (b : Nat) -> $ { 0 } = G a b));
        \ (G : Op) (x : L G) -> R G = x";
    check(source);
    for body in ["G b a", "G b b", "G a a"] {
        rejects(&source.replace("G a b", body));
    }
}

#[test]
fn nested_records_use_distinct_receivers_for_the_same_field_key() {
    let source = r"&{ Nat; } = .std.core.prelude;
        Family = Nat -> Nat -> $ { 0 };
        L = \ (F : Family) -> $ { 0 } = &{
            a : Nat;
            inner : { outer = a; &{ a : Nat; c : F outer a; } };
        };
        R = \ (F : Family) -> $ { 0 } = &{
            a : Nat;
            inner : { saved = a; &{ a : Nat; c : F saved a; } };
        };
        \ (F : Family) (x : L F) -> R F = x";
    check(source);
    for body in ["F a saved", "F a a", "F saved saved"] {
        rejects(&source.replace("F saved a", body));
    }
}

#[test]
fn higher_order_calls_specialize_for_the_requested_export() {
    let c = Compiler::new();
    let unit = c.check(ANSWER).unwrap();
    assert_eq!(unit.as_u32(), Some(42));
    assert!(unit.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    let f = c.check(ADD_TWO).unwrap();
    let ir = f.llvm_ir("addTwo", 1).unwrap();
    assert_eq!(ir.matches("add i32").count(), 2);
    assert_eq!(ir, f.llvm_ir("addTwo", 1).unwrap());
    for (name, arity) in [
        ("addTwo", 0),
        ("addTwo", 2),
        ("", 1),
        ("1bad", 1),
        ("_init", 1),
        ("memory", 1),
        ("main", 1),
        ("x()\n", 1),
    ] {
        assert!(f.llvm_ir(name, arity).is_err());
    }
    assert!(check("42").llvm_ir("number", 0).is_err());
}

#[test]
fn machine_arithmetic_wraps_and_keeps_symbolic_operations_shared() {
    for (expr, expected) in [
        ("wrapSub 0 1", u32::MAX),
        ("wrapAdd 0xffff_ffff 1", 0),
        ("wrapMul 0x8000_0001 2", 2),
        ("bitXor 7 5", 2),
        ("bitOr 1 2", 3),
        ("bitAnd 5 3", 1),
    ] {
        let unit = check(&format!(".machine.{expr}"));
        assert_eq!(unit.as_u32(), Some(expected));
    }
    let mut src = String::from(r"&{ ... } = .machine; \ (v0 : U32) -> U32 = { ");
    for i in 0..64 {
        src.push_str(&format!("v{} = wrapAdd v{i} v{i}; ", i + 1));
    }
    src.push_str("v64 }");
    let ir = check(&src).llvm_ir("double", 1).unwrap();
    assert_eq!(ir.matches("add i32").count(), 64);
    assert!(!ir.contains("nsw") && !ir.contains("nuw"));
}

#[test]
fn resource_failures_are_distinct_from_bad_source() {
    let mut c = Compiler::new();
    assert_eq!(c.check(&[0xff]).unwrap_err().span, 0..1);
    assert_eq!(c.check(b"1e-9999999").unwrap_err().kind, ErrorKind::Limit);
    assert_eq!(
        c.check(b"@{ .std.core.TextSym \"key\" } = 3; key")
            .unwrap()
            .as_nat(),
        Some(3)
    );
    assert_eq!(
        c.check(
            br"&{ Nat; NatSym; } = .std.core.prelude;
            F = \ (n : Nat) -> $ { 0 } = #@ @{ NatSym n } { A : F 0; }; F"
        )
        .unwrap_err()
        .kind,
        ErrorKind::Unsupported
    );
    for src in ["(".repeat(70) + "0" + &")".repeat(70), "1 ".repeat(32769)] {
        assert_eq!(c.check(src.as_bytes()).unwrap_err().kind, ErrorKind::Limit);
    }
    c.limits.steps = 0;
    assert_eq!(c.check(b"3").unwrap_err().kind, ErrorKind::Limit);
    c.limits.steps = 10;
    c.limits.nodes = 1;
    assert_eq!(c.check(b"3").unwrap_err().kind, ErrorKind::Limit);
    c.limits.source_bytes = 1;
    assert_eq!(c.add_unit("a", b"42").unwrap_err().kind, ErrorKind::Limit);
}

#[cfg(feature = "llvm")]
#[test]
fn in_memory_objects_and_links_are_repeatable() {
    use sigmal::Target;
    let unit = Compiler::new().check(ADD_TWO).unwrap();
    for (target, magic) in [(Target::Wasm32, b"\0asm"), (Target::X86_64, b"\x7fELF")] {
        let obj = unit.object("addTwo", 1, target).unwrap();
        let image = unit.link("addTwo", 1, target).unwrap();
        assert!(obj.starts_with(magic) && image.starts_with(magic));
        assert_ne!(image, obj);
        assert_eq!(obj, unit.object("addTwo", 1, target).unwrap());
        assert_eq!(image, unit.link("addTwo", 1, target).unwrap());
    }
}

#[test]
fn introductory_signal_and_nullary_families() {
    let mut c = Compiler::new();
    c.add_unit(
        "signal",
        include_bytes!("../../book/src/examples/signal-value.sigmal"),
    )
    .unwrap();
    assert_eq!(
        c.check(b"^ .signal { Idle => 0; Ready => 1; }")
            .unwrap()
            .as_nat(),
        Some(1)
    );
    check(r"S = #{ Ready; Idle; }; T = #{ Idle; Ready; }; x : S = T.Ready; x");
    check(include_str!(
        "../../book/src/examples/quoted-constructors.sigmal"
    ));
    check(r"E = #{}; \ (A : $ { 0 }) (e : E) -> A = ^ e {}");
    rejects(r"E = #{}; \ (e : E) -> E = { a = ^ e {}; a }");
    rejects("S = #{ Ready; Ready; }; S");
    rejects("S = #{ Ready; Idle; }; Ready");
    rejects("S = #{ False; True; }; x : .std.core.Bool = S.True; x");
    rejects("S = #{ unit; }; x : S = {}; x");
    assert_eq!(check("^ ({}) { unit => 7; }").as_nat(), Some(7));
}

#[test]
fn branch_checking_precedes_selection() {
    for arms in [
        "True => 0;",
        "True => 0; True => 1;",
        "True => 0; Maybe => 1;",
        "True => 0; False => missing;",
        "True => 0; False => Bool.True;",
        "True => Bool.True; False => 0;",
    ] {
        rejects(&format!("Bool = .std.core.Bool; ^ Bool.True {{ {arms} }}"));
    }
    let pick = r"&{ ... } = .std.core.prelude;
        Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => Nat; False => Bool; };";
    assert_eq!(
        check(&format!("{pick} x : Pick Bool.True = 7; x")).as_nat(),
        Some(7)
    );
    rejects(&format!("{pick} x : Pick Bool.False = 7; x"));
    let f = check(
        r"Bool = .std.core.Bool;
        read = \ (b : Bool) -> .machine.U32 = ^ b { False => 0; True => 42; };
        read Bool.True",
    );
    assert_eq!(f.as_u32(), Some(42));
}

#[test]
fn flat_arguments_and_parameters_share_one_source_frame() {
    let params = (0..48).map(|i| format!("(x{i} : A) ")).collect::<String>();
    let definition = format!(
        r"N = .std.core.Nat;
          last = \ (A : $ {{ 0 }}) {params} -> A = x47;
          f : \ (A : $ {{ 0 }}) -> {}A = last;",
        "A -> ".repeat(48)
    );
    let args = "1 ".repeat(47);
    for ty in ["N", "_"] {
        assert_eq!(
            check(&format!("{definition} f {ty} {args}42")).as_nat(),
            Some(42)
        );
        rejects(&format!("{definition} f {ty} {args}N"));
    }
    let bad = format!("{definition} f N {args}42");
    let extra = format!("{bad} 0");
    let err = Compiler::new().check(extra.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert_eq!(&extra[err.span], &bad[definition.len() + 1..]);
}

#[test]
fn arguments_nested_inside_one_another_still_consume_source_depth() {
    let nested = format!(
        r"N = .std.core.Nat; id = \ (x : N) -> N = x; {}42{}",
        "id (".repeat(36),
        ")".repeat(36)
    );
    let e = Compiler::new().check(nested.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Limit);
    assert!(e.message.contains("source checking depth"));
}

#[test]
fn deeply_nested_imports_share_the_source_depth_limit() {
    let mut c = Compiler::new();
    for i in 0..12 {
        let source = format!("{{ {{ {{ {{ .u{} }} }} }} }}", i + 1);
        c.add_unit(&format!("u{i}"), source.as_bytes()).unwrap();
    }
    assert_eq!(c.check(b".u0").unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn unsigned_comparison_agrees_with_specialization() {
    let source = include_str!("../../book/src/examples/compare-words.sigmal");
    let ir = check(source).llvm_ir("compare", 2).unwrap();
    assert!(ir.contains("icmp ult i32"));
    assert!(ir.contains("icmp eq i32"));
    assert_eq!(ir.matches("select i1").count(), 2);
    for x in [0_u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
        for y in [0_u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            let result = check(&format!("compare = {{ {source} }}; compare {x} {y}"));
            assert_eq!(
                result.as_u32(),
                Some(match x.cmp(&y) {
                    std::cmp::Ordering::Less => 0,
                    std::cmp::Ordering::Equal => 1,
                    std::cmp::Ordering::Greater => 2,
                })
            );
        }
    }
    let wrap = check("&{ ... } = .machine; ^ ltWord (wrapSub 0 1) 0 { True => 1; False => 0; }");
    assert_eq!(wrap.as_nat(), Some(0));
    assert!(check(".machine.ltWord").llvm_ir("lt", 2).is_err());
    rejects("r : .machine.U32 = .machine.ltWord 1 2; r");
    rejects(
        r"&{ ... } = .machine; \ (x : U32) -> U32 = ^ ltWord x 0 { True => 0; False => .std.core.Bool.True; }",
    );
    rejects("B = #{ False; True; }; r : B = .machine.eqWord 0 0; r");
}

#[test]
fn a_match_can_compute_the_next_boolean_scrutinee() {
    let src = r"&{ ... } = .machine;
        Bool = .std.core.Bool;
        \ (x : U32) (y : U32) -> U32 = {
            le = ^ ltWord x y { True => Bool.True; False => eqWord x y; };
            ^ le { True => x; False => y; }
        }";
    let ir = check(src).llvm_ir("minimum", 2).unwrap();
    assert_eq!(ir.matches("select i1").count(), 2);
    assert!(ir.contains("i1 true"));
    assert_eq!(
        check(&format!("min = {{ {src} }}; min 4294967295 1")).as_u32(),
        Some(1)
    );
}

#[test]
fn later_initializers_determine_earlier_field_types() {
    for source in [
        include_str!("../../book/src/examples/field-alias.sigmal"),
        include_str!("../../book/src/examples/crossing-argument.sigmal"),
        include_str!("../../book/src/examples/named-argument.sigmal"),
        include_str!("../../book/src/examples/empty-arguments.sigmal"),
        include_str!("../../book/src/examples/nested-argument.sigmal"),
        include_str!("../../book/src/examples/forward-initializer.sigmal"),
    ] {
        check(source);
    }
    let choose = r"&{ U32; } = .machine;
        choose = \ (x : U32) -> $ { 0 } = U32;
        R = &{ A : $ { 0 }; x : A; };";
    let unit = check(include_str!("../../book/src/examples/later-carrier.sigmal"));
    assert_eq!(unit.as_u32(), Some(7));
    assert!(unit.llvm_ir("seven", 0).unwrap().contains("ret i32 7"));
    rejects(&format!(
        "{choose} r : R = &{{ x = 7; A = choose missing; }}; r.x"
    ));
    rejects(&format!(
        "{choose} r : R = &{{ x = 7; A = choose {{}}; }}; r.x"
    ));
    rejects(&format!(
        "{choose} r : R = &{{ x = 7; A = choose x; x = 2; }}; r.x"
    ));
    rejects(&format!(
        "{choose} r : R = &{{ x = later; A = U32; }}; later = 7; r.x"
    ));
}

#[test]
fn later_calls_can_compute_the_domain_of_an_empty_record_argument() {
    let prefix = r"g = \ (A : $ { 0 }) -> $ { 0 } = A;
        f = \ (A : $ { 0 }) (x : A) -> $ { 0 } = A;
        fromBox = \ (box : &{ A : $ { 0 }; }) (x : box.A) -> $ { 0 } = box.A;";
    for fields in [
        "r : &{ T : $ { 0 }; i : T; U : $ { 0 }; V : $ { 0 }; } =
            &{ U = &{}; i = &{}; V = g U; T = f V i; };",
        "r : &{ T : $ { 0 }; i : T; U : &{ A : $ { 0 }; }; V : $ { 0 }; } =
            &{ U = &{ A = &{}; }; i = &{}; V = U.A; T = f V i; };",
        "r : &{ T : $ { 0 }; i : T; } =
            &{ i = &{}; T = fromBox &{ A = &{}; } i; };",
    ] {
        let src = format!("{prefix} {fields} x : &{{}} = r.i; x");
        check(&src);
        rejects(&src.replace("i = &{}", "i = $ { 0 }"));
        rejects(
            &src.replace("U = &{}", "U = .std.core.Nat")
                .replace("A = &{}", "A = .std.core.Nat"),
        );
    }
}

#[test]
fn later_fields_do_not_extend_lexical_scope_backwards() {
    let src = r"&{ Nat; } = .std.core.prelude;
        A = 3;
        r : &{ A : $ { 0 }; x : A; } = &{ x = A; A = Nat; };
        r.x";
    assert_eq!(check(src).as_nat(), Some(3));
    rejects(
        r"&{ Nat; } = .std.core.prelude;
        r : &{ A : $ { 0 }; x : A; } = &{ x = A; A = Nat; }; r.x",
    );
    rejects(
        r"&{ Nat; } = .std.core.prelude;
        earlier = Nat;
        r : &{ A : $ { 0 }; earlier : Nat; x : A; } = &{
            earlier = 3; x = 7; A = earlier;
        }; r.x",
    );
}

#[test]
fn a_hint_cannot_hide_a_domain_error_or_capture_a_name() {
    check(&format!(
        "Output = 7; {}",
        include_str!("../../book/src/examples/field-alias.sigmal")
    ));
    let src = r"&{ Nat; } = .std.core.prelude;
        g = \ (_ : Nat) (_ : .machine.U32) -> $ { 0 } = Nat;
        r : &{ A : $ { 0 }; n : A; } = &{ n = 7; A = g n n; };
        r.n";
    rejects(src);
    let outer = r"&{ Nat; } = .std.core.prelude;
        U = Nat;
        r : &{ U : $ { 0 }; V : $ { 0 }; x : V; } = &{ x = 7; V = U; U = &{}; };
        r.x";
    assert_eq!(check(outer).as_nat(), Some(7));
    let blocked = r"&{ Nat; } = .std.core.prelude;
        kindOf = \ (_ : Nat) -> $ { 0 } = Nat;
        r : &{ A : $ { 0 }; kindOf : A; } = &{ kindOf = 7; A = kindOf 7; }; r";
    assert!(Compiler::new().check(blocked.as_bytes()).is_err());
}

#[test]
fn a_selector_checks_its_argument_before_computing_the_field_type() {
    let src = r"&{ ... } = .machine;
        pick = \ (x : U32) -> $ { 0 } = ^ eqWord x 7 { True => U32; False => .std.core.Nat; };
        r : &{ A : $ { 0 }; x : A; } = &{ x = 7; A = pick x; };
        r.x";
    assert_eq!(check(src).as_u32(), Some(7));
    rejects(&src.replace("x = 7;", "x = 8;"));
    rejects(&src.replace("x = 7;", "x = 4294967296;"));
    rejects(&src.replace("pick x;", "pick missing;"));
    let add = include_str!("../../book/src/examples/inspected-field.sigmal");
    assert_eq!(check(&format!("{{ {add} }} 40")).as_u32(), Some(42));
    assert_eq!(
        check(add).llvm_ir("addTwo", 1).unwrap(),
        Compiler::new()
            .check(ADD_TWO)
            .unwrap()
            .llvm_ir("addTwo", 1)
            .unwrap()
    );
    rejects(&add.replace("amount = 1", "amount = 2"));
}

#[test]
fn a_selector_can_return_a_type_inside_a_record() {
    let src = r"&{ U32; eqWord; } = .machine;
        Meta = &{ T : $ { 0 }; };
        pick = \ (v : U32) -> Meta = &{
            T = ^ eqWord v 7 { True => U32; False => .std.core.Nat; };
        };
        r : &{ info : Meta; x : info.T; } = &{ x = 7; info = pick x; };
        r.x";
    assert_eq!(check(src).as_u32(), Some(7));
    rejects(&src.replace("x = 7", "x = 8"));
    let constant = src.replace(
        "^ eqWord v 7 { True => U32; False => .std.core.Nat; }",
        "U32",
    );
    assert_eq!(check(&constant).as_u32(), Some(7));
}

#[test]
fn a_selector_argument_can_project_from_a_delayed_record() {
    let src = r"U32 = .machine.U32;
        Cell = &{ n : U32; };
        pick = \ (_ : U32) -> $ { 0 } = Cell;
        r : &{ A : $ { 0 }; x : A; } = &{ x = &{ n = 7; }; A = pick x.n; };
        r.x.n";
    assert_eq!(check(src).as_u32(), Some(7));
    rejects(&src.replace("pick x.n", "pick x.missing"));
    rejects(&src.replace("(_ : U32)", "(_ : .std.core.Nat)"));
    let branded = src.replace("Cell = &{", "Cell = &@{} {");
    assert_eq!(check(&branded).as_u32(), Some(7));
    rejects(&branded.replace("pick x.n", "pick x.missing"));
}

#[test]
fn selector_constraints_reach_aliases_blocks_and_nested_calls() {
    let src = r"&{ U8; eqWord8; } = .machine;
        Nat = .std.core.Nat;
        pass = \ (b : U8) -> U8 = b;
        pick = \ (v : U8) -> $ { 0 } = ^ eqWord8 v 7 { True => U8; False => Nat; };
        x = 1000;
        r : &{ A : $ { 0 }; x : A; y : A; } = &{
            x = 7; y = x; A = pick (pass (pass y));
        }; r.y";
    for expr in [
        "7",
        "{ 7 }",
        "{ k : U8 = 7; k }",
        "pass 7",
        "^ .std.core.Bool.True { True => 7; False => 8; }",
    ] {
        let program = src.replace("x = 7;", &format!("x = {expr};"));
        assert_eq!(check(&program).as_u8(), Some(7), "{expr}");
        rejects(&program.replace("v 7", "v 6"));
    }
    rejects(&src.replace("x = 7;", "x = 256;"));
    rejects(&src.replace("x = 7;", "x = y;"));
}

#[test]
fn delayed_literals_keep_their_source_depth() {
    let program = |depth| {
        format!(
            r"U = .machine.U32;
        Row = &{{ n : U; }};
        select = \ (_ : Row) -> $ {{ 0 }} = Row;
        r : &{{ A : $ {{ 0 }}; x : A; }} = &{{
            x = {} &{{ n = {}7{}; }} {};
            A = select x;
        }};
        r.x.n",
            "{ ".repeat(depth),
            "{ ".repeat(depth),
            " }".repeat(depth),
            " }".repeat(depth)
        )
    };
    assert_eq!(check(&program(4)).as_u32(), Some(7));
    let err = Compiler::new().check(program(17).as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    assert!(err.message.contains("source checking depth"));
}

#[test]
fn nested_reordered_literals_share_the_checking_budget() {
    let mut ty = String::from("&{}");
    let mut value = String::from("&{}");
    for _ in 0..16 {
        ty = format!("&{{ A : $ {{ 0 }}; x : A; r : {ty}; }}");
        value = format!("&{{ x = 7; A = Nat; r = {value}; }}");
    }
    let program = format!("Nat = .std.core.Nat; r : {ty} = {value}; r");
    let mut c = Compiler::new();
    c.limits.steps = 20_000;
    c.check(program.as_bytes()).unwrap();
    c.limits.steps = 100;
    assert_eq!(
        c.check(program.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn emitted_selects_use_the_checked_match_motives() {
    let src = r"&{ ... } = .machine; Bool = .std.core.Bool;
        truth = \ (_ : Bool) -> $ { 0 } = Bool;
        word = \ (_ : Bool) -> $ { 0 } = U32;
        \ (x : U32) (y : U32) -> U32 = {
            le = ^ ltWord x y : truth { True => Bool.True; False => eqWord x y; };
            ^ le : word { True => x; False => y; }
        }";
    let plain = src.replace(" : truth {", " {").replace(" : word {", " {");
    assert_eq!(
        check(src).llvm_ir("minimum", 2).unwrap(),
        check(&plain).llvm_ir("minimum", 2).unwrap()
    );
    rejects(&src.replace("^ le : word", "^ le : truth"));
    rejects(&src.replace("x y : truth", "x y : word"));
}
