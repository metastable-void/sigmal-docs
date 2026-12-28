// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, source_definition_at};

#[test]
fn lexical_navigation_follows_the_same_written_scopes_as_checking() {
    let source = "x = 1; y = { x = x; x };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let inner = source.find("{ x =").unwrap() + 2;
    let initializer = source.find("x = x;").unwrap() + 4;
    let tail = source.rfind("; x }").unwrap() + 2;
    assert_eq!(
        source_definition_at(source, initializer).unwrap(),
        Some(0..1)
    );
    assert_eq!(
        source_definition_at(source, tail).unwrap(),
        Some(inner..inner + 1)
    );

    let source = "x = .std.core.Nat; y = { x = 2; n : .std.core.Nat = x; n }; x";
    Compiler::new().check(source.as_bytes()).unwrap();
    let inner = source.find("{ x =").unwrap() + 2;
    let inner_use = source.find("= x; n").unwrap() + 2;
    assert_eq!(
        source_definition_at(source, inner_use).unwrap(),
        Some(inner..inner + 1)
    );
    assert_eq!(
        source_definition_at(source, source.len() - 1).unwrap(),
        Some(0..1)
    );
    assert!(
        Compiler::new()
            .check(source.replace("x = 2", "x = .std.core.Bool").as_bytes())
            .is_err()
    );

    let source = r"A = 1; f = \ (A : $ { 0 }) (x : A) -> A = x;";
    Compiler::new().check(source.as_bytes()).unwrap();
    let parameter = source.find("(A :").unwrap() + 1;
    let domain_use = source.find("(x : A)").unwrap() + 5;
    assert_eq!(
        source_definition_at(source, domain_use).unwrap(),
        Some(parameter..parameter + 1)
    );
    assert!(
        Compiler::new()
            .check(source.replace("(A : $ { 0 })", "(B : $ { 0 })").as_bytes())
            .is_err()
    );

    let source =
        "a = .std.core.Nat; r : &{ a : .std.core.Nat; b : .std.core.Nat; } = &{ a = 2; b = a; };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("{ a =").unwrap() + 2;
    let use_at = source.find("b = a").unwrap() + 4;
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(field..field + 1)
    );
}

#[test]
fn unknown_binders_abstain_while_explicit_opens_keep_other_names() {
    let source = r#"x = 1; k = .std.core.TextSym "x"; y = { @{ k } = 2; x };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let use_at = source.rfind("; x }").unwrap() + 2;
    assert_eq!(source_definition_at(source, use_at).unwrap(), None);

    let source = "x = 1; y = 2; r = &{ x = 3; }; z = { &{ x; } = r; &{ a = x; b = y; } };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let open = source.find("&{ x; }").unwrap() + 3;
    let use_at = source.find("a = x").unwrap() + 4;
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(open..open + 1)
    );
    let other = source.find("b = y").unwrap() + 4;
    assert_eq!(source_definition_at(source, other).unwrap(), Some(7..8));

    let source = "x = 1; r = &{ x = 3; }; z = { &{ ... } = r; x };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let use_at = source.rfind("; x }").unwrap() + 2;
    assert_eq!(source_definition_at(source, use_at).unwrap(), None);
}

#[test]
fn constructor_and_open_binders_keep_their_written_sites() {
    let source = include_str!("../../book/src/examples/destructuring-bindings.sigmal");
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("On n = r").unwrap() + 3;
    let use_at = source.find("r; n }").unwrap() + 3;
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(field..field + 1)
    );

    let named = source.find("right = number;").unwrap() + 8;
    let use_at = source.find("Reading.On number").unwrap() + "Reading.On ".len();
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(named..named + 6)
    );
}

#[test]
fn recursive_self_references_follow_their_definition_without_using_an_outer_spelling() {
    let source = r"N = .std.core.Nat;
        count = 9;
        answer = {
            count = \ (n : N) -> N = ^ n { Zero => 0; S k => N.S (count k); };
            count 1
        };
        &{ outer = count; inner = answer; }";
    Compiler::new().check(source.as_bytes()).unwrap();
    let definition = source.find("count = \\").unwrap();
    let recursive = source.find("count k").unwrap();
    assert_eq!(
        source_definition_at(source, recursive).unwrap(),
        Some(definition..definition + 5)
    );

    let call = source.rfind("count 1").unwrap();
    assert_eq!(
        source_definition_at(source, call).unwrap(),
        Some(definition..definition + 5)
    );
    let outer = source.find("outer = count").unwrap() + 8;
    let outer_definition = source.find("count = 9").unwrap();
    assert_eq!(
        source_definition_at(source, outer).unwrap(),
        Some(outer_definition..outer_definition + 5)
    );

    let source = r"N = .std.core.Nat;
        count = \ (k : N) -> (N -> N) = \ (n : N) -> N = ^ n {
            Zero => k; S i => count k i;
        };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let definition = source.find("count =").unwrap();
    let recursive = source.find("count k i").unwrap();
    assert_eq!(
        source_definition_at(source, recursive).unwrap(),
        Some(definition..definition + 5)
    );

    let ascribed = source
        .replace("= \\ (n : N) -> N = ^ n {", "= ((\\ (n : N) -> N = ^ n {")
        .replace("};", "}) : N -> N);");
    assert!(ascribed.contains("}) : N -> N);"));
    Compiler::new().check(ascribed.as_bytes()).unwrap();
    let recursive = ascribed.find("count k i").unwrap();
    assert_eq!(
        source_definition_at(&ascribed, recursive).unwrap(),
        Some(definition..definition + 5)
    );

    let source = r"N = .std.core.Nat;
        count = (\ (n : N) -> N = ^ n { Zero => 0; S k => N.S (count k); }) : N -> N;";
    Compiler::new().check(source.as_bytes()).unwrap();
    let definition = source.find("count =").unwrap();
    let recursive = source.find("count k").unwrap();
    assert_eq!(
        source_definition_at(source, recursive).unwrap(),
        Some(definition..definition + 5)
    );

    let source = r#"N = .std.core.Nat; count = .std.core.TextSym "S";
        answer = { count = \ (n : N) -> N = ^ n {
            Zero => 0; @{ count } k => N.S (count k); }; count 1 };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let outer = source.find("count =").unwrap();
    let local = source.find("answer = { count =").unwrap() + "answer = { ".len();
    let arm_key = source.find("@{ count }").unwrap() + 3;
    let recursive = source.find("count k").unwrap();
    assert_eq!(
        source_definition_at(source, arm_key).unwrap(),
        Some(outer..outer + 5)
    );
    assert_eq!(
        source_definition_at(source, recursive).unwrap(),
        Some(local..local + 5)
    );

    let source = r#"N = .std.core.Nat;
        x = 9;
        k = .std.core.TextSym "x";
        answer = {
            @{ k } = \ (n : N) -> N = ^ n { Zero => 0; S m => N.S (x m); };
            x 1
        };
        answer"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let recursive = source.find("x m").unwrap();
    assert_eq!(source_definition_at(source, recursive).unwrap(), None);

    let source = r"N = .std.core.Nat;
        count = \ (count : N) -> N = ^ count { Zero => 0; S count => count; };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let parameter = source.find("(count :").unwrap() + 1;
    let arm = source.find("S count").unwrap() + 2;
    let use_at = source.rfind("=> count").unwrap() + 3;
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(arm..arm + 5)
    );
    let subject = source.find("^ count").unwrap() + 2;
    assert_eq!(
        source_definition_at(source, subject).unwrap(),
        Some(parameter..parameter + 5)
    );
}

#[test]
fn inductive_self_references_follow_their_constructor_scope() {
    let source = "List = #{ Nil; Cons (tail : List); }; List.Nil";
    Compiler::new().check(source.as_bytes()).unwrap();
    let self_use = source.find("tail : List").unwrap() + "tail : ".len();
    assert_eq!(source_definition_at(source, self_use).unwrap(), Some(0..4));

    let source = "List = #{ Nil; Cons (tail : List); } : $ { 0 }; List.Nil";
    Compiler::new().check(source.as_bytes()).unwrap();
    let self_use = source.find("tail : List").unwrap() + "tail : ".len();
    assert_eq!(source_definition_at(source, self_use).unwrap(), Some(0..4));

    let source = "Box = \\ (A : $ { 0 }) -> $ { 0 } = #{ Wrap : A -> Box A; };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let self_use = source.find("Box A").unwrap();
    assert_eq!(source_definition_at(source, self_use).unwrap(), Some(0..3));

    let source = r"Pair = \ (A : $ { 0 }) -> ($ { 0 } -> $ { 0 }) =
        ((\ (B : $ { 0 }) -> $ { 0 } = #{ More(rest : Pair A B); })
            : $ { 0 } -> $ { 0 });";
    Compiler::new().check(source.as_bytes()).unwrap();
    let self_use = source.find("Pair A B").unwrap();
    assert_eq!(source_definition_at(source, self_use).unwrap(), Some(0..4));

    let source =
        "Box = (\\ (A : $ { 0 }) -> $ { 0 } = #{ Wrap : A -> Box A; }) : $ { 0 } -> $ { 0 };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let self_use = source.find("Box A").unwrap();
    assert_eq!(source_definition_at(source, self_use).unwrap(), Some(0..3));

    let source = "T = \\ (T : $ { 0 }) -> $ { 0 } = #{ Wrap (item : T); };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let parameter = source.find("(T :").unwrap() + 1;
    let use_at = source.find("item : T").unwrap() + "item : ".len();
    assert_eq!(
        source_definition_at(source, use_at).unwrap(),
        Some(parameter..parameter + 1)
    );

    let source = r#"Tag = .std.core.TextSym "Only";
        value = { Tag = #@ @{ Tag } { @{ Tag } : Tag; }; Tag };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let identity = source.find("#@ @{ Tag }").unwrap() + "#@ @{ ".len();
    let label = source.find("{ @{ Tag }").unwrap() + "{ @{ ".len();
    let signature = source.find(": Tag;").unwrap() + 2;
    assert_eq!(source_definition_at(source, identity).unwrap(), Some(0..3));
    assert_eq!(source_definition_at(source, label).unwrap(), Some(0..3));
    let local = source.find("Tag = #@").unwrap();
    assert_eq!(
        source_definition_at(source, signature).unwrap(),
        Some(local..local + 3)
    );
}

#[test]
fn incomplete_tail_keeps_navigation_in_complete_definitions() {
    let source = "x = 1; y = x; unfinished = {";
    let use_at = source.find("y = x").unwrap() + 4;
    assert_eq!(source_definition_at(source, use_at).unwrap(), Some(0..1));
    assert_eq!(
        source_definition_at(source, source.len() - 1).unwrap(),
        None
    );
}

#[test]
fn record_projection_follows_a_written_literal_field() {
    let source = "r = &{ a = 1; b = 2; }; r.b";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("b = 2").unwrap();
    let projection = source.rfind(".b").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );

    let source = "(&{ a = 1; }).a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 1").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );
}

#[test]
fn record_projection_follows_a_block_result_literal() {
    let source = "r = { x = 1; &{ a = x; } }; s = r; s.a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = x").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );

    let source = "({ x = 1; &{ a = x; } }).a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = x").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );
}

#[test]
fn record_projection_abstains_when_syntax_does_not_identify_the_field() {
    let source = "b = 0; r = &{ a = 1; }; r.b";
    let projection = source.rfind(".b").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);

    let cases = [
        r#"k = .std.core.TextSym "z"; r = &{ @{ k } = 1; a = 2; }; r.a"#,
        "r = &{ a = 1; }; f = \\ (r : &{ a : .std.core.Nat; }) -> .std.core.Nat = r.a;",
        "r = &{ a = 1; }; s = &{ r = &{ a = 2; }; }; x = { &{ ... } = s; r.a } ;",
        "R = &{ a : .std.core.Nat; }; R.a",
        "r = &{ a = 1; a = 2; }; r.a",
    ];
    for source in cases {
        let projection = source.rfind(".a").unwrap() + 1;
        assert_eq!(
            source_definition_at(source, projection).unwrap(),
            None,
            "{source}"
        );
    }
}

#[test]
fn record_alias_keeps_the_literal_selected_at_its_definition() {
    let source = "r = &{ a = 1; }; s = r; t = s; x = { r = &{ a = 2; }; t.a };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 1").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );

    let source = "r = &{ a = 1; }; s = (r : &{ a : .std.core.Nat; }); s.a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 1").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );

    let source = "r = &{ a = 1; }; s = r; (s : &{ a : .std.core.Nat; }).a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 1").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );
}

#[test]
fn record_alias_abstains_when_its_source_is_not_a_written_literal() {
    let source =
        "r = &{ a = 1; }; f = \\ (r : &{ a : .std.core.Nat; }) -> .std.core.Nat = { s = r; s.a };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);

    let source = "s = &{ a = 0; }; r = { s = &{ a = 1; }; s }; r.a";
    Compiler::new().check(source.as_bytes()).unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);

    let source =
        r#"r = &{ a = 1; }; k = .std.core.TextSym "r"; x = { @{ k } = &{ a = 2; }; s = r; s.a };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);

    let source =
        r#"r = &{ a = 1; }; s = r; k = .std.core.TextSym "s"; x = { @{ k } = &{ a = 2; }; s.a };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);
}

#[test]
fn earlier_record_fields_supply_literal_aliases_in_later_initializers() {
    let source = "r = &{ a = 1; }; value = &{ r = &{ a = 2; }; s = r; picked = s.a; };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 2").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );

    let source = r#"r = &{ a = 1; }; k = .std.core.TextSym "r";
        value = &{ @{ k } = &{ a = 2; }; picked = r.a; };"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(source_definition_at(source, projection).unwrap(), None);

    let source = "v : &{ s : &{ a : .std.core.Nat; }; r : &{ a : .std.core.Nat; }; picked : .std.core.Nat; } = &{ r = &{ a = 2; }; s = r; picked = s.a; };";
    Compiler::new().check(source.as_bytes()).unwrap();
    let field = source.find("a = 2").unwrap();
    let projection = source.rfind(".a").unwrap() + 1;
    assert_eq!(
        source_definition_at(source, projection).unwrap(),
        Some(field..field + 1)
    );
}
