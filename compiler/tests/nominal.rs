// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

fn check(src: &str) -> sigmal::Checked {
    Compiler::new()
        .check(src.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str) {
    let e = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{e}\n{src}");
}

const PRELUDE: &str = "&{ ... } = .std.core.prelude;";

#[test]
fn the_written_wrapper_and_record_sugar_convert() {
    let src = include_str!("../../book/src/examples/nominal-wrap.sigmal");
    let program = format!("{PRELUDE} {src}");
    for (key, value) in [("first", 7), ("second", 11)] {
        assert_eq!(
            check(&format!("({{ {program} }}).{key}")).as_nat(),
            Some(value)
        );
    }
    reject(&program.replace("Wrap : R ->", "wrap : R ->"));
    reject(&program.replace("\"Item\"", "\"item\""));
    reject(&program.replace("Wrap : R ->", "Wrap : &{ Wrap : Nat; } ->"));
    reject(&program.replace(
        "make (&{ Wrap = 11; })",
        "({ r : Row = &{ Wrap = 11; }; r })",
    ));

    let header = program.split("created :").next().unwrap();
    assert_eq!(
        check(&format!("{header} t : Manual = &{{ Wrap = 9; }}; t.Wrap")).as_nat(),
        Some(9)
    );
    reject(&format!(
        r#"{header} \ (P : $ {{ 0 }}) -> RecordBox (TextSym "Item") P = &{{ Wrap = 0; }}"#
    ));
    reject(&format!(
        "{header} bad : $ {{ 1 }} = &@ Item {{ Wrap : Nat; }}; bad"
    ));
}

#[test]
fn selected_fields_project_out_of_one_dependent_payload() {
    let src = r"Nat = .std.core.Nat;
        Package = &@{} { Carrier : $ { 0 }; item : Carrier; };
        carrier = \ (p : Package) -> $ { 0 } = p.Carrier;
        selected = \ (p : Package) -> carrier p = { &{ item = x; } = p; x };
        opened = \ (p : Package) -> p.Carrier = { &{ ... } = p; item };
        matched = \ (p : Package) -> carrier p = ^ p : carrier { Wrap r => r.item; };
        matchedCarrier = \ (p : Package) -> $ { 0 } = { Wrap r = p; r.Carrier };
        readAtMatched = \ (p : Package) -> matchedCarrier p = ^ p : matchedCarrier { Wrap r => r.item; };
        p : Package = &{ Carrier = Nat; item = 7; };";
    for f in ["selected", "opened", "matched", "readAtMatched"] {
        assert_eq!(check(&format!("{src} {f} p")).as_nat(), Some(7));
    }
    reject(&src.replace(
        "^ p : carrier { Wrap r => r.item; }",
        "{ Wrap r = p; r.item }",
    ));
    reject(&src.replace("^ p : matchedCarrier { Wrap r => r.item; }", "selected p"));
}

#[test]
fn fresh_sites_follow_the_introduction_not_its_uses() {
    let sites = include_str!("../../book/src/examples/nominal-sites.sigmal");
    let src = format!(
        "{PRELUDE} t = {{ {sites} }}.shared;
        x : t.first = &{{ value = 7; }}; y : t.second = x; y.value"
    );
    assert_eq!(check(&src).as_nat(), Some(7));
    reject(&src.replace(".shared", ".separate"));
    let src = format!(
        r"{PRELUDE}
        get = \ (_ : Nat) -> Sym = {{ k : Sym = (@{{}}); k }};
        X = &@ @{{ get 0 }} {{}}; Y = &@ @{{ get 1 }} {{}};
        x : X = &{{}}; y : Y = x; y"
    );
    check(&src);
    reject(&src.replace("@{ get 1 }", "@{}"));
    reject(&src.replace("@{ get 1 }", "{}"));
    for bad in [
        "@{}",
        "_ = @{};",
        "x = &{ k = @{}; }; x",
        "k : .std.core.Nat = @{}; k",
        "x = &@ Tag { n = 3; }; x",
        "&@ x",
        "#@{}",
        "&@ @{ 3 } {}",
    ] {
        reject(bad);
    }
}

#[test]
fn computed_labels_can_introduce_distinct_local_sites() {
    let compiler = Compiler::new();
    compiler
        .check(b"r = &{ @{ { s = @{}; s } } = 7; @{ { s = @{}; s } } = 9; }; r")
        .unwrap();
    compiler.check(b"s = @{}; r = &{ @{ s } = 7; }; r").unwrap();
    for duplicate in [
        "s = @{}; r = &{ @{ s } = 7; @{ s } = 9; }; r",
        "r = { s = @{}; &{ @{ s } = 7; @{ s } = 9; } }; r",
        "get = \\ (_ : .std.core.Nat) -> .std.core.Sym = { s = @{}; s }; r = &{ @{ get 0 } = 7; @{ get 1 } = 9; }; r",
    ] {
        let error = compiler.check(duplicate.as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(error.message.contains("duplicate record key"), "{error:?}");
    }
}

#[test]
fn the_same_exported_site_survives_aliases_but_not_a_second_unit() {
    let mut c = Compiler::new();
    let producer = b"k = @{}; T = &@ @{ k } {}; x : T = &{}; &{ k = k; T = T; x = x; }";
    for key in ["a", "b"] {
        c.add_unit(key, producer).unwrap();
    }
    c.add_unit("again", b".a").unwrap();
    c.add_unit("rewritten", b"&@ @{ .again.k } {}").unwrap();
    c.check(b"x : .rewritten = .a.x; y : .again.T = x; y")
        .unwrap();
    assert_eq!(
        c.check(b"x : .rewritten = .b.x; x").unwrap_err().kind,
        ErrorKind::Invalid
    );
    c.add_unit("status", b"#@{} { Ready; }").unwrap();
    c.check(b"S = .status; ready : S = S.Ready; ready").unwrap();
}

#[test]
fn an_imported_generic_site_keeps_its_identity_across_specializations() {
    let producer = br#"&{ Sym; } = .std.core.prelude;
        get = \ (K : Sym) -> Sym = { r = &{ token = { k = K; s = @{}; s }; }; r.token };
        &{ get = get; }"#;
    let mut c = Compiler::new();
    c.add_unit("producer", producer).unwrap();
    c.add_unit("alias", b".producer").unwrap();
    c.add_unit("copy", producer).unwrap();
    for unit in ["producer", "alias"] {
        let source = format!(
            r#"&{{ Sym; TextSym; }} = .std.core.prelude;
            a = .producer.get (TextSym "a"); b = .{unit}.get (TextSym "b");
            x : &@ @{{ a }} {{}} = &{{}}; y : &@ @{{ b }} {{}} = x; y"#
        );
        c.check(source.as_bytes()).unwrap();
    }
    let duplicate = br#"TextSym = .std.core.TextSym;
        get = .producer.get;
        &{ @{ get (TextSym "a") } = 1; @{ get (TextSym "b") } = 2; }"#;
    assert!(
        c.check(duplicate)
            .unwrap_err()
            .message
            .contains("duplicate record key")
    );
    c.check(
        br#"TextSym = .std.core.TextSym;
        &{ @{ .producer.get (TextSym "a") } = 1;
           @{ .copy.get (TextSym "b") } = 2; }"#,
    )
    .unwrap();
    let distinct = r#"TextSym = .std.core.TextSym;
        a = .producer.get (TextSym "a"); b = .copy.get (TextSym "b");
        x : &@ @{ a } {} = &{}; y : &@ @{ b } {} = x; y"#;
    c.check(distinct.replace(".producer.get", ".copy.get").as_bytes())
        .unwrap();
    let error = c.check(distinct.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(
        error
            .message
            .contains("expression does not have the expected type")
    );
}

#[test]
fn supplied_keys_are_ordinary_symbol_values() {
    let src = r#"
        &{ Nat; TextSym; } = .std.core.prelude;
        Tag = @{};
        Named = &@ Tag { v : Nat; };
        Local = &@ @{ Tag } { v : Nat; };
        n : Named = &{ v = 7; };
        same : &@ @{ TextSym "Tag" } { v : Nat; } = n;
        same.v"#;
    assert_eq!(check(src).as_nat(), Some(7));
    reject(&src.replace(r#"&@ @{ TextSym "Tag" } { v : Nat; }"#, "Local"));
    reject(&src.replace(r#"TextSym "Tag""#, r#"TextSym "tag""#));
    reject(&src.replace(r#"TextSym "Tag""#, r#".std.core.BytesSym b"Tag""#));
    assert_eq!(
        check(&src.replace("Named = &@ Tag", "Named = &@ `Tag`")).as_nat(),
        Some(7)
    );
    reject("X = &@{} {}; Y = &@{} {}; x : X = &{}; y : Y = x; y");
    reject("X = #@{} { A; }; Y = #@{} { A; }; y : Y = X.A; y");
}

#[test]
fn enumeration_parameters_indices_and_recursive_calls_keep_the_brand() {
    let src = r"Nat = .std.core.Nat;
        Box = \ (A : $ { 0 }) -> $ { 0 } = #@{} { Wrap : A -> Box A; };
        unbox = \ (b : Box Nat) -> Nat = ^ b { Wrap x => x; };
        unbox (Box.Wrap Nat 7)";
    assert_eq!(check(src).as_nat(), Some(7));
    let mut c = Compiler::new();
    let vector =
        include_str!("../../book/src/examples/vector-family.sigmal").replace("#{", "#@ Vector {");
    c.add_unit("vector", vector.as_bytes()).unwrap();
    c.add_unit(
        "map",
        include_bytes!("../../book/src/examples/vector-map.sigmal"),
    )
    .unwrap();
    let call = b"N = .std.core.Nat; V = .vector; xs = V.Cons N 0 41 (V.Nil N);
        ^ .map N N N.S 1 xs { Nil => 0; Cons _ x _ => x; }";
    assert_eq!(c.check(call).unwrap().as_nat(), Some(42));
    let captured = r"&{ Nat; Bool; } = .std.core.prelude;
        f = \ (A : $ { 0 }) -> $ { 0 } = { X = #@{} { K(x : A); }; X };
        one : f Nat = (f Nat).K 1; same : f Nat = one; same";
    check(captured);
    reject(&captured.replace("same : f Nat", "same : f Bool"));
}

#[test]
fn nominal_sites_in_shared_annotations_and_rechecked_signatures() {
    let src = r"Nat = .std.core.Nat;
        f = \ (n : Nat) (x : &@{} { a : Nat; }) -> Nat = x.a; f 0 (&{ a = 7; })";
    assert_eq!(check(src).as_nat(), Some(7));
    let indexed = r"N = .std.core.Nat;
        I = \ (n : N) -> $ { 0 } = #@{} { Z : &@{} {} -> I 0; };
        ^ I.Z (&{}) { Z _ => 7; }";
    assert_eq!(check(indexed).as_nat(), Some(7));
}

#[test]
fn book_examples_compute_with_ordinary_constructors() {
    let src = include_str!("../../book/src/examples/standard-identities.sigmal");
    for key in ["projected", "matched"] {
        assert_eq!(check(&format!("{{ {src} }}.{key}")).as_nat(), Some(7));
    }
    check(include_str!(
        "../../book/src/examples/bool-unit-profile.sigmal"
    ));
    let nat = include_str!("../../book/src/examples/nat-profile.sigmal");
    check(nat);
    reject(&nat.replace("Nat.S Alias.Zero", "Nat.S Copy.Zero"));
}

#[test]
fn a_generic_complex_number_uses_the_supplied_operations() {
    let mut c = Compiler::new();
    c.add_unit(
        "Add",
        include_bytes!("../../book/src/examples/add-dictionary.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "complex",
        include_bytes!("../../book/src/examples/complex-arithmetic.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "real",
        include_bytes!("../../book/src/examples/complex-real.sigmal"),
    )
    .unwrap();

    let ir = c
        .check(b".real")
        .unwrap()
        .llvm_ir("complexReal", 4)
        .unwrap();
    assert_eq!(ir.matches("mul i32").count(), 2);
    assert_eq!(ir.matches("sub i32").count(), 1);
    for (args, expected) in [
        ("7 2 8 7", 42),
        ("1 2 3 4", u32::MAX - 4),
        ("4294967295 2147483648 2 1", 2147483646),
    ] {
        assert_eq!(
            c.check(format!(".real {args}").as_bytes())
                .unwrap()
                .as_u32(),
            Some(expected)
        );
    }

    let src = r"&{ U32; wrapAdd; wrapSub; } = .machine;
        scalar : .Add 0 U32 = &{ add = wrapAdd; };
        ops = .complex.liftAdd 0 U32 scalar;
        z = ops.add (&{ re = 37; im = 7; }) (&{ re = 5; im = 3; });
        z.re";
    assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(42));
    let subtract = src.replace("add = wrapAdd", "add = wrapSub");
    assert_eq!(c.check(subtract.as_bytes()).unwrap().as_u32(), Some(32));
}

#[test]
fn nominal_markers_in_name_and_operand_positions() {
    let src = include_str!("../../book/src/examples/marker-names.sigmal");
    for (key, expected) in [("direct", 7), ("first", 9), ("second", 11)] {
        assert_eq!(
            check(&format!("{{ {src} }}.{key}")).as_nat(),
            Some(expected)
        );
    }
    let shadowed = src.replace("#@ = identity;", "#@ = `&@`;");
    assert_eq!(check(&format!("{{ {shadowed} }}.second")).as_nat(), Some(9));
    reject(&src.replace("`&@` 7", "&@ 7"));
    check("N = .std.core.Nat; &@@ = \\ (x : N) -> N = x; &@@ 3");
}

#[test]
fn a_nominal_enum_and_its_full_structural_expansion_agree() {
    let src = r"&{ ... } = .std.core.prelude;
        Box = \ (A : $ { 0 }) -> $ { 0 } = #@ Item { Wrap : A -> Box A; };
        Row = &{ n : Nat; };
        Id = &@ Item { n : Nat; };
        x : Box Row = &{ n = 42; };
        y : Id = x;
        z : Box Row = Id.Wrap (&{ n = y.n; });
        z.n";
    assert_eq!(check(src).as_nat(), Some(42));
    reject(&src.replace("Id = &@ Item", "Id = &@ Other"));
    reject(&src.replace("Id = &@ Item { n : Nat", "Id = &@ Item { n : Bool"));
    let reused = r"&{ ... } = .std.core.prelude;
        k = @{};
        X = #@ @{ k } { A; B(x : Nat); };
        Y = #@ @{ k } { B(x : Nat); A; };
        y : Y = X.B 7; ^ y { A => 0; B n => n; }";
    assert_eq!(check(reused).as_nat(), Some(7));
    reject(&reused.replace("Y = #@ @{ k }", "Y = #@ k"));
    let shadowed = r"Sym = .std.core.Sym; k = @{}; j = @{};
        X = \ (k : Sym) -> $ { 0 } = #@ @{ k } { A; };
        Raw = \ (brand : Sym) (tag : Sym) -> $ { 0 } = #{ A; };
        x : Raw j j = X.A j; x";
    check(shadowed);
    reject(&shadowed.replace("Raw j j", "Raw k j"));
    reject(&shadowed.replace("Raw j j", "Raw j k"));
}

#[test]
fn a_pure_field_can_have_two_distinct_local_names() {
    let src = r"Package = &@{} { A : $ { 0 }; item : A; };
        choose = \ (p : Package) -> p.A = {
            &{ item = first; item = _; item = second; } = p;
            also : p.A = first;
            second
        };
        choose (&{ A = .std.core.Nat; item = 7; })";
    for declaration in ["&@{}", "&"] {
        let program = src.replace("&@{}", declaration);
        assert_eq!(check(&program).as_nat(), Some(7));
        let duplicate = program.replace("item = _", "A = first");
        let e = Compiler::new().check(duplicate.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid);
        assert!(e.message.contains("duplicate definition"));
        assert_eq!(&duplicate[e.span.clone()], "first");
        assert_eq!(e.span.start, duplicate.find("A = first").unwrap() + 4);
        reject(&program.replace("item = _", "missing = _"));
    }
}

#[test]
fn wildcard_opens_even_reserved_looking_names_from_a_call() {
    let src = r"Nat = .std.core.Nat;
        Packet = \ (A : $ { 0 }) -> $ { 0 } = &@{} { _ : A; `` : A; };
        make = \ (n : Nat) -> Packet Nat = &{ _ = n; `` = 42; };
        &{ ... } = make 7;
        `_`";
    assert_eq!(check(src).as_nat(), Some(7));
    assert_eq!(check(&src.replace("`_`", "``")).as_nat(), Some(42));
    reject(&src.replace("&{ ... }", "`_` = 3; &{ ... }"));
    reject(&src.replace("&{ ... }", "&{ _; }"));
}

#[test]
fn a_wrapper_preserves_the_payload_and_result_universes() {
    let src = r#"&{ ... } = .std.core.prelude;
        W = \ (k : Sym) (P : $ { 1 }) -> $ { 1 } = #{ Wrap : P -> W k P; };
        R = &{ n : Nat; T : $ { 0 }; };
        Id = &@ Item { n : Nat; T : $ { 0 }; };
        x : Id = &{ n = 7; T = Nat; };
        y : W (TextSym "Item") R = x;
        y.n"#;
    assert_eq!(check(src).as_nat(), Some(7));
    let higher = src.replace("-> $ { 1 }", "-> $ { 2 }");
    let error = Compiler::new().check(higher.as_bytes()).unwrap_err();
    assert_eq!(&higher[error.span], "x");
    assert!(error.message.contains("expected type"));
}

#[test]
fn reordering_fields_preserves_the_level_of_a_branded_payload() {
    check(
        r"Nat = .std.core.Nat;
        \ (u : Nat) (v : Nat) (A : $ { u }) (B : $ { v })
          (x : &@ Pair { left : A; right : B; }) -> &@ Pair { right : B; left : A; } = x",
    );
    check(
        r"Nat = .std.core.Nat;
        \ (f : Nat -> Nat) (g : Nat -> Nat)
          (x : &@ Pair { i : Nat; A : $ { f i }; B : $ { g i }; }) ->
               &@ Pair { i : Nat; B : $ { g i }; A : $ { f i }; } = x",
    );

    let src = include_str!("../../book/src/examples/grid-level.sigmal");
    let (producer, client) = src.split_once("byRow =").unwrap();
    let mut compiler = Compiler::new();
    compiler
        .add_unit("pass", format!("{producer}forward").as_bytes())
        .unwrap();
    let imported = format!(
        "Nat = .std.core.Nat; &{{ U32; wrapAdd; }} = .machine; forward = .pass; byRow ={client}"
    );
    let direct = check(".machine.wrapAdd 2").llvm_ir("f", 1).unwrap();
    for src in [src, &imported] {
        let f = compiler.check(src.as_bytes()).unwrap();
        assert_eq!(f.llvm_ir("f", 1).unwrap(), direct);
        for (arg, expected) in [(40, 42), (u32::MAX, 1)] {
            let call = format!("({{ {src} }}) {arg}");
            assert_eq!(
                compiler.check(call.as_bytes()).unwrap().as_u32(),
                Some(expected)
            );
        }
    }
    // A pairing of the level binders never permutes the arguments in a field type.
    reject(&src.replacen("level row column", "level column row", 1));
    reject(&src.replacen("level row column", "level row row", 1));
    reject(&src.replacen("&@ Grid", "&@ Other", 1));
    reject(&src.replace("row = 0", "row = 1"));
    reject(&src.replace("column = 1", "column = 1; other = 0"));
}

#[test]
fn the_carrier_and_element_of_a_wide_table_do_not_need_every_permutation() {
    // The two body levels differ by one successor. Even 7! unsuccessful
    // comparisons would use up the default checking budget.
    let args: Vec<_> = (0..30).map(|i| format!("i{i}")).collect();
    let domain = "Nat -> ".repeat(args.len());
    let row = |keys: &[String]| {
        let fields = keys
            .iter()
            .map(|s| format!("{s} : Nat; "))
            .collect::<String>();
        format!(
            "&@ Table {{ {fields} T : $ {{ f {} }}; item : T; }}",
            args.join(" ")
        )
    };
    let mut reversed = args.clone();
    reversed.reverse();
    let src = format!(
        r"Nat = .std.core.Nat; \ (f : {domain}Nat) (x : {}) -> {} = x",
        row(&args),
        row(&reversed)
    );
    // An intermediate copy of the whole telescope per selector also
    // exhausted the 8 MiB test heap. Keep room for both rows and the call.
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 8_192;
    compiler.limits.steps = 100_000;
    compiler.check(src.as_bytes()).unwrap();
    let call = format!("f {}", args.join(" "));
    let conditional = src.replace(&call, &format!("^ i0 {{ Zero => 5; S _ => {call}; }}"));
    compiler.check(conditional.as_bytes()).unwrap();
    let projected = src
        .replace("(f : ", "(p : &{ level : ")
        .replace("Nat) (x :", "Nat; }) (x :")
        .replace(&call, &format!("p.level {}", args.join(" ")));
    compiler.check(projected.as_bytes()).unwrap();
    for wrong in [
        src.replacen("f i0 i1", "f i1 i0", 1),
        conditional.replacen("Zero => 5", "Zero => 6", 1),
        conditional.replacen("^ i0 ", "^ i1 ", 1),
        projected.replacen("level i0 i1", "level i1 i0", 1),
        src.replace("f i0", "f (Nat.S i0)")
            .replacen("(Nat.S i0)", "(Nat.S (Nat.S i0))", 1),
    ] {
        let error = compiler.check(wrong.as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid, "{error}");
    }
}

#[test]
fn independent_positions_can_have_two_different_lengths() {
    let mut fields = String::new();
    let mut arguments = String::new();
    let mut domains = String::new();
    for n in ["m", "n"] {
        for i in 0..15 {
            fields.push_str(&format!("{n}{i} : Fin {n}; "));
            arguments.push_str(&format!(" {n}{i}"));
            domains.push_str(&format!("Fin {n} -> "));
        }
    }
    let row = format!(
        "&@ Grid {{ {fields}Cell : $ {{ ^ flag m0 {{ True => 5; False => f{arguments}; }} }}; item : Cell; }}"
    );
    let src = format!(
        r"&{{ Nat; Bool; Fin; }} = .std.core;
        \ (m : Nat) (n : Nat) (f : {domains}Nat) (flag : Fin m -> Bool)
          (x : {row}) -> {row} = x"
    );
    check(&src);
    reject(&src.replacen("flag m0", "flag m1", 1));
    let other = domains.replacen("Fin n ->", "Fin m ->", 1);
    let unequal = src
        .replacen("(flag :", &format!("(g : {other}Nat) (flag :"), 1)
        .replacen("n0 : Fin n;", "n0 : Fin m;", 1)
        .replacen("False => f", "False => g", 1);
    reject(&unequal);
}

#[test]
fn an_empty_position_type_does_not_lower_a_constant_field_level() {
    let src = r"&{ Nat; Fin; } = .std.core;
        h = \ (i : Fin 0) -> Nat = 5;
        R : $ { 6 } = &{ i : Fin 0; Cell : $ { h i }; };
        R";
    check(src);
    reject(&src.replace("$ { 6 }", "$ { 0 }"));
    let stuck = src.replace("= 5;", "= ^ i {};");
    reject(&stuck);
    reject(&stuck.replace("$ { 6 }", "$ { 0 }"));
}

#[test]
fn specialization_can_remove_a_position_from_a_record_level() {
    let src = include_str!("../../book/src/examples/selector-level.sigmal");
    assert_eq!(check(src).as_nat(), Some(42));
    // The initializer happens to use n = 1. Its type must still work for
    // a record whose length is unknown, without assuming a position exists.
    reject(&src.replace("Cell : $ { g n }", "Cell : $ { 0 }"));

    let nested = src.replace(
        "(_ : Fin n) -> Nat = g n;",
        r"(i : Fin n) -> Nat = (\ (_ : Fin n) -> Nat = g n) i;",
    );
    assert_eq!(check(&nested).as_nat(), Some(42));
    let structural = src.replace("&@ Packet", "&");
    for source in [src, &structural] {
        let (producer, client) = source.split_once("\n\ng =").unwrap();
        let (header, body) = producer.split_once("forward = ").unwrap();
        let function = format!("{header}{}", body.trim_end_matches(';'));
        let claim = function.strip_suffix(" = r").unwrap();
        let mut compiler = Compiler::new();
        compiler.add_unit("forward", claim.as_bytes()).unwrap();
        compiler
            .add_evidence("forward", check(&function).into_proof_package().unwrap())
            .unwrap();
        let client = format!("{header}forward = .forward; g ={client}");
        assert_eq!(
            compiler.check(client.as_bytes()).unwrap().as_nat(),
            Some(42)
        );
    }
}

#[test]
fn specializing_a_domain_can_make_two_selectors_independent() {
    let src = r"Nat = .std.core.Nat;
        pass = \ (D : Nat -> $ { 0 }) (f : \ (i : Nat) -> D i -> Nat)
            (x : &@ Grid { z : Nat; a : D z; Cell : $ { f z a }; }) ->
                 &@ Grid { z : Nat; a : D z; Cell : $ { f z a }; } = x;
        \ (f : Nat -> Nat -> Nat)
            (x : &@ Grid { z : Nat; a : Nat; Cell : $ { f z a }; }) ->
                 &@ Grid { z : Nat; a : Nat; Cell : $ { f z a }; } =
            pass (\ (_ : Nat) -> $ { 0 } = Nat) f x";
    check(src);
    check(&src.replace(" z", " b").replace(" a", " y"));
    reject(&src.replacen("f z a", "f z z", 1));
}

#[test]
fn a_header_parameter_survives_even_when_no_field_uses_it() {
    let src = r"&{ Nat; Bool; } = .std.core.prelude;
        f = \ (A : $ { 0 }) -> $ { 0 } = #@{} { K; };
        x : f Nat = (f Nat).K; y : f Bool = x; y";
    let e = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(&src[e.span], "x");
    assert!(e.message.contains("expected type"));
    // The inner X has no parameters and captures nothing from its caller.
    check(&src.replace("= #@{} { K; };", "= { X = #@{} { K; }; X };"));
}

#[test]
fn closing_a_family_preserves_both_the_capture_and_the_brand() {
    let src = r#"&{ ... } = .std.core.prelude;
        make = \ (A : $ { 0 }) -> $ { 0 } = {
            Local = #@ Box { Wrap(x : A); }; Local
        };
        Raw = \ (B : $ { 0 }) (key : Sym) -> $ { 0 } = #{ Wrap(x : B); };
        box : Raw Nat (TextSym "Box") = (make Nat).Wrap 42;
        Wrap n = box; n"#;
    assert_eq!(check(src).as_nat(), Some(42));
    reject(&src.replace("Raw Nat", "Raw Bool"));
    reject(&src.replace("TextSym \"Box\"", "TextSym \"Other\""));
}

#[test]
fn an_indexed_enum_matches_a_family_with_a_leading_key_parameter() {
    let src = r#"&{ ... } = .std.core.prelude;
        D = \ (n : Nat) -> $ { 0 } = #@ Marker {
            Z : D 0;
            S : \ (k : Nat) -> D k -> D (Nat.S k);
        };
        W = \ (b : Sym) (n : Nat) -> $ { 0 } = #{
            S : \ (k : Nat) -> W b k -> W b (Nat.S k);
            Z : W b 0;
        };
        w = W (TextSym "Marker");
        t : w 1 = D.S 0 D.Z;
        ^ t { Z => 0; S k _ => Nat.S k; }"#;
    assert_eq!(check(src).as_nat(), Some(1));
    reject(&src.replace("W b (Nat.S k)", "W b k"));
    reject(&src.replace("TextSym \"Marker\"", "TextSym \"Other\""));
}

#[test]
fn changing_an_index_preserves_the_record_brand_and_field_choice() {
    let src = r"Nat = .std.core.Nat;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        Box = \ (T : $ { 0 }) -> $ { 0 } = &@{} { data : T; extra : T; };
        Copy = \ (T : $ { 0 }) -> $ { 0 } = &@{} { data : T; extra : T; };
        keep = \ (F : Nat -> $ { 0 }) (n : Nat) (m : Nat) (r : Box (F m)) (p : Eq Nat n m)
                 -> Box (F n) = ^ p { Refl => r; };
        read = \ (F : Nat -> $ { 0 }) (n : Nat) (m : Nat) (r : Box (F m)) (p : Eq Nat n m)
                 -> F n = { &{ data = x; } = r; ^ p { Refl => x; } };
        F = \ (_ : Nat) -> $ { 0 } = Nat;
        r : Box Nat = &{ data = 17; extra = 25; };
        p = Eq.Refl Nat 1;
        first : Eq Nat (read F 1 1 r p) 17 = Eq.Refl Nat 17;
        second : Eq Nat (keep F 1 1 r p).extra 25 = Eq.Refl Nat 25;
        second";
    check(src);
    reject(&src.replace("-> Box (F n)", "-> Copy (F n)"));
    reject(&src.replace("data = x;", "extra = x;"));
}

#[test]
fn copied_base_profiles_need_explicit_conversions() {
    let mut c = Compiler::new();
    c.add_unit(
        "numbers",
        include_bytes!("../../book/src/examples/nat-profile.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "flags",
        include_bytes!("../../book/src/examples/bool-unit-profile.sigmal"),
    )
    .unwrap();
    let src = include_str!("../../book/src/examples/base-profile-client.sigmal");
    let answer = c.check(src.as_bytes()).unwrap();
    assert_eq!(answer.as_u32(), Some(42));
    assert_eq!(
        answer.llvm_ir("answer", 0).unwrap(),
        check(include_str!("../../book/src/examples/answer.sigmal"))
            .llvm_ir("answer", 0)
            .unwrap()
    );
    for src in [
        "x : .std.core.Nat = .numbers.one; x",
        "x : .numbers.T = 0; x",
        "$ { .numbers.one }",
        "x : .std.core.Bool = .flags.Bool.True; x",
        "x : .flags.Bool = .machine.eqWord 1 1; x",
        "x : .std.core.Unit = .flags.unit; x",
        "x : .flags.Unit = {}; x",
    ] {
        let Err(e) = c.check(src.as_bytes()) else {
            panic!("accepted {src}")
        };
        assert_eq!(e.kind, ErrorKind::Invalid, "{src}\n{e}");
        assert!(e.message.contains("type"), "{src}\n{e}");
    }
    let level = format!(
        "{}$ {{ count (.numbers.one) }}",
        src.split_once("answer :").unwrap().0
    );
    c.check(level.as_bytes()).unwrap();
}

#[test]
fn the_tag_and_source_parameter_both_survive_a_computed_brand() {
    let src = r#"&{ Nat; Sym; NatSym; } = .std.core.prelude;
        D = \ (n : Nat) (A : $ { 0 }) -> $ { 0 } = #@ @{ NatSym n } { Pack(v : A); };
        Raw = \ (brand : Sym) (n : Nat) (A : $ { 0 }) -> $ { 0 } = #{ Pack(v : A); };
        x : Raw (NatSym 1) 1 Nat = D.Pack 1 Nat 42;
        y : D 1 Nat = Raw.Pack (NatSym 1) 1 Nat 41;
        ^ x { Pack i => i; }"#;
    assert_eq!(check(src).as_nat(), Some(42));
    check(&src.replace("D.Pack 1 Nat", "D.Pack _ _"));
    reject(&src.replace("Raw (NatSym 1) 1", "Raw (NatSym 2) 1"));
    reject(&src.replace("Raw (NatSym 1) 1", "Raw (NatSym 1) 2"));
    reject(&src.replace("Raw.Pack (NatSym 1)", "Raw.Pack (NatSym 2)"));

    let via = src.replace(
        "x : Raw",
        r"next = \ (i : Nat) -> $ { 0 } -> $ { 0 } = D (Nat.S i);
        x : Raw",
    );
    check(&via.replace("D.Pack 1", "(next 0).Pack"));
    reject(&via.replace("D.Pack 1", "next.Pack 0"));
}

#[test]
fn a_recursive_family_keeps_its_tag_while_the_index_changes() {
    let src = r#"&{ Nat; Sym; TextSym; } = .std.core.prelude;
        Tree = \ (tag : Sym) (n : Nat) -> $ { 0 } = #@ @{ tag } {
          Leaf : Tree tag 0;
          More : \ (k : Nat) -> Tree tag k -> Tree tag (Nat.S k);
        };
        size = \ (tag : Sym) (n : Nat) (tree : Tree tag n) -> Nat = ^ tree {
          Leaf => 0;
          More k child => Nat.S (size tag k child);
        };
        t = TextSym "tree";
        size t 1 (Tree.More t 0 ((Tree t).Leaf))"#;
    assert_eq!(check(src).as_nat(), Some(1));
    reject(&src.replace("(Tree t).Leaf", "(Tree t 0).Leaf"));
    reject(&src.replace("(Tree t).Leaf", r#"(Tree (TextSym "other")).Leaf"#));

    let indexed = r#"&{ Nat; NatSym; } = .std.core.prelude;
        D = \ (i : Nat) -> $ { 0 } = #@ @{ NatSym i } { Z : D 0; };
        D"#;
    let err = Compiler::new().check(indexed.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported);
    assert!(err.message.contains("key depends on an index"));
    let child = indexed.replace("Z : D 0;", "Next : D 0 -> D i;");
    let err = Compiler::new().check(child.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported);
    assert!(err.message.contains("key depends on an index"));
    check(&indexed.replace("NatSym i", r"(\ (_ : Nat) -> .std.core.Sym = NatSym 0) i"));
}

#[test]
fn constructor_aliases_keep_dependent_parameters_and_captures() {
    let src = r#"&{ Nat; Sym; NatSym; } = .std.core.prelude;
        D = \ (A : $ { 0 }) (x : A) (tag : A -> Sym) -> $ { 0 } = #@ @{ tag x } { Pack(v : A); };
        Alias : \ (B : $ { 0 }) (y : B) (f : B -> Sym) -> $ { 0 } = D;
        a : D Nat 1 NatSym = Alias.Pack Nat 1 NatSym 42;
        b : D Nat 1 NatSym = (Alias Nat).Pack 1 NatSym 42;
        ^ b { Pack x => x; }"#;
    assert_eq!(check(src).as_nat(), Some(42));
    reject(&src.replace("Alias.Pack Nat 1", "Alias.Pack Nat 2"));
    check(
        r"&{ Nat; Sym; NatSym; } = .std.core.prelude;
        D = \ (l : Nat) (T : $ { l }) (tag : Sym) -> $ { l } = #@ @{ tag } { Put(x : T); };
        a : D 1 ($ { 0 }) (NatSym 3) = D.Put 1 ($ { 0 }) (NatSym 3) Nat;
        r : $ { 0 } = ^ a { Put x => x; }; r",
    );
    let captured = r#"&{ Nat; Sym; TextSym; } = .std.core.prelude;
        factory = \ (A : $ { 0 }) -> Sym -> $ { 0 } = {
            D = \ (key : Sym) -> $ { 0 } = #@ @{ key } { Store(x : A); };
            D
        };
        k = TextSym "item";
        T = factory Nat;
        a : T k = T.Store k 42;
        ^ a { Store x => x; }"#;
    assert_eq!(check(captured).as_nat(), Some(42));
    reject(&captured.replace("T.Store k", "(factory Sym).Store k"));

    // The type of the result alone cannot supply a constructor.
    reject(r"N = .std.core.Nat; f = \ (_ : N) -> $ { 0 } = N; f.Zero");
    reject(r"N = .std.core.Nat; f = \ (T : N -> $ { 0 }) -> N = T.Make 1; f");
}

#[test]
fn imported_packet_tags_disappear_from_the_exported_function() {
    let mut c = Compiler::new();
    let source = include_str!("../../book/src/examples/packet-tag.sigmal");
    let (defs, client) = source.split_once("rx =").unwrap();
    let unit = format!("{defs} &{{ Packet = Packet; advance = advance; }}");
    c.add_unit("api", unit.as_bytes()).unwrap();
    let client =
        format!("&{{ ... }} = .api; U32 = .machine.U32; TextSym = .std.core.TextSym; rx ={client}");
    for (arg, answer) in [(40, 42), (u32::MAX, 1)] {
        let call = format!("({{ {client} }}) {arg}");
        assert_eq!(c.check(call.as_bytes()).unwrap().as_u32(), Some(answer));
    }
    let ir = c
        .check(client.as_bytes())
        .unwrap()
        .llvm_ir("apply", 1)
        .unwrap();
    let direct = check(include_str!("../../book/src/examples/add-two.sigmal"));
    assert_eq!(ir, direct.llvm_ir("apply", 1).unwrap());
    let wrong = client.replace("advance rx (make", r#"advance (TextSym "send") (make"#);
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}
