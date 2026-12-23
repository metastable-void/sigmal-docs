// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

const HEADER: &str = r"
&{ Nat; Bool; Rat; } = .std.core.prelude;
&{ U32; wrapAdd; } = .machine;
S = Nat.S;
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
same = \ (A : $ { 0 }) (x : A) (y : A) -> A = x;
";

fn check(body: &str) -> Checked {
    Compiler::new()
        .check(format!("{HEADER}{body}").as_bytes())
        .unwrap()
}

fn reject(body: &str) -> String {
    let source = format!("{HEADER}{body}");
    let err = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid, "{body}: {err}");
    assert!(err.span.end <= source.len());
    err.message
}

#[test]
fn registration_reads_the_previous_scope_and_shadows_only_afterwards() {
    let fixture = include_str!("../../book/src/examples/default-initializer.sigmal");
    for (path, n) in [
        ("named", 9),
        ("inner.before", 3),
        ("inner.after", 4),
        ("outside", 3),
    ] {
        assert_eq!(check(&format!("{{ {fixture} }}.{path}")).as_nat(), Some(n));
    }
    assert!(reject("N = Nat; _ (N) = 2; _ (Nat) = 3; 0").contains("duplicate default"));
    assert!(reject("_ (Nat) = S _; 0").contains("Nat"));
    reject("_ (Nat) = Bool.True; 0");
    reject("_ (Nat) = 1; _");
    reject("_ = 3; S _");
    reject("_ = { _ (Nat) = 3; S _ }; S _");
    assert_eq!(
        check("default = 2; _ (Nat) = default; S _").as_nat(),
        Some(3)
    );
    for ty in ["Nat -> Nat", "(Nat -> Nat)", "\\ (x : Nat) -> Nat"] {
        let body = format!(
            "id = \\ (x : Nat) -> Nat = x; _ {ty} = id; use = \\ (f : Nat -> Nat) -> Nat = f 7; use _"
        );
        assert_eq!(check(&body).as_nat(), Some(7));
    }
}

#[test]
fn defaults_do_not_cross_resolver_boundaries() {
    let mut c = Compiler::new();
    c.add_unit(
        "producer",
        b"Nat = .std.core.prelude.Nat; _ (Nat) = 3; &{ n = Nat.S _; }",
    )
    .unwrap();
    c.add_unit("consumer", b".std.core.prelude.Nat.S _")
        .unwrap();
    assert!(
        c.check(b"&{ ... } = .producer; .std.core.prelude.Nat.S _")
            .is_err()
    );
    assert!(
        c.check(b"_ (.std.core.prelude.Nat) = 7; .consumer")
            .is_err()
    );
    assert_eq!(
        c.check(b"_ (.std.core.prelude.Nat) = 7; .producer.n")
            .unwrap()
            .as_nat(),
        Some(4)
    );
}

#[test]
fn generic_references_are_fixed_before_specialization() {
    let pick = r"pickBoth = \ (A : $ { 0 }) (B : $ { 0 }) (a : A) (b : B)
              -> &{ first : A; second : B; } = {
        _ (A) = a;
        _ (B) = b;
        &{ first = identity 0 A _; second = identity 0 B _; }
    };";
    assert_eq!(
        check(&format!("{pick} (pickBoth Nat Nat 11 22).second")).as_nat(),
        Some(22)
    );
    reject(r"_ (Nat) = 2; f = \ (A : $ { 0 }) -> A = identity 0 A _; f Nat");
}

#[test]
fn typed_arguments_and_results_take_priority_over_defaults() {
    let defaults = "_ (Nat) = 3; _ ($ { 0 }) = Nat;";
    assert_eq!(
        check(&format!("{defaults} identity 0 _ _")).as_nat(),
        Some(3)
    );
    check(&format!("{defaults} identity _ _ Bool.True"));
    assert!(reject(&format!("{defaults} t : Bool = identity 0 _ _; t")).contains("Bool"));
    check(&format!("{defaults} f : U32 -> U32 = identity 0 _; f 3"));
    assert_eq!(
        check(&format!("{defaults} wrapAdd (identity 0 _ 7) 1")).as_u32(),
        Some(8)
    );
    assert_eq!(check("same _ 7 (wrapAdd 1 2)").as_u32(), Some(7));
    reject("identity 1 _ Bool.True");
    reject("same _ Bool.True Nat.Zero");
    reject("same _ 42 Bool.True");
}

#[test]
fn a_match_infers_one_numeric_type_before_choosing_a_constructor() {
    for (left, right) in [
        ("7", "0.5"),
        ("{ n = 1; 7 }", "1e0"),
        ("^ Bool.False { True => 7; False => 8; }", "0.5"),
        ("identity 0 _ 7", "0.5"),
        ("7", "identity 0 _ 0.5"),
        ("identity 0 _ 7", "identity 0 _ 0.5"),
        (
            "identity 0 _ (^ Bool.True { True => 1; False => 2; })",
            "0.5",
        ),
    ] {
        for (a, b) in [(left, right), (right, left)] {
            let body = format!("x = ^ Bool.True {{ False => {a}; True => {b}; }}; y : Rat = x; y");
            check(&body);
            reject(&body.replace("y : Rat", "y : Nat"));
        }
    }
    let src = "_ ($ { 0 }) = U32; ^ Bool.True { True => 0xFE; False => 0b10; }";
    assert_eq!(check(src).as_nat(), Some(254));
    let src = "v : .machine.Float32 = 1; ^ Bool.False { True => v; False => 0.1; }";
    assert_eq!(check(src).as_f32_bits(), Some(0.1f32.to_bits()));
}

#[test]
fn a_result_constraint_can_cross_a_match_in_an_argument_or_field() {
    let choice = "^ Bool.True { True => 7; False => { y = 0.1; 8 }; }";
    for call in [
        format!("same _ ({choice}) (wrapAdd 1 2)"),
        format!("identity 0 _ ({choice})"),
        format!("same _ ({choice}) 1"),
    ] {
        assert_eq!(
            check(&format!("_ ($ {{ 0 }}) = U32; {call}")).as_u32(),
            Some(7)
        );
        assert_eq!(check(&format!("n : U32 = {call}; n")).as_u32(), Some(7));
    }
    assert_eq!(
        check(&format!("same _ ({choice}) (wrapAdd 1 2)")).as_u32(),
        Some(7)
    );
    let mixed = choice.replace("8 }", "8e0 }");
    check(&format!("x = same _ 1 ({mixed}); y : Rat = x; y"));
    let row =
        format!("R = &{{ A : $ {{ 0 }}; x : A; }}; r : R = &{{ x = {choice}; A = U32; }}; r.x");
    assert_eq!(check(&row).as_u32(), Some(7));
    reject(&row.replace("8 }", "0.5 }"));
    reject(&row.replace("7;", "{ n = 7; n };"));
}

#[test]
fn generic_arms_keep_their_own_arguments_and_share_only_the_result_type() {
    let src = concat!(
        "{ ",
        include_str!("../../book/src/examples/inferred-reading.sigmal"),
        " }"
    );
    let explicit = src
        .replace("value = ^", "value : U8 = ^")
        .replace("keep _", "keep U8");
    let ir = |s: &str| check(s).llvm_ir("readSample", 1).unwrap();
    let direct = ir(&explicit);
    for s in [
        src.to_owned(),
        src.replace("keep _ 42", "42"),
        src.replace("keep _ x", "x"),
        src.replace("Missing; Sample(x : U8);", "Sample(x : U8); Missing;"),
        src.replace(
            "Missing => keep _ 42;",
            "Missing => { _ ($ { 0 }) = Nat; keep _ 42 };",
        ),
    ] {
        assert_eq!(ir(&s), direct);
        for (input, expected) in [(0, 42), (1, 1), (256, 0), (511, 255)] {
            assert_eq!(
                check(&format!("{{ {s} }} {input}")).as_u32(),
                Some(expected)
            );
        }
    }
    for bad in ["256", "0.5", "Bool.True", "x", "{ y = 42; y }"] {
        reject(&src.replace("keep _ 42", bad));
    }
    reject(&src.replace("Sample x => keep _ x;", ""));
    let private = r"T = #{ A(n : Nat); B; };
        J = \ (n : Nat) -> $ { 0 } = #{ C : \ (m : Nat) -> J m; };
        f = \ (i : Nat) (x : J i) -> U32 = 1;
        ^ T.B { A n => f _ (J.C n); B => f _ (J.C 1); }";
    assert_eq!(check(private).as_u32(), Some(1));
    reject(&private.replace("J.C 1", "J.C n"));
}

#[test]
fn matches_share_constraints_with_the_call_and_with_other_matches() {
    let choice = "^ Bool.True { True => identity 0 _ 7; False => 2; }";
    for expression in [
        format!("same _ 0.5 ({choice})"),
        format!("same _ ({choice}) 1e0"),
        format!("same _ 0.5 {{ x = 1; {choice} }}"),
        format!("^ Bool.True {{ True => {choice}; False => 0.5; }}"),
        format!("^ Bool.True {{ True => 1.0; False => {choice}; }}"),
        format!("same _ ({choice}) (^ Bool.False {{ True => identity 0 _ 2; False => 1.5; }})"),
    ] {
        check(&format!("x = {expression}; y : Rat = x; y"));
    }
    let two = format!(
        "n : U32 = 9; same _ ({choice}) ({})",
        choice.replace("_ 7", "_ n")
    );
    assert_eq!(check(&two).as_u32(), Some(7));
    assert_eq!(check(&two.replace("_ 7", "_ 7.0")).as_u32(), Some(7));
    reject(&two.replace("_ 7", "_ 7.5"));
    // The second operand is erased, but all of its arms must still check.
    reject(&two.replace("_ n; False => 2;", "_ n; False => 0.5;"));
    reject(&two.replace("_ n; False => 2;", "_ n;"));
    let local = format!("same _ 0.5 {{ local = {choice}; local }}");
    reject(&local);
}

#[test]
fn nested_defaults_follow_source_order_and_the_scope_of_each_hole() {
    let choice = "^ Bool.True { True => { _ ($ { 0 }) = Nat; identity 0 _ 7 }; False => 2; }";
    let outer = format!("_ ($ {{ 0 }}) = U32; same _ ({choice}) 1");
    assert_eq!(check(&outer).as_u32(), Some(7));
    reject(&outer.replace(") 1", ") 0.5"));
    let inner = format!("same _ ({choice}) 1");
    assert_eq!(check(&inner).as_nat(), Some(7));
    assert_eq!(check(&inner.replace("= Nat;", "= U32;")).as_u32(), Some(7));
    let nested = r"T = #{ A(x : U32); B; };
        same _ (^ T.A 42 {
            A x => ^ Bool.True {
                True => { _ (U32) = x; identity 0 _ _ };
                False => 1;
            };
            B => { z : U32 = 3; identity 0 _ z };
        }) 0";
    assert_eq!(check(nested).as_u32(), Some(42));
    reject(&nested.replace("0 _ z", "0 _ _"));
    reject(&nested.replace("0 _ z", "0 _ x"));
}

#[test]
fn a_deferred_match_still_checks_coverage_at_the_subject_index() {
    let read = r"Vec = .std.core.Vec;
        get = \ (n : Nat) (xs : Vec U32 (S n)) -> U32 = {
            v = same _ (^ xs { Cons _ x _ => identity 0 _ x; }) 0;
            v
        };
        get 0 (Vec.Cons U32 0 42 (Vec.Nil U32))";
    assert_eq!(check(read).as_u32(), Some(42));
    let unknown = read.replace("(S n)", "n").replace("get 0", "get 1");
    assert!(reject(&unknown).contains("Nil"));
}

#[test]
fn a_nested_match_uses_the_outer_samples_byte_type() {
    let source = concat!(
        "{ ",
        include_str!("../../book/src/examples/nested-reading.sigmal"),
        " }"
    );
    let explicit = source
        .replace("value = ^", "value : .machine.U8 = ^")
        .replace("keep _", "keep (.machine.U8)");
    let ir = |s: &str| check(s).llvm_ir("readMode", 2).unwrap();
    assert_eq!(ir(source), ir(&explicit));
    for (word, mode, expected) in [(0, 0, 42), (0, 1, 0), (256, 0, 0), (511, 1, 255)] {
        assert_eq!(
            check(&format!("{source} {word} {mode}")).as_u32(),
            Some(expected)
        );
    }
    reject(&source.replace("keep _ 42", "keep _ 256"));
    reject(&source.replace("keep _ 42", "keep _ 0.5"));
}

#[test]
fn defaults_in_arms_follow_source_order_and_keep_local_values_private() {
    let first = "True => { _ ($ { 0 }) = U32; identity 0 _ 7 };";
    let second = "False => { _ ($ { 0 }) = Nat; identity 0 _ 1 };";
    let pick = |a, b| check(&format!("^ Bool.True {{ {a} {b} }}"));
    assert_eq!(pick(first, second).as_u32(), Some(7));
    assert_eq!(pick(second, first).as_nat(), Some(7));
    let one = r"T = #{ A(x : U32); B(y : U32); };
        ^ T.A 42 {
            A x => { _ (U32) = x; identity 0 _ _ };
            B y => identity 0 _ y;
        }";
    assert_eq!(check(one).as_u32(), Some(42));
    reject(&one.replace("identity 0 _ y", "identity 0 U32 _"));

    // The two holes must agree on the index of J. A closed default can
    // fill them both. The field n exists only in the A arm.
    let index = r"T = #{ A(n : Nat); B; };
        J = \ (n : Nat) -> $ { 0 } = #{ C : \ (m : Nat) -> J m; };
        f = \ (n : Nat) -> J n = J.C n;
        ^ T.B { A n => { _ (Nat) = n; f _ }; B => f _; }";
    assert!(reject(index).contains("field from another match arm"));
    check(&index.replace("_ (Nat) = n;", "_ (Nat) = 1;"));
    let escape = r"Box : $ { 1 } = #{ Pack(T : $ { 0 })(x : T); Absent; };
        ^ Box.Absent {
            Pack T x => { _ ($ { 0 }) = T; _ (T) = x; identity 0 _ _ };
            Absent => identity 0 _ _;
        }";
    reject(escape);
    reject(&escape.replace("identity 0 _ _", "identity 0 T x"));
}

#[test]
fn a_sibling_can_supply_the_type_of_an_empty_match_or_a_nominal_literal() {
    let src = r"E = #{}; T = #{ A(e : E); B; };
        ^ T.B { A e => ^ e {}; B => 7; }";
    assert_eq!(check(src).as_nat(), Some(7));
    reject(&src.replace("E = #{}", "E = #{ One; }"));
    reject(r"E = #{}; f = \ (e : E) -> Nat = { x = ^ e {}; x }; f");
    let src = "R = &@{} { x : U32; }; r : R = &{ x = 2; };
        v = ^ Bool.False { False => &{ x = 7; }; True => r; }; p : R = v; p.x";
    assert_eq!(check(src).as_u32(), Some(7));
    reject(&src.replace("x = 7", "x = Bool.False"));

    let whole = "True => &{ x = 7; };";
    let decimal = "False => &{ x = 1.0; };";
    for (a, b) in [(whole, decimal), (decimal, whole)] {
        let body = format!("^ Bool.True {{ {a} {b} }}");
        reject(&body);
        let annotated = format!("r : &{{ x : U32; }} = {body}; r.x");
        assert_eq!(check(&annotated).as_u32(), Some(7));
    }
}

#[test]
fn numerals_share_a_carrier_across_a_call() {
    for body in [
        "same _ 1 0.5",
        "same _ 2e0 1",
        "same _ (identity 0 _ 1) 0.5",
        "same _ 1 (identity 0 _ 0.5)",
    ] {
        check(&format!("x = {body}; y : Rat = x; y"));
    }
    assert_eq!(check("same _ 1 2").as_nat(), Some(1));
    assert_eq!(check("_ ($ { 0 }) = U32; same _ 1 2").as_u32(), Some(1));
    reject("_ ($ { 0 }) = U32; same _ 1 0.5");
    reject("wrapAdd { x = identity 0 _ 7; x } 1");
}

#[test]
fn ordinary_nested_calls_share_constraints_in_a_recursive_arm() {
    check(
        r"fraction = \ (n : Nat) -> Rat = ^ n {
        Zero => { t = same _ (identity 0 _ 1) 0.5; t };
        S k => fraction k;
    };
    fraction 1",
    );
}

#[test]
fn solving_under_binders_preserves_scope() {
    let fixture = include_str!("../../book/src/examples/inferred-function-arguments.sigmal");
    for (path, n) in [("first", 23), ("second", 7)] {
        assert_eq!(check(&format!("{{ {fixture} }}.{path}")).as_nat(), Some(n));
    }
    let (setup, _) = fixture.split_once("&{ first =").unwrap();
    reject(&format!("{setup} applyAt _ (idAt _)"));
    reject(&format!("{setup} atNat _ idAt"));
}

#[test]
fn dictionary_selection_elaborates_to_ordinary_addition() {
    let source = include_str!("../../book/src/examples/default-add.sigmal");
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let direct = Compiler::new()
        .check(include_bytes!("../../book/src/examples/add-two.sigmal"))
        .unwrap();
    assert_eq!(
        checked.llvm_ir("addTwo", 1).unwrap(),
        direct.llvm_ir("addTwo", 1).unwrap()
    );
}

#[test]
fn infer_only_injective_arguments() {
    let header = format!(
        "{HEADER} Vec = {{ {} }}; ",
        include_str!("../../book/src/examples/vector-family.sigmal")
    );
    let setup = r"two = Vec.Cons Nat 1 10 (Vec.Cons Nat 0 20 (Vec.Nil Nat));
        first = \ (n : Nat) (_ : Vec Nat (S n)) -> Nat = n;
        double = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => S (S (double k)); };
        pairs = \ (n : Nat) (_ : Vec Nat (double n)) -> Nat = n;";
    let c = Compiler::new();
    let call = |body: &str| c.check(format!("{header}{setup}{body}").as_bytes());
    assert_eq!(call("_ (Nat) = 42; first _ two").unwrap().as_nat(), Some(1));
    assert_eq!(call("_ (Nat) = 1; pairs _ two").unwrap().as_nat(), Some(1));
    assert_eq!(call("pairs _ two").unwrap_err().kind, ErrorKind::Invalid);
    assert_eq!(
        call("_ (Nat) = 42; pairs _ two").unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn erased_arguments_and_candidates_still_need_checked_types() {
    let erased = r"drop = \ (A : $ { 0 }) (_ : A) -> Nat = 1;";
    reject(&format!("{erased} drop _ _"));
    reject(&format!("{erased} drop _ Nat"));
    reject(&format!("{erased} _ ($ {{ 0 }}) = Nat; drop _ 0.5"));
    reject(
        r"atNat = \ (A : $ { 0 }) (get : \ (T : $ { 0 }) -> A) -> A = get Nat;
              Wrap = \ (T : $ { 0 }) -> $ { 0 } = #{ Empty; More(x : T); };
              maker = \ (T : $ { 0 }) -> Wrap T = (Wrap T).Empty;
              atNat _ maker",
    );
    check("identity 1 _ Bool");
    check("identity _ _ Nat");
    check("identity _ _ (identity 0 Nat)");
}

#[test]
fn infer_structural_and_projected_types() {
    assert_eq!(
        check("r = &{ n = 7; }; (identity 0 _ r).n").as_nat(),
        Some(7)
    );
    assert_eq!(check("(identity 0 _ (&{ n = 8; })).n").as_nat(), Some(8));
    check(
        r"Packet = &{ A : $ { 0 }; item : A; };
            get = \ (p : Packet) -> p.A = identity 0 _ p.item;
            get (&{ A = Nat; item = 10; })",
    );
}

#[test]
fn field_order_selects_the_first_eligible_default_in_a_shared_group() {
    let fixture = include_str!("../../book/src/examples/record-initializers.sigmal");
    let source = format!("Nat = .std.core.prelude.Nat; U8 = .machine.U8; {fixture}");
    let c = Compiler::new();
    let get =
        |input: &str, path: &str| c.check(format!("{{ {input} }}.{path}").as_bytes()).unwrap();
    assert_eq!(get(&source, "byte").as_u8(), Some(17));
    assert_eq!(get(&source, "count").as_nat(), Some(37));
    assert_eq!(get(&source, "second").as_u8(), Some(17));
    let test = |input: &str| {
        c.check(format!("A = {{ {input} }}.carrier; x : A = 7; x").as_bytes())
            .unwrap()
    };
    assert_eq!(test(&source).as_u8(), Some(7));
    let fields = "    item = { _ ($ { 0 }) = U8; identity 0 _ 7 };\n    copy = { _ ($ { 0 }) = Nat; identity 0 _ 7 };";
    let (a, b) = fields.split_once('\n').unwrap();
    assert_eq!(
        test(&source.replace(fields, &format!("{b}\n{a}"))).as_nat(),
        Some(7)
    );
}

#[test]
fn a_selector_reduces_after_a_shared_default_has_been_chosen() {
    let source = include_str!("../../book/src/examples/inspected-default.sigmal");
    let c = Compiler::new();
    assert_eq!(c.check(source.as_bytes()).unwrap().as_nat(), Some(42));
    let bad = source.replace("_ (Bool) = Bool.True", "_ (Bool) = Bool.False");
    assert_eq!(
        c.check(bad.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    let missing = source.replace("_ (Bool) = Bool.True;", "");
    let err = c.check(missing.as_bytes()).unwrap_err();
    assert_eq!(&missing[err.span], "_");
    assert!(err.message.contains("Bool"));
}

#[test]
fn a_default_can_refer_to_a_preceding_deferred_value() {
    let src = r"R = &{ A : $ { 0 }; x : A; y : A; };
        _ (U32) = 19;
        r : R = &{
            x = identity 0 U32 _;
            y = { _ (U32) = x; identity 0 _ _ };
            A = U32;
        }; r.y";
    assert_eq!(check(src).as_u32(), Some(19));
    assert_eq!(
        check(&src.replace("= x;", "= wrapAdd x 1;")).as_u32(),
        Some(20)
    );
}

#[test]
fn a_deferred_record_literal_can_copy_a_preceding_value() {
    let src = r"R = &{ A : $ { 0 }; B : $ { 0 }; x : A; y : B; };
        _ (U32) = 19;
        row = \ (_ : U32) -> $ { 0 } = &{ n : U32; };
        r : R = &{
            x = identity 0 U32 _;
            y = &{ n = wrapAdd x 1; };
            A = U32;
            B = row x;
        }; r.y.n";
    assert_eq!(check(src).as_u32(), Some(20));
    let inferred = src
        .replace("identity 0 U32 _", "19")
        .replace("A = U32;", "A = pick x;");
    let pick =
        r"pick = \ (x : U32) -> $ { 0 } = ^ .machine.eqWord x 19 { True => U32; False => Nat; };";
    for body in [
        inferred.clone(),
        inferred.replace("B = row x;", "B = &{ n : U32; };"),
    ] {
        assert_eq!(check(&format!("{pick} {body}")).as_u32(), Some(20));
    }
}

#[test]
fn a_field_block_finishes_definitions_but_shares_its_tail() {
    let src = r"R = &{ A : $ { 0 }; x : A; };
        _ ($ { 0 }) = U32;
        r : R = &{ x = { 7 }; A = identity 1 ($ { 0 }) _; }; r.x";
    for block in ["{ 7 }", "{ k = 0; { 7 } }", "{ &{ U32; } = .machine; 7 }"] {
        assert_eq!(check(&src.replace("{ 7 }", block)).as_u32(), Some(7));
    }
    let destructure = format!(
        "One = #{{ Only(n : Nat); }}; {}",
        src.replace("{ 7 }", "{ Only _ = One.Only 0; 7 }")
    );
    assert_eq!(check(&destructure).as_u32(), Some(7));
    assert_eq!(
        check(&destructure.replace("_ ($ { 0 }) = U32;", "")).as_nat(),
        Some(7)
    );
    reject(&destructure.replace("Only _ = One.Only 0", "Only _ = Nat.Zero"));
    let local = src.replace("{ 7 }", "{ local = 7; local }");
    assert_eq!(check(&local).as_nat(), Some(7));
    let explicit = src.replace("identity 1 ($ { 0 }) _", "U32");
    reject(&explicit.replace("{ 7 }", "{ local = 7; local }"));
    let override_local = src.replace("{ 7 }", "{ T = Nat; _ ($ { 0 }) = T; identity 0 _ 7 }");
    assert_eq!(check(&override_local).as_nat(), Some(7));
}

#[test]
fn a_constructor_binding_keeps_the_selected_default_in_its_arm() {
    let src = include_str!("../../book/src/examples/constructor-default.sigmal");
    let c = Compiler::new();
    for source in [
        src.to_string(),
        src.replace("identity _ _", "identity U32 head"),
        src.replace("identity _ _", "{ identity _ _ }"),
        src.replace(
            "identity _ _",
            "{ Cons _ x _ = Vec.Cons U32 0 head (Vec.Nil U32);
               _ (U32) = x; identity _ _ }",
        ),
    ] {
        assert_eq!(c.check(source.as_bytes()).unwrap().as_u32(), Some(42));
    }
    for (source, message) in [
        (src.replacen("Vec U32 (Nat.S n)", "Vec U32 n", 1), "Nil"),
        (src.replace("carrier _", "carrier head"), "unbound name"),
        (
            src.replace("_ (U32) = head;", ""),
            "missing argument of type U32",
        ),
        (
            src.replacen("Cons _ head", "_ (U32) = 0; Cons _ head", 1),
            "duplicate default",
        ),
        (src.replace("=> head;", "=> 41;"), "expected type"),
    ] {
        let err = c.check(source.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(err.message.contains(message), "{err}");
    }
}

#[test]
fn the_subject_of_a_constructor_binding_can_await_an_earlier_default() {
    let src = r"Vec = .std.core.Vec;
        R = &{ A : $ { 0 }; xs : Vec A 1; x : A; };
        r : R = &{
            xs = { _ (Vec U32 1) = Vec.Cons U32 0 42 (Vec.Nil U32); identity 0 (Vec U32 1) _ };
            x = { Cons _ head _ = xs; _ (U32) = head; identity 0 _ _ };
            A = { _ ($ { 0 }) = U32; identity 1 ($ { 0 }) _ };
        }; r.x";
    for input in [
        src.to_string(),
        src.replace("identity 0 (Vec U32 1) _", "identity 0 _ _"),
    ] {
        assert_eq!(check(&input).as_u32(), Some(42));
        reject(&input.replace("Vec.Cons U32 0 42 (Vec.Nil U32)", "Vec.Nil U32"));
    }
}

#[test]
fn a_declared_vector_keeps_its_shape_while_the_element_and_length_are_unknown() {
    let src = include_str!("../../book/src/examples/inferred-subject.sigmal");
    let c = Compiler::new();
    let no_defaults = src
        .replace("_ ($ { 0 }) = T;", "")
        .replace("_ (Nat) = m;", "");
    for input in [
        src.to_string(),
        src.replace("identity _ _", "identity (Vec T (Nat.S m)) values"),
        no_defaults.replace("xs; tail", "xs; t : Vec T m = tail; t"),
        no_defaults.replace("xs; tail", "xs; _ (Vec T m) = tail; identity _ _"),
    ] {
        let checked = c.check(input.as_bytes()).unwrap();
        assert_eq!(checked.as_u32(), Some(42));
    }
    for (input, message) in [
        (src.replace("xs : Vec A (Nat.S n)", "xs : Vec A n"), "Nil"),
        (
            src.replace("xs; tail", "xs; Cons _ _ _ = tail; tail"),
            "Nil",
        ),
        (
            src.replace("xs; tail", "xs; identity (Vec A n) tail"),
            "unbound name",
        ),
        (
            src.replace("xs; tail", "xs; _ (Nat) = tail; tail"),
            "expected type",
        ),
        (
            src.replace("xs; tail", "xs; ignored : Vec T m = tail; tail")
                .replace("carrier _", "carrier Nat"),
            "expected type",
        ),
        (
            src.replace("identity _ _", "identity _ Nat.Zero")
                .replace("row.rest", "^ values { Cons _ _ tail => tail; }"),
            "expected type",
        ),
    ] {
        let err = c.check(input.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(err.message.contains(message), "{err}");
    }
}

#[test]
fn opening_a_field_uses_the_brand_of_the_expected_literal() {
    let src = r"Box = \ (T : $ { 0 }) -> $ { 0 } = &@{} { value : T; };
        R = &{ A : $ { 0 }; box : Box A; x : A; };
        r : R = &{
            box = &{ value = 42; };
            x = { &{ value; } = box; value };
            A = { _ ($ { 0 }) = U32; identity 1 ($ { 0 }) _ };
        }; r.x";
    for value in ["&{ value = 42; }", "identity 0 _ { &{ value = 42; } }"] {
        let input = src.replace("&{ value = 42; }", value);
        assert_eq!(check(&input).as_u32(), Some(42));
        reject(&input.replace("42;", "42; extra = 0;"));
    }
    reject(&src.replace("&{ value = 42; }", "{ local = &{ value = 42; }; local }"));
}

#[test]
fn a_reducing_binding_accepts_an_outer_type_but_keeps_its_own_default_local() {
    let src = r"One : $ { 1 } = #{ Only(T : $ { 0 }); };
        R = &{ A : $ { 0 }; x : A; };
        r : R = &{
            x = { _ ($ { 0 }) = U32; identity 0 _ 7 };
            A = { Only T = One.Only Nat; _ ($ { 0 }) = T; identity 1 ($ { 0 }) _ };
        }; r.x";
    assert_eq!(check(src).as_u32(), Some(7));
    assert_eq!(
        check(&src.replace("_ ($ { 0 }) = U32;", "")).as_nat(),
        Some(7)
    );
    let escape = r"Box : $ { 1 } = #{ Pack(T : $ { 0 }) (x : T); };
        R = &{ A : $ { 0 }; x : A; };
        r : R = &{
            x = { Pack T x = Box.Pack U32 7; _ ($ { 0 }) = T; _ (T) = x; identity 0 _ _ };
            A = identity 1 ($ { 0 }) _;
        }; r.x";
    assert!(reject(escape).contains("match result depends on a field"));
}

#[test]
fn an_equal_hole_can_still_supply_a_missing_default() {
    let src = r"R = &{ A : $ { 0 }; x : A; y : A; };
        pair : R = &{
            x = identity 0 _ 1;
            y = { _ ($ { 0 }) = U32; identity 0 _ 2 };
            A = identity 1 ($ { 0 }) _;
        }; pair.x";
    assert_eq!(check(src).as_u32(), Some(1));
    reject(&src.replace("0 _ 1;", "0 _ 1.2;"));
    reject(
        &src.replace("0 _ 1;", "0 _ Bool.True;")
            .replace("0 _ 2 ", "0 _ 0 "),
    );
}

const CHOOSE: &str = include_str!("../../book/src/examples/refined-defaults.sigmal");

fn with_vector() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit(
        "vector",
        include_bytes!("../../book/src/examples/vector-family.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "id",
        include_bytes!("../../book/src/examples/level-identity.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "context",
        include_bytes!("../../book/src/examples/refined-defaults-context.sigmal"),
    )
    .unwrap();
    c
}

#[test]
fn refinement_detects_a_new_ambiguity_without_revisiting_previous_choices() {
    let c = with_vector();
    let source = CHOOSE;
    let ambiguous = source.replace("_ (Vec Nat n) = ys;", "");
    let err = c.check(ambiguous.as_bytes()).unwrap_err();
    let end = ambiguous.rfind("_;").unwrap();
    assert_eq!(err.span, end..end + 1);
    assert!(err.message.contains("ambiguous default"));
    for name in ["_ (Vec Nat n)", "_ (Vec Nat m)"] {
        let i = ambiguous.find(name).unwrap();
        assert!(err.message.contains(&format!("{i}..{}", i + 1)));
    }
    for explicit in ["previous", "xs"] {
        let src = ambiguous.replace(
            "current = identity 0 (Vec Nat n) _;",
            &format!("current = {explicit};"),
        );
        c.check(src.as_bytes()).unwrap();
    }
    c.check(
        source
            .replace("_ (Vec Nat n) = ys;", "_ (Vec Nat n) = xs;")
            .as_bytes(),
    )
    .unwrap();
    let transport = ambiguous
        .replace("_ (Vec Nat n) = xs;", "")
        .replace("previous = identity 0 (Vec Nat n) _;", "previous = xs;");
    for body in [source, &transport] {
        let mut client = with_vector();
        client.add_unit("choose", body.as_bytes()).unwrap();
        for (field, want) in [("earlier", 11), ("current", 22)] {
            let program = format!(
                r"&{{ ... }} = .context;
                singleton = \ (x : Nat) -> Vec Nat 1 = Vec.Cons Nat 0 x (Vec.Nil Nat);
                pair = .choose 1 1 (singleton 11) (singleton 22) (Eq.Refl Nat 1);
                ^ pair.{field} {{ Nil => 0; Cons _ x _ => x; }}"
            );
            assert_eq!(
                client.check(program.as_bytes()).unwrap().as_nat(),
                Some(want)
            );
        }
    }
}

#[test]
fn transport_has_the_same_open_term_as_the_written_motive() {
    let expanded = include_str!("../../book/src/examples/refined-defaults-explicit.sigmal");
    let proof = include_bytes!("../../book/src/examples/refined-defaults-proof.sigmal");
    let compare = |a: &str, b: &str| {
        let mut c = with_vector();
        c.add_unit("choose", a.as_bytes()).unwrap();
        c.add_unit("expanded", b.as_bytes()).unwrap();
        c.check(proof)
    };
    compare(CHOOSE, expanded).unwrap();
    let wrong = expanded.replace("current = v;", "current = xs;");
    let err = compare(CHOOSE, &wrong).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert_eq!(err.unit, None);
    let explicit_name = CHOOSE
        .replace("_ (Vec Nat n) = ys;", "")
        .replace("current = identity 0 (Vec Nat n) _;", "current = ys;");
    compare(&explicit_name, expanded).unwrap();
    let inferred = explicit_name.replace("current = ys;", "current = identity 0 _ ys;");
    compare(&inferred, expanded).unwrap();
}

#[test]
fn a_computed_length_exports_the_same_proof_with_or_without_a_motive() {
    let source = include_str!("../../book/src/examples/computed-length.sigmal");
    let request = include_bytes!("../../book/src/examples/computed-length-claim.sigmal");
    let package = |body: &str| {
        let s = source.replace("^ p { Refl => xs; }", body);
        assert_ne!(s, source);
        Compiler::new()
            .check(s.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let explicit = package(
        r"{
        P = \ (i : Size) (_ : Eq Size n i) -> $ { 0 } = Vec A (f i) -> Vec A (f n);
        receive = ^ p : P { Refl => \ (v : Vec A (f n)) -> Vec A (f n) = v; };
        receive xs
    }",
    );
    let c = Compiler::new();
    let inferred = c
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(inferred, explicit);
    c.replay(&inferred, request).unwrap();
    let default = package(
        r"{
        id = \ (T : $ { 0 }) (x : T) -> T = x;
        _ (Vec A (f m)) = xs;
        ^ p { Refl => id (Vec A (f n)) _; }
    }",
    );
    assert_eq!(default, explicit);
    // Closing a local family has to find the arm binder, even if the
    // initializer that selected it ran inside a nested scope.
    let captured = package(
        r"^ p { Refl => {
        carried : Vec A (f n) = { xs };
        Box = #{ Pack : Eq (Vec A (f n)) carried carried -> Box; };
        _ = Box.Pack (Eq.Refl (Vec A (f n)) carried);
        carried
    }; }",
    );
    assert_eq!(captured, explicit);
}

#[test]
fn carrying_dependent_vectors_matches_the_explicit_proof() {
    let source = include_str!("../../book/src/examples/dependent-lengths.sigmal");
    let claim = include_bytes!("../../book/src/examples/dependent-lengths-claim.sigmal");
    let package = |body: &str| {
        let s = source.replace("^ p { Refl => &{ first = xs; second = ys; }; }", body);
        assert_ne!(source, s);
        Compiler::new()
            .check(s.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let written = package(
        r"{
        Pair = &{ first : Vec A n; second : Vec A (width n first); };
        P = \ (i : Size) (_ : Eq Size n i) -> $ { 0 } =
            \ (v : Vec A i) -> Vec A (width i v) -> Pair;
        receive = ^ p : P {
            Refl => \ (v : Vec A n) (w : Vec A (width n v)) -> Pair =
                &{ first = v; second = w; };
        };
        receive xs ys
    }",
    );
    let c = Compiler::new();
    let inferred = c
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(inferred, written);
    c.replay(&inferred, claim).unwrap();
    let reversed = package("^ p { Refl => &{ second = ys; first = xs; }; }");
    assert_eq!(reversed, written);
    let default = package(
        r"{
        id = \ (T : $ { 0 }) (z : T) -> T = z;
        _ (Vec A (width m xs)) = ys;
        ^ p { Refl => &{ first = xs; second = id (Vec A (width n first)) _; }; }
    }",
    );
    assert_eq!(default, written);
    let wrong = source.replace("second = ys;", "second = xs;");
    let err = c.check(wrong.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert_eq!(&wrong[err.span], "xs");
}

#[test]
fn dependent_vector_fields_can_be_supplied_in_any_order() {
    let claim = include_str!("../../book/src/examples/dependent-lengths-claim.sigmal")
        .replace("(p : Eq", "(zs : Vec A (width (width m xs) ys)) (p : Eq")
        .replace(
            "second : Vec A (width n first);",
            "second : Vec A (width n first); third : Vec A (width (width n first) second);",
        );
    let check = |fields: &str| {
        let source = format!("{claim} = ^ p {{ Refl => &{{ {fields} }}; }}");
        Compiler::new().check(source.as_bytes())
    };
    let forward = check("first = xs; second = ys; third = zs;")
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new().replay(&forward, claim.as_bytes()).unwrap();
    for fields in [
        "first = xs; third = zs; second = ys;",
        "second = ys; first = xs; third = zs;",
        "second = ys; third = zs; first = xs;",
        "third = zs; first = xs; second = ys;",
        "third = zs; second = ys; first = xs;",
    ] {
        let proof = check(fields).unwrap().into_proof_package().unwrap();
        assert_eq!(proof, forward, "{fields}");
    }
    let err = check("third = ys; second = ys; first = xs;").unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
}

#[test]
fn projected_fields_keep_their_dependency_on_the_same_record() {
    let source = include_str!("../../book/src/examples/repack.sigmal");
    let claim = include_bytes!("../../book/src/examples/repack-claim.sigmal");
    let package = |s: &str| {
        Compiler::new()
            .check(s.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let arm = "^ p { Refl => &{ first = packet.header; second = packet.payload; }; }";
    let explicit = source.replace(
        arm,
        r"{
        Pair = &{ first : F n; second : G n first; };
        Packet = \ (i : I) -> $ { 0 } = &{ header : F i; payload : G i header; };
        P = \ (i : I) (_ : Eq I n i) -> $ { 0 } = Packet i -> Pair;
        read = ^ p : P {
            Refl => \ (r : Packet n) -> Pair = &{ first = r.header; second = r.payload; };
        };
        read packet
    }",
    );
    assert_ne!(source, explicit);
    let written = package(&explicit);
    Compiler::new().replay(&written, claim).unwrap();
    let reversed = "^ p { Refl => &{ second = packet.payload; first = packet.header; }; }";
    let alias = r"{
        &{ header; payload; } = packet;
        packet = I;
        ^ p { Refl => &{ first = header; second = payload; }; }
    }";
    let default = r"{
        _ (G m packet.header) = packet.payload;
        id = \ (T : $ { 0 }) (x : T) -> T = x;
        ^ p { Refl => &{ first = id _ packet.header; second = id (G n first) _; }; }
    }";
    for body in [arm, reversed, alias, default] {
        let s = source.replace(arm, body);
        assert_eq!(package(&s), written);
        let branded = s.replace("packet : &{", "packet : &@{} {");
        Compiler::new().check(branded.as_bytes()).unwrap();
    }
    // The header no longer needs refinement on its own. The payload
    // must still refer to the very same header selected for first.
    let fixed_header = |s: &str| {
        s.replace("(F : I ->", "(F :")
            .replace("F i", "F")
            .replace("F m", "F")
            .replace("F n", "F")
    };
    let fixed = package(&fixed_header(&explicit));
    for body in [arm, reversed, alias] {
        let s = fixed_header(&source.replace(arm, body));
        assert_eq!(package(&s), fixed);
    }
    for wrong in [
        source.replace("second = packet.payload;", "second = packet.header;"),
        source.replace(arm, "&{ first = packet.header; second = packet.payload; }"),
        source
            .replace(
                "(packet :",
                "(other : &{ header : F m; payload : G m header; }) (packet :",
            )
            .replace("first = packet.header", "first = other.header"),
    ] {
        let err = Compiler::new().check(wrong.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
    }
}

#[test]
fn only_a_real_field_path_can_select_a_carried_record() {
    let source = r"Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        Box = \ (T : $ { 0 }) -> $ { 0 } = &@{} { data : T; extra : T; };
        \ (F : Nat -> $ { 0 }) (n : Nat) (m : Nat)
          (r : &{ inner : Box (F m); }) (p : Eq Nat n m)
          -> F n = ^ p { Refl => r.inner.data; }";
    check(source);
    let changed = source.replace(
        "r.inner.data",
        "(^ r.inner { Wrap v => &{ data = v.extra; }; }).data",
    );
    assert!(reject(&changed).contains("expected type"));
    let another = source
        .replace("(r : &{", "(other : &{ inner : Box (F m); }) (r : &{")
        .replace(
            "r.inner.data",
            "(^ r.inner { Wrap _ => other; }).inner.data",
        );
    assert!(reject(&another).contains("expected type"));
}

#[test]
fn a_match_can_carry_abstract_types_and_functions_at_a_fixed_universe() {
    let source = r"Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        \ (u : Nat) (F : Nat -> $ { u }) (n : Nat) (m : Nat)
          (x : F m) (f : F m -> F m) (p : Eq Nat n m)
          -> &{ value : F n; apply : F n -> F n; } =
            ^ p { Refl => &{ value = x; apply = f; }; }";
    check(source);
    let varying = source.replace("Nat -> $ { u }", r"\ (i : Nat) -> $ { i }");
    assert!(reject(&varying).contains("expected type"));
    let row = source
        .replace("(x : F m)", "(r : &{ T : $ { u }; x : F m; })")
        .replace("value = x;", "value = r.x;");
    check(&row);
    // Even a projection of x must bind the whole record in the motive.
    let changing = row.replace("T : $ { u }", "T : $ { m }");
    assert!(reject(&changing).contains("expected type"));
}

#[test]
fn a_dependency_erased_by_one_arm_still_belongs_in_the_motive() {
    let header = r"Vec = .std.core.Vec;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        P = \ (k : Nat) -> $ { 0 } = Vec Nat k -> Nat;
        measure = \ (k : Nat) -> Vec Nat k -> Nat = ^ k : P {
            Zero => \ (_ : Vec Nat 0) -> Nat = 0;
            S j => \ (_ : Vec Nat (S j)) -> Nat = j;
        };";
    // measure 0 ignores its argument. At a general i the motive still
    // needs the first vector before it can give the second its type.
    let ty = r"\ (n : Nat) (xs : Vec Nat n) (ys : Vec Nat (measure n xs))
                 (p : Eq Nat 0 n) -> Vec Nat 0";
    let written = r"{
        Both = \ (i : Nat) (_ : Eq Nat 0 i) -> $ { 0 } =
            \ (v : Vec Nat i) -> Vec Nat (measure i v) -> Vec Nat 0;
        (^ p : Both {
            Refl => \ (_ : Vec Nat 0) (w : Vec Nat 0) -> Vec Nat 0 = w;
        }) xs ys
    }";
    for body in ["^ p { Refl => ys; }", "{ xs = 0; ^ p { Refl => ys; } }"] {
        let program = format!(
            r"{header}
            Read = {ty};
            read = {ty} = {body};
            written = {ty} = {written};
            proof : Eq Read read written = Eq.Refl Read read;
            proof"
        );
        check(&program);
    }
    let stale = written.replace("measure i v", "measure i xs");
    assert!(reject(&format!("{header} {ty} = {stale}")).contains("expected type"));
    // The dependency can also run through a projection of an earlier argument.
    let hidden = ty
        .replace("(xs : Vec Nat n)", "(xs : &{ data : Vec Nat n; })")
        .replace("measure n xs", "measure n xs.data");
    let expanded = written
        .replace("(v : Vec Nat i)", "(v : &{ data : Vec Nat i; })")
        .replace("measure i v", "measure i v.data")
        .replace("(_ : Vec Nat 0)", "(_ : &{ data : Vec Nat 0; })");
    check(&format!(
        r"{header}
        read = {hidden} = ^ p {{ Refl => ys; }};
        written = {hidden} = {expanded};
        proof : Eq ({hidden}) read written = Eq.Refl ({hidden}) read;
        proof"
    ));
    let stale = expanded.replace("measure i v.data", "measure i xs.data");
    assert!(reject(&format!("{header} {hidden} = {stale}")).contains("expected type"));
}

#[test]
fn a_computed_length_uses_both_indices_in_the_written_order() {
    let source = r"Vec = .std.core.Vec;
        Pair = \ (n : Nat) (m : Nat) -> $ { 0 } = #{ Left : Pair 0 1; Right : Pair 1 0; };
        count = \ (x : Nat) (y : Nat) -> Nat = ^ x { Zero => y; S _ => S (S y); };
        first = \ (n : Nat) (xs : Vec Nat (S n)) -> Nat = { Cons _ x _ = xs; x };
        read = \ (a : Nat) (b : Nat) (xs : Vec Nat (S (count b a))) (p : Pair a b) -> Nat =
            ^ p { Left => first 2 xs; Right => first 1 xs; };
        one = Vec.Cons Nat 0 10 (Vec.Nil Nat);
        two = Vec.Cons Nat 1 25 one;
        three = Vec.Cons Nat 2 42 two;";
    assert_eq!(
        check(&format!("{source} read 0 1 three Pair.Left")).as_nat(),
        Some(42)
    );
    assert_eq!(
        check(&format!("{source} read 1 0 two Pair.Right")).as_nat(),
        Some(25)
    );
    let wrong = source.replace("count b a", "count a b");
    assert!(reject(&format!("{wrong} read")).contains("expected type"));
}

#[test]
fn an_unused_refinement_does_not_run_a_large_recursion() {
    let source = r"Vec = .std.core.Vec;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        count = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => count k; };
        take = \ (k : Nat) (v : Vec Nat k) -> Nat = 0;
        \ (n : Nat) (ys : Vec Nat (count n)) (p : Eq Nat 10000000000 n)
          -> Nat = ^ p { Refl => BODY; }";
    for body in [
        "0",
        "take _ ys",
        "{ _ = identity 0 _ ys; 0 }",
        "{ _ (Vec Nat (count n)) = ys; 0 }",
    ] {
        check(&source.replace("BODY", body));
    }
}

#[test]
fn two_indices_give_the_same_reader_with_names_defaults_or_an_explicit_motive() {
    let source = include_str!("../../book/src/examples/adjacent-lengths.sigmal");
    let c = Compiler::new();
    let defaults = source.replace(
        "^ p { Adjacent n => addHeads n xs ys; }",
        "{ _ (Vec U32 a) = xs; _ (Vec U32 b) = ys; ^ p { Adjacent n => addHeads n _ _; } }",
    );
    assert_ne!(source, defaults);
    // Renaming the first vector puts it last in lexical key order.
    for program in [source, &defaults, &source.replace("xs", "zs")] {
        assert_eq!(c.check(program.as_bytes()).unwrap().as_u32(), Some(42));
    }
    // A constant answer agrees on this input but fails the open proof.
    let wrong = source.replace(
        "Adjacent n => addHeads n;",
        r"Adjacent n => \ (_ : Vec U32 (S n)) (_ : Vec U32 (S (S n))) -> U32 = 42;",
    );
    let err = c.check(wrong.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert_eq!(&wrong[err.span], "Eq.Refl Read read");
    let without_proof = wrong
        .replace("proof : Eq Read read expanded = Eq.Refl Read read;", "")
        .replace("read 1 2", "expanded 1 2");
    assert_eq!(
        c.check(without_proof.as_bytes()).unwrap().as_u32(),
        Some(42)
    );
    for bad in ["addHeads n ys xs", "addHeads (S n) xs ys"] {
        let wrong = source.replace("addHeads n xs ys", bad);
        let err = c.check(wrong.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(matches!(&wrong[err.span], "xs" | "ys"));
    }
}

#[test]
fn one_local_can_follow_both_indices_in_reverse_order() {
    let source = r"
        Two = \ (A : $ { 0 }) (a : Nat) (b : Nat) -> $ { 0 } = #{
            Left : A -> Two A 0 1;
            Right : A -> Two A 1 0;
        };
        first = \ (x : Two Nat 1 0) -> Nat = ^ x { Right n => n; };
        second = \ (x : Two Nat 0 1) -> Nat = ^ x { Left n => n; };
        swap = \ (b : Nat) (a : Nat) (q : Two Nat b a) (p : Two Nat a b) -> Nat =
            ^ p { Left _ => first q; Right _ => second q; };
        l = Two.Left Nat 17;
        r = Two.Right Nat 25;";
    assert_eq!(check(&format!("{source} swap 0 1 l r")).as_nat(), Some(17));
    assert_eq!(check(&format!("{source} swap 1 0 r l")).as_nat(), Some(25));
    let wrong = source.replace("first q", "second q");
    assert!(reject(&format!("{wrong} swap")).contains("expected type"));
}

#[test]
fn constructor_fields_precede_transported_values_in_every_arm() {
    let source = r"&{ Nat; } = .std.core.prelude;
        V = .vector;
        head = \ (n : Nat) (xs : V Nat n) -> Nat = ^ xs {
            Nil => 0;
            Cons _ x _ => x;
        };
        read = \ (n : Nat) (ys : V Nat n) (zs : V Nat n) (xs : V Nat n)
                  -> &{ first : Nat; second : Nat; own : Nat; } = ^ xs {
            Nil => &{ first = 10; second = 20; own = 30; };
            Cons k x _ => &{
                second = head (Nat.S k) zs;
                first = head (Nat.S k) ys;
                own = x;
            };
        };
        one = \ (x : Nat) -> V Nat 1 = V.Cons Nat 0 x (V.Nil Nat);
        pair = read 1 (one 11) (one 22) (one 33);
        nil = V.Nil Nat;
        blank = read 0 nil nil nil;";
    let c = with_vector();
    for (expr, want) in [
        ("pair.first", 11),
        ("pair.second", 22),
        ("pair.own", 33),
        ("blank.first", 10),
        ("blank.second", 20),
        ("blank.own", 30),
    ] {
        assert_eq!(
            c.check(format!("{source} {expr}").as_bytes())
                .unwrap()
                .as_nat(),
            Some(want)
        );
    }
    let wrong = source.replace("head (Nat.S k) zs", "head k zs");
    assert_eq!(
        c.check(format!("{wrong} pair").as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn having_a_proof_in_scope_cannot_change_the_type_of_a_local() {
    let c = with_vector();
    for body in ["ys", "{ _ = ^ p { Refl => 0; }; ys }"] {
        let source = format!(
            r"&{{ ... }} = .context;
            \ (n : Nat) (m : Nat) (ys : Vec Nat m) (p : Eq Nat n m) ->
                Vec Nat n = {body}"
        );
        let err = c.check(source.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert_eq!(&source[err.span], "ys");
    }
}

#[test]
fn a_short_budget_cannot_change_the_selected_value() {
    let src = br"&{ U32; wrapAdd; } = .machine;
        _ (U32) = 11;
        { T = U32; _ (T) = 22; wrapAdd _ 0 }";
    let mut c = Compiler::new();
    let mut completed = false;
    for steps in 0..256 {
        c.limits.steps = steps;
        match c.check(src) {
            Ok(value) => {
                completed = true;
                assert_eq!(value.as_u32(), Some(22));
            }
            Err(e) => {
                assert!(!completed);
                assert_eq!(e.kind, ErrorKind::Limit);
            }
        }
    }
    assert!(completed);
}
