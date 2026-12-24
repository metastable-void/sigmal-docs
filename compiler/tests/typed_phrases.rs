// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const HEADER: &str = "&{ Nat; Bool; } = .std.core.prelude; Choice = #{ One (n : Nat); Empty; };";

fn check(body: &str) -> sigmal::Checked {
    let source = format!("{HEADER} {body}");
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{source}"))
}

fn reject(body: &str) -> String {
    let source = format!("{HEADER} {body}");
    let error = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid, "{error}\n{source}");
    error.message
}

#[test]
fn expression_ascription_checks_the_value() {
    assert_eq!(check("(3 : Nat)").as_nat(), Some(3));
    assert_eq!(check("x : Nat = 3; (x : Nat)").as_nat(), Some(3));
    assert_eq!(
        check("id = \\ (n : Nat) -> Nat = n; (id : Nat -> Nat) 3").as_nat(),
        Some(3)
    );
    assert_eq!(
        check("id = \\ (n : Nat) -> Nat = n; (id 3 : Nat)").as_nat(),
        Some(3)
    );
    assert!(reject("(3 : Bool)").contains("expected type"));
    reject("(3 : Nat : Nat)");
    reject("\\ x : Nat -> Nat = x");
    check("site = (@{} : .std.core.Sym); site");
}

#[test]
fn a_colon_after_an_annotation_needs_grouping() {
    assert_eq!(check("x : (Nat : $ { 0 }) = 3; x").as_nat(), Some(3));
    assert_eq!(
        check("id = \\ (n : (Nat : $ { 0 })) -> Nat = n; id 3").as_nat(),
        Some(3)
    );
    assert_eq!(
        check("(\\ (f : Nat -> Nat) -> Nat = f 3) (\\ (n : Nat) -> Nat = n)").as_nat(),
        Some(3)
    );
    check("($ { 0 } -> Nat : $ { 1 })");
    assert_eq!(
        check("T : $ { 0 } = Nat; f : (T : $ { 0 }) -> Nat = \\ (_ : Nat) -> Nat = 7; f 3")
            .as_nat(),
        Some(7)
    );
    check("(\\ (_ : $ { 0 }) -> Nat : $ { 1 })");
    check("\\ (_ : $ { 0 }) -> (Nat : $ { 0 })");
    check("id = \\ (T : $ { 0 }) -> $ { 0 } = T; (id \\ (n : Nat) -> Nat : $ { 0 })");
    check("_ (Nat : $ { 0 }) = 3; 4");
    assert_eq!(
        check("^ (Choice.One 3 : Choice) { One n => n; Empty => 0; }").as_nat(),
        Some(3)
    );
    for source in [
        "x : Nat : $ { 0 } = 3; x",
        "_ Nat : $ { 0 } = 3; 4",
        "\\ (n : Nat : $ { 0 }) -> Nat = n",
        "\\ (_ : $ { 0 }) -> Nat : $ { 0 }",
        "(\\ (n : Nat) -> Nat = n : Nat : Nat -> Nat) 3",
        "id = \\ (f : Nat -> Nat) -> Nat -> Nat = f; id \\ (n : Nat) -> Nat = n : Nat : Nat -> Nat",
        "\\ (n : Nat) -> Nat : $ { 0 } = n",
        "^ Choice.One 3 : Nat : Nat { One n => n; Empty => 0; }",
        "R = &{ x : Nat : $ { 0 }; }; R",
        "E = #{ C : E : $ { 0 }; }; E.C",
        "&{ x : Nat : $ { 0 }; } = &{ x = 3; }; x",
        "^ Choice.One 3 { One (n : Nat : $ { 0 }) => n; Empty => 0; }",
    ] {
        reject(source);
    }
}

#[test]
fn pattern_annotations_check_constructor_field_types() {
    assert_eq!(
        check("^ Choice.One 3 { One (n : Nat) => n; Empty => 0; }").as_nat(),
        Some(3)
    );
    assert_eq!(
        check("Unique = #{ Only (n : Nat); }; Only (n : Nat) = Unique.Only 3; n").as_nat(),
        Some(3)
    );
    check("^ Choice.One 3 { One (_ : Nat) => 0; Empty => 0; }");
    assert_eq!(
        check("key = .std.core.TextSym \"field\"; ^ Choice.One 3 { One (@{ key } : Nat) => @{ key }; Empty => 0; }").as_nat(),
        Some(3)
    );
    assert_eq!(
        check("Shadow = #{ Wrap (Nat : Nat); }; ^ Shadow.Wrap 3 { Wrap (Nat : Nat) => Nat; }")
            .as_nat(),
        Some(3)
    );
    reject("Pair = #{ Make (a : Nat) (b : Nat); }; ^ Pair.Make 1 2 { Make (a : b) b => a; }");
    assert!(
        reject("^ Choice.One 3 { One (n : Bool) => n; Empty => 0; }")
            .contains("pattern binder annotation")
    );
    assert!(
        reject("Unique = #{ Only (n : Nat); }; Only (n : Bool) = Unique.Only 3; n")
            .contains("pattern binder annotation")
    );
    reject("^ Choice.One 3 { One(n) => n; Empty => 0; }");
}

#[test]
fn record_selection_annotations_check_field_types() {
    assert_eq!(
        check("&{ value : Nat; } = &{ value = 3; }; value").as_nat(),
        Some(3)
    );
    assert_eq!(
        check("&{ value = n : Nat; } = &{ value = 3; }; n").as_nat(),
        Some(3)
    );
    assert!(
        reject("&{ value : Bool; } = &{ value = 3; }; value").contains("field binder annotation")
    );
}

#[test]
fn indexed_field_annotation_uses_constructor_refinement() {
    let vector = r"Vec = \ (A : $ { 0 }) (n : Nat) -> $ { 0 } = #{
        Nil : Vec A 0;
        Cons : \ (k : Nat) -> A -> Vec A k -> Vec A (Nat.S k);
    };
    read = \ (n : Nat) (v : Vec Nat (Nat.S n)) -> Nat = ^ v {
        Cons (k : Nat) (x : Nat) (tail : Vec Nat n) => x;
    };
    read 0 (Vec.Cons Nat 0 3 (Vec.Nil Nat))";
    assert_eq!(check(vector).as_nat(), Some(3));
}

#[test]
fn the_lambda_argument_fixture_checks_its_groupings() {
    let source = include_str!("../../book/src/examples/lambda-arguments.sigmal");
    for (field, expected) in [
        ("bare", 11),
        ("grouped", 9),
        ("projected", 7),
        ("constant", 7),
        ("scoped", 13),
    ] {
        let checked = Compiler::new()
            .check(format!("{source}.{field}").as_bytes())
            .unwrap_or_else(|err| panic!("{field}: {err}"));
        assert_eq!(checked.as_nat(), Some(expected), "{field}");
    }
    let ungrouped = source.replace(
        "callAt (\\ (x : Nat) -> Nat = x) 9",
        "callAt \\ (x : Nat) -> Nat = x 9",
    );
    assert_ne!(ungrouped, source);
    let ungrouped = format!("{ungrouped}.grouped");
    let error = Compiler::new().check(ungrouped.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(error.message, "expected a function");
}
