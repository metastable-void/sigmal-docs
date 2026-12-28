// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

fn check(source: &str) -> Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}\n{source}"))
}

fn rejects(source: &str) {
    let err = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid, "{err}\n{source}");
    assert!(err.span.end <= source.len());
}

macro_rules! example {
    ($name:literal) => {
        include_str!(concat!("../../book/src/examples/", $name, ".sigmal"))
    };
}

#[test]
fn family_result_accepts_a_finite_maximum_but_not_a_retained_bound() {
    let source = r"&{ Nat; Bool; } = .std.core.prelude;
        \ (u : Nat) (v : Nat) (A : $ { u }) (B : $ { v }) (b : Bool) -> Nat = {
            T = ^ b { True => A -> B; False => #{ L(x : A); R(y : B); }; };
            0
        }";
    check(source);
    let too_high = source.replace("R(y : B)", "R(Y : $ { v })");
    let error = Compiler::new().check(too_high.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid, "{error}");
    assert!(error.message.contains("stored field exceeds"), "{error}");
    let omega = source.replace("True => A -> B", "True => \\ (n : Nat) -> $ { n }");
    let error = Compiler::new().check(omega.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported, "{error}");
    assert!(
        error.message.contains("cannot retain an inferred bound"),
        "{error}"
    );
}

#[test]
fn curried_family_parameters_form_one_checked_header() {
    let source = r"Nat = .std.core.Nat;
        Pair = \ (A : $ { 0 }) -> ($ { 0 } -> $ { 0 }) =
            \ (B : $ { 0 }) -> $ { 0 } = #{ Make(x : A)(y : B); More(rest : Pair A B); };
        Pair.Make Nat Nat 2 3";
    check(source);
    let grouped = source.replace(
        "\\ (A : $ { 0 }) -> ($ { 0 } -> $ { 0 }) =\n            \\ (B : $ { 0 })",
        "\\ (A : $ { 0 }) (B : $ { 0 })",
    );
    assert_ne!(grouped, source);
    check(&grouped);
    let common = source.strip_suffix("Pair.Make Nat Nat 2 3").unwrap();
    check(&format!(
        "{common} Other = \\ (A : $ {{ 0 }}) (B : $ {{ 0 }}) -> $ {{ 0 }} = #{{
            Make(x : A)(y : B); More(rest : Other A B);
        }}; value : Other Nat Nat = Pair.Make Nat Nat 2 3; value"
    ));
    check(
        r"Nat = .std.core.Nat; key = @{};
        Pair = \ (A : $ { 0 }) -> ($ { 0 } -> $ { 0 }) =
            \ (B : $ { 0 }) -> $ { 0 } = #@ @{ key } { Make(x : A)(y : B); };
        Other = \ (A : $ { 0 }) (B : $ { 0 }) -> $ { 0 } =
            #@ @{ key } { Make(x : A)(y : B); };
        value : Other Nat Nat = Pair.Make Nat Nat 2 3; value",
    );
    rejects(&source.replace("($ { 0 } -> $ { 0 })", "(Nat -> $ { 0 })"));
    rejects(
        r"N = .std.core.Nat; B = .std.core.Bool;
        Tag = \ (A : $ { 0 }) -> ($ { 0 } -> $ { 0 }) =
            \ (X : $ { 0 }) -> $ { 0 } = #{ Make(x : X); };
        v : Tag N N = (Tag B).Make N 3; v",
    );
    let ascribed = source
        .replace(
            "=\n            \\ (B : $ { 0 })",
            "=\n            ((\\ (B : $ { 0 })",
        )
        .replace(
            "};\n        Pair.Make",
            "}) : $ { 0 } -> $ { 0 });\n        Pair.Make",
        );
    assert!(ascribed.contains("}) : $ { 0 } -> $ { 0 });"));
    check(&ascribed);
    rejects(&ascribed.replace(") : $ { 0 } -> $ { 0 });", ") : Nat -> $ { 0 });"));
}

#[test]
fn curried_family_keeps_its_index_after_the_uniform_parameter() {
    let source = r"N = .std.core.Nat;
        D = \ (A : $ { 0 }) -> (N -> $ { 0 }) =
            \ (n : N) -> $ { 0 } = #{
                Nil : D A 0;
                Cons : \ (m : N) -> A -> D A m -> D A (N.S m);
            };
        D.Cons N 0 7 (D.Nil N)";
    check(source);
    rejects(&source.replace("\\ (m : N) -> A ->", "A ->"));
}

#[test]
fn identity_proof_replays_and_changing_the_endpoint_fails() {
    for src in [example!("closed-identity"), example!("lambda-proof")] {
        check(src);
        let changed = src.replace(" Unary.Zero =", " (Unary.Next Unary.Zero) =");
        assert_ne!(src, changed);
        rejects(&changed);
    }
    let mut compiler = Compiler::new();
    compiler
        .add_unit("proof", example!("closed-identity").as_bytes())
        .unwrap();
    compiler.check(b".proof").unwrap();
}

#[test]
fn constructor_qualification_and_factories() {
    for source in [
        example!("computed-constructor"),
        example!("computed-receiver"),
        example!("discarded-child"),
        example!("inline-factory"),
        example!("local-index"),
        example!("nested-factory"),
        example!("nested-initializer"),
        example!("ordered-family"),
        example!("packed-type"),
        example!("projected-constructors"),
        example!("qualified-constructors"),
        example!("record-factory"),
        example!("record-inference"),
        example!("recursive-call"),
        example!("return-factory"),
    ] {
        check(source);
    }
    rejects(&example!("qualified-constructors").replace("J.Mark z", "(J z).Mark z"));
    rejects(&example!("ordered-family").replace("= T;", "= T -> T;"));
    rejects(&example!("packed-type").replace("$ { 1 }", "$ { 0 }"));
    rejects(&example!("discarded-child").replace("(Unary.Next tag)", "Unary"));
}

#[test]
fn a_specialized_fold_can_agree_with_a_plain_match_in_either_order() {
    let definitions = r"N = #{ Z; S(k : N); };
        B = #{ Yes; No; };
        Eq = \ (x : N -> N) (y : N -> N) -> $ { 0 } = #{ Refl : Eq x x; };
        pred = \ (n : N) -> N = ^ n { Z => N.Z; S k => k; };
        choose = \ (b : B) (n : N) -> N = ^ n {
            Z => N.Z;
            S k => ^ b { Yes => choose b k; No => k; };
        };";
    for endpoints in ["pred (choose B.No)", "(choose B.No) pred"] {
        let source = format!("{definitions} p : Eq {endpoints} = Eq.Refl pred; p");
        check(&source);
        rejects(&source.replace("B.No", "B.Yes"));
    }
}

#[test]
fn a_signature_cannot_recover_an_erased_index_from_an_outer_scope() {
    let src = example!("computed-constructor")
        .replace("D = ", "i = Unary.Zero; D = ")
        .replace("= k) Unary.Zero", "= k) i");
    assert!(src.contains("= k) i"));
    rejects(&src);
    rejects(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ Zero : D n; Step : D 0 -> D n; }; D",
    );
    rejects(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ Zero; Step : D 0; }; D",
    );
    check(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ Zero : D 0; Step : \ (n : N) -> D 0 -> D n; };
        D.Step 3 D.Zero",
    );
    rejects(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { 0 } = #{ Zero : D 0; Step : \ (n : N) -> D 0 -> D n; };
        D.Step 3 (D.Step 1 D.Zero)",
    );
}

#[test]
fn positivity_and_universe_bounds_apply_before_use() {
    for src in [
        "D = #{ K : D -> .std.core.Nat; };",
        "D = #{ K : (D -> D) -> D; };",
        "D = #{ K : &{ bad : D -> D; } -> D; };",
        "D = #{ K : #{ W(x : D); } -> D; };",
        r"W = \ (A : $ { 0 }) -> $ { 0 } = #{ K(x : A); }; D = #{ K : W D -> D; };",
        r"D = \ (A : $ { 0 }) -> $ { 0 } = #{ K : D (D A); };",
        r"D = #{ K(x : $ { 0 }); };",
        r"D = #{ K : (\ (X : $ { 0 }) -> .std.core.Nat) -> D; };",
        r"D = \ (n : .std.core.Nat) -> $ { n } = #{ K : D 0; };",
        r"D = \ (n : .std.core.Nat) -> $ { n } = #{ K(A : $ { 0 }); };",
        r"D = #{ K : (\ (T : $ { 0 }) -> $ { 0 } = T -> .std.core.Nat) D -> D; };",
    ] {
        rejects(src);
    }
    check("D : $ { 1 } = #{ K(A : $ { 0 }); }; D.K (.std.core.Nat)");
    rejects("D : $ { 0 } = #{ K(A : $ { 0 }); }; D");
    rejects(
        r"Neg = \ (F : $ { 0 }) -> $ { 0 } = F -> .std.core.Nat;
        Bad = #{ K : Neg Bad -> Bad; }; Bad",
    );
    rejects(
        r"Wrap = \ (F : $ { 0 }) -> $ { 1 } = \ (A : $ { 0 }) -> F;
        Bad = #{ K : Wrap Bad; }; Bad",
    );
    check(
        r"N = .std.core.Nat;
        D = \ (n : N) -> $ { (\ (_ : N) -> N = 0) n } = #{ K : D 0; }; D.K",
    );
    check(r"D = \ (D : $ { 0 }) -> $ { 0 } = #{ Keep(x : D); }; D.Keep (.std.core.Nat) 42");
    check(r"D = #{ Stop; More : &{ next : .std.core.Nat -> D; } -> D; }; D.Stop");
    check(
        r"D = \ (u : .std.core.Nat) (A : $ { u }) -> $ { u } = #{ Put(x : A); };
        D.Put 0 (.std.core.Nat) 42",
    );
}

#[test]
fn families_compare_under_distinct_self_binders() {
    let types = r"Left = #{ Zero; Next : Left -> Left; };
        Right = #{ Next : Right -> Right; Zero; };
        Layer = #{ Zero; Next : Left -> Layer; };";
    check(&format!("{types} v : Left = Right.Next Right.Zero; v"));
    rejects(&format!("{types} v : Layer = Left.Next Left.Zero; v"));
    rejects(&format!("{types} v : Left = Layer.Next Left.Zero; v"));
    let captured = r"make = \ (A : $ { 0 }) -> $ { 0 } = {
        D = #{ Empty; More : A -> D -> D; }; D
    };
    N = make (.std.core.Nat); W = make (.machine.U32);";
    check(&format!("{captured} v : N = N.More 5 N.Empty; v"));
    rejects(&format!("{captured} v : N = W.More 5 W.Empty; v"));
}

#[test]
fn a_consumer_can_use_the_lifted_list_and_reject_a_different_payload() {
    let mut c = Compiler::new();
    c.add_unit("copy", example!("captured-list").as_bytes())
        .unwrap();
    let client = example!("captured-list-client");
    let source = format!("f = {{ {client} }}; f 40");
    assert_eq!(c.check(source.as_bytes()).unwrap().as_u32(), Some(42));
    let wrong = client.replace(".copy U32 ones", ".copy (.std.core.Nat) ones");
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_local_header_can_capture_its_universe_without_storing_a_field() {
    let source = r"N = .std.core.Nat;
        make = \ (n : N) -> $ { n } = { D : $ { n } = #{ K; }; D };
        Explicit = \ (u : N) -> $ { u } = #{ K; };
        x : Explicit 2 = (make 2).K; x";
    check(source);
    rejects(&source.replace("Explicit 2", "Explicit 1"));
}

#[test]
fn stored_fields_are_bound_in_order_after_uniform_parameters() {
    let src = r"N = .std.core.Nat;
        Pair = \ (A : $ { 0 }) -> $ { 0 } = #{ Make(left : A)(right : A); };
        right = \ (p : Pair N) -> N = ^ p { Make _ y => y; };
        p = (Pair N).Make 1 2;";
    assert_eq!(check(&format!("{src} right p")).as_nat(), Some(2));
    assert_eq!(check(&format!("{src} Make x _ = p; x")).as_nat(), Some(1));
    rejects(&format!("{src} Make x x = p; x"));
    rejects(&format!("{src} Make x = p; x"));
    rejects(&format!("{src} Make x _ = p; x = 7; x"));
    rejects(&format!("{src} ^ p {{ Make _ x y => x; }}"));
    rejects(&format!("{src} ^ p {{ Make x x => x; }}"));
    rejects("D = #{ Yes(x : .std.core.Nat); No; }; Yes _ = D.Yes 0; 0");
    check("^ ({}) { unit => 42; }");
}

#[test]
fn match_motives_check_at_fresh_indices_and_all_branches() {
    check(example!("unit-elimination"));
    let src = r"&{ Bool; Nat; } = .std.core.prelude;
        Pick = \ (b : Bool) -> $ { 0 } = ^ b { True => Nat; False => Bool; };
        choose = \ (b : Bool) -> Pick b = ^ b : Pick {
            True => 7; False => Bool.False;
        };
        choose Bool.True";
    assert_eq!(check(src).as_nat(), Some(7));
    rejects(&src.replace("False => Bool.False", "False => 7"));
    rejects(&src.replace(": Pick {", ": Pick b {"));
    rejects(&src.replace("-> Pick b =", "-> Nat ="));
    let eq = r"N = .std.core.Nat;
        Eq = \ (x : N) (y : N) -> $ { 0 } = #{ Refl : Eq x x; };
        P = \ (y : N) (_ : Eq 3 y) -> $ { 0 } = N;
        ^ Eq.Refl 3 : P { Refl => 7; }";
    assert_eq!(check(eq).as_nat(), Some(7));
    rejects(&eq.replace("Eq 3 y", "Eq 3 3"));
    rejects(&eq.replace("(y : N) (_ : Eq 3 y)", "(_ : Eq 3 3)"));
}

#[test]
fn matching_does_not_let_a_field_escape_into_the_result_type() {
    let src = r"N = .std.core.Nat;
        D = \ (_ : N) -> $ { 1 } = #{ K(T : $ { 0 })(x : T); };
        v = D.K 0 N 4;";
    rejects(&format!("{src} ^ v {{ K _ x => x; }}"));
    rejects(&format!("{src} K _ x = v; x"));
    check(&format!("{src} ^ v {{ K A _ => A; }}"));
}

#[test]
fn proof_and_single_constructor_reduce_before_codegen() {
    let src = example!("checked-unpack");
    let ir = check(src).llvm_ir("addTwo", 1).unwrap();
    assert_eq!(
        ir,
        check(
            r"&{ U32; wrapAdd; } = .machine;
        \ (x : U32) -> U32 = wrapAdd x 2"
        )
        .llvm_ir("addTwo", 1)
        .unwrap()
    );
    assert_eq!(check(&format!("{{ {src} }} 40")).as_u32(), Some(42));
    rejects(&src.replace("Same U32 y x", "Same U32 y (wrapAdd x 1)"));
}

#[test]
fn match_headers_compute_each_field() {
    let src = example!("match-headers");
    for (key, result) in [
        ("projected", 42),
        ("chosen", 5),
        ("applied", 9),
        ("sigils", 7),
        ("caret", 19),
        ("picked", 17),
    ] {
        let unit = check(&format!(
            "&{{ Bool; Nat; }} = .std.core.prelude; {{ {src} }}.{key}"
        ));
        assert_eq!(unit.as_nat(), Some(result));
    }
}
