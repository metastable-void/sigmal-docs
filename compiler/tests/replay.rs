// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

include!("../../book/src/examples/cbor-items.rs");

const IDENTITY: &[u8] = include_bytes!("../../book/src/examples/closed-identity.cbor");
const CLAIM: &[u8] = include_bytes!("../../book/src/examples/identity-claim.sigmal");

fn bytes(t: &Item) -> Vec<u8> {
    let mut out = Vec::new();
    encode(t, &mut out);
    out
}

fn edit<'a>(root: &'a mut Item, path: &[usize]) -> &'a mut Item {
    let mut t = root;
    for &i in path {
        let Array(xs) = t else {
            panic!("expected array")
        };
        t = &mut xs[i];
    }
    t
}

macro_rules! a {
    ($($v:expr),* $(,)?) => {Array(vec![$($v),*])}
}

fn universe(n: u64) -> Item {
    a![Uint(2), Uint(n)]
}
fn var(n: u64) -> Item {
    a![Uint(0), Uint(n)]
}
fn family(n: u64) -> Item {
    a![Uint(10), Uint(n)]
}
fn key(name: &str) -> Item {
    a![Uint(0), Text(name.into())]
}
fn ctor(name: &str) -> Item {
    a![Uint(11), Uint(0), key(name)]
}
fn app(f: Item, x: Item) -> Item {
    a![Uint(5), f, x]
}
fn lam(a: Item, b: Item) -> Item {
    a![Uint(4), a, b]
}
fn pi(a: Item, b: Item) -> Item {
    a![Uint(3), a, b]
}
fn package(claim: Item, proof: Item) -> Item {
    a![
        Text("sigmal-proof".into()),
        Uint(1),
        Text("first".into()),
        a![],
        a![],
        a![],
        claim,
        proof
    ]
}
fn profile_package(role: &str, claim: Item, proof: Item) -> Item {
    let mut p = package(claim, proof);
    *edit(&mut p, &[1]) = Uint(2);
    *edit(&mut p, &[4]) = a![a![Text("profile".into()), Text(role.into())]];
    p
}

#[test]
fn inferred_level_is_reconstructed_from_checked_terms() {
    let nat = family(0);
    let bound = a![Uint(29), nat.clone(), a![Uint(26), var(0)]];
    let sort = a![Uint(25), bound.clone()];
    let value = pi(nat.clone(), a![Uint(20), var(0)]);
    let proof = a![Uint(6), sort, value, ctor("Zero")];
    let mut p = profile_package("Nat", nat, proof);
    *edit(&mut p, &[1]) = Uint(6);
    Compiler::new()
        .replay(&bytes(&p), b".std.core.Nat")
        .unwrap();
    let mut successor = p.clone();
    *edit(&mut successor, &[7, 1, 1]) = a![Uint(27), Uint(1), bound.clone()];
    *edit(&mut successor, &[7, 2]) = a![Uint(25), bound.clone()];
    Compiler::new()
        .replay(&bytes(&successor), b".std.core.Nat")
        .unwrap();
    let mut maximum = p.clone();
    *edit(&mut maximum, &[7, 1, 1]) = a![Uint(28), bound.clone(), bound];
    Compiler::new()
        .replay(&bytes(&maximum), b".std.core.Nat")
        .unwrap();

    let mut bad = p.clone();
    *edit(&mut bad, &[7, 1, 1, 2, 1]) = universe(0);
    reject(&bad, b".std.core.Nat", ErrorKind::Invalid, "wrong type");
    let mut bad = p.clone();
    *edit(&mut bad, &[7, 1, 1, 2, 1]) = var(1);
    reject(
        &bad,
        b".std.core.Nat",
        ErrorKind::Invalid,
        "variable out of scope",
    );
    let mut bad = p.clone();
    *edit(&mut bad, &[1]) = Uint(5);
    reject(
        &bad,
        b".std.core.Nat",
        ErrorKind::Invalid,
        "unknown term form",
    );
    let mut bad = p;
    *edit(&mut bad, &[7, 1, 1, 2]) = a![Uint(27), Uint(u64::MAX), a![Uint(26), var(0)]];
    reject(&bad, b".std.core.Nat", ErrorKind::Limit, "limit");
}

#[test]
fn deeply_nested_inferred_level_exhausts_the_checker_depth() {
    let finite = a![Uint(26), a![Uint(19), a![Uint(0)], Uint(0)]];
    let mut level = finite.clone();
    for _ in 0..96 {
        level = a![Uint(28), level, finite.clone()];
    }
    let mut p = profile_package(
        "Nat",
        family(0),
        a![Uint(6), a![Uint(25), level], ctor("Zero"), ctor("Zero")],
    );
    *edit(&mut p, &[1]) = Uint(6);
    reject(
        &p,
        b".std.core.Nat",
        ErrorKind::Limit,
        "normalization depth limit",
    );
}
fn changed(path: &[usize], replacement: Item) -> Item {
    let mut p = decode(IDENTITY).unwrap();
    *edit(&mut p, path) = replacement;
    p
}
fn reject(p: &Item, ty: &[u8], kind: ErrorKind, reason: &str) {
    let b = bytes(p);
    let e = Compiler::new().replay(&b, ty).unwrap_err();
    assert_eq!(e.unit.as_deref(), Some("<proof>"), "{e}");
    assert_eq!(e.span, 0..b.len());
    assert_eq!(e.kind, kind, "{e}");
    assert!(e.message.contains(reason), "{e}");
}

#[test]
fn independent_request_and_evidence() {
    let mut c = Compiler::new();
    c.add_unit("claim", CLAIM).unwrap();
    c.replay(IDENTITY, b".claim").unwrap();
    let wrong = std::str::from_utf8(CLAIM).unwrap().replace(
        "Unary.Zero Unary.Zero",
        "Unary.Zero (Unary.Next Unary.Zero)",
    );
    reject(
        &decode(IDENTITY).unwrap(),
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
    assert_eq!(c.replay(IDENTITY, b"42").unwrap_err().unit, None);
    let next = app(ctor("Next"), ctor("Zero"));
    reject(
        &changed(&[7, 2], next),
        CLAIM,
        ErrorKind::Invalid,
        "wrong type",
    );
    // The altered definition is still scoped. It is ill typed even if unused.
    let mut p = changed(&[5, 0, 1, 1], universe(1));
    *edit(&mut p, &[6, 1, 2]) = ctor("Zero");
    reject(&p, CLAIM, ErrorKind::Invalid, "wrong type");
    reject(
        &changed(&[6], ctor("Zero")),
        CLAIM,
        ErrorKind::Invalid,
        "expected a type",
    );
}

#[test]
fn identity_function_and_let_keep_the_written_domains() {
    let ty = pi(universe(0), pi(var(0), var(1)));
    let id = lam(universe(0), lam(var(0), var(0)));
    let expected = br"\ (A : $ { 0 }) -> A -> A";
    let p = package(ty.clone(), id.clone());
    let b = bytes(&p);
    assert_eq!(list(&p).unwrap().len(), 8);
    assert_eq!(b.len(), 50);
    Compiler::new().replay(&b, expected).unwrap();
    let mut p = package(ty.clone(), a![Uint(6), ty, id, var(0)]);
    Compiler::new().replay(&bytes(&p), expected).unwrap();
    *edit(&mut p, &[7, 2, 1]) = universe(1);
    reject(&p, expected, ErrorKind::Invalid, "wrong type");

    let mut nested = package(
        pi(universe(0), pi(var(0), var(1))),
        lam(
            universe(0),
            lam(
                var(0),
                a![
                    Uint(6),
                    var(1),
                    var(0),
                    a![Uint(6), universe(1), universe(0), var(1)]
                ],
            ),
        ),
    );
    Compiler::new()
        .replay(&bytes(&nested), br"\ (A : $ { 0 }) (a : A) -> A")
        .unwrap();
    *edit(&mut nested, &[7, 2, 2, 3, 3, 1]) = Uint(0);
    reject(
        &nested,
        br"\ (A : $ { 0 }) (a : A) -> A",
        ErrorKind::Invalid,
        "wrong type",
    );
    let unchecked_annotation = package(
        universe(1),
        a![
            Uint(6),
            app(lam(universe(0), universe(1)), universe(0)),
            universe(0),
            var(0)
        ],
    );
    reject(
        &unchecked_annotation,
        br"$ { 1 }",
        ErrorKind::Invalid,
        "argument type mismatch",
    );
}

#[test]
fn standard_natural_constructors_convert_to_compact_numbers() {
    let natural = family(0);
    let zero = ctor("Zero");
    let one = a![Uint(19), a![Uint(0)], Uint(1)];
    let successor = app(ctor("S"), zero.clone());
    let function = pi(natural, universe(0));
    let dependent = |a: Item, b: Item| {
        let applies = |index, value| app(var(index), value);
        profile_package(
            "Nat",
            pi(function.clone(), pi(applies(0, a.clone()), applies(1, b))),
            lam(function.clone(), lam(applies(0, a), var(0))),
        )
    };
    for (a, b, valid) in [
        (zero.clone(), a![Uint(19), a![Uint(0)], Uint(0)], true),
        (successor.clone(), one.clone(), true),
        (one.clone(), successor.clone(), true),
        (successor, a![Uint(19), a![Uint(0)], Uint(0)], false),
    ] {
        let mut compiler = Compiler::new();
        compiler
            .add_portable_package("p", bytes(&dependent(a, b)))
            .unwrap();
        assert_eq!(compiler.check(b".p").is_ok(), valid);
    }
    let mut alias = dependent(app(a![Uint(1), Uint(0)], zero), one);
    *edit(&mut alias, &[5]) = a![a![pi(family(0), family(0)), ctor("S")]];
    let mut compiler = Compiler::new();
    compiler.add_portable_package("p", bytes(&alias)).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn constructor_split_and_positivity_are_rechecked() {
    let bad = pi(family(0), family(0));
    reject(
        &changed(&[4, 0, 2, 1, 1, 0], bad),
        CLAIM,
        ErrorKind::Invalid,
        "function domain",
    );
    reject(
        &changed(&[4, 0, 2, 1, 1, 0], universe(0)),
        CLAIM,
        ErrorKind::Invalid,
        "stored field",
    );
    // Refl now returns Same A y x. Both x and y become unavailable.
    reject(
        &changed(&[4, 1, 2, 0, 2, 1, 2], var(0)),
        CLAIM,
        ErrorKind::Invalid,
        "removed index",
    );
    reject(
        &changed(&[4, 0, 2, 0, 2], pi(family(0), family(0))),
        CLAIM,
        ErrorKind::Invalid,
        "constructor result",
    );
    reject(
        &changed(&[4, 0, 2, 1, 1, 0], ctor("Zero")),
        CLAIM,
        ErrorKind::Invalid,
        "not declared yet",
    );
}

#[test]
fn telescope_scope_and_record_entry_scope_differ() {
    let row = a![
        Uint(7),
        a![a![key("T"), universe(0)], a![key("value"), var(0)]]
    ];
    let value = a![
        Uint(8),
        row,
        a![a![key("value"), ctor("Zero")], a![key("T"), family(0)]]
    ];
    let get = a![Uint(9), value, key("value")];
    let mut p = changed(&[6, 1, 2], get);
    Compiler::new().replay(&bytes(&p), CLAIM).unwrap();
    *edit(&mut p, &[6, 1, 2, 1, 2, 0, 1]) = var(0);
    reject(&p, CLAIM, ErrorKind::Invalid, "variable out of scope");
    *edit(&mut p, &[6, 1, 2, 1, 2, 0, 1]) = family(0);
    reject(&p, CLAIM, ErrorKind::Invalid, "wrong type");
    *edit(&mut p, &[6, 1, 2, 1, 2, 0, 0]) = key("T");
    reject(&p, CLAIM, ErrorKind::Invalid, "duplicate key");
}

fn numeral(n: u64) -> Item {
    a![Uint(18), ctor("Zero"), ctor("Next"), Uint(n)]
}
fn fold(n: u64) -> Item {
    let motive = lam(family(0), family(0));
    let step = lam(family(0), lam(family(0), var(0)));
    a![
        Uint(12),
        Uint(0),
        Uint(0),
        a![],
        motive,
        a![a![key("Zero"), ctor("Zero")], a![key("Next"), step]],
        a![],
        numeral(n)
    ]
}

#[test]
fn eliminator_checks_all_arms_before_selecting_one() {
    let p = changed(&[6, 1, 2], fold(4));
    Compiler::new().replay(&bytes(&p), CLAIM).unwrap();
    let mut p = changed(&[6, 1, 2], fold(0));
    *edit(&mut p, &[6, 1, 2, 5, 1, 1]) = lam(family(0), var(0));
    reject(&p, CLAIM, ErrorKind::Invalid, "wrong type");
    *edit(&mut p, &[6, 1, 2, 2]) = Uint(1);
    reject(&p, CLAIM, ErrorKind::Invalid, "wrong motive universe");
    *edit(&mut p, &[6, 1, 2, 3]) = a![ctor("Zero")];
    reject(&p, CLAIM, ErrorKind::Invalid, "family parameters");
}

#[test]
fn an_inferred_motive_level_cannot_depend_on_the_scrutinee() {
    let motive = lam(family(0), a![Uint(20), var(0)]);
    let proof = a![
        Uint(12),
        Uint(0),
        a![],
        motive,
        a![a![key("S"), family(0)], a![key("Zero"), family(0)]],
        a![],
        ctor("Zero")
    ];
    let mut package = profile_package("Nat", universe(0), proof);
    *edit(&mut package, &[1]) = Uint(5);
    reject(
        &package,
        b"$ { 0 }",
        ErrorKind::Invalid,
        "motive universe varies",
    );
}

fn omega_row() -> Item {
    a![
        Uint(7),
        a![a![key("n"), family(0)], a![key("A"), a![Uint(20), var(0)]]]
    ]
}

#[test]
fn version_five_replays_an_inferred_omega_motive() {
    let row = omega_row();
    let answer = a![
        Uint(8),
        row.clone(),
        a![a![key("n"), ctor("Zero")], a![key("A"), family(0)]]
    ];
    let proof = a![
        Uint(12),
        Uint(0),
        a![],
        lam(family(0), row.clone()),
        a![
            a![key("Zero"), answer.clone()],
            a![key("S"), lam(family(0), lam(row.clone(), answer))]
        ],
        a![],
        ctor("Zero")
    ];
    let mut package = profile_package("Nat", row, proof);
    *edit(&mut package, &[1]) = Uint(5);
    Compiler::new()
        .replay(&bytes(&package), b"&{ n : .std.core.Nat; A : $ { n }; }")
        .unwrap();
}

#[test]
fn an_imported_written_omega_motive_is_rejected() {
    let nat = family(0);
    let claim = pi(
        nat.clone(),
        a![Uint(25), a![Uint(29), nat.clone(), a![Uint(26), var(0)]]],
    );
    let mut package = profile_package("Nat", claim, lam(nat, omega_row()));
    *edit(&mut package, &[1]) = Uint(6);
    let mut compiler = Compiler::new();
    compiler.add_portable_package("m", bytes(&package)).unwrap();
    let source = br"Nat = .std.core.Nat;
        \ (x : Nat) -> .m x = ^ x : .m {
            Zero => &{ n = 0; A = Nat; };
            S y => &{ n = 0; A = Nat; };
        }";
    let error = compiler.check(source).unwrap_err();
    assert!(error.message.contains("finite motive universe"), "{error}");
    let omitted = std::str::from_utf8(source)
        .unwrap()
        .replace("^ x : .m {", "^ x {");
    compiler.check(omitted.as_bytes()).unwrap();
}

#[test]
fn a_general_family_cannot_use_an_imported_inferred_result_level() {
    let nat = family(0);
    let omega = a![Uint(29), nat, a![Uint(26), var(0)]];
    let mut package = profile_package(
        "Nat",
        a![Uint(25), a![Uint(27), Uint(1), omega.clone()]],
        a![Uint(25), omega],
    );
    *edit(&mut package, &[1]) = Uint(6);
    let mut compiler = Compiler::new();
    compiler
        .add_portable_package("omega", bytes(&package))
        .unwrap();
    compiler.check(b"Big : $ { 1 } = #{ Mk; }; Big").unwrap();
    let error = compiler.check(b"Big : .omega = #{ Mk; }; Big").unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(
        error.message.contains("cannot retain an inferred bound"),
        "{error}"
    );
    assert!(error.span.start > 0, "{error}");
    let wrapper = br"&{ Sym; } = .std.core;
        W = \ (b : Sym) (R : .omega) -> .omega = #{
            Wrap : R -> W b R;
        }; W";
    compiler
        .check(wrapper)
        .unwrap()
        .into_proof_package()
        .unwrap();
    let equivalent = br#"&{ Sym; Nat; TextSym; } = .std.core;
        W = \ (b : Sym) (R : .omega) -> .omega = #{
            Wrap : R -> W b R;
        };
        R = &{ n : Nat; A : $ { n }; };
        Manual = W (TextSym "Item") R;
        Auto = &@ Item { n : Nat; A : $ { n }; };
        same : Manual = Auto.Wrap (&{ n = 0; A = Nat; });
        same"#;
    compiler
        .check(equivalent)
        .unwrap()
        .into_proof_package()
        .unwrap();
    let other = std::str::from_utf8(wrapper)
        .unwrap()
        .replace("Wrap :", "Other :");
    let error = compiler.check(other.as_bytes()).unwrap_err();
    assert!(
        error.message.contains("cannot retain an inferred bound"),
        "{error}"
    );
}

#[test]
fn a_replayed_step_can_receive_its_function_after_the_fold() {
    // The step is still a variable when the eliminator sees the constructor.
    let step = pi(family(0), pi(family(0), family(0)));
    let mut body = fold(8);
    *edit(&mut body, &[5, 1, 1]) = var(0);
    let apply = |result| {
        let f = lam(family(0), lam(family(0), result));
        changed(&[6, 1, 2], app(lam(step.clone(), body.clone()), f))
    };
    Compiler::new()
        .replay(&bytes(&apply(var(0))), CLAIM)
        .unwrap();
    reject(&apply(var(1)), CLAIM, ErrorKind::Invalid, "wrong type");
}

#[test]
fn validation_precedes_typing_and_checks_unused_terms() {
    let mut p = changed(&[5, 0, 1, 1], universe(1));
    *edit(&mut p, &[7]) = a![Uint(19), a![Uint(2)], a![a![Uint(0), Uint(2)], Uint(4)]];
    reject(&p, CLAIM, ErrorKind::Invalid, "literal payload");
    *edit(&mut p, &[7]) = a![Uint(19), a![Uint(6)], Bytes(vec![65, 0, 66, 0])];
    reject(&p, CLAIM, ErrorKind::Invalid, "literal payload");
    *edit(&mut p, &[7]) = a![Uint(1), Uint(1)];
    reject(&p, CLAIM, ErrorKind::Invalid, "out of scope");
    for i in 0..IDENTITY.len() {
        assert_eq!(
            Compiler::new()
                .replay(&IDENTITY[..i], b"$ { 0 }")
                .unwrap_err()
                .kind,
            ErrorKind::Invalid
        );
    }
    let mut trailing = IDENTITY.to_vec();
    trailing.push(0);
    assert_eq!(
        Compiler::new().replay(&trailing, CLAIM).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_computed_level_has_type_nat() {
    let value = a![Uint(19), a![Uint(0)], Uint(2)];
    let level = a![Uint(6), universe(1), universe(0), value.clone()];
    let p = package(universe(3), a![Uint(20), level]);
    Compiler::new().replay(&bytes(&p), b"$ { 3 }").unwrap();
    reject(
        &package(universe(3), a![Uint(20), value]),
        b"$ { 3 }",
        ErrorKind::Invalid,
        "cannot wrap",
    );
    reject(
        &package(universe(3), a![Uint(20), universe(0)]),
        b"$ { 3 }",
        ErrorKind::Invalid,
        "wrong type",
    );
}

#[test]
fn incomplete_replay_never_returns_evidence() {
    let mut c = Compiler::new();
    c.limits.source_bytes = IDENTITY.len() - 1;
    let error = c.replay(IDENTITY, CLAIM).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.unit.as_deref(), Some("<proof>"));
    assert_eq!(error.span, 0..IDENTITY.len());
    let named = c
        .replay_resolved(
            IDENTITY,
            CLAIM,
            Some("request"),
            |_, _| Err(sigmal::ProviderError::Missing),
            |_, _| Err(sigmal::ProviderError::Missing),
        )
        .unwrap_err();
    assert_eq!(named.unit.as_deref(), Some("<proof>"));
    reject(
        &changed(&[6, 1, 2], numeral(u64::MAX)),
        CLAIM,
        ErrorKind::Limit,
        "limit",
    );
    let mut body = universe(0);
    for _ in 0..400 {
        body = lam(universe(0), body);
    }
    reject(&changed(&[7], body), CLAIM, ErrorKind::Limit, "depth");
    for (i, replacement) in [
        (2, Text("later".into())),
        (5, a![a![family(0)]]),
        (7, a![Uint(13), Uint(0)]),
    ] {
        reject(
            &changed(&[i], replacement),
            CLAIM,
            ErrorKind::Unsupported,
            "",
        );
    }
}

#[test]
fn a_named_non_type_claim_keeps_its_origin() {
    let checked = Compiler::new()
        .check_with(b"0", Some("request"), |_, _| {
            Err(sigmal::ProviderError::Missing)
        })
        .unwrap();
    let error = checked.into_proof_reference(&[]).unwrap_err();
    assert_eq!(error.unit.as_deref(), Some("request"));
}

#[test]
fn the_motive_checks_at_arbitrary_indices() {
    let zero = || ctor("Zero");
    let same = app(app(family(1), family(0)), zero());
    let refl = app(app(a![Uint(11), Uint(1), key("Refl")], family(0)), zero());
    let motive = lam(family(0), lam(app(same.clone(), var(0)), family(0)));
    let elim = a![
        Uint(12),
        Uint(1),
        Uint(0),
        a![family(0), zero()],
        motive,
        a![a![key("Refl"), zero()]],
        a![zero()],
        refl
    ];
    let mut p = changed(&[6, 1, 2], elim);
    Compiler::new().replay(&bytes(&p), CLAIM).unwrap();
    // The closed scrutinee has index Zero, but a motive restricted to
    // that one endpoint fails at a fresh index.
    *edit(&mut p, &[6, 1, 2, 4, 2, 1]) = app(same, zero());
    reject(&p, CLAIM, ErrorKind::Invalid, "motive has the wrong domain");
}

#[test]
fn functions_and_records_supply_their_child_results() {
    // Branch takes a record of two recursive fields. The second is a
    // function over the empty record, so the answer must itself be callable.
    let tree = || family(0);
    let unit = || a![Uint(7), a![]];
    let record = || {
        a![
            Uint(7),
            a![
                a![key("left"), tree()],
                a![key("right"), pi(unit(), tree())]
            ]
        ]
    };
    let leaf = || ctor("Leaf");
    let branch = a![key("Branch"), a![record()], tree()];
    let decl = a![a![], universe(0), a![a![key("Leaf"), a![], tree()], branch]];
    let value = a![
        Uint(8),
        record(),
        a![
            a![key("right"), lam(unit(), leaf())],
            a![key("left"), leaf()]
        ]
    ];
    let input = app(ctor("Branch"), value);
    let call = app(a![Uint(9), var(0), key("right")], a![Uint(8), unit(), a![]]);
    let arm = lam(record(), lam(record(), call));
    let branches = a![a![key("Branch"), arm], a![key("Leaf"), leaf()]];
    let elim = a![
        Uint(12),
        Uint(0),
        Uint(0),
        a![],
        lam(tree(), tree()),
        branches,
        a![],
        input
    ];
    let same = app(app(app(family(1), tree()), elim), leaf());
    let mut p = changed(&[4, 0], decl);
    *edit(&mut p, &[6]) = same;
    *edit(&mut p, &[7, 2]) = leaf();
    let wanted = std::str::from_utf8(CLAIM)
        .unwrap()
        .replace(
            "Zero; Next : Unary -> Unary;",
            "Leaf; Branch(r : &{ left : Unary; right : &{} -> Unary; });",
        )
        .replace("Unary.Zero", "Unary.Leaf");
    Compiler::new()
        .replay(&bytes(&p), wanted.as_bytes())
        .unwrap();
    *edit(&mut p, &[6, 1, 2, 5, 0, 1, 2]) = lam(tree(), var(0));
    reject(&p, wanted.as_bytes(), ErrorKind::Invalid, "wrong type");
}

#[test]
fn large_natural_keys_are_big_endian_and_distinct_from_bytes() {
    let mut digits = vec![0; 17];
    digits[0] = 1;
    digits[16] = 7;
    let natural = a![Uint(1), Bytes(digits.clone())];
    let raw = a![Uint(2), Bytes(digits)];
    let empty = a![Uint(7), a![]];
    let unit = a![Uint(8), empty.clone(), a![]];
    let row = a![
        Uint(7),
        a![a![natural.clone(), empty.clone()], a![raw.clone(), empty]]
    ];
    let record = a![
        Uint(8),
        row.clone(),
        a![a![raw, unit.clone()], a![natural, unit]]
    ];
    let p = package(row, record);
    let wanted = br#"&{ ... } = .std.core.prelude;
        &{ @{ NatSym 340282366920938463463374607431768211463 } : &{};
           @{ BytesSym b"\x01\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\x07" } : &{}; }"#;
    Compiler::new().replay(&bytes(&p), wanted).unwrap();
}

#[test]
fn malformed_heads_and_out_of_range_positions_fail_before_narrowing() {
    let mut bad = IDENTITY.to_vec();
    bad.splice(0..1, [0x98, 8]);
    let e = Compiler::new().replay(&bad, CLAIM).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid);
    assert!(e.message.contains("shortest"));
    for t in [
        family(1 << 32),
        a![Uint(1), Uint(1 << 32)],
        lam(universe(0), var(1 << 32)),
    ] {
        reject(&changed(&[7], t), CLAIM, ErrorKind::Invalid, "scope");
    }
    let mut nested = vec![0x81; DEPTH_LIMIT + 1];
    nested.push(0);
    assert_eq!(
        Compiler::new().replay(&nested, CLAIM).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[path = "replay/imports.rs"]
mod imports;
#[path = "replay/interfaces.rs"]
mod interfaces;
#[path = "replay/literals.rs"]
mod literals;
#[path = "replay/open.rs"]
mod open;
#[path = "replay/produce.rs"]
mod produce;
#[path = "replay/scalars.rs"]
mod scalars;
#[path = "replay/symbols.rs"]
mod symbols;
