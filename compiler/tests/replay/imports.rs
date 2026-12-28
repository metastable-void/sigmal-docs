// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use sigmal::{Lookup, ProviderError};
use std::collections::BTreeMap;
include!("../../../book/src/examples/package-digest.rs");

const LIBRARY: &[u8] = include_bytes!("../../../book/src/examples/identity-library.cbor");
const CLIENT: &[u8] = include_bytes!("../../../book/src/examples/identity-client.cbor");
const TYPE: &[u8] = b"$ { 1 }";
const DIGEST: [u8; 32] = [
    0x1a, 0x65, 0x22, 0xf5, 0x63, 0x61, 0x32, 0x7e, 0xc2, 0x2f, 0x91, 0xc7, 0x12, 0x37, 0x6f, 0x64,
    0xba, 0x83, 0xa3, 0xde, 0x72, 0x0e, 0x7c, 0xd5, 0x14, 0x5c, 0xac, 0x43, 0xed, 0xc3, 0x4c, 0x18,
];

fn pin(mut p: Item, dependencies: &[&[u8]]) -> Vec<u8> {
    *edit(&mut p, &[3]) = Array(
        dependencies
            .iter()
            .map(|bytes| Bytes(sha256(bytes).to_vec()))
            .collect(),
    );
    bytes(&p)
}

fn trivial(deps: &[&[u8]]) -> Vec<u8> {
    pin(package(universe(1), universe(0)), deps)
}

fn replay(
    root: &[u8],
    expected: &[u8],
    imports: &[&[u8]],
) -> Result<sigmal::Checked, sigmal::Diagnostic> {
    Compiler::new().replay_with(root, expected, |hash, offer| {
        let input = imports
            .iter()
            .find(|x| sha256(x) == *hash)
            .ok_or(ProviderError::Missing)?;
        offer(input)
    })
}

#[test]
fn a_library_exports_its_checked_value_as_definition_zero() {
    let twice = include_bytes!("../../../book/src/examples/twice.sigmal");
    let ty = include_bytes!("../../../book/src/examples/twice-claim.sigmal");
    let header = r"Nat = .std.core.Nat;
        Packet = &@ Packet { n : Nat; T : $ { n }; item : T; };
        Holder = \ (p : Packet) -> $ { 0 } = #{ Make : Holder p; };";
    let make = format!("{header} Holder.Make");
    let make_ty = format!(r"{header} \ (p : Packet) -> Holder p");
    for (source, claim) in [
        (twice.as_slice(), ty.as_slice()),
        (b"$ { 0 }", TYPE),
        (make.as_bytes(), make_ty.as_bytes()),
    ] {
        let c = Compiler::new();
        let plain = c.check(source).unwrap().into_proof_package().unwrap();
        let library = c.check(source).unwrap().into_proof_library().unwrap();
        let mut package = decode(&plain).unwrap();
        let annotation = edit(&mut package, &[6]).clone();
        let body = std::mem::replace(edit(&mut package, &[7]), a![Uint(1), Uint(0)]);
        *edit(&mut package, &[5]) = a![a![annotation, body]];
        assert_eq!(library, bytes(&package));
        let read = c.replay(&library, claim).unwrap();
        assert_eq!(read.into_proof_package().unwrap(), plain);
        let link = |data: &[u8]| c.check(claim).unwrap().into_proof_reference(data);
        let reference = link(&library).unwrap();
        assert_eq!(
            c.replay(&reference, claim).unwrap_err().kind,
            ErrorKind::InputMissing
        );
        let read = replay(&reference, claim, &[&library]).unwrap();
        assert_eq!(read.into_proof_package().unwrap(), plain);
        assert_eq!(link(&plain).unwrap_err().kind, ErrorKind::Invalid);
        assert_eq!(link(&reference).unwrap_err().kind, ErrorKind::Invalid);
        *edit(&mut package, &[5, 0, 1]) = universe(1);
        assert_eq!(
            c.replay(&bytes(&package), claim).unwrap_err().kind,
            ErrorKind::Invalid
        );
        assert_eq!(link(&bytes(&package)).unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn a_long_byte_list_library_imports_its_last_definition() {
    let source = format!(
        "&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine; bytes.toList b\"{}\"",
        "A".repeat(1024)
    );
    let claim = b"&{ List; } = .std.core; &{ U8; } = .machine; List U8";
    let c = Compiler::new();
    let library = c
        .check(source.as_bytes())
        .unwrap()
        .into_proof_library()
        .unwrap();
    let reference = c
        .check(claim)
        .unwrap()
        .into_proof_reference(&library)
        .unwrap();
    assert_eq!(
        *edit(&mut decode(&reference).unwrap(), &[7]),
        a![Uint(16), Uint(0), Uint(33)]
    );
    let imported = replay(&reference, claim, &[&library]).unwrap();
    assert_eq!(
        imported.into_proof_package().unwrap(),
        c.check(source.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    );
    assert_eq!(
        c.check(b"&{ List; Nat; } = .std.core; List Nat")
            .unwrap()
            .into_proof_reference(&library)
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_library_reference_relocates_lists_in_the_claim() {
    let literal = "A".repeat(1024);
    let pre = format!(
        r#"&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine;
            Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
            xs = bytes.toList b"{literal}";"#
    );
    let claim = format!("{pre} Eq (List U8) xs xs");
    let source = format!("{pre} p : Eq (List U8) xs xs = Eq.Refl (List U8) xs; p");
    let c = Compiler::new();
    let library = c
        .check(source.as_bytes())
        .unwrap()
        .into_proof_library()
        .unwrap();
    let reference = c
        .check(claim.as_bytes())
        .unwrap()
        .into_proof_reference(&library)
        .unwrap();
    replay(&reference, claim.as_bytes(), &[&library]).unwrap();
    let changed = claim.replace("b\"AAAAAAAA", "b\"BAAAAAAA");
    assert_eq!(
        replay(&reference, changed.as_bytes(), &[&library])
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_library_reference_preserves_natural_symbol_keys() {
    let claim = b"&{ List; NatSym; } = .std.core; &{ U8; } = .machine;
        R = &{ @{ NatSym 0 } : List U8; }; R";
    let c = Compiler::new();
    for length in [1, 1024] {
        let source = format!(
            "&{{ List; NatSym; bytes; }} = .std.core; &{{ U8; }} = .machine;
             R = &{{ @{{ NatSym 0 }} : List U8; }};
             v : R = &{{ @{{ NatSym 0 }} = bytes.toList b\"{}\"; }}; v",
            "A".repeat(length)
        );
        let library = c
            .check(source.as_bytes())
            .unwrap()
            .into_proof_library()
            .unwrap();
        let reference = c
            .check(claim)
            .unwrap()
            .into_proof_reference(&library)
            .unwrap();
        replay(&reference, claim, &[&library]).unwrap();
    }
}

#[test]
fn a_library_reference_preserves_record_values_and_projection_keys() {
    let pre = r"&{ Int; NatSym; } = .std.core;
        R = &{ @{ NatSym 0 } : Int; };
        r : R = &{ @{ NatSym 0 } = Int.NegativeStep 0; };
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";
    let c = Compiler::new();
    for (claim, source) in [
        ("Eq R r r", "Eq.Refl R r"),
        (
            r"\ (v : R) -> Eq Int v.@{ NatSym 0 } v.@{ NatSym 0 }",
            r"\ (v : R) -> Eq Int v.@{ NatSym 0 } v.@{ NatSym 0 } = Eq.Refl Int v.@{ NatSym 0 }",
        ),
    ] {
        let claim = format!("{pre} {claim}");
        let source = format!("{pre} {source}");
        let library = c
            .check(source.as_bytes())
            .unwrap()
            .into_proof_library()
            .unwrap();
        let reference = c
            .check(claim.as_bytes())
            .unwrap()
            .into_proof_reference(&library)
            .unwrap();
        replay(&reference, claim.as_bytes(), &[&library]).unwrap();
    }
}

#[test]
fn imported_inferred_level_relocates_its_family() {
    let bound = a![Uint(29), family(0), a![Uint(26), var(0)]];
    let mut library = profile_package("Nat", family(0), ctor("Zero"));
    *edit(&mut library, &[1]) = Uint(6);
    *edit(&mut library, &[5]) = a![a![a![Uint(25), bound], pi(family(0), a![Uint(20), var(0)])]];
    let library = bytes(&library);
    let sibling = bytes(&profile_package("Bool", universe(1), universe(0)));
    let mut root = decode(&trivial(&[&sibling, &library])).unwrap();
    *edit(&mut root, &[1]) = Uint(6);
    replay(&bytes(&root), b"$ { 1 }", &[&sibling, &library]).unwrap();
    *edit(&mut root, &[1]) = Uint(5);
    let error = replay(&bytes(&root), b"$ { 1 }", &[&sibling, &library]).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("newer package version"), "{error}");
}

#[test]
fn a_symbolic_motive_level_survives_library_linking() {
    let source = br"Nat = .std.core.Nat;
        Bool = .std.core.Bool;
        choose = \ (u : Nat) (A : $ { u }) (b : Bool) -> $ { u } =
            ^ b { False => A; True => A; };
        choose";
    let claim = br"\ (u : .std.core.Nat) (A : $ { u }) (b : .std.core.Bool) -> $ { u }";
    let c = Compiler::new();
    let library = c.check(source).unwrap().into_proof_library().unwrap();
    assert_eq!(*edit(&mut decode(&library).unwrap(), &[1]), Uint(5));
    c.replay(&library, claim).unwrap();
    let reference = c
        .check(claim)
        .unwrap()
        .into_proof_reference(&library)
        .unwrap();
    replay(&reference, claim, &[&library]).unwrap();
    let mut old_reference = decode(&reference).unwrap();
    *edit(&mut old_reference, &[1]) = Uint(4);
    assert!(
        replay(&bytes(&old_reference), claim, &[&library])
            .unwrap_err()
            .message
            .contains("newer package version")
    );

    let mut bad = decode(&c.check(source).unwrap().into_proof_package().unwrap()).unwrap();
    *edit(&mut bad, &[7, 2, 2, 2, 3]) = universe(0);
    reject(&bad, claim, ErrorKind::Invalid, "motive");

    let mut old = decode(&library).unwrap();
    *edit(&mut old, &[1]) = Uint(4);
    reject(&old, claim, ErrorKind::Invalid, "unknown term form");
}

#[test]
fn a_reference_uses_the_library_families_and_checks_its_root() {
    let c = Compiler::new();
    let source = include_bytes!("../../../book/src/examples/closed-identity.sigmal");
    let library = c.check(source).unwrap().into_proof_library().unwrap();
    let link = |data: &[u8]| c.check(CLAIM).unwrap().into_proof_reference(data);
    let reference = link(&library).unwrap();
    let mut p = decode(&reference).unwrap();
    assert_eq!(*edit(&mut p, &[3]), a![Bytes(sha256(&library).to_vec())]);
    assert_eq!(*edit(&mut p, &[4]), a![]);
    assert_eq!(*edit(&mut p, &[5]), a![]);
    assert_eq!(*edit(&mut p, &[7]), a![Uint(16), Uint(0), Uint(0)]);
    let read = replay(&reference, CLAIM, &[&library]).unwrap();
    assert_eq!(read.into_proof_library().unwrap(), library);
    let mut bad = decode(&library).unwrap();
    *edit(&mut bad, &[6]) = universe(0);
    let bad = bytes(&bad);
    let error = link(&bad).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(error.unit.as_deref(), Some("<proof>"));
    assert_eq!(error.span, 0..bad.len());
    let mut bad = decode(&library).unwrap();
    *edit(&mut bad, &[7]) = universe(0);
    assert_eq!(link(&bytes(&bad)).unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn a_reference_requires_the_last_transparent_definition_and_the_exact_judgment() {
    let c = Compiler::new();
    let ty = universe(1);
    let value = universe(0);
    let def = a![ty.clone(), value.clone()];
    let mut p = package(ty.clone(), a![Uint(1), Uint(0)]);
    let reject = |data: &[u8]| {
        let result = c.check(TYPE).unwrap().into_proof_reference(data);
        assert_eq!(result.unwrap_err().kind, ErrorKind::Invalid);
    };
    reject(&[]);
    *edit(&mut p, &[5]) = a![a![ty.clone()]];
    reject(&bytes(&p));
    *edit(&mut p, &[5]) = a![def.clone(), a![ty.clone(), a![Uint(1), Uint(0)]]];
    c.replay(&bytes(&p), TYPE).unwrap();
    reject(&bytes(&p));
    *edit(&mut p, &[7]) = a![Uint(1), Uint(1)];
    let reference = c
        .check(TYPE)
        .unwrap()
        .into_proof_reference(&bytes(&p))
        .unwrap();
    assert_eq!(
        *edit(&mut decode(&reference).unwrap(), &[7]),
        a![Uint(16), Uint(0), Uint(1)]
    );
    *edit(&mut p, &[7]) = a![Uint(1), Uint(0)];
    *edit(&mut p, &[5]) = a![def];
    let mut trailing = bytes(&p);
    trailing.push(0);
    reject(&trailing);
    // The identity application converts to the right type but uses a different encoding.
    *edit(&mut p, &[6]) = app(lam(universe(2), var(0)), ty);
    c.replay(&bytes(&p), TYPE).unwrap();
    reject(&bytes(&p));
}

#[test]
fn the_reference_and_claim_share_the_request_limits() {
    let library = Compiler::new()
        .check(b"$ { 0 }")
        .unwrap()
        .into_proof_library()
        .unwrap();
    let mut c = Compiler::new();
    let wrong = c
        .check(b"$ { 0 }")
        .unwrap()
        .into_proof_reference(&library)
        .unwrap_err();
    assert_eq!(wrong.unit.as_deref(), Some("<proof>"));
    assert_eq!(wrong.span, 0..library.len());
    let link = |c: &Compiler| {
        c.check_with(b".t", None, |query, offer| match query {
            Lookup::Text("t") => offer(b"t"),
            Lookup::Read("t") => offer(TYPE),
            _ => unreachable!(),
        })
        .unwrap()
        .into_proof_reference(&library)
    };
    c.limits.resolver_bytes = 1 + TYPE.len() + library.len();
    let reference = link(&c).unwrap();
    c.limits.resolver_bytes -= 1;
    assert_eq!(link(&c).unwrap_err().kind, ErrorKind::Limit);
    c.limits.resolver_bytes += 1;
    for size in [library.len(), reference.len()] {
        c.limits.source_bytes = size - 1;
        assert_eq!(link(&c).unwrap_err().kind, ErrorKind::Limit);
    }
    c.limits.source_bytes = library.len().max(reference.len());
    assert_eq!(link(&c).unwrap(), reference);
}

#[test]
fn digest_matches_the_book_and_chunk_boundaries_do_not_matter() {
    assert_eq!(sha256(LIBRARY), DIGEST);
    let mut c = Compiler::new();
    c.add_unit("claim", CLAIM).unwrap();
    c.limits.resolver_bytes = LIBRARY.len();
    for width in [1, 7, 64, LIBRARY.len()] {
        let mut reads = 0;
        c.replay_with(CLIENT, b".claim", |hash, offer| {
            reads += 1;
            assert_eq!(hash, &DIGEST);
            for chunk in LIBRARY.chunks(width) {
                let mut scratch = chunk.to_vec();
                offer(&scratch)?;
                scratch.fill(0);
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(reads, 1);
    }
    assert_eq!(
        c.replay(CLIENT, CLAIM).unwrap_err().kind,
        ErrorKind::InputMissing
    );
    let err = c
        .replay_with(CLIENT, CLAIM, |_, offer| offer(&[0xff]))
        .unwrap_err();
    assert_eq!(err.kind, ErrorKind::ProviderFailed);
    assert!(err.message.contains("digest differs"));
    assert!(
        err.message
            .contains("1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18")
    );
    c.replay_with(IDENTITY, CLAIM, |_, _| {
        panic!("closed proof requested an import")
    })
    .unwrap();
}

#[test]
fn a_client_applies_a_definition_from_a_pinned_library() {
    // Position 0 in the library is identity. It is polymorphic at level zero.
    let id = a![Uint(16), Uint(1), Uint(0)];
    let ty = pi(universe(0), pi(var(0), var(1)));
    let mut c = Compiler::new();
    c.add_unit("id", br"\ (A : $ { 0 }) -> A -> A").unwrap();
    // The first import already brings in the second. Both paths share it.
    let parent = trivial(&[LIBRARY]);
    c.add_evidence("id", pin(package(ty, id), &[&parent, LIBRARY]))
        .unwrap();
    let source = b".id (.std.core.Nat) 42";
    let mut reads = Vec::new();
    let result = c
        .check_with_packages(source, |hash, offer| {
            reads.push(*hash);
            offer(if *hash == DIGEST { LIBRARY } else { &parent })
        })
        .unwrap();
    assert_eq!(reads, [sha256(&parent), DIGEST]);
    assert_eq!(result.as_nat(), Some(42));
    let proof = result.into_proof_package().unwrap();
    assert_eq!(
        Compiler::new()
            .replay(&proof, b".std.core.Nat")
            .unwrap()
            .as_nat(),
        Some(42)
    );
    let error = c
        .check_with_packages(source, |_, offer| offer(IDENTITY))
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);
    assert_eq!(error.unit.as_deref(), Some("id (evidence)"));
}

#[test]
fn a_unit_and_its_alias_share_one_replay_and_one_budget() {
    let mut c = Compiler::new();
    c.add_evidence("row", CLIENT).unwrap();
    let bytes = 2 * "row".len() + CLAIM.len() + CLIENT.len() + LIBRARY.len();
    let short_import = bytes - "row".len() - 1;
    for limit in [bytes, bytes - 1, short_import] {
        c.limits.resolver_bytes = limit;
        let mut reads = 0;
        let mut imports = 0;
        let result = c.check_resolved(
            b"_ = .a; ^ .b { Refl => 42; }",
            Some("main"),
            |key, offer| match key {
                Lookup::Text("a" | "b") => offer(b"row"),
                Lookup::Read("row") => {
                    reads += 1;
                    offer(CLAIM)
                }
                _ => panic!("unexpected source query {key:?}"),
            },
            |hash, offer| {
                assert_eq!(hash, &DIGEST);
                imports += 1;
                for chunk in LIBRARY.chunks(5) {
                    offer(chunk)?;
                }
                Ok(())
            },
        );
        assert_eq!((reads, imports), (1, 1));
        if limit == bytes {
            assert_eq!(result.unwrap().as_nat(), Some(42));
        } else {
            let error = result.unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            let label = if limit == short_import {
                "row (evidence)"
            } else {
                "main"
            };
            assert_eq!(error.unit.as_deref(), Some(label));
        }
    }
}

#[test]
fn separate_units_do_not_share_an_import_read() {
    let mut c = Compiler::new();
    for id in ["a", "b"] {
        c.add_unit(id, CLAIM).unwrap();
        c.add_evidence(id, CLIENT).unwrap();
    }
    let source = b"^ .a { Refl => .b; }";
    c.limits.resolver_bytes = 2 * (CLIENT.len() + LIBRARY.len());
    let mut reads = 0;
    let result = c
        .check_with_packages(source, |_, offer| {
            reads += 1;
            offer(LIBRARY)
        })
        .unwrap();
    assert_eq!(reads, 2);
    let proof = result.into_proof_package().unwrap();
    Compiler::new().replay(&proof, CLAIM).unwrap();
    c.limits.resolver_bytes -= 1;
    let error = c
        .check_with_packages(source, |_, offer| offer(LIBRARY))
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.unit.as_deref(), Some("b (evidence)"));
}

#[test]
fn the_claim_and_final_proof_each_pin_their_own_imports() {
    let mut c = Compiler::new();
    c.add_unit("witness", CLAIM).unwrap();
    c.add_evidence("witness", CLIENT).unwrap();
    c.add_unit("type", CLAIM).unwrap();
    let request = b"^ .witness { Refl => .type; }";
    let exact = CLIENT.len() + 2 * LIBRARY.len();
    for limit in [exact, exact - 1] {
        c.limits.resolver_bytes = limit;
        let mut reads = 0;
        let result = c.replay_with(CLIENT, request, |hash, offer| {
            assert_eq!(hash, &DIGEST);
            reads += 1;
            offer(LIBRARY)
        });
        assert_eq!(reads, 2);
        if limit == exact {
            let direct = Compiler::new().replay(IDENTITY, CLAIM).unwrap();
            assert_eq!(
                result.unwrap().into_proof_package().unwrap(),
                direct.into_proof_package().unwrap()
            );
        } else {
            let error = result.unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            assert_eq!(error.unit.as_deref(), Some("<proof>"));
        }
    }
}

#[test]
fn a_cycle_after_a_verified_sibling_stops_before_the_final_proof() {
    let mut c = Compiler::new();
    c.add_evidence("row", CLIENT).unwrap();
    let mut reads = 0;
    let error = c
        .replay_resolved(
            CLIENT,
            b"_ = .theorem; .again",
            Some("main"),
            |q, offer| match q {
                Lookup::Text("theorem") => offer(b"row"),
                Lookup::Read("row") => offer(CLAIM),
                Lookup::Text("again") => offer(b"main"),
                _ => panic!("unexpected source query {q:?}"),
            },
            |hash, offer| {
                assert_eq!(hash, &DIGEST);
                reads += 1;
                offer(LIBRARY)
            },
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::DependencyCycle);
    assert_eq!(reads, 1);
}

#[test]
fn imports_wait_for_a_well_formed_claim_and_room_for_the_package() {
    let mut c = Compiler::new();
    c.add_unit("bad", b"7").unwrap();
    c.add_unit("ok", CLAIM).unwrap();
    for id in ["bad", "ok"] {
        c.add_evidence(id, CLIENT).unwrap();
    }
    c.limits.resolver_bytes = CLIENT.len() - 1;
    let check = |source: &[u8]| c.check_with_packages(source, |_, _| panic!("premature import"));
    check(b"42").unwrap();
    assert_eq!(check(b".bad").unwrap_err().kind, ErrorKind::Invalid);
    let error = check(b".ok").unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.unit.as_deref(), Some("ok (evidence)"));
}

#[test]
fn claim_resolution_and_proof_imports_share_the_input_budget() {
    let mut compiler = Compiler::new();
    let exact = b"row".len() + CLAIM.len() + LIBRARY.len();
    for limit in [exact, exact - 1, exact] {
        compiler.limits.resolver_bytes = limit;
        let mut reads = 0;
        let mut imports = 0;
        let result = compiler.replay_resolved(
            CLIENT,
            b"_ = .claim; .claim",
            Some("request"),
            |key, offer| match key {
                Lookup::Text("claim") => offer(b"row"),
                Lookup::Read("row") => {
                    reads += 1;
                    for chunk in CLAIM.chunks(5) {
                        offer(chunk)?;
                    }
                    Ok(())
                }
                _ => panic!("unexpected unit query {key:?}"),
            },
            |hash, offer| {
                assert_eq!(hash, &DIGEST);
                imports += 1;
                offer(LIBRARY)
            },
        );
        assert_eq!((reads, imports), (1, 1));
        if limit == exact {
            result.unwrap();
        } else {
            let err = result.unwrap_err();
            assert_eq!(err.kind, ErrorKind::Limit);
            assert_eq!(err.unit.as_deref(), Some("<proof>"));
        }
    }
}

#[test]
fn an_invalid_claim_stops_before_any_package_lookup() {
    let mut c = Compiler::new();
    for (src, kind, unit) in [
        ("0", ErrorKind::Invalid, "request"),
        (".absent", ErrorKind::InputMissing, "request"),
        (".bad", ErrorKind::Invalid, "broken"),
        (".self", ErrorKind::DependencyCycle, "request"),
    ] {
        let err = c
            .replay_resolved(
                CLIENT,
                src.as_bytes(),
                Some("request"),
                |key, offer| match key {
                    Lookup::Text("bad") => offer(b"broken"),
                    Lookup::Read("broken") => offer(b"="),
                    Lookup::Text("self") => offer(b"request"),
                    Lookup::Text("absent") => Err(ProviderError::Missing),
                    _ => panic!("unexpected unit query {key:?}"),
                },
                |_, _| panic!("invalid claim requested an import"),
            )
            .unwrap_err();
        assert_eq!(err.kind, kind);
        assert_eq!(err.unit.as_deref(), Some(unit));
    }
    c.add_unit("claim", CLAIM).unwrap();
    let err = c
        .replay_resolved(
            CLIENT,
            b".claim",
            None,
            |_, _| panic!("cannot mix two snapshots"),
            |_, _| panic!("cannot mix two snapshots"),
        )
        .unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported);
}

#[test]
fn a_refused_chunk_or_incomplete_answer_cannot_publish_a_proof() {
    let mut c = Compiler::new();
    let failure = c
        .replay_with(CLIENT, CLAIM, |_, offer| {
            offer(LIBRARY)?;
            Err(ProviderError::Missing)
        })
        .unwrap_err();
    assert_eq!(failure.kind, ErrorKind::ProviderFailed);
    c.limits.resolver_bytes = LIBRARY.len() - 1;
    let err = c
        .replay_with(CLIENT, CLAIM, |_, offer| {
            offer(&LIBRARY[..LIBRARY.len() - 1])?;
            assert!(offer(&[0]).is_err());
            assert!(offer(&[]).is_err());
            Ok(())
        })
        .unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    let root = trivial(&[LIBRARY]);
    c.limits.resolver_bytes = LIBRARY.len();
    c.limits.source_bytes = LIBRARY.len() - 1;
    assert_eq!(
        c.replay_with(&root, TYPE, |_, offer| offer(LIBRARY))
            .unwrap_err()
            .kind,
        ErrorKind::Limit
    );
}

#[test]
fn each_import_checks_the_declaring_version_even_after_placement() {
    let nat = profile_package("Nat", family(0), ctor("Zero"));
    let child = pin(nat.clone(), &[LIBRARY]);
    let mut root = profile_package(
        "Nat",
        family(0),
        a![Uint(15), Uint(1), Uint(0), key("Zero")],
    );
    // A v1 structural library comes first. The imported and local Nat slots
    // both resolve to the standard family, despite their different offsets.
    let mixed = pin(root.clone(), &[LIBRARY, &child]);
    replay(&mixed, b".std.core.Nat", &[LIBRARY, &child]).unwrap();

    let v1 = trivial(&[&child]);
    let err = replay(&v1, TYPE, &[&child]).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.message.contains("newer package version"));
    *edit(&mut root, &[7]) = ctor("Zero");
    let cached = pin(root.clone(), &[&child, &v1]);
    let err = replay(&cached, b".std.core.Nat", &[&child, LIBRARY, &v1]).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.message.contains("newer package version"));

    let mut forged = nat;
    *edit(&mut forged, &[1]) = Uint(1);
    let forged = bytes(&forged);
    let err = replay(&pin(root, &[&forged]), b".std.core.Nat", &[&forged]).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.message.contains("invalid profile family"));
}

#[test]
fn replay_nominal_library_at_a_concrete_level() {
    let c = Compiler::new();
    let source = include_bytes!("../../../book/src/examples/packet-read.sigmal");
    let claim = include_bytes!("../../../book/src/examples/packet-read-claim.sigmal");
    let client = include_bytes!("../../../book/src/examples/packet-client.sigmal");
    let lib = c.check(source).unwrap().into_proof_library().unwrap();
    let reference = c.check(claim).unwrap().into_proof_reference(&lib).unwrap();
    let read = replay(&reference, claim, &[&lib]).unwrap();
    assert_eq!(read.into_proof_library().unwrap(), lib);

    let mut consumer = Compiler::new();
    consumer.add_unit("read", claim).unwrap();
    consumer.add_evidence("read", lib.as_slice()).unwrap();
    consumer.add_unit("client", client).unwrap();
    assert_eq!(consumer.check(b".client 40").unwrap().as_u32(), Some(42));

    let mut root = package(universe(1), universe(0));
    *edit(&mut root, &[1]) = Uint(3);
    let e = replay(&pin(root.clone(), &[&lib]), TYPE, &[&lib]).unwrap_err();
    assert!(e.message.contains("newer package version"));
    *edit(&mut root, &[1]) = Uint(4);
    let mut forged = decode(&lib).unwrap();
    *edit(&mut forged, &[1]) = Uint(3);
    let child = bytes(&forged);
    let err = replay(&pin(root, &[&child]), TYPE, &[&child]).unwrap_err();
    assert!(err.message.contains("unknown term form"));
}

#[test]
fn a_conversion_requires_version_three_on_every_import_path() {
    let c = Compiler::new();
    let ty = b".machine.U32 -> .machine.U8";
    let library = c
        .check(b".machine.lowByte")
        .unwrap()
        .into_proof_library()
        .unwrap();
    let reference = c.check(ty).unwrap().into_proof_reference(&library).unwrap();
    let read = replay(&reference, ty, &[&library]).unwrap();
    assert_eq!(read.into_proof_library().unwrap(), library);

    let mut root = package(universe(1), universe(0));
    *edit(&mut root, &[1]) = Uint(3);
    let mut older = root.clone();
    *edit(&mut older, &[1]) = Uint(2);
    let indirect = pin(older.clone(), &[&library]);
    let diamond = pin(root.clone(), &[&library, &indirect]);
    let e = replay(&diamond, TYPE, &[&library, &indirect]).unwrap_err();
    assert!(e.message.contains("newer package version"));

    // Check even the discarded judgment against its own version.
    *edit(&mut older, &[7]) = a![Uint(21), Text("lowByte".into())];
    let forged = bytes(&older);
    let e = replay(&pin(root, &[&forged]), TYPE, &[&forged]).unwrap_err();
    assert!(e.message.contains("unknown term form"));
}

#[test]
fn imported_definitions_keep_the_same_literal_types_as_the_claim() {
    for (role, src, other) in [
        ("Int", ".std.core.Int.NegativeStep 0", "Rat"),
        ("Rat", "1e-40", "Int"),
        ("Text", r#""é""#, "ByteString"),
        ("ByteString", r#"b"A\0""#, "CString"),
        ("CString", r#"c"A""#, "ByteString"),
    ] {
        let proof = Compiler::new()
            .check(src.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap();
        let mut child = decode(&proof).unwrap();
        let ty = edit(&mut child, &[6]).clone();
        let body = edit(&mut child, &[7]).clone();
        *edit(&mut child, &[5]) = a![a![ty, body]];
        let child = bytes(&child);
        let via = |name| {
            pin(
                profile_package(name, family(0), a![Uint(16), Uint(1), Uint(0)]),
                &[LIBRARY, &child],
            )
        };
        let claim = format!(".std.core.{role}");
        let read = replay(&via(role), claim.as_bytes(), &[LIBRARY, &child]).unwrap();
        assert_eq!(read.into_proof_package().unwrap(), proof);
        let err = replay(&via(other), claim.as_bytes(), &[LIBRARY, &child]).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(err.message.contains("wrong type"));
    }
}

#[test]
fn both_scalar_replays_share_the_import_snapshot() {
    let value = a![
        Uint(19),
        a![Uint(3), Uint(8), Uint(1)],
        a![Uint(1), Uint(127)]
    ];
    let mut child = profile_package("I8", family(0), value.clone());
    *edit(&mut child, &[5]) = a![a![family(0), value]];
    let child = bytes(&child);
    let root = profile_package("I8", family(0), a![Uint(16), Uint(0), Uint(0)]);
    let root = pin(root, &[&child]);
    let mut reads = 0;
    let result = Compiler::new()
        .replay_with(&root, b".machine.I8", |hash, offer| {
            reads += 1;
            assert_eq!(*hash, sha256(&child));
            offer(&child)
        })
        .unwrap();
    assert_eq!(reads, 1);
    assert_eq!(result.as_i8(), Some(-128));
}

#[test]
fn invalid_headers_stop_before_the_first_lookup() {
    for (position, value, kind) in [
        (1, Uint(8), ErrorKind::Invalid),
        (2, Text("later".into()), ErrorKind::Unsupported),
        (3, a![Bytes(vec![0; 31])], ErrorKind::Invalid),
        (3, a![Uint(0)], ErrorKind::Invalid),
    ] {
        let mut p = decode(CLIENT).unwrap();
        *edit(&mut p, &[position]) = value;
        let e = Compiler::new()
            .replay_with(&bytes(&p), CLAIM, |_, _| panic!("unusable request"))
            .unwrap_err();
        assert_eq!(e.kind, kind);
    }
    let mut lib = decode(LIBRARY).unwrap();
    *edit(&mut lib, &[2]) = Text("later".into());
    let input = bytes(&lib);
    let e = replay(&trivial(&[&input]), TYPE, &[&input]).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid);
    assert!(e.message.contains("another kernel profile"));
}

#[test]
fn only_the_root_judgment_is_proved_but_all_judgments_must_be_scoped() {
    let mut lib = decode(LIBRARY).unwrap();
    *edit(&mut lib, &[7]) = universe(1);
    let input = bytes(&lib);
    let client = pin(decode(CLIENT).unwrap(), &[&input]);
    replay(&client, CLAIM, &[&input]).unwrap();
    assert_eq!(
        Compiler::new().replay(&input, TYPE).unwrap_err().kind,
        ErrorKind::Invalid
    );

    for (evidence, kind) in [
        (var(0), ErrorKind::Invalid),
        (
            a![Uint(19), a![Uint(6)], Bytes(vec![42])],
            ErrorKind::Invalid,
        ),
        (a![Uint(13), Uint(0)], ErrorKind::Unsupported),
        (
            a![Uint(7), a![a![a![Uint(3), Uint(0)], universe(0)]]],
            ErrorKind::Unsupported,
        ),
    ] {
        *edit(&mut lib, &[7]) = evidence;
        let bad = bytes(&lib);
        let middle = trivial(&[&bad]);
        let err = replay(&trivial(&[&middle]), TYPE, &[&middle, &bad]).unwrap_err();
        assert_eq!(err.kind, kind, "{err}");
    }
}

#[test]
fn all_transitive_definitions_are_checked_even_when_unused() {
    let mut lib = decode(LIBRARY).unwrap();
    *edit(&mut lib, &[5, 0, 1, 1]) = universe(1);
    for kind in [ErrorKind::Invalid, ErrorKind::Unsupported] {
        let input = bytes(&lib);
        let middle = trivial(&[&input]);
        let e = replay(&trivial(&[&middle]), TYPE, &[&middle, &input]).unwrap_err();
        assert_eq!(e.kind, kind, "{e}");
        // Omit the body on the second pass.
        let Array(pair) = edit(&mut lib, &[5, 0]) else {
            unreachable!()
        };
        pair.pop();
    }
}

#[test]
fn duplicate_positions_survive_but_the_provider_runs_once_per_digest() {
    let left = trivial(&[LIBRARY]);
    let right = trivial(&[LIBRARY, LIBRARY]);
    let imports = [left.as_slice(), &right, LIBRARY, LIBRARY];
    let root = |i| {
        pin(
            package(
                a![Uint(14), Uint(i), Uint(0)],
                a![Uint(15), Uint(3), Uint(0), key("Zero")],
            ),
            &imports,
        )
    };
    let wanted = b"Unary = #{ Zero; Next : Unary -> Unary; }; Unary";
    let mut reads = Vec::new();
    let mut c = Compiler::new();
    c.limits.resolver_bytes = left.len() + LIBRARY.len() + right.len();
    c.replay_with(&root(3), wanted, |hash, offer| {
        reads.push(*hash);
        let input = imports.iter().find(|s| sha256(s) == *hash).unwrap();
        offer(input)
    })
    .unwrap();
    assert_eq!(reads, [sha256(&left), DIGEST, sha256(&right)]);
    c.limits.resolver_bytes -= 1;
    let err = c
        .replay_with(&root(2), wanted, |hash, offer| {
            offer(imports.iter().find(|s| sha256(s) == *hash).unwrap())
        })
        .unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    // Left imports Unary but has no family at its own position zero.
    for bad in [0, 4, 1 << 32] {
        let e = replay(&root(bad), wanted, &imports).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid);
        assert!(e.message.contains("out of scope"), "{e}");
    }
}

#[test]
fn an_imported_eliminator_uses_the_imports_own_family_number() {
    let unary = || a![Uint(14), Uint(1), Uint(0)];
    let ctor = |k| a![Uint(15), Uint(1), Uint(0), key(k)];
    let motive = lam(unary(), unary());
    let arms = a![
        a![key("Next"), lam(unary(), lam(unary(), var(0)))],
        a![key("Zero"), ctor("Zero")]
    ];
    let input = a![Uint(18), ctor("Zero"), ctor("Next"), Uint(3)];
    let elim = a![
        Uint(17),
        Uint(1),
        Uint(0),
        Uint(0),
        a![],
        motive,
        arms,
        a![],
        input
    ];
    // Another package already occupies family position zero.
    let mut side = package(universe(1), universe(0));
    *edit(&mut side, &[4]) = a![a![a![], universe(0), a![a![key("Only"), a![], family(0)]]]];
    let side = bytes(&side);
    let deps = [side.as_slice(), LIBRARY];
    let root = pin(package(unary(), elim), &deps);
    replay(
        &root,
        b"Unary = #{ Zero; Next : Unary -> Unary; }; Unary",
        &deps,
    )
    .unwrap();
}

#[test]
fn a_long_import_chain_uses_an_explicit_stack() {
    let mut inputs = BTreeMap::new();
    let mut root = trivial(&[]);
    for _ in 0..2048 {
        let parent = trivial(&[&root]);
        inputs.insert(sha256(&root), root);
        root = parent;
    }
    Compiler::new()
        .replay_with(&root, TYPE, |hash, offer| offer(inputs.get(hash).unwrap()))
        .unwrap();
}

#[test]
fn a_client_can_supply_the_offset_after_importing_the_page_checker() {
    let c = Compiler::new();
    let prove = |src: &str| {
        c.check(src.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let source = include_str!("../../../book/src/examples/page-index-proof.sigmal");
    let child = c
        .check(source.as_bytes())
        .unwrap()
        .into_proof_library()
        .unwrap();
    let claim = include_bytes!("../../../book/src/examples/page-index-claim.sigmal");
    let reference = c
        .check(claim)
        .unwrap()
        .into_proof_reference(&child)
        .unwrap();
    replay(&reference, claim, &[&child]).unwrap();
    let page = a![Uint(16), Uint(0), Uint(0)];
    let at = a![Uint(9), page, key("at")];
    for request in [0, 1, 65535, 65536, 65537] {
        let src = format!(
            r"&{{ Result; Fin; BoundsError; checkIndex; }} = .std.core;
              Index = Result (Fin 65536) BoundsError;
              Eq = \ (x : Index) (y : Index) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};
              answer = checkIndex 65536 {request};"
        );
        let direct = prove(&format!("{src} Eq.Refl answer"));
        let claim = format!("{src} Eq answer answer");
        // Keep the direct claim. Only the evidence calls the imported field.
        let run = |offset| {
            let mut client = decode(&direct).unwrap();
            *edit(&mut client, &[7, 2]) = app(at.clone(), a![Uint(19), a![Uint(0)], Uint(offset)]);
            replay(&pin(client, &[&child]), claim.as_bytes(), &[&child])
        };
        assert_eq!(run(request).unwrap().into_proof_package().unwrap(), direct);
        let other = if request < 65536 { 65536 } else { 65535 };
        assert_eq!(run(other).unwrap_err().kind, ErrorKind::Invalid);
    }
}
