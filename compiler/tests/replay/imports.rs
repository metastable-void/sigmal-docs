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
        (1, Uint(3), ErrorKind::Invalid),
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
    let mut child = decode(&prove(source)).unwrap();
    let ty = edit(&mut child, &[6]).clone();
    let body = edit(&mut child, &[7]).clone();
    *edit(&mut child, &[5]) = a![a![ty, body]];
    *edit(&mut child, &[7]) = a![Uint(1), Uint(0)];
    let child = bytes(&child);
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
