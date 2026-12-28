// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Lookup, ProviderError};

include!("../../book/src/examples/cbor-items.rs");

const TWICE: &[u8] = include_bytes!("../../book/src/examples/twice.sigmal");
const CLAIM: &[u8] = include_bytes!("../../book/src/examples/twice-claim.sigmal");
const CLIENT: &[u8] = include_bytes!("../../book/src/examples/twice-client.sigmal");

fn package(source: &[u8]) -> Vec<u8> {
    Compiler::new()
        .check(source)
        .unwrap()
        .into_proof_package()
        .unwrap()
}

fn library(id: &str, claim: &[u8], bytes: Vec<u8>) -> Compiler {
    let mut compiler = Compiler::new();
    compiler.add_unit(id, claim).unwrap();
    compiler.add_evidence(id, bytes).unwrap();
    compiler
}

#[test]
fn portable_package_supplies_its_own_checked_claim() {
    let bytes = package(TWICE);
    let mut compiler = Compiler::new();
    compiler
        .add_portable_package("twice", bytes.clone())
        .unwrap();
    let mut direct = Compiler::new();
    direct.add_unit("twice", TWICE).unwrap();
    let export = Export::new("addTwo", 1);
    assert_eq!(
        export.llvm_ir(&compiler.check(CLIENT).unwrap()).unwrap(),
        export.llvm_ir(&direct.check(CLIENT).unwrap()).unwrap()
    );
    assert_eq!(
        compiler
            .check(b".twice")
            .unwrap()
            .into_proof_package()
            .unwrap(),
        bytes
    );
    assert_eq!(
        compiler
            .check(b"f : .machine.U32 = .twice; f")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
    assert_eq!(
        compiler.add_unit("twice", CLAIM).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        compiler
            .check_with(
                b"&{ Nat; } = .std.core; .twice 0 Nat Nat.S 40",
                None,
                |_, _| { unreachable!() }
            )
            .unwrap()
            .as_nat(),
        Some(42)
    );
    assert_eq!(
        compiler
            .check_with(
                b"&{ Nat; } = .std.core; .alias 0 Nat Nat.S 40",
                None,
                |query, offer| match query {
                    Lookup::Text("alias") => offer(b"twice"),
                    _ => panic!("portable source requested: {query:?}"),
                }
            )
            .unwrap()
            .as_nat(),
        Some(42)
    );
    let mut invalid = Compiler::new();
    invalid
        .add_portable_package("bad", b"broken".as_slice())
        .unwrap();
    assert_eq!(invalid.check(b".bad").unwrap_err().kind, ErrorKind::Invalid);

    let mut imported = Compiler::new();
    imported
        .add_portable_package(
            "theorem",
            include_bytes!("../../book/src/examples/identity-client.cbor").as_slice(),
        )
        .unwrap();
    assert_eq!(
        imported.check(b".theorem").unwrap_err().kind,
        ErrorKind::InputMissing
    );
    imported
        .check_with_packages(b".theorem", |_, offer| {
            offer(include_bytes!(
                "../../book/src/examples/identity-library.cbor"
            ))
        })
        .unwrap();

    let mut scalar = Compiler::new();
    scalar
        .add_portable_package("word", package(b"n : .machine.U32 = 4294967295; n"))
        .unwrap();
    assert_eq!(
        scalar
            .check(b".machine.wrapAdd (.word) 1")
            .unwrap()
            .as_u32(),
        Some(0)
    );
}

#[test]
fn portable_package_keeps_its_own_nominal_brands_distinct() {
    let source = include_bytes!("../../book/src/examples/portable-local-brands.sigmal");
    let bytes = package(source);
    let decoded = decode(&bytes).unwrap();
    let fields = list(&decoded).unwrap();
    assert_eq!(fields[1], Uint(8));
    assert!(matches!(&fields[4], Array(sites) if sites.len() == 2));
    let edited = String::from_utf8(source.to_vec())
        .unwrap()
        .replace("note = 1", "note = 2");
    let edited = decode(&package(edited.as_bytes())).unwrap();
    assert_eq!(fields[4], list(&edited).unwrap()[4]);
    let mut compiler = Compiler::new();
    compiler.add_portable_package("ids", bytes.clone()).unwrap();
    assert_eq!(
        compiler
            .check(include_bytes!(
                "../../book/src/examples/portable-local-brand-client.sigmal"
            ))
            .unwrap()
            .as_nat(),
        Some(7)
    );
    assert_eq!(
        compiler
            .check(b"&{ makeOrder; readUser; } = .ids; readUser (makeOrder 7)")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
    let mut separate = Compiler::new();
    separate.add_portable_package("a", bytes.clone()).unwrap();
    separate
        .add_portable_package("b", bytes.as_slice())
        .unwrap();
    assert_eq!(
        separate
            .check(b".b.readUser (.b.makeUser 7)")
            .unwrap()
            .as_nat(),
        Some(7)
    );
    assert_eq!(
        separate
            .check(b"x : .a.UserId = &{ value = 7; }; y : .b.UserId = x; y")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
    let mut duplicate = decode(&bytes).unwrap();
    let Array(fields) = &mut duplicate else {
        panic!("package array")
    };
    let Array(sites) = &mut fields[4] else {
        panic!("site table")
    };
    sites[1] = sites[0].clone();
    let mut corrupted = Vec::new();
    encode(&duplicate, &mut corrupted);
    let mut compiler = Compiler::new();
    compiler.add_portable_package("bad", corrupted).unwrap();
    assert_eq!(
        compiler.check(b".bad").unwrap_err().kind,
        ErrorKind::Invalid
    );

    let mut named = Compiler::new();
    let named_package = named
        .check_with(source, Some("producer"), |_, _| unreachable!())
        .unwrap()
        .into_proof_package()
        .unwrap();
    named.add_portable_package("named", named_package).unwrap();
    assert_eq!(
        named
            .check(b".named.readUser (.named.makeUser 7)")
            .unwrap()
            .as_nat(),
        Some(7)
    );
    let forwarded = named
        .check(b".named.UserId")
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(list(&decode(&forwarded).unwrap()).unwrap()[1], Uint(9));
    named.add_portable_package("forwarded", forwarded).unwrap();
    assert_eq!(
        named
            .check(b"x : .forwarded = &{ value = 7; }; y : .named.UserId = x; y.value")
            .unwrap()
            .as_nat(),
        Some(7)
    );
    assert_eq!(
        named
            .check(b"x : .named.OrderId = &{ value = 7; }; y : .forwarded = x; y.value")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn portable_foreign_sites_require_the_exact_verified_producer() {
    let producer =
        package(b"Nat = .std.core.Nat; UserId = &@{} { value : Nat; }; &{ UserId = UserId; }");
    let mut writer = Compiler::new();
    writer
        .add_portable_package("ids", producer.clone())
        .unwrap();
    let forwarded = writer
        .check(b".ids.UserId")
        .unwrap()
        .into_proof_package()
        .unwrap();
    let witness = writer
        .check(b"x : .ids.UserId = &{ value = 7; }; x")
        .unwrap()
        .into_proof_package()
        .unwrap();
    let mut claim = Compiler::new();
    claim.add_portable_package("ids", producer.clone()).unwrap();
    claim.replay(&witness, b".ids.UserId").unwrap();
    claim.add_unit("claim", b".ids.UserId").unwrap();
    claim.add_evidence("claim", witness).unwrap();
    claim.check(b".claim").unwrap();
    writer
        .add_portable_package("middle", forwarded.clone())
        .unwrap();
    let transitive = writer
        .check(b".middle")
        .unwrap()
        .into_proof_package()
        .unwrap();
    let mut flattened = Compiler::new();
    flattened
        .add_portable_package("ids", producer.clone())
        .unwrap();
    flattened
        .add_portable_package("transitive", transitive)
        .unwrap();
    assert_eq!(
        flattened
            .check(b"x : .transitive = &{ value = 8; }; y : .ids.UserId = x; y.value")
            .unwrap()
            .as_nat(),
        Some(8)
    );

    let mut missing = Compiler::new();
    missing
        .add_portable_package("forwarded", forwarded.clone())
        .unwrap();
    assert_eq!(
        missing.check(b".forwarded").unwrap_err().kind,
        ErrorKind::InputMissing
    );

    let mut limited = Compiler::new();
    limited
        .add_portable_package("ids", producer.clone())
        .unwrap();
    limited
        .add_portable_package("forwarded", forwarded.clone())
        .unwrap();
    limited.limits.resolver_bytes = producer.len() + forwarded.len() - 1;
    assert_eq!(
        limited.check(b".forwarded").unwrap_err().kind,
        ErrorKind::Limit
    );

    let edited = package(
        b"Nat = .std.core.Nat; UserId = &@{} { value : Nat; }; &{ UserId = UserId; note = 1; }",
    );
    let mut changed = Compiler::new();
    changed.add_portable_package("ids", edited).unwrap();
    changed
        .add_portable_package("forwarded", forwarded.clone())
        .unwrap();
    assert_eq!(
        changed.check(b".forwarded").unwrap_err().kind,
        ErrorKind::Invalid
    );

    let mut source = Compiler::new();
    source
        .add_unit(
            "ids",
            b"Nat = .std.core.Nat; UserId = &@{} { value : Nat; }; &{ UserId = UserId; }",
        )
        .unwrap();
    source
        .add_portable_package("forwarded", forwarded.clone())
        .unwrap();
    assert_eq!(
        source.check(b".forwarded").unwrap_err().kind,
        ErrorKind::InputMissing
    );

    let mut forged = decode(&forwarded).unwrap();
    let Array(fields) = &mut forged else {
        panic!("package array")
    };
    let Array(sites) = &mut fields[4] else {
        panic!("site table")
    };
    let Array(reference) = &mut sites[0] else {
        panic!("foreign reference")
    };
    let Bytes(path) = &mut reference[2] else {
        panic!("site path")
    };
    path.push(0);
    let mut bytes = Vec::new();
    encode(&forged, &mut bytes);
    let mut forged = Compiler::new();
    forged
        .add_portable_package("ids", producer.clone())
        .unwrap();
    forged.add_portable_package("forwarded", bytes).unwrap();
    assert_eq!(
        forged.check(b".forwarded").unwrap_err().kind,
        ErrorKind::Invalid
    );

    let mut duplicate = decode(&forwarded).unwrap();
    let Array(fields) = &mut duplicate else {
        panic!("package array")
    };
    let Array(sites) = &mut fields[4] else {
        panic!("site table")
    };
    sites.push(sites[0].clone());
    let mut bytes = Vec::new();
    encode(&duplicate, &mut bytes);
    let mut duplicate = Compiler::new();
    duplicate.add_portable_package("ids", producer).unwrap();
    duplicate.add_portable_package("forwarded", bytes).unwrap();
    assert_eq!(
        duplicate.check(b".forwarded").unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn portable_package_can_keep_its_own_and_a_foreign_site_at_the_same_path() {
    let producer =
        package(b"Nat = .std.core.Nat; UserId = &@{} { value : Nat; }; &{ UserId = UserId; }");
    let mut writer = Compiler::new();
    writer
        .add_portable_package("ids", producer.clone())
        .unwrap();
    let mixed = writer
        .check(b"Nat = .std.core.Nat; UserId = &@{} { value : Nat; }; &{ local = UserId; foreign = .ids.UserId; }")
        .unwrap()
        .into_proof_package()
        .unwrap();
    let fields = decode(&mixed).unwrap();
    let sites = &list(&fields).unwrap()[4];
    assert!(matches!(sites, Array(sites) if sites.len() == 2));
    let mut reader = Compiler::new();
    reader.add_portable_package("ids", producer).unwrap();
    reader.add_portable_package("mixed", mixed).unwrap();
    assert_eq!(
        reader
            .check(b"x : .mixed.foreign = &{ value = 7; }; y : .ids.UserId = x; y.value")
            .unwrap()
            .as_nat(),
        Some(7)
    );
    assert_eq!(
        reader
            .check(b"x : .mixed.local = &{ value = 7; }; y : .ids.UserId = x; y.value")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn portable_local_sites_reject_untrusted_identity_claims() {
    let bytes = package(b"T = &@{} { value : .std.core.Nat; }; T");
    let make = |edit: &mut dyn FnMut(&mut Vec<Item>)| {
        let mut decoded = decode(&bytes).unwrap();
        let Array(fields) = &mut decoded else {
            panic!("package array")
        };
        edit(fields);
        let mut output = Vec::new();
        encode(&decoded, &mut output);
        output
    };
    for corrupted in [
        make(&mut |fields| {
            let Array(sites) = &mut fields[4] else {
                panic!("site table")
            };
            sites[0] = Bytes(b"unknown-site-path".to_vec());
        }),
        make(&mut |fields| {
            let Array(sites) = &mut fields[4] else {
                panic!("site table")
            };
            sites[0] = Bytes(b"sigmal-local-site-v10".to_vec());
        }),
        make(&mut |fields| {
            let Array(sites) = &mut fields[4] else {
                panic!("site table")
            };
            sites[0] = Bytes(b"sigmal-local-site-v100\xff".to_vec());
        }),
        make(&mut |fields| {
            let Array(sites) = &mut fields[4] else {
                panic!("site table")
            };
            sites[0] = Bytes(b"sigmal-local-site-v10\x01".to_vec());
        }),
        make(&mut |fields| {
            let Array(sites) = &mut fields[4] else {
                panic!("site table")
            };
            let Bytes(path) = &mut sites[0] else {
                panic!("site path")
            };
            assert!(path.starts_with(b"sigmal-local-site-v10"));
            path.splice(
                ..b"sigmal-local-site-v10".len(),
                b"sigmal-local-site-v9".iter().copied(),
            );
        }),
        make(&mut |fields| {
            fields[3] = Array(vec![Bytes(vec![0; 32])]);
        }),
        make(&mut |fields| {
            fn poison(term: &mut Item) -> bool {
                let Array(items) = term else { return false };
                if let [Uint(13), slot @ Uint(_)] = items.as_mut_slice() {
                    *slot = Uint(99);
                    return true;
                }
                items.iter_mut().any(poison)
            }
            assert!(poison(&mut fields[8]));
        }),
    ] {
        let mut compiler = Compiler::new();
        compiler.add_portable_package("bad", corrupted).unwrap();
        assert_eq!(
            compiler.check(b".bad").unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
    assert_eq!(
        Compiler::new().replay(&bytes, b"$ { 0 }").unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let mut claim = Compiler::new();
    claim.add_unit("claim", b"$ { 0 }").unwrap();
    claim.add_evidence("claim", bytes.as_slice()).unwrap();
    assert_eq!(
        claim.check(b".claim").unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let mut foreign = Compiler::new();
    foreign
        .add_unit("source", b"T = &@{} { value : .std.core.Nat; }; T")
        .unwrap();
    assert_eq!(
        foreign
            .check(b".source")
            .unwrap()
            .into_proof_package()
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    let word = package(b"T = &@{} { value : .machine.U32; }; T");
    let mut scalar = Compiler::new();
    scalar.add_portable_package("word", word).unwrap();
    scalar.check(b".word").unwrap();

    let local_key = package(b"k = @{}; &{ key = k; @{ k } = 42; }");
    let mut corrupt = decode(&local_key).unwrap();
    let Array(fields) = &mut corrupt else {
        panic!("package array")
    };
    fn poison_key(term: &mut Item) -> bool {
        let Array(items) = term else { return false };
        if let [Uint(3), slot @ Uint(_)] = items.as_mut_slice() {
            *slot = Uint(99);
            return true;
        }
        items.iter_mut().any(poison_key)
    }
    assert!(poison_key(&mut fields[8]));
    let mut corrupted = Vec::new();
    encode(&corrupt, &mut corrupted);
    let mut invalid = Compiler::new();
    invalid.add_portable_package("key", corrupted).unwrap();
    assert_eq!(invalid.check(b".key").unwrap_err().kind, ErrorKind::Invalid);

    let mut lookup = Compiler::new();
    lookup.add_portable_package("key", local_key).unwrap();
    assert_eq!(
        lookup
            .check_with(b".@{ .key.key }", None, |query, offer| match query {
                Lookup::Local {
                    producer: Some("key"),
                    site,
                } if site.starts_with(b"sigmal-local-site-v10") => offer(b"target"),
                Lookup::Read("target") => offer(b"42"),
                _ => panic!("unexpected lookup: {query:?}"),
            })
            .unwrap()
            .as_nat(),
        Some(42)
    );
}

#[test]
fn built_in_root_names_can_be_resolver_unit_ids() {
    let mut claim = Compiler::new();
    claim.add_evidence("std", package(b"42")).unwrap();
    let table_error = claim.check(b"0").unwrap_err();
    assert_eq!(table_error.kind, ErrorKind::Unsupported);
    assert_eq!(table_error.unit.as_deref(), Some("std"));
    assert!(table_error.message.contains("table mode"));
    assert_eq!(
        claim
            .check_with(
                br#"_ = .std.core.Nat; .@{ .std.core.BytesSym b"std" }"#,
                None,
                |lookup, offer| match lookup {
                    Lookup::Bytes(b"std") => offer(b"std"),
                    Lookup::Read("std") => offer(b".std.core.Nat"),
                    _ => panic!("{lookup:?}"),
                },
            )
            .unwrap()
            .as_nat(),
        Some(42)
    );

    let mut portable = Compiler::new();
    portable
        .add_portable_package("machine", package(b"41"))
        .unwrap();
    assert_eq!(
        portable.check(b"0").unwrap_err().unit.as_deref(),
        Some("machine")
    );
    assert_eq!(
        portable
            .check_with(
                br#".@{ .std.core.BytesSym b"machine" }"#,
                None,
                |lookup, offer| match lookup {
                    Lookup::Bytes(b"machine") => offer(b"machine"),
                    _ => panic!("portable source requested: {lookup:?}"),
                },
            )
            .unwrap()
            .as_nat(),
        Some(41)
    );
    assert_eq!(
        portable
            .check_with(b".machine.wrapAdd 1 2", None, |lookup, _| {
                panic!("built-in root requested: {lookup:?}")
            })
            .unwrap()
            .as_u32(),
        Some(3)
    );
}

#[test]
fn portable_package_obeys_budgets_and_grants_no_ownership_contract() {
    let bytes = package(TWICE);
    let mut compiler = Compiler::new();
    compiler
        .add_portable_package("twice", bytes.clone())
        .unwrap();
    compiler.limits.resolver_bytes = bytes.len() - 1;
    assert_eq!(
        compiler.check(b".twice").unwrap_err().kind,
        ErrorKind::Limit
    );
    compiler.limits.resolver_bytes = bytes.len();
    compiler.check(b".twice").unwrap();
    compiler.limits.source_bytes = bytes.len() - 1;
    assert_eq!(
        compiler.check(b".twice").unwrap_err().kind,
        ErrorKind::Limit
    );

    let source = br"&{ ... } = .std.ownership; H = .machine.U32;
        pass = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) pass) = transfer H pass;
        pass";
    let mut compiler = Compiler::new();
    compiler.add_portable_package("p", package(source)).unwrap();
    let wrapper = br"&{ ... } = .std.ownership; H = .machine.U32;
        f = \ (h : H) -> H = .p h;
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    assert!(
        compiler
            .check(wrapper)
            .unwrap_err()
            .message
            .contains("no checked ownership contract")
    );

    let source = br"&{ ... } = .std.ownership;
        H = &@{} { value : .machine.U32; };
        pass = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) pass) = transfer H pass;
        &{ H = H; pass = pass; }";
    let mut compiler = Compiler::new();
    compiler.add_portable_package("p", package(source)).unwrap();
    let wrapper = br"&{ ... } = .std.ownership;
        H = .p.H;
        f = \ (h : H) -> H = .p.pass h;
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    assert!(
        compiler
            .check(wrapper)
            .unwrap_err()
            .message
            .contains("no checked ownership contract")
    );
}

#[test]
fn explicit_symbol_brands_match_across_distinct_portable_packages() {
    let source = include_str!("../../book/src/examples/portable-brand.sigmal");
    let client = b"x : .left.Type = &{ value = 7; }; y : .right.Type = x; y.value";
    let mut compiler = Compiler::new();
    compiler
        .add_portable_package("left", package(source.as_bytes()))
        .unwrap();
    compiler
        .add_portable_package(
            "right",
            package(source.replace("note = 1", "note = 2").as_bytes()),
        )
        .unwrap();
    assert_eq!(compiler.check(client).unwrap().as_nat(), Some(7));

    for changed in [
        source.replace("\"Cell\"", "\"Other\""),
        source.replace(".std.core.Nat", ".std.core.Bool"),
    ] {
        let mut wrong = Compiler::new();
        wrong
            .add_portable_package("left", package(source.as_bytes()))
            .unwrap();
        wrong
            .add_portable_package("right", package(changed.as_bytes()))
            .unwrap();
        assert_eq!(wrong.check(client).unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn the_consumer_can_compute_with_a_replayed_function() {
    let bytes = package(TWICE);
    let compiler = library("twice", CLAIM, bytes.clone());
    let add = Export::new("addTwo", 1);
    let mut direct = Compiler::new();
    direct.add_unit("twice", TWICE).unwrap();
    assert_eq!(
        add.llvm_ir(&compiler.check(CLIENT).unwrap()).unwrap(),
        add.llvm_ir(&direct.check(CLIENT).unwrap()).unwrap()
    );
    assert_eq!(
        compiler
            .check(b".twice")
            .unwrap()
            .into_proof_package()
            .unwrap(),
        bytes
    );
    let result = compiler
        .check(br#"&{ Nat; } = .std.core; .twice 0 Nat Nat.S 40"#)
        .unwrap();
    assert_eq!(result.as_nat(), Some(42));
    let once = std::str::from_utf8(TWICE)
        .unwrap()
        .replace("f (f x)", "f x");
    let other = library("twice", CLAIM, package(once.as_bytes()));
    let result = other
        .check(b"&{ Nat; } = .std.core; .twice 0 Nat Nat.S 40")
        .unwrap();
    assert_eq!(result.as_nat(), Some(41));
    let ty = br#".twice 1 ($ { 0 }) (\ (A : $ { 0 }) -> $ { 0 } = A) (.std.core.Nat)"#;
    assert_eq!(
        compiler.replay(&package(b"42"), ty).unwrap().as_nat(),
        Some(42)
    );
}

#[test]
fn an_imported_theorem_still_requires_the_right_record_premise() {
    let families = r"Unary = #{ Zero; Next : Unary -> Unary; };
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Same A x x; };
P = \ (n : Unary) -> $ { 0 } = Same Unary Unary.Zero n;
";
    let claim = format!(
        "{families}{}",
        r"\ (n : Unary) (facts : &{ zero : P n; }) -> P n"
    );
    let mut compiler = Compiler::new();
    compiler.add_unit("fromFacts", claim.as_bytes()).unwrap();
    compiler
        .add_evidence(
            "fromFacts",
            package(format!("{claim} = facts.zero").as_bytes()),
        )
        .unwrap();
    let client = |argument: &str| {
        format!("{families}.fromFacts ({argument}) (&{{ zero = Same.Refl Unary Unary.Zero; }})")
    };
    let proof = compiler
        .check(client("Unary.Zero").as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &proof,
            include_bytes!("../../book/src/examples/identity-claim.sigmal"),
        )
        .unwrap();
    let wrong = compiler
        .check(client("Unary.Next Unary.Zero").as_bytes())
        .unwrap_err();
    assert_eq!(wrong.kind, ErrorKind::Invalid);
}

#[test]
fn reexporting_a_theorem_keeps_its_shared_family_declarations() {
    let proof = package(include_bytes!(
        "../../book/src/examples/closed-identity.sigmal"
    ));
    let compiler = library(
        "theorem",
        include_bytes!("../../book/src/examples/identity-claim.sigmal"),
        proof.clone(),
    );
    assert_eq!(
        compiler
            .check(b".theorem")
            .unwrap()
            .into_proof_package()
            .unwrap(),
        proof
    );
}

#[test]
fn scalar_imports_use_the_checked_machine_carrier() {
    let compiler = library(
        "word",
        b".machine.U32",
        package(b"n : .machine.U32 = 4294967295; n"),
    );
    let checked = compiler.check(b".machine.wrapAdd (.word) 1").unwrap();
    assert_eq!(checked.as_u32(), Some(0));
    assert!(
        Export::new("answer", 0)
            .llvm_ir(&checked)
            .unwrap()
            .contains("ret i32 0")
    );
    let signed = library("word", b".machine.U32", package(b"n : .machine.I32 = 1; n"));
    assert_eq!(signed.check(b".word").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn check_the_original_claim_before_any_application_or_discard() {
    let bytes = package(TWICE);
    let wrong = library("twice", b".machine.U32", bytes.clone());
    let error = wrong.check(b"_ = .twice; 7").unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(error.unit.as_deref(), Some("twice (evidence)"));
    assert_eq!(error.span, 0..bytes.len());
    let bad = library("twice", b"7", vec![0xff; 64]);
    let error = bad.check(b".twice").unwrap_err();
    assert_eq!(error.unit.as_deref(), Some("twice"));
    assert_eq!(error.span, 0..1);
    assert!(error.message.contains("must be a type"));
    let invalid = library("twice", CLAIM, vec![0xff; 1024]);
    invalid.check(b"42").unwrap();
    assert_eq!(
        invalid.check(b".twice").unwrap_err().kind,
        ErrorKind::Invalid
    );
    let mut open = Compiler::new();
    open.add_evidence(
        "proof",
        include_bytes!("../../book/src/examples/identity-client.cbor").as_slice(),
    )
    .unwrap();
    let error = open
        .check_with(b".proof", None, |query, offer| match query {
            Lookup::Text("proof") => offer(b"proof"),
            Lookup::Read("proof") => offer(include_bytes!(
                "../../book/src/examples/identity-claim.sigmal"
            )),
            _ => panic!("unit evidence requested {query:?}"),
        })
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::InputMissing);
    assert!(error.message.contains("missing proof import"));
    assert_eq!(error.unit.as_deref(), Some("proof (evidence)"));
    let mut cycle = library("twice", b".next", bytes);
    cycle.add_unit("next", b".twice").unwrap();
    let error = cycle.check(b".twice").unwrap_err();
    assert_eq!(error.kind, ErrorKind::DependencyCycle);
    assert!(error.message.contains("twice -> next -> twice"));
}

#[test]
fn aliases_pay_for_one_claim_and_one_package_per_request() {
    let bytes = package(TWICE);
    let mut compiler = Compiler::new();
    let cost = 2 + CLAIM.len() + bytes.len();
    compiler.add_evidence("r", bytes).unwrap();
    for limit in [cost, cost - 1] {
        let mut reads = 0;
        compiler.limits.resolver_bytes = limit;
        let client = b"&{ Nat; } = .std.core; _ = .a; .b 0 Nat Nat.S 40";
        let checked = compiler.check_with(client, Some("client"), |q, offer| match q {
            Lookup::Text("a" | "b") => offer(b"r"),
            Lookup::Read("r") => {
                reads += 1;
                offer(CLAIM)
            }
            _ => Err(ProviderError::Missing),
        });
        assert_eq!(reads, 1);
        if limit == cost {
            assert_eq!(checked.unwrap().as_nat(), Some(42));
        } else {
            assert_eq!(checked.unwrap_err().kind, ErrorKind::Limit);
        }
    }
    let duplicate = compiler.add_evidence("r", vec![]).unwrap_err();
    assert_eq!(duplicate.kind, ErrorKind::Unsupported);
    assert!(compiler.check(b"7").is_err());
    assert!(
        compiler
            .check_with(b"7", Some("r"), |_, _| unreachable!())
            .is_err()
    );
}

#[test]
fn the_resolved_id_selects_the_role_even_when_claim_text_is_identical() {
    let mut compiler = Compiler::new();
    compiler
        .add_evidence("test", package(b".std.core.Nat"))
        .unwrap();
    compiler.add_evidence("broken", &[0xff][..]).unwrap();
    let entry = b"T : $ { 0 } = .t; x : T = 7; x";
    let check = |id: &str| {
        compiler.check_with(entry, None, |query, offer| match query {
            Lookup::Text("t") => offer(id.as_bytes()),
            Lookup::Read(key) if key == id => offer(b"$ { 0 }"),
            _ => panic!("{query:?}"),
        })
    };
    assert_eq!(check("test").unwrap().as_nat(), Some(7));
    assert_eq!(check("tset").unwrap_err().kind, ErrorKind::Invalid);
    let error = check("broken").unwrap_err();
    assert_eq!(error.unit.as_deref(), Some("broken (evidence)"));
}

#[test]
fn an_imported_family_and_word_reexport_together() {
    let proof = package(b"U = #{ Zero; }; n : .machine.U32 = 41; &{ tag = U.Zero; word = n; }");
    let compiler = library(
        "api",
        b"U = #{ Zero; }; &{ word : .machine.U32; tag : U; }",
        proof.clone(),
    );
    let result = compiler.check(b".machine.wrapAdd (.api.word) 1").unwrap();
    assert_eq!(result.as_u32(), Some(42));
    assert_eq!(
        compiler
            .check(b".api")
            .unwrap()
            .into_proof_package()
            .unwrap(),
        proof
    );
}

#[test]
fn a_new_request_checks_the_limits_again() {
    let bytes = package(TWICE);
    let mut compiler = library("twice", CLAIM, bytes.clone());
    compiler.limits.resolver_bytes = bytes.len() - 1;
    assert_eq!(
        compiler.check(b".twice").unwrap_err().kind,
        ErrorKind::Limit
    );
    compiler.limits.resolver_bytes = bytes.len();
    compiler.check(b".twice").unwrap();
    compiler.limits.source_bytes = bytes.len() - 1;
    assert_eq!(
        compiler.check(b".twice").unwrap_err().kind,
        ErrorKind::Limit
    );
    assert_eq!(
        compiler.add_evidence("other", bytes).unwrap_err().kind,
        ErrorKind::Limit
    );
    assert!(compiler.add_evidence("", vec![]).is_err());
    assert!(compiler.add_evidence(&"x".repeat(4097), vec![]).is_err());
}
