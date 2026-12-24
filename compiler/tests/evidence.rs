// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Lookup, ProviderError};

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
