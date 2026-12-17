// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

const SOURCE: &[u8] = include_bytes!("../../../book/src/examples/closed-identity.sigmal");

fn round_trip(source: &str, claim: &str) -> Vec<u8> {
    let bytes = Compiler::new()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let verified = Compiler::new().replay(&bytes, claim.as_bytes()).unwrap();
    assert_eq!(verified.into_proof_package().unwrap(), bytes);
    bytes
}

#[test]
fn source_and_linked_evidence_export_the_same_reduced_judgment() {
    let c = Compiler::new();
    let proof = c.check(SOURCE).unwrap().into_proof_package().unwrap();
    let client = include_bytes!("../../../book/src/examples/identity-client.cbor");
    let library = include_bytes!("../../../book/src/examples/identity-library.cbor");
    let linked = c
        .replay_with(client, CLAIM, |_, offer| offer(library))
        .unwrap();
    assert_eq!(linked.into_proof_package().unwrap(), proof);
    let p = decode(&proof).unwrap();
    let root = list(&p).unwrap();
    assert!(list(&root[3]).unwrap().is_empty());
    assert_eq!(list(&root[4]).unwrap().len(), 2);
    assert!(list(&root[5]).unwrap().is_empty());
    c.replay(&proof, CLAIM).unwrap();
    let other = std::str::from_utf8(CLAIM).unwrap().replace(
        "Unary.Zero Unary.Zero",
        "Unary.Zero (Unary.Next Unary.Zero)",
    );
    reject(&p, other.as_bytes(), ErrorKind::Invalid, "requested type");
}

#[test]
fn the_package_records_which_parameter_is_returned() {
    let first = r"\ (A : $ { 0 }) (x : A) (y : A) -> A = x";
    let second = r"\ (A : $ { 0 }) (x : A) (y : A) -> A = y";
    let ty = r"\ (A : $ { 0 }) -> A -> A -> A";
    let expected = package(
        pi(universe(0), pi(var(0), pi(var(1), var(2)))),
        lam(universe(0), lam(var(0), lam(var(1), var(1)))),
    );
    assert_eq!(round_trip(first, ty), bytes(&expected));
    assert_ne!(round_trip(second, ty), bytes(&expected));
    let renamed = first.replace('x', "other");
    assert_eq!(round_trip(&renamed, ty), bytes(&expected));
}

#[test]
fn later_constructor_dependencies_precede_recursive_self_references() {
    let types = "N = #{ Z; S : N -> N; }; Tree = #{ Branch(t : Tree); Leaf(x : N); };";
    let p = round_trip(
        &format!("{types} Tree.Branch (Tree.Leaf N.Z)"),
        &format!("{types} Tree"),
    );
    let mut p = decode(&p).unwrap();
    assert_eq!(*edit(&mut p, &[4, 1, 2, 0, 1, 0]), family(1));
    assert_eq!(*edit(&mut p, &[4, 1, 2, 1, 1, 0]), family(0));
    *edit(&mut p, &[4, 1, 2, 0, 1, 0]) = family(0);
    assert_eq!(
        Compiler::new()
            .replay(&bytes(&p), format!("{types} Tree").as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn annotations_survive_reordered_fields_projections_and_constructor_arguments() {
    let row = "R = &{ A : $ { 0 }; x : A; };";
    round_trip(
        &format!("{row} B = #{{ T; F; }}; p : R = &{{ x = B.T; A = B; }}; p"),
        &format!("{row} R"),
    );
    round_trip(
        &format!(r"{row} \ (r : R) -> r.A = r.x"),
        &format!(r"{row} \ (r : R) -> r.A"),
    );
    let family = r"K : $ { 1 } = #{ Keep(f : \ (A : $ { 0 }) -> A -> A); };";
    round_trip(
        &format!(r"{family} K.Keep (\ (A : $ {{ 0 }}) (x : A) -> A = x)"),
        &format!("{family} K"),
    );
}

#[test]
fn induction_replays_with_both_indices_and_a_recursive_hypothesis() {
    // A structural carrier avoids assuming the identity of standard Nat.
    let proof = include_str!("../../../book/src/examples/zero-left.sigmal")
        .replace(".std.core.Nat", "#{ Zero; S(n : Nat); }")
        .replace("add 0", "add Nat.Zero")
        .replace("Refl 0;", "Refl Nat.Zero;");
    let declarations = proof.split_once("congS =").unwrap().0;
    let claim = format!(r"{declarations} \ (n : Nat) -> Eq (add Nat.Zero n) n");
    let bytes = round_trip(&proof, &claim);
    let wrong = claim.replace(" n) n", " n) Nat.Zero");
    reject(
        &decode(&bytes).unwrap(),
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn levels_and_natural_keys_keep_every_bit() {
    round_trip("$ { 18446744073709551615 }", "$ { 18446744073709551616 }");
    round_trip(
        "$ { 340282366920938463463374607431768211463 }",
        "$ { 340282366920938463463374607431768211464 }",
    );
    let keys = r#"&{ ... } = .std.core.prelude;
    big = NatSym 340282366920938463463374607431768211463;
    raw = BytesSym b"\x01\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\x07";"#;
    round_trip(
        &format!("{keys} &{{ @{{ big }} = &{{}}; @{{ raw }} = &{{}}; }}"),
        &format!("{keys} &{{ @{{ raw }} : &{{}}; @{{ big }} : &{{}}; }}"),
    );
}

#[test]
fn missing_evidence_and_resource_exhaustion_cannot_yield_bytes() {
    let mut c = Compiler::new();
    for source in [
        "42",
        "x : .machine.U32 = 1; x",
        "k = @{}; &{ @{ k } = &{}; }",
        r"\ (A : $ { 0 }) -> $ { 0 } = { Box = #{ Mk(x : A); }; Box }",
    ] {
        let e = c
            .check(source.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap_err();
        assert_eq!(e.kind, ErrorKind::Unsupported, "{source}: {e}");
    }
    let ty = b"$ { 0 }";
    let len = c.check(ty).unwrap().into_proof_package().unwrap().len();
    c.limits.source_bytes = len;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap().len(),
        len
    );
    c.limits.source_bytes -= 1;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap_err().kind,
        ErrorKind::Limit
    );
    c.limits.source_bytes = len;
    c.limits.steps = len;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap_err().kind,
        ErrorKind::Limit
    );
}
