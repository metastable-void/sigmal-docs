// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::produce::round_trip;
use super::*;

const PRE: &str = r"&{ ... } = .std.core.prelude;
    Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";

fn check_literal(name: &str, tag: u64, payload: Item, sources: &[&str]) {
    let proof = profile_package(name, family(0), a![Uint(19), a![Uint(tag)], payload]);
    let claim = format!(".std.core.{name}");
    for src in sources {
        let checked = round_trip(&format!("{PRE} {src}"), &claim);
        assert_eq!(checked, bytes(&proof), "{src}");
    }
    let mut old = proof;
    *edit(&mut old, &[1]) = Uint(1);
    reject(
        &old,
        claim.as_bytes(),
        ErrorKind::Invalid,
        "invalid profile",
    );
}

#[test]
fn constructor_and_literal_strings_agree_on_every_byte_and_scalar() {
    check_literal(
        "Text",
        4,
        Text("e\u{301}\r\n\0".into()),
        &[
            "\"e\\u{301}\r\n\\0\"",
            r#"t : Text = &{ scalars = "e\u{301}\r\n\0".scalars; }; t"#,
        ],
    );
    check_literal(
        "ByteString",
        5,
        Bytes(vec![255, 0]),
        &[
            r#"b"\xff\0""#,
            r#"b : ByteString = &{ octets = b"\xff\0".octets; }; b"#,
        ],
    );
    check_literal(
        "CString",
        6,
        Bytes(vec![1, 255, 0]),
        &[
            r#"c"\x01\xff""#,
            r#"CString.More (.std.core.Fin.First 254) c"\xff""#,
        ],
    );
    check_literal("CString", 6, Bytes(vec![0]), &["CString.End", r#"c"""#]);
    check_literal("ByteString", 5, Bytes(vec![]), &[r#"b"""#]);
    check_literal("Text", 4, Text(String::new()), &[r#""""#]);
}

#[test]
fn exact_numbers_export_the_signed_constructor_payload_and_reduced_denominator() {
    let wide = Bytes([vec![1], vec![0; 16]].concat());
    check_literal(
        "Int",
        1,
        a![Uint(0), wide.clone()],
        &["i : Int = 0x1_0000_0000_0000_0000_0000_0000_0000_0000; i"],
    );
    check_literal(
        "Int",
        1,
        a![Uint(1), wide],
        &["Int.NegativeStep 340282366920938463463374607431768211456"],
    );
    check_literal("Rat", 2, a![a![Uint(0), Uint(0)], Uint(1)], &["0e-60"]);
    check_literal(
        "Rat",
        2,
        a![a![Uint(0), Uint(1)], Uint(2)],
        &["0.500", "Rat.Make 1 2 (Eq.Refl Bool Bool.True)"],
    );
    check_literal(
        "Rat",
        2,
        a![a![Uint(1), Uint(1)], Uint(5)],
        &["Rat.Make (Int.NegativeStep 1) 5 (Eq.Refl Bool Bool.True)"],
    );
}

#[test]
fn a_wide_denominator_or_open_witness_keeps_the_ordinary_constructor() {
    let proof = round_trip("1e-40", ".std.core.Rat");
    let mut p = decode(&proof).unwrap();
    assert_eq!(*edit(&mut p, &[7, 1, 1, 1]), ctor("Make"));
    let value = edit(&mut p, &[7, 1, 2]);
    assert_eq!(*edit(value, &[0]), Uint(19));
    assert!(matches!(edit(value, &[2]), Bytes(b) if b.len() > 16));
    *value = a![Uint(19), a![Uint(0)], Uint(0)];
    reject(
        &p,
        b".std.core.Rat",
        ErrorKind::Invalid,
        "argument type mismatch",
    );

    let src = format!(r"{PRE} \ (h : Eq Bool Bool.True Bool.True) -> Rat = Rat.Make 1 2 h");
    let claim = format!("{PRE} Eq Bool Bool.True Bool.True -> Rat");
    let open = round_trip(&src, &claim);
    let closed = round_trip(&src.replace("Rat.Make 1 2 h", "0.5"), &claim);
    assert_ne!(open, closed);
    assert_eq!(*edit(&mut decode(&open).unwrap(), &[7, 2, 2]), var(0));
}

#[test]
fn slots_preserve_the_brand_through_constructors_and_elimination() {
    let src = format!(
        r"{PRE} \ (i : Int) -> Nat = ^ i {{
         Nonnegative(n) => n; NegativeStep(n) => Nat.S n;
    }}"
    );
    let claim = format!("{PRE} Int -> Nat");
    let proof = round_trip(&src, &claim);
    let mut p = decode(&proof).unwrap();
    assert_eq!(*edit(&mut p, &[7, 2, 3]), a![]);
    *edit(&mut p, &[7, 2, 3]) = a![universe(0)];
    reject(
        &p,
        claim.as_bytes(),
        ErrorKind::Invalid,
        "family parameters",
    );
    round_trip(".std.core.Int.NegativeStep", &format!("{PRE} Nat -> Int"));

    let other = format!(
        "{PRE} Copy = #@{{}} {{ Nonnegative(n : Nat); NegativeStep(n : Nat); }}; Copy -> Nat"
    );
    reject(
        &decode(&proof).unwrap(),
        other.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
    let other = format!(
        "{PRE} Copy = #@{{}} {{ Nonnegative(n : Nat); NegativeStep(n : Nat); }}; Copy.Nonnegative 3"
    );
    assert_eq!(
        Compiler::new()
            .check(other.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_consumer_checks_the_label_without_the_encoder() {
    let src = include_bytes!("../../../book/src/examples/label-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/label-claim.sigmal");
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "wire",
            include_bytes!("../../../book/src/examples/c-string.sigmal"),
        )
        .unwrap();
    let proof = compiler.check(src).unwrap().into_proof_package().unwrap();
    let verified = Compiler::new().replay(&proof, claim.as_bytes()).unwrap();
    assert_eq!(verified.into_proof_package().unwrap(), proof);
    for wrong in [
        claim.replace('é', "e\\u{301}"),
        claim.replace(r#"c"\xc3\xa9\xff""#, r#"c"\xc3\xa9""#),
        claim.replace(r"\xff\0", r"\xff"),
    ] {
        reject(
            &decode(&proof).unwrap(),
            wrong.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
}
