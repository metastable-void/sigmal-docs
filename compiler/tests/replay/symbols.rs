// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::produce::round_trip;
use super::*;

const CLIENT: &str = include_str!("../../../book/src/examples/core-prelude.sigmal");
const SYM: &str = ".std.core.Sym";

#[test]
fn a_fresh_client_can_open_the_complete_prelude() {
    let header = CLIENT.split_once(":: ANCHOR_END: interface").unwrap().0;
    let claim = format!("{header} Prelude");
    let proof = round_trip(".std.core.prelude", &claim);
    let mut wrong = decode(&proof).unwrap();
    let Array(fields) = edit(&mut wrong, &[7, 2]) else {
        panic!()
    };
    for field in fields {
        if edit(field, &[0]) == &key("NatSym") {
            *edit(field, &[1]) = a![Uint(21), Text("BytesSym".into())];
        }
    }
    reject(&wrong, claim.as_bytes(), ErrorKind::Invalid, "type");
    let mut c = Compiler::new();
    c.add_unit("base", claim.as_bytes()).unwrap();
    c.add_evidence("base", proof).unwrap();
    let src = CLIENT.replace(".std.core.prelude", ".base");
    let imported = c
        .check(src.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let direct = Compiler::new()
        .check(CLIENT.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(imported, direct);
}

#[test]
fn exchanging_carriers_and_their_functions_preserves_only_the_type() {
    let header = CLIENT.split_once(":: ANCHOR_END: interface").unwrap().0;
    let claim = format!("{header} Prelude");
    let swap = include_str!("../../../book/src/examples/prelude-carrier-swap.sigmal");
    let (fields, _) = swap.split_once(":: ANCHOR: client").unwrap();
    let same = include_bytes!("../../../book/src/examples/prelude-same.sigmal");
    for name in ["p", "candidate"] {
        let mut c = Compiler::new();
        c.add_unit("Prelude", claim.as_bytes()).unwrap();
        let value = c.check(format!("{fields} {name}").as_bytes()).unwrap();
        let mut client = Compiler::new();
        client.add_unit("Prelude", claim.as_bytes()).unwrap();
        client.add_unit("base", claim.as_bytes()).unwrap();
        client
            .add_evidence("base", value.into_proof_package().unwrap())
            .unwrap();
        client.check(b".base").unwrap();
        if name == "p" {
            client.check(same).unwrap().into_proof_package().unwrap();
        } else {
            assert_eq!(client.check(same).unwrap_err().kind, ErrorKind::Invalid);
        }
    }
}

#[test]
fn symbol_payloads_round_trip_as_checked_applications() {
    for (name, ty, arg) in [
        ("TextSym", "Text", r#""""#),
        ("NatSym", "Nat", "0"),
        ("BytesSym", "ByteString", r#"b"""#),
        ("TextSym", "Text", r#""\u{10ffff}""#),
        ("TextSym", "Text", r#""e\u{301}""#),
        ("NatSym", "Nat", "340282366920938463463374607431768211456"),
        ("BytesSym", "ByteString", r#"b"\x00\xff""#),
    ] {
        let function = format!(".std.core.{name}");
        let sig = format!(".std.core.{ty} -> {SYM}");
        let mut f = decode(&round_trip(&function, &sig)).unwrap();
        assert_eq!(*edit(&mut f, &[1]), Uint(3));
        let reference = a![Uint(21), Text(name.into())];
        assert_eq!(*edit(&mut f, &[7]), reference);
        let mut value = decode(&round_trip(&format!("{function} {arg}"), SYM)).unwrap();
        assert_eq!(*edit(&mut value, &[7, 1]), reference);
        *edit(&mut value, &[7, 1, 1]) = Text(
            if name == "NatSym" {
                "TextSym"
            } else {
                "NatSym"
            }
            .into(),
        );
        assert_eq!(
            Compiler::new()
                .replay(&bytes(&value), SYM.as_bytes())
                .unwrap_err()
                .kind,
            ErrorKind::Invalid
        );
        *edit(&mut f, &[1]) = Uint(2);
        reject(&f, sig.as_bytes(), ErrorKind::Invalid, "unknown term form");
    }
}

#[test]
fn a_replayed_proof_distinguishes_symbol_tags() {
    let proof = include_str!("../../../book/src/examples/symbol-proof.sigmal");
    let header = proof.split_once("local = @{};").unwrap().0;
    let claim = format!("{header} Eq (NatSym 65) (NatSym 65)");
    let package = round_trip(proof, &claim);
    let other = format!(r#"{header} Eq (NatSym 65) (BytesSym b"A")"#);
    let text = format!(r#"{header} Eq (TextSym "A") (TextSym "A")"#);
    let proof = round_trip(&format!(r#"{header} Eq.Refl (TextSym "A")"#), &text);
    let bytes = format!(r#"{header} Eq (TextSym "A") (BytesSym b"A")"#);
    reject(
        &decode(&proof).unwrap(),
        bytes.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
    reject(
        &decode(&package).unwrap(),
        other.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn an_open_symbol_uses_the_original_argument() {
    let pre = "&{ ... } = .std.core.prelude;";
    for (name, domain, argument, sample, expected) in [
        ("NatSym", "Nat", "x", "65", "65"),
        ("NatSym", "Nat", "(Nat.S x)", "0", "1"),
        ("TextSym", "Text", "x", r#""A""#, r#""A""#),
        ("BytesSym", "ByteString", "x", r#"b"A""#, r#"b"A""#),
    ] {
        let ty = format!("{pre} {domain} -> Sym");
        let source = format!(r"{pre} \ (x : {domain}) -> Sym = {name} {argument}");
        let package = round_trip(&source, &ty);
        let mut p = decode(&package).unwrap();
        assert_eq!(*edit(&mut p, &[7, 2, 1]), a![Uint(21), Text(name.into())]);
        let mut c = Compiler::new();
        c.add_unit("f", ty.as_bytes()).unwrap();
        c.add_evidence("f", package).unwrap();
        let call = c.check(format!(".f {sample}").as_bytes()).unwrap();
        assert_eq!(
            call.into_proof_package().unwrap(),
            round_trip(&format!("{pre} {name} {expected}"), SYM)
        );
    }
}

#[test]
fn a_symbol_can_wrap_an_open_list() {
    for (name, elem, key, first) in [
        (
            "TextSym",
            "Scalar",
            "scalars",
            "(Scalar.Make 1114111 Holds.Yes)",
        ),
        ("BytesSym", "(Fin 256)", "octets", "(Fin.First 255)"),
    ] {
        let pre = "&{ ... } = .std.core;";
        let source = format!(r"{pre} \ (xs : List {elem}) -> Sym = {name} (&{{ {key} = xs; }})");
        round_trip(&source, &format!("{pre} List {elem} -> Sym"));
        let prepend = format!(
            r"{pre} \ (x : {elem}) (xs : List {elem}) -> Sym =
            {name} (&{{ {key} = List.Cons {elem} {first} (List.Cons {elem} x xs); }})"
        );
        let proof = round_trip(&prepend, &format!("{pre} {elem} -> List {elem} -> Sym"));
        assert!(proof.len() < 1024);
    }
}

#[test]
fn an_open_octet_preserves_both_fin_bounds() {
    let pre = "&{ ... } = .std.core;";
    let source = format!(
        r"{pre} \ (i : Fin 254) -> Sym =
        BytesSym (&{{ octets = List.Cons (Fin 256)
            (Fin.Next 255 (Fin.Next 254 i)) (List.Nil (Fin 256)); }})"
    );
    round_trip(&source, &format!("{pre} Fin 254 -> Sym"));
}

#[test]
fn the_profile_exposes_no_private_symbol_constructor_or_site() {
    round_trip(SYM, "$ { 0 }");
    for name in ["T", "B", "N", "L"] {
        reject(
            &profile_package("Sym", family(0), ctor(name)),
            SYM.as_bytes(),
            ErrorKind::Invalid,
            "unknown constructor",
        );
    }
    let impossible = a![
        Uint(12),
        Uint(0),
        Uint(0),
        a![],
        universe(0),
        a![],
        a![],
        var(0)
    ];
    reject(
        &profile_package(
            "Sym",
            pi(family(0), universe(0)),
            lam(family(0), impossible),
        ),
        b".std.core.Sym -> $ { 0 }",
        ErrorKind::Invalid,
        "no public eliminator",
    );
    let mut p = profile_package("Sym", family(0), a![Uint(21), Text("LocalSym".into())]);
    *edit(&mut p, &[1]) = Uint(3);
    reject(&p, SYM.as_bytes(), ErrorKind::Invalid, "unknown term form");
    let private = Compiler::new().check(b"site = @{}; site").unwrap();
    assert_eq!(
        private.into_proof_package().unwrap_err().kind,
        ErrorKind::Unsupported
    );
}
