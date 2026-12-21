// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

fn literal(role: &str, carrier: Item, value: Item) -> Item {
    profile_package(role, family(0), a![Uint(19), carrier, value])
}

fn verify(source: &str, name: &str, expected: Item) -> sigmal::Checked {
    let claim = format!(".machine.{name}");
    let proof = Compiler::new()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(proof, bytes(&expected), "{source}");
    let checked = Compiler::new().replay(&proof, claim.as_bytes()).unwrap();
    assert_eq!(checked.into_proof_package().unwrap(), proof);
    let mut consumer = Compiler::new();
    consumer.add_unit("value", claim.as_bytes()).unwrap();
    consumer.add_evidence("value", proof).unwrap();
    consumer.check(b".value").unwrap()
}

#[test]
fn each_width_keeps_its_magnitude_and_signedness() {
    for n in [8, 16, 32, 64] {
        let mask = u64::MAX >> (64 - n);
        let name = format!("U{n}");
        let unsigned = a![Uint(3), Uint(n), Uint(0)];
        let p = literal(&name, unsigned.clone(), Uint(mask));
        verify(
            &format!("x : .machine.{name} = {mask}; x"),
            &name,
            p.clone(),
        );
        reject(
            &p,
            format!(".machine.I{n}").as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
        if n != 64 {
            let large = literal(&name, unsigned, Uint(mask + 1));
            reject(&large, b"$ { 0 }", ErrorKind::Invalid, "literal payload");
        }
        let name = format!("I{n}");
        let signed = a![Uint(3), Uint(n), Uint(1)];
        for (sign, mag, bits) in [
            (0, 0, 0),
            (0, mask / 2, mask / 2),
            (1, 0, mask),
            (1, mask / 2, mask / 2 + 1),
        ] {
            let source = format!(".machine.fromBits{name} {bits}");
            let p = literal(&name, signed.clone(), a![Uint(sign), Uint(mag)]);
            let v = verify(&source, &name, p);
            let actual = match n {
                8 => i64::from(v.as_i8().unwrap()),
                16 => i64::from(v.as_i16().unwrap()),
                32 => i64::from(v.as_i32().unwrap()),
                _ => v.as_i64().unwrap(),
            };
            assert_eq!(actual, if sign == 1 { !(mag as i64) } else { mag as i64 });
        }
        for sign in [0, 1] {
            let large = literal(&name, signed.clone(), a![Uint(sign), Uint(mask / 2 + 1)]);
            reject(&large, b"$ { 0 }", ErrorKind::Invalid, "literal payload");
        }
    }
}

#[test]
fn ieee_bits_are_big_endian_and_never_pass_through_host_floats() {
    for b in [0u32, 1, 0x80000000, 0x7f800000, 0x7f800001, 0xffc00042] {
        let p = literal(
            "Float32",
            a![Uint(7), Uint(32)],
            Bytes(b.to_be_bytes().into()),
        );
        let v = verify(&format!(".machine.fromBits {b}"), "Float32", p);
        assert_eq!(v.as_f32_bits(), Some(b));
    }
    for b in [
        0u64,
        1,
        1 << 63,
        0x7ff0000000000000,
        0x7ff0000000000001,
        0xfff8000000000042,
    ] {
        let p = literal(
            "Float64",
            a![Uint(7), Uint(64)],
            Bytes(b.to_be_bytes().into()),
        );
        let v = verify(&format!(".machine.fromBits64 {b}"), "Float64", p);
        assert_eq!(v.as_f64_bits(), Some(b));
    }
    let wrong = literal("U32", a![Uint(7), Uint(32)], Bytes(vec![0; 4]));
    reject(&wrong, b".machine.U32", ErrorKind::Invalid, "wrong type");
    let short = literal("Float64", a![Uint(7), Uint(64)], Bytes(vec![0; 4]));
    reject(
        &short,
        b".machine.Float64",
        ErrorKind::Invalid,
        "literal payload",
    );
}

#[test]
fn the_private_packing_constructor_cannot_be_named_or_matched() {
    let p = profile_package("U8", family(0), ctor("Pack"));
    reject(
        &p,
        b".machine.U8",
        ErrorKind::Invalid,
        "unknown constructor",
    );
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
    let p = profile_package("U8", pi(family(0), universe(0)), lam(family(0), impossible));
    reject(
        &p,
        b".machine.U8 -> $ { 0 }",
        ErrorKind::Invalid,
        "no public eliminator",
    );
}

#[test]
fn a_conversion_selects_a_fixed_signature_and_cannot_add_a_rule() {
    let ty = ".machine.U32 -> .machine.U8";
    let proof = produce::round_trip(".machine.lowByte", ty);
    let mut p = decode(&proof).unwrap();
    assert_eq!(*edit(&mut p, &[1]), Uint(3));
    assert_eq!(*edit(&mut p, &[7]), a![Uint(21), Text("lowByte".into())]);
    for name in ["LowByte", "wrapAdd", ".machine.lowByte", "low16"] {
        let mut bad = p.clone();
        *edit(&mut bad, &[7, 1]) = Text(name.into());
        let why = if name == "low16" {
            "wrong type"
        } else {
            "unknown term form"
        };
        reject(&bad, ty.as_bytes(), ErrorKind::Invalid, why);
    }
    for term in [
        a![Uint(21)],
        a![Uint(21), Text("lowByte".into()), Uint(0)],
        a![Uint(21), Bytes(b"lowByte".to_vec())],
    ] {
        let mut bad = p.clone();
        *edit(&mut bad, &[7]) = term;
        reject(&bad, ty.as_bytes(), ErrorKind::Invalid, "unknown term form");
    }
    *edit(&mut p, &[1]) = Uint(2);
    reject(&p, ty.as_bytes(), ErrorKind::Invalid, "unknown term form");

    // A folded conversion still has the original bytes.
    verify(
        ".machine.lowByte 298",
        "U8",
        literal("U8", a![Uint(3), Uint(8), Uint(0)], Uint(42)),
    );
}

#[test]
fn replay_reduces_conversions_that_the_writer_would_have_folded() {
    for (name, ty, input, result, wrong) in [
        (
            "widenI8",
            "I32",
            ".machine.fromBitsI8 128",
            ".machine.fromBitsI32 0xffffff80",
            "128",
        ),
        (
            "fromBits",
            "Float32",
            "n : .machine.U32 = 0x7fa00001; n",
            ".machine.fromBits 0x7fa00001",
            ".machine.fromBits 0x7fa00002",
        ),
    ] {
        let pre = format!(
            r"T = .machine.{ty}; Eq = \ (a : T) (b : T) -> $ {{ 0 }} = #{{ Refl : Eq a a; }};"
        );
        let c = Compiler::new();
        let export = |src: &str| {
            decode(
                &c.check(src.as_bytes())
                    .unwrap()
                    .into_proof_package()
                    .unwrap(),
            )
            .unwrap()
        };
        let input = edit(&mut export(input), &[7]).clone();
        let mut p = export(&format!("{pre} Eq.Refl ({result})"));
        *edit(&mut p, &[1]) = Uint(3);
        *edit(&mut p, &[7, 2]) = app(a![Uint(21), Text(name.into())], input);
        let request = format!("{pre} Eq ({result}) ({result})");
        c.replay(&bytes(&p), request.as_bytes()).unwrap();

        // Require the application to agree with the literal in the package itself.
        let mut changed = export(&format!("{pre} x : T = {wrong}; Eq.Refl x"));
        *edit(&mut p, &[6]) = edit(&mut changed, &[6]).clone();
        reject(&p, request.as_bytes(), ErrorKind::Invalid, "wrong type");
    }
}

#[test]
fn a_known_conversion_has_a_lambda_body_but_an_unknown_function_does_not() {
    let pre = r"&{ U8; U32; lowByte; } = .machine;
        F = U32 -> U8;
        Eq = \ (a : F) (b : F) -> $ { 0 } = #{ Refl : Eq a a; };";
    let wrapper = r"(\ (x : U32) -> U8 = lowByte x)";
    let claim = format!("{pre} Eq lowByte {wrapper}");
    for f in ["lowByte", wrapper] {
        let source = format!("{pre} Eq.Refl {f}");
        let checked = format!("{pre} p : Eq lowByte {wrapper} = Eq.Refl {f}; p");
        Compiler::new().check(checked.as_bytes()).unwrap();
        let proof = produce::round_trip(&source, &claim);
        let wrong = claim.replace("lowByte x", "lowByte 0");
        reject(
            &decode(&proof).unwrap(),
            wrong.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
    let unknown = format!(r"{pre} \ (f : F) -> Eq f (\ (x : U32) -> U8 = f x) = Eq.Refl f");
    assert_eq!(
        Compiler::new().check(unknown.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn an_open_conversion_can_appear_in_a_dependent_claim() {
    let pre = r"&{ U8; U32; lowByte; } = .machine;
        Eq = \ (a : U8) (b : U8) -> $ { 0 } = #{ Refl : Eq a a; };";
    let ty = format!(r"{pre} \ (x : U32) -> Eq (lowByte x) (lowByte x)");
    let proof = produce::round_trip(&format!(r"{ty} = Eq.Refl (lowByte x)"), &ty);
    let wrong = ty.replace("(lowByte x)", "42");
    reject(
        &decode(&proof).unwrap(),
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn logger_proofs_depend_on_the_program_in_the_requested_claim() {
    let source = include_str!("../../../book/src/examples/log-sample.sigmal");
    let claim = include_bytes!("../../../book/src/examples/log-sample-claim.sigmal");
    let proof = include_bytes!("../../../book/src/examples/log-sample-proof.sigmal");
    let compiler = |logger: &str| {
        let mut c = Compiler::new();
        c.add_unit("logSample", logger.as_bytes()).unwrap();
        c
    };
    let bytes = compiler(source)
        .check(proof)
        .unwrap()
        .into_proof_package()
        .unwrap();
    let checked = compiler(source).replay(&bytes, claim).unwrap();
    assert_eq!(checked.into_proof_package().unwrap(), bytes);
    let stale = source.replace("io.readSample channel slot", "io.lastSample channel");
    let e = compiler(&stale).replay(&bytes, claim).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid);
    assert!(e.message.contains("requested type"));
}
