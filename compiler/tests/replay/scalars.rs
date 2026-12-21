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
