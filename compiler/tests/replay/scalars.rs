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
    for name in [
        "LowByte",
        "wrapAdd",
        "wrapAdd32",
        ".machine.lowByte",
        "low16",
    ] {
        let mut bad = p.clone();
        *edit(&mut bad, &[7, 1]) = Text(name.into());
        let why = if matches!(name, "low16" | "wrapAdd") {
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
fn replay_reduces_profile_calls_that_the_writer_would_have_folded() {
    let cases: &[(&str, &str, &[&str], &str, &str)] = &[
        (
            "widenI8",
            ".machine.I32",
            &[".machine.fromBitsI8 128"],
            ".machine.fromBitsI32 0xffffff80",
            "128",
        ),
        (
            "fromBits",
            ".machine.Float32",
            &["n : .machine.U32 = 0x7fa00001; n"],
            ".machine.fromBits 0x7fa00001",
            ".machine.fromBits 0x7fa00002",
        ),
        (
            "wrapAdd",
            ".machine.U32",
            &["n : .machine.U32 = 2; n", "n : .machine.U32 = 2; n"],
            "4",
            "5",
        ),
        (
            "shiftRightI8",
            ".machine.I8",
            &[".machine.fromBitsI8 128", ".machine.fromBitsI8 255"],
            ".machine.fromBitsI8 255",
            "1",
        ),
        (
            "ltI64",
            ".std.core.Bool",
            &[
                ".machine.fromBitsI64 0x8000000000000000",
                ".machine.fromBitsI64 0",
            ],
            "T.True",
            "T.False",
        ),
        (
            "ltWord8",
            ".std.core.Bool",
            &["n : .machine.U8 = 1; n", "n : .machine.U8 = 128; n"],
            "T.True",
            "T.False",
        ),
    ];
    for &(name, ty, inputs, result, wrong) in cases {
        let pre =
            format!(r"T = {ty}; Eq = \ (a : T) (b : T) -> $ {{ 0 }} = #{{ Refl : Eq a a; }};");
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
        let call = inputs.iter().fold(a![Uint(21), Text(name.into())], |f, x| {
            app(f, edit(&mut export(x), &[7]).clone())
        });
        let mut p = export(&format!("{pre} Eq.Refl ({result})"));
        let folded = bytes(&p);
        assert_eq!(*edit(&mut p, &[1]), Uint(2));
        *edit(&mut p, &[1]) = Uint(3);
        *edit(&mut p, &[7, 2]) = call;
        let request = format!("{pre} Eq ({result}) ({result})");
        let checked = c.replay(&bytes(&p), request.as_bytes()).unwrap();
        assert_eq!(checked.into_proof_package().unwrap(), folded);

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

#[test]
fn open_word_functions_use_the_profile_spelling_and_ordinary_application() {
    let ty = ".machine.U32 -> .machine.U32";
    let mut p = decode(&produce::round_trip(".machine.wrapAdd 2", ty)).unwrap();
    let add = a![Uint(21), Text("wrapAdd".into())];
    let two = a![Uint(19), a![Uint(3), Uint(32), Uint(0)], Uint(2)];
    assert_eq!(*edit(&mut p, &[1]), Uint(3));
    assert_eq!(*edit(&mut p, &[7]), app(add.clone(), two.clone()));
    for bad in [
        "eq",
        "eq8",
        "eqWordI8",
        "wrapAdd32",
        "wrapadd",
        "wrapAddU32",
    ] {
        let mut q = p.clone();
        *edit(&mut q, &[7, 1, 1]) = Text(bad.into());
        reject(&q, ty.as_bytes(), ErrorKind::Invalid, "unknown term form");
    }
    *edit(&mut p, &[7, 1, 1]) = Text("eqWord".into());
    reject(&p, ty.as_bytes(), ErrorKind::Invalid, "wrong type");
    *edit(&mut p, &[1]) = Uint(2);
    reject(&p, ty.as_bytes(), ErrorKind::Invalid, "unknown term form");
}

#[test]
fn known_binary_and_partial_applications_unfold_only_the_remaining_binders() {
    for (domain, value, expanded) in [
        ("W -> W -> W", "add", r"(\ (x : W) (y : W) -> W = add x y)"),
        ("W -> W", "(add 2)", r"(\ (y : W) -> W = add 2 y)"),
    ] {
        let pre = format!(
            r"W = .machine.U32; add = .machine.wrapAdd; F = {domain};
            Eq = \ (a : F) (b : F) -> $ {{ 0 }} = #{{ Refl : Eq a a; }};"
        );
        for (left, right) in [(value, expanded), (expanded, value)] {
            let claim = format!("{pre} Eq {left} {right}");
            let source = format!("{pre} p : Eq {left} {right} = Eq.Refl {left}; p");
            produce::round_trip(&source, &claim);
        }
        let wrong = expanded
            .replace("add x y", "add y x")
            .replace("add 2 y", "add y 2");
        let source = format!("{pre} p : Eq {value} {wrong} = Eq.Refl {value}; p");
        assert!(Compiler::new().check(source.as_bytes()).is_err());
    }
}

#[test]
fn an_open_partial_application_keeps_the_captured_operand() {
    let pre = r"W = .machine.U32; add = .machine.wrapAdd; F = W -> W;
        Eq = \ (a : F) (b : F) -> $ { 0 } = #{ Refl : Eq a a; };";
    let claim = format!(r"{pre} \ (x : W) -> Eq (add x) (\ (y : W) -> W = add x y)");
    let source = format!("{claim} = Eq.Refl (add x)");
    let p = produce::round_trip(&source, &claim);
    let wrong = claim.replace("add x y", "add y y");
    reject(
        &decode(&p).unwrap(),
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn open_words_survive_composition_comparisons_and_conversions() {
    for (source, claim) in [
        (
            include_str!("../../../book/src/examples/add-two.sigmal"),
            "W -> W",
        ),
        (
            include_str!("../../../book/src/examples/saturating-add8.sigmal"),
            "B -> B -> B",
        ),
        (
            include_str!("../../../book/src/examples/compare-words.sigmal"),
            "W -> W -> W",
        ),
        (
            include_str!("../../../book/src/examples/word-shifts.sigmal"),
            "&{ rotateLeft : F; rotateRight : F; signedRight : F; }",
        ),
        (
            ".machine.ltI8",
            ".machine.I8 -> .machine.I8 -> .std.core.Bool",
        ),
        (
            r"\ (x : .machine.U64) -> .machine.U64 -> .std.core.Bool = .machine.eqWord64 x",
            ".machine.U64 -> .machine.U64 -> .std.core.Bool",
        ),
    ] {
        let claim = format!("W = .machine.U32; B = .machine.U8; F = W -> W -> W; {claim}");
        produce::round_trip(source, &claim);
    }
}

#[test]
fn several_imports_share_the_checked_profile_within_one_request() {
    let mut c = Compiler::new();
    let add = c
        .check(include_bytes!("../../../book/src/examples/add-two.sigmal"))
        .unwrap()
        .into_proof_library()
        .unwrap();
    let mut source = String::from("x0 : .machine.U32 = 2;");
    for i in 1..=20 {
        let name = format!("f{i}");
        c.add_unit(&name, b".machine.U32 -> .machine.U32").unwrap();
        c.add_evidence(&name, add.as_slice()).unwrap();
        source.push_str(&format!("x{i} = .{name} x{};", i - 1));
    }
    source.push_str("x20");
    assert_eq!(c.check(source.as_bytes()).unwrap().as_u32(), Some(42));
}
