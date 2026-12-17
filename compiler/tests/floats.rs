// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind};

#[allow(dead_code)] // The standalone fixture also has a command-line entry point.
#[path = "../../book/src/examples/decimal-boundaries.rs"]
mod boundaries;

fn check(source: &str) -> Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}\n{source}"))
}

fn expect(ty: &str, text: &str, expected: Option<u64>) {
    let source = format!("v : .machine.{ty} = {text}; v");
    let result = Compiler::new().check(source.as_bytes());
    let Some(bits) = expected else {
        let err = result.unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{err}");
        assert_eq!(err.message, format!("literal overflows {ty}"));
        assert_eq!(&source[err.span], text);
        return;
    };
    let value = result.unwrap_or_else(|err| panic!("{err}\n{source}"));
    assert_eq!(value.as_u32(), None);
    match ty {
        "Float32" => {
            assert_eq!(value.as_f32_bits().map(u64::from), Some(bits), "{text}");
            assert_eq!(value.as_f64_bits(), None);
        }
        "Float64" => {
            assert_eq!(value.as_f64_bits(), Some(bits), "{text}");
            assert_eq!(value.as_f32_bits(), None);
        }
        _ => unreachable!(),
    }
}

#[test]
fn both_neighbors_and_the_tie_at_every_book_boundary() {
    let mut count = 0;
    for around_one in [false, true] {
        boundaries::cases(around_one, |format, text, bits| {
            let ty = match format {
                "binary32" => "Float32",
                "binary64" => "Float64",
                _ => unreachable!(),
            };
            expect(ty, text, bits);
            count += 1;
        });
    }
    assert_eq!(count, 36);
}

#[test]
fn whole_numbers_use_the_same_rounding_rule_in_every_radix() {
    for n in [
        0u128,
        16_777_217,
        16_777_219,
        (1 << 53) + 1,
        (1 << 53) + 3,
        u128::MAX,
    ] {
        for spelling in [
            format!("{n}"),
            format!("0x{n:X}"),
            format!("0b{n:b}"),
            format!("0o{n:o}"),
        ] {
            let f = n as f32;
            expect(
                "Float32",
                &spelling,
                f.is_finite().then(|| u64::from(f.to_bits())),
            );
            expect("Float64", &spelling, Some((n as f64).to_bits()));
        }
    }
    expect("Float32", "0x00_00_fe", Some(0x437e_0000));
    expect(
        "Float64",
        &format!("0x{}8{}", "0".repeat(300), "0".repeat(255)),
        Some(0x7fe0_0000_0000_0000),
    );
    expect("Float64", &format!("0o2{}", "0".repeat(341)), None);
    expect("Float64", &format!("0b1{}", "0".repeat(1024)), None);
}

#[test]
fn long_coefficients_and_exponents_do_not_expand_unbounded_powers() {
    let zeros = "0".repeat(4096);
    let huge = "9".repeat(4096);
    for (ty, one) in [("Float32", 0x3f80_0000), ("Float64", 0x3ff0_0000_0000_0000)] {
        expect(ty, &format!("1{zeros}e-4_096"), Some(one));
        expect(ty, &format!("0.{zeros}1e+4097"), Some(one));
        expect(ty, &format!("1e+{huge}"), None);
        expect(ty, &format!("1e-{huge}"), Some(0));
        expect(ty, &format!("0.0e{huge}"), Some(0));
        expect(ty, &format!("0_1.0E+{zeros}0"), Some(one));
        let malformed = format!("x : .machine.{ty} = 0e{huge}x; x");
        assert!(Compiler::new().check(malformed.as_bytes()).is_err());
    }
    for (ty, one, tie) in [
        ("Float32", 0x3f80_0000, "1.000000059604644775390625"),
        (
            "Float64",
            0x3ff0_0000_0000_0000,
            "1.00000000000000011102230246251565404236316680908203125",
        ),
    ] {
        expect(ty, &format!("{tie}{zeros}"), Some(one));
        expect(ty, &format!("{tie}{zeros}1"), Some(one + 1));
    }
    let mut compiler = Compiler::new();
    compiler.limits.steps = 500;
    let source = b"x : .machine.Float64 = 3e-324; x";
    assert_eq!(compiler.check(source).unwrap_err().kind, ErrorKind::Limit);
    expect("Float64", "3e-324", Some(1));
}

#[test]
fn defaults_and_explicit_constraints_precede_literal_fallback() {
    let prefix = r"&{ ... } = .machine;
        first = \ (A : $ { 0 }) (x : A) (y : A) -> A = x;
        _ ($ { 0 }) = Float32;";
    let value = check(&format!("{prefix} first _ 0.1 3"));
    assert_eq!(value.as_f32_bits(), Some(0x3dcc_cccd));
    let value = check(&format!("{prefix} x : Float64 = 3; first _ 0.1 x"));
    assert_eq!(value.as_f64_bits(), Some(0x3fb9_9999_9999_999a));
    let value = check("0.1");
    assert_eq!(value.as_f32_bits(), None);
    assert_eq!(value.as_f64_bits(), None);
    assert!(value.llvm_ir("f", 0).is_err());
    assert_eq!(
        check("Float32 = .machine.U32; x : Float32 = 7; x").as_u32(),
        Some(7)
    );
    for source in [
        "x : .machine.Float32 = 0; y : .machine.Float64 = x; y",
        "x = 0.1; .machine.toBits x",
        "x : .machine.Float64 = 1; .machine.toBits x",
        "x : .machine.Float32 = 1; .machine.fromBits x",
        ".std.core.prelude.Float32",
    ] {
        assert!(
            Compiler::new().check(source.as_bytes()).is_err(),
            "{source}"
        );
    }
}

#[test]
fn conversion_compares_bits_and_the_abi_keeps_the_word_view_explicit() {
    let eq = r"&{ ... } = .machine;
        Eq = \ (x : Float32) (y : Float32) -> $ { 0 } = #{ Refl : Eq x x; };
        n = fromBits 0x7f80_1234;
        same : Eq n (fromBits 0x7f80_1234) = Eq.Refl n;";
    check(eq);
    for proof in [
        "zero : Eq 0 (fromBits 0x8000_0000) = Eq.Refl 0;",
        "other : Eq n (fromBits 0x7f80_1235) = Eq.Refl n;",
    ] {
        assert!(
            Compiler::new()
                .check(format!("{eq}{proof}").as_bytes())
                .is_err()
        );
    }
    let source = include_str!("../../book/src/examples/float-literals.sigmal");
    let unit = check(source);
    let ir = unit.llvm_ir("absBits", 1).unwrap();
    assert!(ir.contains("and i32 %arg0, 2147483647"));
    for bits in [0x8000_0000u32, 0xff80_0000, 0xff80_1234, 0xffc0_5678] {
        assert_eq!(
            check(&format!("({{ {source} }}) {bits}")).as_u32(),
            Some(bits & 0x7fff_ffff)
        );
    }
    let choose = check(
        r"&{ ... } = .machine;
        \ (x : U32) -> U32 = toBits (^ eqWord x 0 {
            True => 5.9e-44; False => fromBits x;
        })",
    );
    let ir = choose.llvm_ir("choose", 1).unwrap();
    assert!(ir.contains("select i1") && ir.contains("i32 42") && ir.contains("i32 %arg0"));
    let float = check(".machine.fromBits 42");
    assert_eq!(float.as_f32_bits(), Some(42));
    assert!(float.llvm_ir("notAWord", 0).is_err());
}

#[test]
fn binary32_dictionary_reduces_closed_calls_and_emits_integer_arithmetic() {
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "Add",
            include_bytes!("../../book/src/examples/add-dictionary.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "binary32",
            include_bytes!("../../book/src/examples/binary32-add.sigmal"),
        )
        .unwrap();
    let entry = include_bytes!("../../book/src/examples/binary32-add-bits.sigmal");
    let ir = compiler
        .check(entry)
        .unwrap()
        .llvm_ir("add_binary32", 2)
        .unwrap();
    assert!(ir.contains("lshr i32"));
    assert!(!ir.contains("float") && !ir.contains("call "));

    let call = br"F = .machine.Float32;
        + = \ (ops : .Add 0 F) -> F -> F -> F = ops.add;
        _ (.Add 0 F) = .binary32;
        + _ 1 5.9604644775390625e-8";
    assert_eq!(
        compiler.check(call).unwrap().as_f32_bits(),
        Some(0x3f80_0000)
    );

    let wrong = br"U32 = .machine.U32;
        Eq = \ (x : U32) (y : U32) -> $ { 0 } = #{ Refl : Eq x x; };
        bits = .machine.toBits (.binary32.add 1 5.9604644775390625e-8);
        even : Eq bits 0x3f80_0001 = Eq.Refl 0x3f80_0001;";
    let error = compiler.check(wrong).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(&wrong[error.span], b"Eq.Refl 0x3f80_0001");
}

#[test]
fn binary32_products_round_before_the_real_subtraction() {
    use sigmal::{Export, RecordExports, Scalar::*};

    let mut c = Compiler::new();
    for (name, source) in [
        (
            "Add",
            include_str!("../../book/src/examples/add-dictionary.sigmal"),
        ),
        (
            "complexArithmetic",
            include_str!("../../book/src/examples/complex-arithmetic.sigmal"),
        ),
        (
            "binary32",
            include_str!("../../book/src/examples/binary32-add.sigmal"),
        ),
        (
            "times",
            include_str!("../../book/src/examples/binary32-multiply.sigmal"),
        ),
        (
            "products",
            include_str!("../../book/src/examples/complex-float32.sigmal"),
        ),
    ] {
        c.add_unit(name, source.as_bytes()).unwrap();
    }
    let proof = include_str!("../../book/src/examples/binary32-product-proof.sigmal");
    c.check(proof.as_bytes()).unwrap();
    for wrong in [
        proof.replace("0x4000_0000_0000_0000", "0x4000_0000_a880_0000"),
        proof.replace("0x7fc0_0000", "0xffc0_0000"),
        proof.replace("3 0x3f00_0000", "1 0x3f00_0000"),
    ] {
        assert_eq!(
            c.check(wrong.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }

    let unit = c.check(b".products").unwrap();
    let exports = RecordExports::new(vec![
        Export::new("mul_binary32", 2)
            .with_scalars(&[U32; 2], U32)
            .unwrap(),
        Export::new("product_bits", 4)
            .with_scalars(&[U32; 4], U64)
            .unwrap(),
    ])
    .unwrap();
    let ir = exports.llvm_ir(&unit).unwrap();
    assert!(ir.contains("mul i64"));
    for op in ["float", "double", "call "] {
        assert!(!ir.contains(op), "{op}");
    }
}
