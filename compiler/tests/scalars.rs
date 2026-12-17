// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind, Export, Scalar::*};

const SAMPLE: &str = include_str!("../../book/src/examples/sample-or.sigmal");

fn check(source: &str) -> Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{source}"))
}

#[test]
fn halfwords_are_distinct_and_literals_must_fit_after_scaling() {
    for literal in [
        "0xffff",
        "0o177777",
        "0b1111_1111_1111_1111",
        "655350e-1",
        "6.5535e4",
    ] {
        let value = check(&format!("x : .machine.U16 = {literal}; x"));
        assert_eq!(value.as_u16(), Some(65535));
        assert_eq!(value.as_u8(), None);
        assert_eq!(value.as_u32(), None);
    }
    for literal in ["65536", "0x1_0000", "6553.6e1", "65534.9"] {
        let src = format!("x : .machine.U16 = {literal}; x");
        let e = Compiler::new().check(src.as_bytes()).unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid);
        assert_eq!(&src[e.span], literal);
    }
    assert_eq!(check(".machine.low16 0x1234_abcd").as_u16(), Some(0xabcd));
    assert_eq!(check(".machine.widen16 0xffff").as_u32(), Some(65535));
    let src = r"&{ ... } = .machine; _ (U16) = 42; wrapAdd16 _ 3";
    assert_eq!(check(src).as_u16(), Some(45));
    let eq = r"&{ ... } = .machine;
        Eq = \ (x : U16) (y : U16) -> $ { 0 } = #{ Refl : Eq x x; };
        same : Eq 0 (wrapAdd16 65535 1) = Eq.Refl 0; same";
    check(eq);
    for bad in [
        eq.replace("65535", "65534"),
        "x : .machine.U16 = .machine.lowByte 42; x".into(),
        ".machine.widen16 (.machine.lowWord 1)".into(),
        ".machine.wrapAdd16 1 (.machine.lowByte 2)".into(),
    ] {
        assert_eq!(
            Compiler::new().check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn narrow_arithmetic_and_shifts_use_the_operand_width() {
    for bits in [8u32, 16] {
        let mask = (1u32 << bits) - 1;
        for (x, y) in [
            (0, 1),
            (1, bits),
            (3, bits + 1),
            (mask, mask),
            (mask, 1),
            (mask / 2 + 1, bits - 1),
        ] {
            for (name, result) in [
                ("wrapAdd", x + y),
                ("wrapSub", x.wrapping_sub(y)),
                ("wrapMul", x * y),
                ("bitAnd", x & y),
                ("bitOr", x | y),
                ("bitXor", x ^ y),
                ("shiftLeft", x << (y % bits)),
                ("shiftRight", x >> (y % bits)),
            ] {
                let src = format!(".machine.{name}{bits} {x} {y}");
                let unit = check(&src);
                let got = if bits == 8 {
                    unit.as_u8().map(u32::from)
                } else {
                    unit.as_u16().map(u32::from)
                };
                assert_eq!(got, Some(result & mask), "{src}");
            }
            for (name, expected) in [("eqWord", x == y), ("ltWord", x < y)] {
                let src = format!("^ .machine.{name}{bits} {x} {y} {{ True => 1; False => 0; }}");
                assert_eq!(check(&src).as_nat(), Some(u128::from(expected)), "{src}");
            }
        }
    }
}

#[test]
fn network_pairs_fold_the_carry_into_the_low_bit() {
    let source = include_str!("../../book/src/examples/add-pair.sigmal");
    let unit = check(source);
    let export = Export::new("addPair", 3);
    let ir = export
        .with_scalars(&[U16, U8, U8], U16)
        .unwrap()
        .llvm_ir(&unit)
        .unwrap();
    assert!(ir.contains(
        "define zeroext i16 @addPair(i16 zeroext %arg0, i8 zeroext %arg1, i8 zeroext %arg2)"
    ));
    assert!(ir.contains("select i1 ") && ir.contains("ret i16 "));
    for (params, result) in [
        ([U8, U8, U8], U16),
        ([U16, U8, U8], U32),
        ([U16, U8, U16], U16),
    ] {
        let wrong = export.with_scalars(&params, result).unwrap();
        assert_eq!(
            wrong.llvm_ir(&unit).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    let mut compiler = Compiler::new();
    compiler.add_unit("pair", source.as_bytes()).unwrap();
    for (args, expected) in [
        ("0 1 2", 0x0102),
        ("65535 0 0", 65535),
        ("65535 0 1", 1),
        ("32768 128 0", 1),
        ("65535 255 255", 65535),
        (
            "(.pair (.pair (.pair 0 0 1) 0xf2 3) 0xf4 0xf5) 0xf6 0xf7",
            0xddf2,
        ),
    ] {
        let src = format!(".pair {args}");
        assert_eq!(
            compiler.check(src.as_bytes()).unwrap().as_u16(),
            Some(expected),
            "{src}"
        );
    }
}

#[test]
fn byte_exports_extend_only_at_the_abi_boundary() {
    let src = include_str!("../../book/src/examples/saturating-add8.sigmal");
    let unit = check(src);
    let add = Export::new("satAdd8", 2);
    let ir = add
        .with_scalars(&[U8, U8], U8)
        .unwrap()
        .llvm_ir(&unit)
        .unwrap();
    assert!(ir.starts_with("define zeroext i8 @satAdd8(i8 zeroext %arg0, i8 zeroext %arg1)"));
    assert!(ir.contains("ret i8 "));
    for (params, result) in [([U32, U8], U8), ([U8, U32], U8), ([U8, U8], U32)] {
        let wrong = add.with_scalars(&params, result).unwrap();
        assert_eq!(
            wrong.llvm_ir(&unit).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    assert_eq!(
        unit.llvm_ir("satAdd8", 2).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    for (x, y) in [(0u8, 0), (42, 127), (128, 127), (128, 128), (255, 255)] {
        let folded = check(&format!("({{ {src} }}) {x} {y}"));
        assert_eq!(folded.as_u8(), Some(x.saturating_add(y)));
        let ir = Export::new("folded", 0)
            .with_scalars(&[], U8)
            .unwrap()
            .llvm_ir(&folded)
            .unwrap();
        assert!(ir.contains(&format!("ret i8 {}", x.saturating_add(y))));
    }
    let out_of_range = format!("({{ {src} }}) 0 256");
    assert_eq!(
        Compiler::new()
            .check(out_of_range.as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn mixed_scalar_slots_preserve_the_byte_width() {
    let src = r"&{ ... } = .machine;
        \ (x : U8) (y : Float32) (z : U8) -> U32 =
            ^ eqWord (toBits y) 0 { True => widen x; False => widen z; }";
    let entry = Export::new("mixed", 3)
        .with_scalars(&[U8, Float32, U8], U32)
        .unwrap();
    let ir = entry.llvm_ir(&check(src)).unwrap();
    assert!(ir.contains("define i32 @mixed(i8 zeroext %arg0, float %arg1, i8 zeroext %arg2)"));
    assert!(ir.contains("bitcast float %arg1 to i32"));
    assert!(ir.contains("ret i32 "));
    let truncate = Export::new("truncate", 1).with_scalars(&[U32], U8).unwrap();
    let ir = truncate.llvm_ir(&check(".machine.lowByte")).unwrap();
    assert!(ir.contains("define zeroext i8 @truncate(i32 %arg0)"));
    assert!(ir.contains("trunc i32 %arg0 to i8"));
}

#[test]
fn word64_checks_exact_range_after_decimal_scaling() {
    for literal in [
        "0xffff_ffff_ffff_ffff",
        "0o1777777777777777777777",
        "184467440737095516150e-1",
        "18.446744073709551615e18",
    ] {
        let word = check(&format!("x : .machine.U64 = {literal}; x"));
        assert_eq!(word.as_u64(), Some(u64::MAX));
        assert_eq!(word.as_u32(), None);
        assert_eq!(word.as_f64_bits(), None);
        assert!(word.llvm_ir("answer", 0).is_err());
        let typed = Export::new("answer", 0).with_scalars(&[], U64).unwrap();
        assert!(
            typed
                .llvm_ir(&word)
                .unwrap()
                .contains("ret i64 18446744073709551615")
        );
    }
    for literal in [
        "18446744073709551616",
        "0x1_0000_0000_0000_0000",
        "1e20",
        "1e-1",
    ] {
        let src = format!("x : .machine.U64 = {literal}; x");
        let err = Compiler::new().check(src.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert_eq!(&src[err.span], literal);
    }
}

#[test]
fn bit_views_preserve_all_patterns_during_checking() {
    let prefix = r"&{ ... } = .machine;
        Eq = \ (x : Float64) (y : Float64) -> $ { 0 } = #{ Refl : Eq x x; };
        n = fromBits64 0x7ff0_0000_0000_0123;
        same : Eq n (fromBits64 0x7ff0_0000_0000_0123) = Eq.Refl n;";
    for bits in [
        0u64,
        1,
        1 << 63,
        0x7ff0000000000123,
        0xfff8000000000001,
        u64::MAX,
    ] {
        let float = check(&format!("{prefix} fromBits64 {bits}"));
        assert_eq!(float.as_f64_bits(), Some(bits));
        assert_eq!(float.as_u64(), None);
        let word = check(&format!("{prefix} toBits64 (fromBits64 {bits})"));
        assert_eq!(word.as_u64(), Some(bits));
        let chosen = check(&format!("({{ {SAMPLE} }}) 1 {bits} 0.1"));
        assert_eq!(chosen.as_f64_bits(), Some(bits));
    }
    assert_eq!(
        check(&format!("({{ {SAMPLE} }}) 0 0 0.1")).as_f64_bits(),
        Some(0x3fb9_9999_9999_999a)
    );
    for bad in [
        "other : Eq n (fromBits64 0x7ff0_0000_0000_0124) = Eq.Refl n;",
        "zero : Eq 0 (fromBits64 0x8000_0000_0000_0000) = Eq.Refl 0;",
        "fromBits64 (toBits 1)",
        "toBits64 (fromBits 1)",
        "x : U32 = toBits64 0; x",
    ] {
        assert!(
            Compiler::new()
                .check(format!("{prefix} {bad}").as_bytes())
                .is_err(),
            "{bad}"
        );
    }
}

#[test]
fn abi_checks_argument_order_width_and_carrier_before_emission() {
    let checked = check(SAMPLE);
    let export = Export::new("sampleOr", 3);
    let params = [U32, U64, Float64];
    let binding = export.with_scalars(&params, Float64).unwrap();
    let ir = binding.llvm_ir(&checked).unwrap();
    assert!(ir.contains("define double @sampleOr(i32 %arg0, i64 %arg1, double %arg2)"));
    assert!(ir.contains("bitcast double %arg2 to i64"));
    assert!(ir.contains("select i1 %v0, i64 %bits2, i64 %arg1"));
    assert!(ir.contains("bitcast i64 %v1 to double"));
    for (args, out) in [
        ([U32, Float64, U64], Float64),
        ([U32, U32, Float64], Float64),
        ([Float32, U64, Float64], Float64),
        (params, U64),
        (params, Float32),
    ] {
        let wrong = export.with_scalars(&args, out).unwrap();
        assert_eq!(
            wrong.llvm_ir(&checked).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    assert!(export.with_scalars(&params[..2], Float64).is_err());
    let importing = Export {
        import_u32: Some("read"),
        ..export
    };
    assert!(importing.with_scalars(&params, Float64).is_err());
    assert!(
        Export::new("entry", 65)
            .with_scalars(&[U64; 65], U32)
            .is_err()
    );
    assert!(
        Export::new("entry", 64)
            .with_scalars(&[Float32; 64], Float64)
            .is_ok()
    );
    assert!(Export::new("memory", 0).with_scalars(&[], U32).is_err());
}

#[test]
fn an_explicit_word_signature_preserves_the_existing_export() {
    let unit = check(".machine.wrapAdd");
    let binding = Export::new("add", 2)
        .with_scalars(&[U32, U32], U32)
        .unwrap();
    assert_eq!(
        unit.llvm_ir("add", 2).unwrap(),
        binding.llvm_ir(&unit).unwrap()
    );
    let literal = check("x : .machine.Float64 = 0.1; x");
    let out = Export::new("tenth", 0).with_scalars(&[], Float64).unwrap();
    assert!(
        out.llvm_ir(&literal)
            .unwrap()
            .contains("bitcast i64 4591870180066957722 to double")
    );
    assert!(out.llvm_ir(&unit).is_err());
    assert!(binding.llvm_ir(&literal).is_err());
}

#[test]
fn one_parameter_group_can_fill_all_64_export_slots() {
    let types = [U32, Float32, U64, Float64].repeat(16);
    let params: String = types
        .iter()
        .enumerate()
        .map(|(i, ty)| format!("(x{i} : {ty:?}) "))
        .collect();
    let src = format!(
        r"&{{ ... }} = .machine; \ {params}-> Float64 = ^ eqWord x0 x60 {{
            True => fromBits64 x62;
            False => ^ eqWord (toBits x1) (toBits x61) {{ True => x63; False => x3; }};
        }}"
    );
    let unit = check(&src);
    let entry = Export::new("spill", 64)
        .with_scalars(&types, Float64)
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        // The entry is the only object in the link.
        let bytes = unsafe { entry.link(&unit, target, &[]) }.unwrap();
        assert!(!bytes.is_empty());
    }
    assert!(ir.contains("double %arg63)") && ir.contains("i64 %bits63"));
    let over = src.replace("-> Float64", "(extra : U32) -> Float64");
    assert_eq!(
        Compiler::new().check(over.as_bytes()).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn a_separate_lambda_checks_its_own_annotation() {
    let example = include_str!("../../book/src/examples/grouped-lambda.sigmal");
    assert_eq!(check(example).as_u32(), Some(42));
    let second = example.replace(r"\ (y : U32) -> U32 = x;", r"\ (y : U32) -> U32 = y;");
    assert_eq!(
        Compiler::new().check(second.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    let src = r"f = \ (A : $ { 0 }) (x : A) -> A -> A = \ (y : A) -> A = x;
                f (.machine.U64) 42 7";
    assert_eq!(check(src).as_u64(), Some(42));
    for bad in [
        src.replace("-> A -> A", "-> A -> .machine.U32"),
        src.replace("(y : A) -> A", "(y : A) -> .machine.U32"),
    ] {
        assert_eq!(
            Compiler::new().check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn word64_folds_to_the_unsigned_result_after_substitution() {
    let src = include_str!("../../book/src/examples/saturating-add64.sigmal");
    for (a, b) in [
        (0u64, 1u64),
        (1, 63),
        (1 << 63, 63),
        (1 << 63, 64),
        (u64::MAX, 65),
        (1 << 63, 1 << 63),
        (0x0123_4567_89ab_cdef, u64::MAX),
    ] {
        let prefix = format!(
            r"&{{ ... }} = .machine;
            apply = \ (f : U64 -> U64) -> U64 = f {b};"
        );
        for (op, expected) in [
            ("wrapAdd64", a.wrapping_add(b)),
            ("wrapSub64", a.wrapping_sub(b)),
            ("wrapMul64", a.wrapping_mul(b)),
            ("bitAnd64", a & b),
            ("bitOr64", a | b),
            ("bitXor64", a ^ b),
            ("shiftLeft64", a.wrapping_shl(b as u32)),
            ("shiftRight64", a.wrapping_shr(b as u32)),
        ] {
            let call = format!("{prefix} apply ({op} {a})");
            assert_eq!(check(&call).as_u64(), Some(expected), "{call}");
        }
        let call = format!("({{ {src} }}) {a} {b}");
        assert_eq!(check(&call).as_u64(), Some(a.saturating_add(b)));
        for (op, expected) in [("eqWord64", a == b), ("ltWord64", a < b)] {
            let call = format!("{prefix} x : U32 = ^ {op} {a} {b} {{ True => 1; False => 0; }}; x");
            assert_eq!(check(&call).as_u32(), Some(expected.into()), "{call}");
        }
    }
}

#[test]
fn word_operations_keep_their_width_through_choices_and_conversions() {
    let src = r"&{ ... } = .machine;
        \ (n : U32) (a : U64) (b : U64) -> U32 = {
            x = ^ eqWord n 0 { True => a; False => b; };
            op = ^ ltWord64 (widenWord (lowWord x)) x {
                True => shiftRight64;
                False => shiftLeft64;
            };
            lowWord (op a b)
        }";
    let ir = Export::new("shift", 3)
        .with_scalars(&[U32, U64, U64], U32)
        .unwrap()
        .llvm_ir(&check(src))
        .unwrap();
    for instruction in [
        "trunc i64",
        "zext i32",
        "icmp ult i64",
        "and i64 %arg2, 63",
        "lshr i64",
        "shl i64",
    ] {
        assert!(ir.contains(instruction), "{ir}");
    }
    for (n, a, b, result) in [
        (0, 1u64 << 63, 127, 1),
        (1, 1, 65, 2),
        (0, u32::MAX as u64, 64, u32::MAX),
    ] {
        assert_eq!(
            check(&format!("({{ {src} }}) {n} {a} {b}")).as_u32(),
            Some(result)
        );
    }
    for bad in [
        "wrapAdd64 (lowWord 1) 0",
        "shiftLeft64 1 (lowByte 1)",
        "ltWord64 0 (fromBits64 0)",
        "widenWord (widenWord 0)",
        "lowWord (wrapMul 1 2)",
        "eqWord (widenWord 0) 0",
        "f : U32 -> U64 = wrapSub64 1; f",
    ] {
        let src = format!("&{{ ... }} = .machine; {bad}");
        assert_eq!(
            Compiler::new().check(src.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid,
            "{bad}"
        );
    }
}
