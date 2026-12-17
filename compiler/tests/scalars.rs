// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, ErrorKind, Export, Scalar::*};

const SAMPLE: &str = include_str!("../../book/src/examples/sample-or.sigmal");

fn check(source: &str) -> Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{source}"))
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
