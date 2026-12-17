// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Scalar};

const PROOF: &str = include_str!("../../book/src/examples/fixed-arithmetic-proof.sigmal");
const SIZE: &str = include_str!("../../book/src/examples/checked-size.sigmal");

fn reject(src: &str) {
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid, "{err}");
}

#[test]
fn products_keep_high_bits_and_distinguish_both_overflows() {
    Compiler::new().check(PROOF.as_bytes()).unwrap();
    for (a, b) in [
        ("mul min minusOne", "mul min 1"),
        ("Overflow.Below", "Overflow.Above"),
        ("wrapping.mul base base", "saturating.mul base base"),
        ("checked.mul base base", "checked.mul base 1"),
    ] {
        reject(&PROOF.replace(a, b));
    }
}

#[test]
fn checked_size_rejects_a_wrapped_product_or_header() {
    let mut compiler = Compiler::new();
    compiler.add_unit("size", SIZE.as_bytes()).unwrap();
    for (count, stride, expected) in [
        (0, u64::MAX, 16),
        (3, 8, 40),
        (u64::MAX - 16, 1, u64::MAX),
        (u64::MAX - 15, 1, 0),
        (1 << 32, 1 << 32, 0),
    ] {
        let source = format!(".size {count} {stride}");
        let result = compiler.check(source.as_bytes()).unwrap();
        assert_eq!(result.as_u64(), Some(expected), "{source}");
    }
    let entry = Compiler::new()
        .check_with(SIZE.as_bytes(), None, |_, _| {
            panic!("unexpected resolver lookup")
        })
        .unwrap();
    let ir = Export::new("size", 2)
        .with_scalars(&[Scalar::U64; 2], Scalar::U64)
        .unwrap()
        .llvm_ir(&entry)
        .unwrap();
    assert!(ir.contains("mul i64") && !ir.contains("i128"));
    reject(&SIZE.replace("checked.mul", "wrapping.mul"));
}

#[test]
fn a_default_can_select_a_policy_without_changing_the_machine_operations() {
    let src = r"&{ I8; } = .machine;
        &{ Operations; i8; } = .std.low;
        Op = Operations I8 I8;
        + = \ (ops : Op) (x : I8) (y : I8) -> I8 = ops.add x y;
        _ (Op) = i8.saturating;
        + _ 127 1";
    let call = |text: &str| Compiler::new().check(text.as_bytes()).unwrap().as_i8();
    assert_eq!(call(src), Some(127));
    assert_eq!(call(&src.replace("+ _", "+ i8.wrapping")), Some(-128));
    let local = src.replace("+ _", "{ _ (Op) = i8.wrapping; + _") + " }";
    assert_eq!(call(&local), Some(-128));
    reject(&src.replace("i8.saturating", "i8.checked"));
    reject(&src.replace("_ (Op) = i8.saturating;", ""));
    reject(&src.replace("127 1", "128 0"));
}

#[test]
fn every_import_uses_the_same_nominal_dictionaries_and_result_type() {
    let mut compiler = Compiler::new();
    compiler.add_unit("ops", b".std.low.i16.checked").unwrap();
    compiler.add_unit("types", b".std.core").unwrap();
    let client = r"lib = .std;
        Out = lib.core.Result (.machine.I16) lib.low.Overflow;
        ops : .std.low.Operations (.machine.I16) Out = .ops;
        r : types.Result (.machine.I16) (.std.low.Overflow) = ops.sub 1 2;
        ^ r { Ok(n) => n; Err(_) => .machine.fromBitsI16 0; }";
    for prefix in ["types = .types;", "_ = .ops; types = .types;"] {
        let src = format!("{prefix} {client}");
        let result = compiler.check(src.as_bytes()).unwrap();
        assert_eq!(result.as_i16(), Some(-1));
    }
    reject(
        "E = #@{} { Below; Above; };
        x : .std.core.Result (.machine.I8) E = .std.low.i8.checked.add 1 2;",
    );
    reject(
        "T = .machine.U32; w = .std.low.u32.wrapping;
        r = &{ add = w.add; sub = w.sub; mul = w.mul; neg = w.neg; };
        x : .std.low.Operations T T = r;",
    );
    reject(".std.low.u16.wrapping.add (.std.low.i16.wrapping.neg 1) 1");
}
