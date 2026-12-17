// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const CLAIM: &str = include_str!("../../book/src/examples/complex-division-claim.sigmal");
const PROOF: &str = include_str!("../../book/src/examples/complex-division-proof.sigmal");
const COORDINATE: &str = include_str!("../../book/src/examples/complex-coordinate.sigmal");

fn arithmetic() -> Compiler {
    let mut c = Compiler::new();
    for (key, source) in [
        (
            "Add",
            include_str!("../../book/src/examples/add-dictionary.sigmal"),
        ),
        (
            "complexArithmetic",
            include_str!("../../book/src/examples/complex-arithmetic.sigmal"),
        ),
        (
            "integers",
            include_str!("../../book/src/examples/signed-arithmetic.sigmal"),
        ),
        (
            "rationalOps",
            include_str!("../../book/src/examples/rational-operations.sigmal"),
        ),
        (
            "divide",
            include_str!("../../book/src/examples/complex-division.sigmal"),
        ),
        ("claim", CLAIM),
    ] {
        c.add_unit(key, source.as_bytes()).unwrap();
    }
    c
}

#[test]
fn only_the_profile_gcd_is_accelerated() {
    let mut c = Compiler::new();
    c.add_unit("gcd", br"N = .std.core.Nat; \ (_ : N) (_ : N) -> N = 7")
        .unwrap();
    c.add_unit("alias", b".std.core.gcd").unwrap();
    for (expr, expected) in [
        (".gcd 21 15", 7),
        ("gcd = .gcd; gcd 21 15", 7),
        (".alias 21 15", 3),
        (".std.core.gcd 0 0", 0),
        (".std.core.gcd 5 0", 5),
        ("c = .std.core; c.gcd 0 12", 12),
        ("g = .alias 15; g 1e60", 5),
        (
            r"N = .std.core.Nat; f = \ (x : N) (y : N) -> N = .alias x y; f 1e60 15",
            5,
        ),
    ] {
        assert_eq!(
            c.check(expr.as_bytes()).unwrap().as_nat(),
            Some(expected),
            "{expr}"
        );
    }
    assert_eq!(
        c.check(b".std.core.prelude.gcd").unwrap_err().kind,
        ErrorKind::Invalid
    );
}

// Construct the reference answer from the two integers. The source checks
// both the coprimality witness and equality with the computed fraction.
fn fraction(p: i32, q: i32) -> String {
    assert!(q > 0);
    let (mut a, mut b) = (p.abs(), q);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    let n = p / a;
    let signed = if n < 0 {
        format!("(Int.NegativeStep {})", -n - 1)
    } else {
        n.to_string()
    };
    format!("(Rat.Make {signed} {} valid)", q / a)
}

#[test]
fn exact_operations_agree_with_cross_products_in_every_sign_case() {
    let c = arithmetic();
    let inputs = [(-4, 3), (-1, 2), (0, 1), (1, 2), (1, 3), (5, 4), (2, 1)];
    for (p, b) in inputs {
        for (q, d) in inputs {
            let source = format!(
                r"&{{ Rat; Int; Bool; }} = .std.core.prelude;
                Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
                valid = Eq.Refl Bool Bool.True;
                &{{ add; sub; mul; }} = .rationalOps;
                x = {}; y = {};
                sum : Eq Rat (add x y) {} = Eq.Refl Rat (add x y);
                diff : Eq Rat (sub x y) {} = Eq.Refl Rat (sub x y);
                product : Eq Rat (mul x y) {} = Eq.Refl Rat (mul x y);
                product",
                fraction(p, b),
                fraction(q, d),
                fraction(p * d + q * b, b * d),
                fraction(p * d - q * b, b * d),
                fraction(p * q, b * d),
            );
            c.check(source.as_bytes())
                .unwrap_or_else(|e| panic!("{e}\n{source}"));
        }
    }
}

#[test]
fn division_exports_the_signed_components_without_importing_the_math_library_on_replay() {
    let c = arithmetic();
    let bytes = c
        .check(PROOF.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let reader = Compiler::new();
    reader.replay(&bytes, CLAIM.as_bytes()).unwrap();
    for claim in [
        CLAIM.replace("magnitude = 1", "magnitude = 2"),
        CLAIM.replace("negative = Bool.True", "negative = Bool.False"),
        CLAIM.replace("denominator = 5", "denominator = 10"),
    ] {
        assert_eq!(
            reader.replay(&bytes, claim.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
    for wrong in [
        PROOF.replace("Int.NegativeStep 4", "Int.NegativeStep 5"),
        PROOF.replace("pair 0 2.5", "pair 0 2.4"),
        PROOF.replace("(-0.4)", "0.4"),
        PROOF.replace("0.44", "0.45"),
        PROOF.replace("(-1.5)", "1.5"),
        PROOF.replace("one zero) err", "one one) err"),
        PROOF.replace("pair 0 1", "pair 1 0"),
    ] {
        assert_eq!(
            c.check(wrong.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn only_whole_coefficients_reach_the_machine_program() {
    let mut c = arithmetic();
    c.add_unit("real", COORDINATE.as_bytes()).unwrap();
    let ir = c.check(b".real").unwrap().llvm_ir("coordinate", 2).unwrap();
    assert!(ir.contains("mul i32 4294967294, %arg1"));
    assert!(!ir.contains("call ") && !ir.contains("br "));
    for (a, b) in [(40u32, 1u32), (0, 1 << 31), (u32::MAX, u32::MAX)] {
        let call = format!(".real {a} {b}");
        assert_eq!(
            c.check(call.as_bytes()).unwrap().as_u32(),
            Some(a.wrapping_add(b.wrapping_mul(2)))
        );
    }
    for bad in [
        COORDINATE.replace("mul 5 v.re", "mul 4 v.re"),
        COORDINATE.replace("re = 1; im = 2", "re = 0; im = 0"),
    ] {
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}
