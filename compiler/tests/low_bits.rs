// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const PRE: &str = r"
    &{ Nat; Int; Result; Unit; unit; Fin; } = .std.core;
    &{ Positive; pow2; value; lowBits; toU8; } = .std.low.bits;
    Eq = \ (T : $ { 0 }) (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq T x x; };
";
const SOURCE: &str = include_str!("../../book/src/examples/low-bits.sigmal");

#[test]
fn reference_recursors_agree_on_both_sides_of_wraparound() {
    // A separate copy shares the doubling rule but computes the residue
    // by following the constructors instead of using the profile shortcut.
    for k in 1..=4 {
        let bound = 1 << k;
        let mut src = format!(
            "{PRE} raw = {{ {SOURCE} }}; fast = lowBits {k} (Positive.Succ {}); \
             size : Eq Nat (raw.pow2 {k}) {bound} = Eq.Refl Nat {bound};",
            k - 1
        );
        for (index, n) in [0, 1, bound - 1, bound, bound + 1].into_iter().enumerate() {
            for tag in ["Nonnegative", "NegativeStep"] {
                let input = format!("(Int.{tag} {n})");
                let slow = format!("(raw.residue {k} {input})");
                src.push_str(&format!(
                    "p{tag}{index} : Eq (Fin {bound}) (fast {input}) {slow} = Eq.Refl _ {slow};"
                ));
            }
        }
        Compiler::new()
            .check(src.as_bytes())
            .unwrap_or_else(|e| panic!("{k}: {e}"));
    }
}

#[test]
fn positions_remain_indices_and_require_positive_widths() {
    let compiler = Compiler::new();
    compiler
        .check(include_bytes!(
            "../../book/src/examples/low-bits-proof.sigmal"
        ))
        .unwrap();
    for bad in [
        "lowBits 0 (Positive.Succ 0) 1",
        "lowBits 5 (Positive.Succ 5) 1",
        "lowBits 8 8 1",
        "toU8 (lowBits 7 (Positive.Succ 6) 42)",
        "p : .machine.U8 = lowBits 8 (Positive.Succ 7) 42;",
        "p : Fin 31 = lowBits 5 (Positive.Succ 4) 1;",
        "p : Eq (Fin 32) (lowBits 5 (Positive.Succ 4) 1) (Fin.First 31) = Eq.Refl _ (Fin.First 31);",
        r"bad = \ (k : Nat) (p : Positive k) (x : Int) -> .machine.U8 = toU8 (lowBits k p x);",
    ] {
        let err = compiler
            .check(format!("{PRE}{bad}").as_bytes())
            .unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{bad}: {err}");
    }
}

#[test]
fn closed_residues_use_only_the_requested_bits_of_the_payload() {
    let compiler = Compiler::new();
    let payload = [0x96, 0xd5, 0x0, 0x7d, 0x10, 0xab, 0xff].repeat(6);
    let hex: String = payload.iter().rev().map(|b| format!("{b:02x}")).collect();
    for k in [
        1usize, 7, 8, 9, 63, 64, 65, 127, 128, 129, 256, 257, 383, 384,
    ] {
        for negative in [false, true] {
            let tag = if negative {
                "NegativeStep"
            } else {
                "Nonnegative"
            };
            let src = format!(
                r"{PRE}
                read = \ (width : Nat) (p : Positive width) (n : Nat) -> Nat =
                    value (pow2 width) (lowBits width p (Int.{tag} n));
                read {k} (Positive.Succ {}) 0x{hex}",
                k - 1
            );
            let result = compiler.check(src.as_bytes()).unwrap();
            let mut expected = vec![0u8; k.div_ceil(8)];
            for i in 0..k {
                let byte = payload.get(i / 8).copied().unwrap_or(0);
                if ((byte >> (i % 8)) & 1 != 0) != negative {
                    expected[i / 8] |= 1 << (i % 8);
                }
            }
            while expected.last() == Some(&0) {
                expected.pop();
            }
            assert_eq!(result.nat_le_bytes(), Some(expected), "{tag}, width {k}");
        }
    }
}

#[test]
fn a_wide_position_exposes_one_constructor_and_rebuilds_exactly() {
    let src = format!(
        r"{PRE}
        m = pow2 257;
        i = lowBits 257 (Positive.Succ 256) (Int.NegativeStep 0);
        rebuild = \ (n : Nat) (p : Fin n) -> Fin n = ^ p : (\ (k : Nat) (_ : Fin k) -> $ {{ 0 }} = Fin k) {{
            First(j) => Fin.First j;
            Next(j, q) => Fin.Next j q;
        }};
        law : Eq (Fin m) (rebuild m i) i = Eq.Refl _ i;
        tail = ^ i {{ First(_) => 0; Next(j, q) => value j q; }};
        Nat.S (Nat.S tail)"
    );
    let result = Compiler::new().check(src.as_bytes()).unwrap();
    let mut expected = vec![0; 33];
    expected[32] = 2;
    assert_eq!(result.nat_le_bytes(), Some(expected));
}

#[test]
fn specializing_a_successor_width_keeps_the_compact_result() {
    // Both calls have a known sign, but n + 1 is still open in the function.
    let src = format!(
        r"{PRE}
        read = \ (n : Nat) (p : Positive (Nat.S n)) -> Nat =
            value (pow2 (Nat.S n)) (lowBits (Nat.S n) p (Int.NegativeStep 1e60));
        big = read 256 (Positive.Succ 256);
        direct = value (pow2 257) (lowBits 257 (Positive.Succ 256) (Int.NegativeStep 1e60));
        p : Eq Nat big direct = Eq.Refl Nat direct;
        read 7 (Positive.Succ 7)"
    );
    assert_eq!(
        Compiler::new().check(src.as_bytes()).unwrap().as_nat(),
        Some(255)
    );
}

#[test]
fn a_fixed_increment_can_read_a_wide_position_without_the_profile_reader() {
    let c = Compiler::new();
    let read = |base: &str, step: &str, bound: &str, pos: &str| {
        let src = format!(
            r"{PRE}
            custom = \ (n : Nat) (i : Fin n) -> Nat = ^ i {{
                First(k) => {base};
                Next(j, p) => {step};
            }};
            custom ({bound}) ({pos})"
        );
        c.check(src.as_bytes())
    };
    let wide = "lowBits 257 (Positive.Succ 256) (Int.NegativeStep 0)";
    let small = "lowBits 3 (Positive.Succ 2) 3";
    let inc = "Nat.S (custom j p)";
    let mut bound = vec![0; 33];
    bound[32] = 2;
    assert_eq!(
        read("1", inc, "pow2 257", wide).unwrap().nat_le_bytes(),
        Some(bound)
    );

    // Three bytes per position and a four-byte header yield 3 * 2^257 + 1.
    let stride = "Nat.S (Nat.S (Nat.S (custom j p)))";
    let mut offset = vec![0; 33];
    offset[32] = 6;
    offset[0] = 1;
    assert_eq!(
        read("4", stride, "pow2 257", wide).unwrap().nat_le_bytes(),
        Some(offset)
    );
    assert_eq!(read("4", stride, "8", small).unwrap().as_nat(), Some(13));

    // A base that reads the remaining capacity depends on the constructor.
    assert_eq!(read("Nat.S k", inc, "8", small).unwrap().as_nat(), Some(8));
    assert_eq!(
        read("Nat.S k", inc, "pow2 257", wide).unwrap_err().kind,
        ErrorKind::Limit
    );
    assert_eq!(read("0", "Nat.S j", "8", small).unwrap().as_nat(), Some(8));
}

#[test]
fn closed_positions_replay_as_ordinary_constructor_terms() {
    let build = include_str!("../../book/src/examples/fin-position.sigmal");
    let c = Compiler::new();
    let prove = |source: &str| {
        c.check(source.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    for i in [0, 1, 15, 16, 42, 127, 254, 255] {
        let fast = prove(&format!("{PRE} lowBits 8 (Positive.Succ 7) {i}"));
        let plain = prove(&format!("{PRE} make = {{ {build} }}; make {} {i}", 255 - i));
        assert_eq!(fast, plain);
        let read = c.replay(&fast, b".std.core.Fin 256").unwrap();
        assert_eq!(read.into_proof_package().unwrap(), fast);
        assert_eq!(
            c.replay(&fast, b".std.core.Fin 255").unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
    let wrap = prove(&format!(
        "{PRE} lowBits 8 (Positive.Succ 7) (Int.NegativeStep 0)"
    ));
    assert_eq!(
        wrap,
        prove(&format!("{PRE} lowBits 8 (Positive.Succ 7) 255"))
    );
    let wide = prove(&format!("{PRE} lowBits 257 (Positive.Succ 256) 255"));
    c.replay(&wide, b".std.core.Fin (.std.low.bits.pow2 257)")
        .unwrap();
}

#[test]
fn replay_handles_wide_bounds_indices_and_constructor_prefixes() {
    let c = Compiler::new();
    let build = include_str!("../../book/src/examples/fin-position.sigmal");
    let prove = |term: &str| {
        c.check(format!("{PRE} {term}").as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    for width in [16, 32, 64, 127, 128, 129, 256, 257] {
        let raw = format!("lowBits {width} (Positive.Succ {})", width - 1);
        let claim = format!("{PRE} Fin (pow2 {width})");
        for n in ["0", "1", "127", "65534"] {
            let package = prove(&format!("{raw} (Int.NegativeStep {n})"));
            let verified = c.replay(&package, claim.as_bytes()).unwrap();
            assert_eq!(verified.into_proof_package().unwrap(), package);
        }
        // One explicit Next adds a carry to an all-ones position.
        let prefix = format!("Fin.Next (pow2 {width}) ({raw} (Int.NegativeStep 0))");
        let simple = format!("make = {{ {build} }}; make 0 (pow2 {width})");
        assert_eq!(prove(&prefix), prove(&simple));
    }
    // Both arguments of the exported position function exceed 128 bits.
    let big = "pow2 256";
    let mask = format!("0x{}", "f".repeat(64));
    let raw = format!("lowBits 257 (Positive.Succ 256) (Int.NegativeStep ({big}))");
    assert_eq!(
        prove(&raw),
        prove(&format!("make = {{ {build} }}; make ({big}) {mask}"))
    );
}

#[test]
fn position_builder_agrees_with_explicit_constructors() {
    let build = include_str!("../../book/src/examples/fin-position.sigmal");
    for base in [0, 1, 16, u128::MAX - 20] {
        let mut raw = format!("Fin.First {base}");
        let mut src = format!("{PRE} make = {{ {build} }};");
        for i in 0..=18 {
            let bound = base + i + 1;
            src.push_str(&format!(
                "p{i} : Eq (Fin {bound}) (make {base} {i}) ({raw}) = Eq.Refl _ ({raw});"
            ));
            raw = format!("Fin.Next {bound} ({raw})");
        }
        Compiler::new().check(src.as_bytes()).unwrap();
    }
}

#[test]
fn another_brand_or_a_different_step_keeps_ordinary_recursion() {
    let src = format!(
        r"{PRE}
        Other = \ (n : Nat) -> $ {{ 0 }} = #@{{}} {{
            First : \ (k : Nat) -> Other (Nat.S k);
            Next : \ (k : Nat) -> Other k -> Other (Nat.S k);
        }};
        copy = \ (n : Nat) -> Other (Nat.S n) = ^ n {{
            Zero => Other.First 0;
            S(k) => Other.Next (Nat.S k) (copy k);
        }};
        two = Other.Next 2 (Other.Next 1 (Other.First 0));
        law : Eq (Other 3) (copy 2) two = Eq.Refl _ two;
        reset = \ (n : Nat) -> Fin (Nat.S n) = ^ n {{
            Zero => Fin.First 0;
            S(k) => Fin.Next (Nat.S k) (^ reset k {{
                First(_) => Fin.First k;
                Next(_, _) => Fin.First k;
            }});
        }};
        value 42 (reset 41)"
    );
    assert_eq!(
        Compiler::new().check(src.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
}

#[test]
fn enormous_widths_report_a_limit() {
    let src = format!("{PRE} pow2 1e60");
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
}

#[test]
fn the_mask_fold_requires_both_zero_bases_and_the_previous_answer() {
    let c = Compiler::new();
    let fold = r"&{ Nat; } = .std.core; S = Nat.S;
        twice = \ (n : Nat) -> Nat = ^ n { Zero => 0; S(i) => S (S (twice i)); };
        mask = \ (k : Nat) -> Nat = ^ k { Zero => 0; S(j) => S (twice (mask j)); };
        mask 4";
    for (from, to, expected) in [
        ("mask 4", "mask 4", 15),
        ("0; S(j)", "1; S(j)", 31),
        ("0; S(i)", "1; S(i)", 30),
        ("S (twice (mask j))", "S (S (twice (mask j)))", 30),
        ("twice (mask j)", "twice j", 7),
        ("S (S (twice i))", "S (twice i)", 4),
        ("S (S (twice i))", "S (S i)", 7),
    ] {
        let src = fold.replace(from, to);
        assert_eq!(
            c.check(src.as_bytes()).unwrap().as_nat(),
            Some(expected),
            "{src}"
        );
    }
}

#[test]
fn a_large_mask_replays_against_an_independent_hexadecimal_bound() {
    let c = Compiler::new();
    let src = include_str!("../../book/src/examples/last-position-proof.sigmal")
        .replace("257", "4096")
        .replace("256", "4095");
    let claim = include_str!("../../book/src/examples/last-position-claim.sigmal");
    let mask = claim.lines().find(|s| s.starts_with("mask = ")).unwrap();
    let claim = claim.replace(mask, &format!("mask = 0x{};", "f".repeat(1024)));
    let proof = c
        .check(src.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    c.replay(&proof, claim.as_bytes()).unwrap();
    let smaller = claim.replace("0xff", "0x7f");
    assert_eq!(
        c.replay(&proof, smaller.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}
