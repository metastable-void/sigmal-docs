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
fn only_the_checked_index_reader_skips_the_predecessor_chain() {
    let src = format!(
        r"{PRE}
        custom = \ (n : Nat) (i : Fin n) -> Nat = ^ i {{
            First(_) => 1;
            Next(j, p) => Nat.S (custom j p);
        }};
        small = lowBits 3 (Positive.Succ 2) (Int.NegativeStep 0);
        p : Eq Nat (custom 8 small) 8 = Eq.Refl Nat 8;
        custom (pow2 257) (lowBits 257 (Positive.Succ 256) (Int.NegativeStep 0))"
    );
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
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
fn enormous_positions_stop_before_rebuilding_their_predecessors() {
    let src = format!("{PRE} lowBits 257 (Positive.Succ 256) (Int.NegativeStep 0)");
    let unit = Compiler::new().check(src.as_bytes()).unwrap();
    assert_eq!(
        unit.into_proof_package().unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn enormous_widths_report_a_limit() {
    let src = format!("{PRE} pow2 1e60");
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
}
