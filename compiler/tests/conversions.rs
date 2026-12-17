// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};
use std::fmt::Write;

const PROOF: &[u8] = include_bytes!("../../book/src/examples/integer-conversion-proof.sigmal");

#[test]
fn integer_limits_and_distinct_error_brands() {
    let c = Compiler::new();
    c.check(PROOF).unwrap();
    for src in [
        "bad : .std.low.Overflow = .std.low.convert.RangeError.Below;",
        "x : .machine.U8 = .std.low.convert.i8.u8 7;",
        "x : .machine.I8 = .std.low.convert.u8.i8 7;",
        "x : .std.core.Nat = .std.low.convert.int.nat 0;",
        "x : .machine.U64 = .std.low.convert.nat.u64 1;",
    ] {
        let err = c.check(src.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{src}: {err}");
        assert!(err.message.contains("expected type"), "{src}: {err}");
    }
}

fn literal(t: &str, x: i128) -> String {
    if x >= 0 {
        return x.to_string();
    }
    if t == "Int" {
        return format!("(Int.NegativeStep {})", -1 - x);
    }
    let width = t[1..].parse::<u32>().unwrap();
    format!("(fromBits{t} {})", (1i128 << width) + x)
}

#[test]
fn every_pair_has_the_result_type_and_value_implied_by_its_range() {
    // i128 endpoints stand for unbounded sides. All probes are strictly inside them.
    let ranges = [
        ("Nat", 0, i128::MAX),
        ("Int", i128::MIN, i128::MAX),
        ("U8", 0, u8::MAX as i128),
        ("I8", i8::MIN as i128, i8::MAX as i128),
        ("U16", 0, u16::MAX as i128),
        ("I16", i16::MIN as i128, i16::MAX as i128),
        ("U32", 0, u32::MAX as i128),
        ("I32", i32::MIN as i128, i32::MAX as i128),
        ("U64", 0, u64::MAX as i128),
        ("I64", i64::MIN as i128, i64::MAX as i128),
    ];
    let c = Compiler::new();
    for (s, lo, hi) in ranges {
        let mut source = String::from(
            r"
            &{ ... } = .machine;
            &{ Nat; Int; Result; } = .std.core;
            c = .std.low.convert;
            E = c.RangeError;
            Eq = \ (T : $ { 0 }) (x : T) (y : T) -> $ { 0 } = #{ Refl : Eq T x x; };
        ",
        );
        for (d, min, max) in ranges {
            let direct = min <= lo && hi <= max;
            let dst = if direct {
                d.to_owned()
            } else {
                format!("(Result {d} E)")
            };
            let func = format!("c.{}.{}", s.to_lowercase(), d.to_lowercase());
            writeln!(source, "to{d} : {s} -> {dst} = {func};").unwrap();
            let mut cases = vec![-1, 0, 1];
            for end in [lo, hi, min, max] {
                if end != i128::MIN && end != i128::MAX {
                    cases.extend([end - 1, end, end + 1]);
                }
            }
            cases.sort_unstable();
            cases.dedup();
            for (i, x) in cases
                .into_iter()
                .filter(|n| (lo..=hi).contains(n))
                .enumerate()
            {
                let want = if x < min {
                    format!("(Result.Err {d} E E.Below)")
                } else if x > max {
                    format!("(Result.Err {d} E E.Above)")
                } else if direct {
                    literal(d, x)
                } else {
                    format!("(Result.Ok {d} E {})", literal(d, x))
                };
                let input = literal(s, x);
                writeln!(
                    source,
                    "proof{d}{i} : Eq {dst} (to{d} {input}) {want} = Eq.Refl {dst} {want};"
                )
                .unwrap();
            }
        }
        c.check(source.as_bytes())
            .unwrap_or_else(|err| panic!("{s}: {err} near {:?}", source.get(err.span.clone())));
    }
}
