// Compute seed × factor^power + offset in decimal digits, least significant first.
fn coefficient(seed: u64, factor: u8, power: usize, offset: i8) -> String {
    let mut digits: Vec<u8> = seed.to_string().bytes().rev().map(|b| b - b'0').collect();
    for _ in 0..power {
        let mut carry = 0;
        for d in &mut digits {
            let product = *d * factor + carry;
            *d = product % 10;
            carry = product / 10;
        }
        if carry != 0 {
            digits.push(carry);
        }
    }
    let mut carry = offset;
    for d in &mut digits {
        let sum = *d as i8 + carry;
        *d = sum.rem_euclid(10) as u8;
        carry = sum.div_euclid(10);
        if carry == 0 {
            break;
        }
    }
    if carry != 0 {
        assert_eq!(carry, 1);
        digits.push(1);
    }
    digits
        .into_iter()
        .rev()
        .map(|d| char::from(b'0' + d))
        .collect()
}

// Return a decimal coefficient and scale for seed × 2^exponent.
// The offset selects an adjacent digit at that scale.
fn dyadic(seed: u64, exponent: i32, offset: i8) -> (String, usize) {
    if exponent < 0 {
        let places = exponent.unsigned_abs() as usize;
        (coefficient(seed, 5, places, offset), places)
    } else {
        (coefficient(seed, 2, exponent as usize, offset), 0)
    }
}

// Input digits come from a validated decimal coefficient. Keep its decimal
// order, the digits that can overlap a midpoint, and whether the tail is nonzero.
struct DecimalPrefix {
    order: i128,
    kept: Vec<u8>,
    nonzero_tail: bool,
}

impl DecimalPrefix {
    // The lexer has already validated this decimal token, including separators.
    fn from_token(token: &str, limit: usize) -> Self {
        let (coefficient, exponent) = token.split_once(['e', 'E']).unwrap_or((token, ""));
        let mut input = Self {
            order: 0,
            kept: Vec::with_capacity(limit),
            nonzero_tail: false,
        };
        let mut fractional = false;
        for d in coefficient.bytes() {
            match d {
                b'_' => continue,
                b'.' => {
                    fractional = true;
                    continue;
                }
                _ => {}
            }
            if input.kept.is_empty() {
                if fractional {
                    input.order -= 1;
                }
                if d == b'0' {
                    continue;
                }
            } else if !fractional {
                input.order += 1;
            }
            if input.kept.len() < limit {
                input.kept.push(d);
            } else if d != b'0' {
                input.nonzero_tail = true;
            }
        }
        while input.kept.last() == Some(&b'0') {
            input.kept.pop();
        }
        if exponent.is_empty() || input.kept.is_empty() {
            return input;
        }

        // Every midpoint of either target has decimal order in [-324, 308].
        // Once this cap is reached the exponent's sign settles every comparison.
        let cap = input.order.abs() + 325;
        let digits = exponent.strip_prefix(['-', '+']).unwrap_or(exponent);
        let magnitude = digits.bytes().filter(|&d| d != b'_').fold(0_i128, |n, d| {
            n.saturating_mul(10)
                .saturating_add(i128::from(d - b'0'))
                .min(cap)
        });
        if exponent.starts_with('-') {
            input.order -= magnitude;
        } else {
            input.order += magnitude;
        }
        input
    }

    fn compare_midpoint(&self, digits: &str, places: usize) -> std::cmp::Ordering {
        let order = digits.len() as i128 - 1 - places as i128;
        // Both coefficients start with a nonzero digit. With trailing zeros
        // removed, lexicographic comparison agrees with padding them with zeros.
        self.order
            .cmp(&order)
            .then_with(|| {
                self.kept
                    .as_slice()
                    .cmp(digits.trim_end_matches('0').as_bytes())
            })
            .then_with(|| self.nonzero_tail.cmp(&false))
    }
}

struct Format {
    name: &'static str,
    precision: u32,
    exponent_bits: u32,
}

const BINARY32: Format = Format {
    name: "binary32",
    precision: 24,
    exponent_bits: 8,
};
const BINARY64: Format = Format {
    name: "binary64",
    precision: 53,
    exponent_bits: 11,
};

impl Format {
    fn bias(&self) -> u32 {
        (1 << (self.exponent_bits - 1)) - 1
    }

    fn limit_bits(&self) -> u64 {
        ((1u64 << self.exponent_bits) - 1) << (self.precision - 1)
    }

    // Midpoint between this finite encoding and the next candidate. At the
    // last finite encoding the next candidate is the power-of-two limit.
    fn midpoint(&self, lower: u64) -> (String, usize) {
        let fraction_bits = self.precision - 1;
        let exponent_field = (lower >> fraction_bits) as i32;
        let hidden = 1u64 << fraction_bits;
        let fraction = lower & (hidden - 1);
        let significand = if exponent_field == 0 {
            fraction
        } else {
            hidden + fraction
        };
        let power = exponent_field.max(1) - self.bias() as i32 - fraction_bits as i32 - 1;
        dyadic(2 * significand + 1, power, 0)
    }

    fn midpoint_digit_limit(&self) -> usize {
        let last_at_min_spacing = (1u64 << self.precision) - 1;
        let (at_min_spacing, _) = self.midpoint(last_at_min_spacing);
        let (at_overflow, _) = self.midpoint(self.limit_bits() - 1);
        at_min_spacing.len().max(at_overflow.len())
    }

    fn round(&self, token: &str) -> Option<u64> {
        use std::cmp::Ordering::*;
        let input = DecimalPrefix::from_token(token, self.midpoint_digit_limit());
        if input.kept.is_empty() {
            return Some(0);
        }
        let mut low = 0;
        let mut high = self.limit_bits();
        while low < high {
            let lower = low + (high - low) / 2;
            let (boundary, boundary_places) = self.midpoint(lower);
            match input.compare_midpoint(&boundary, boundary_places) {
                Greater => low = lower + 1,
                Equal if lower & 1 == 1 => low = lower + 1,
                _ => high = lower,
            }
        }
        (low != self.limit_bits()).then_some(low)
    }

    fn generate(&self, around_one: bool, emit: &mut impl FnMut(&str, &str, Option<u64>)) {
        let p = self.precision as i32;
        let normal = 1u64 << (p - 1);
        let one = u64::from(self.bias()) << (p - 1);
        let upper_exponent = self.bias() as i32 + 1;
        let half_subnormal_exponent = 1 - self.bias() as i32 - p;
        let top = self.limit_bits() - 1;
        let cases = if around_one {
            [
                (
                    (1u64 << (p + 1)) - 1,
                    -p - 1,
                    [Some(one - 1), Some(one), Some(one)],
                ),
                ((1u64 << p) + 1, -p, [Some(one), Some(one), Some(one + 1)]),
                (
                    (1u64 << p) + 3,
                    -p,
                    [Some(one + 1), Some(one + 2), Some(one + 2)],
                ),
            ]
        } else {
            [
                (1, half_subnormal_exponent, [Some(0), Some(0), Some(1)]),
                (
                    (1u64 << p) - 1,
                    half_subnormal_exponent,
                    [Some(normal - 1), Some(normal), Some(normal)],
                ),
                (
                    (1u64 << (p + 1)) - 1,
                    upper_exponent - p - 1,
                    [Some(top), None, None],
                ),
            ]
        };
        for (seed, exponent, answers) in cases {
            for (offset, expected) in [-1, 0, 1].into_iter().zip(answers) {
                let (mut text, places) = dyadic(seed, exponent, offset);
                if places > 0 {
                    text.push_str(&format!("e-{places}"));
                }
                assert_eq!(self.round(&text), expected, "{} {text}", self.name);

                let bits = match self.precision {
                    24 => u64::from(text.parse::<f32>().unwrap().to_bits()),
                    53 => text.parse::<f64>().unwrap().to_bits(),
                    _ => unreachable!(),
                };
                assert_eq!(
                    bits,
                    expected.unwrap_or(self.limit_bits()),
                    "{} {text}",
                    self.name
                );
                emit(self.name, &text, expected);
            }
        }
    }
}

pub fn cases(around_one: bool, mut emit: impl FnMut(&str, &str, Option<u64>)) {
    BINARY32.generate(around_one, &mut emit);
    BINARY64.generate(around_one, &mut emit);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let around_one = match (args.next().as_deref(), args.next()) {
        (None, None) => false,
        (Some("--around-one"), None) => true,
        _ => {
            eprintln!("usage: decimal-boundaries [--around-one]");
            std::process::exit(2);
        }
    };
    cases(around_one, |format, text, expected| {
        let width = if format == "binary32" { 8 } else { 16 };
        let answer = expected.map_or_else(|| "overflow".into(), |b| format!("{b:0width$x}"));
        println!("{format}\t{answer}\t{text}");
    });
}

#[test]
fn every_boundary_in_a_small_format() {
    let small = Format {
        name: "test",
        precision: 3,
        exponent_bits: 3,
    };
    // In units of 1/16, list every nonnegative finite value, then the limit.
    let units = [
        0u32, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112,
        128, 160, 192, 224, 256,
    ];
    let limit = (units.len() - 1) as u64;
    let expected = |code| (code < limit).then_some(code);
    for (code, &value) in (0u64..).zip(&units) {
        let exact = (value * 6250).to_string();
        assert_eq!(small.round(&format!("{exact}e-5")), expected(code));
    }
    for (lower, neighbors) in (0u64..).zip(units.windows(2)) {
        let midpoint = (neighbors[0] + neighbors[1]) * 3125;
        for (input, code) in [
            (midpoint - 1, lower),
            (midpoint, lower + lower % 2),
            (midpoint + 1, lower + 1),
        ] {
            assert_eq!(small.round(&format!("{input}e-5")), expected(code));
        }
    }
}

#[test]
fn discarded_digits_on_both_sides_of_a_tie() {
    for (format, limit) in [(BINARY32, 113), (BINARY64, 768)] {
        assert_eq!(format.midpoint_digit_limit(), limit);
        let min_power = 1 - format.bias() as i32 - format.precision as i32;
        for lower in [
            (1u64 << format.precision) - 2,
            (1u64 << format.precision) - 1,
        ] {
            let (midpoint, places) = format.midpoint(lower);
            assert_eq!(midpoint.len(), limit);
            let (below, _) = dyadic(2 * lower + 1, min_power, -1);
            let tail_len = 4096;
            let scale = places + tail_len;
            let tie = format!("000{midpoint}{}", "0".repeat(tail_len));
            let above = format!("{midpoint}{}1", "0".repeat(tail_len - 1));
            let below = format!("{below}{}", "9".repeat(tail_len));
            let shorter = |s: &str| {
                let prefix = DecimalPrefix::from_token(&format!("{s}e-{scale}"), limit - 1);
                (prefix.order, prefix.kept, prefix.nonzero_tail)
            };
            assert_eq!(shorter(&below), shorter(&above));
            for (input, expected) in [(below, lower), (tie, lower + lower % 2), (above, lower + 1)]
            {
                let spelling = format!("{input}e-{scale}");
                assert_eq!(format.round(&spelling), Some(expected));
                let native = match format.precision {
                    24 => u64::from(spelling.parse::<f32>().unwrap().to_bits()),
                    53 => spelling.parse::<f64>().unwrap().to_bits(),
                    _ => unreachable!(),
                };
                assert_eq!(native, expected);
            }
        }
    }
}

#[test]
fn exponents_and_fractional_digits() {
    let positive = "1e18446744073709551616";
    let negative = "1e-18446744073709551616";
    let zero = "0e18446744073709551616";
    let cancelled = format!("0.{}1e401", "0".repeat(400));
    let cancelled_negative = format!("1{}E-4_000", "0".repeat(4000));
    let large_positive = format!("1e+{}", "9".repeat(2048));
    let large_negative = format!("1e-{}", "9".repeat(2048));
    let padded_exponent = format!("0_0.0_2E+{}2", "0".repeat(2048));
    for (text, b32, b64) in [
        (positive, f32::INFINITY, f64::INFINITY),
        (negative, 0.0, 0.0),
        (zero, 0.0, 0.0),
        (cancelled.as_str(), 1.0, 1.0),
        (cancelled_negative.as_str(), 1.0, 1.0),
        (large_positive.as_str(), f32::INFINITY, f64::INFINITY),
        (large_negative.as_str(), 0.0, 0.0),
        (padded_exponent.as_str(), 2.0, 2.0),
    ] {
        let expected32 = b32.is_finite().then(|| u64::from(b32.to_bits()));
        let expected64 = b64.is_finite().then(|| b64.to_bits());
        assert_eq!(BINARY32.round(text), expected32);
        assert_eq!(BINARY64.round(text), expected64);
        let rust_text = text.replace('_', "");
        assert_eq!(rust_text.parse::<f32>().unwrap().to_bits(), b32.to_bits());
        assert_eq!(rust_text.parse::<f64>().unwrap().to_bits(), b64.to_bits());
    }
    assert_eq!(BINARY32.round("1e-46"), Some(0));
    assert_eq!(BINARY32.round("9e-46"), Some(1));
    assert_eq!(BINARY64.round("1e-324"), Some(0));
    assert_eq!(BINARY64.round("3e-324"), Some(1));
    assert_eq!(BINARY64.round("3e-325"), Some(0));
    assert_eq!(BINARY64.round("3000e-327"), Some(1));
    assert_eq!(BINARY64.round("2000e-327"), Some(0));
}
