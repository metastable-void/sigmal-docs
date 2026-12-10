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

// Compare n/10^places exactly. All inputs to this fixture are decimal digits.
fn compare_decimal(a: &str, a_places: usize, b: &str, b_places: usize) -> std::cmp::Ordering {
    let a = a.trim_start_matches('0').as_bytes();
    let b = b.trim_start_matches('0').as_bytes();
    if a.is_empty() || b.is_empty() {
        return a.len().cmp(&b.len());
    }
    let places = a_places.max(b_places);
    let a_len = a.len() + (places - a_places);
    let b_len = b.len() + (places - b_places);
    a_len.cmp(&b_len).then_with(|| {
        let zeros = std::iter::repeat(b'0');
        a.iter()
            .copied()
            .chain(zeros.clone())
            .take(a_len)
            .cmp(b.iter().copied().chain(zeros).take(b_len))
    })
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

    fn round(&self, digits: &str, places: usize) -> Option<u64> {
        use std::cmp::Ordering::*;
        let mut low = 0;
        let mut high = self.limit_bits();
        while low < high {
            let lower = low + (high - low) / 2;
            let (boundary, boundary_places) = self.midpoint(lower);
            match compare_decimal(digits, places, &boundary, boundary_places) {
                Greater => low = lower + 1,
                Equal if lower & 1 == 1 => low = lower + 1,
                _ => high = lower,
            }
        }
        (low != self.limit_bits()).then_some(low)
    }

    fn generate(&self, around_one: bool) {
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
                assert_eq!(self.round(&text, places), expected, "{} {text}", self.name);
                if places > 0 {
                    text.push_str(&format!("e-{places}"));
                }

                let (bits, width) = match self.precision {
                    24 => (u64::from(text.parse::<f32>().unwrap().to_bits()), 8),
                    53 => (text.parse::<f64>().unwrap().to_bits(), 16),
                    _ => unreachable!(),
                };
                assert_eq!(
                    bits,
                    expected.unwrap_or(self.limit_bits()),
                    "{} {text}",
                    self.name
                );
                let answer =
                    expected.map_or_else(|| "overflow".into(), |b| format!("{b:0width$x}"));
                println!("{}\t{answer}\t{text}", self.name);
            }
        }
    }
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
    BINARY32.generate(around_one);
    BINARY64.generate(around_one);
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
        assert_eq!(small.round(&exact, 5), expected(code));
    }
    for (lower, neighbors) in (0u64..).zip(units.windows(2)) {
        let midpoint = (neighbors[0] + neighbors[1]) * 3125;
        for (input, code) in [
            (midpoint - 1, lower),
            (midpoint, lower + lower % 2),
            (midpoint + 1, lower + 1),
        ] {
            assert_eq!(small.round(&input.to_string(), 5), expected(code));
        }
    }
}

#[test]
fn exponents_and_fractional_digits() {
    let positive = "1e18446744073709551616";
    let negative = "1e-18446744073709551616";
    let zero = "0e18446744073709551616";
    let cancelled = format!("0.{}1e401", "0".repeat(400));
    for (text, b32, b64) in [
        (positive, f32::INFINITY, f64::INFINITY),
        (negative, 0.0, 0.0),
        (zero, 0.0, 0.0),
        (cancelled.as_str(), 1.0, 1.0),
    ] {
        assert_eq!(text.parse::<f32>().unwrap().to_bits(), b32.to_bits());
        assert_eq!(text.parse::<f64>().unwrap().to_bits(), b64.to_bits());
    }
    assert_eq!(BINARY32.round("1", 46), Some(0));
    assert_eq!(BINARY32.round("9", 46), Some(1));
    assert_eq!(BINARY64.round("1", 324), Some(0));
    assert_eq!(BINARY64.round("3", 324), Some(1));
}
