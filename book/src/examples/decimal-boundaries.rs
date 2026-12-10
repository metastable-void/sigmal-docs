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

enum Format {
    Binary32,
    Binary64,
}

impl Format {
    fn generate(&self) {
        let (name, p, k, max_exp, min_normal, max_finite) = match self {
            Self::Binary32 => ("binary32", 24, 150, 128, 0x00800000, 0x7f7fffff),
            Self::Binary64 => (
                "binary64",
                53,
                1075,
                1024,
                0x0010000000000000,
                0x7fefffffffffffff,
            ),
        };
        let cases = [
            (1, 5, k, k, [Some(0), Some(0), Some(1)]),
            (
                (1u64 << p) - 1,
                5,
                k,
                k,
                [Some(min_normal - 1), Some(min_normal), Some(min_normal)],
            ),
            (
                (1u64 << (p + 1)) - 1,
                2,
                max_exp - p - 1,
                0,
                [Some(max_finite), None, None],
            ),
        ];
        for (seed, factor, power, places, answers) in cases {
            for (offset, expected) in [-1, 0, 1].into_iter().zip(answers) {
                let mut text = coefficient(seed, factor, power, offset);
                if places > 0 {
                    text.push_str(&format!("e-{places}"));
                }

                // Parse into the requested format directly, preserving the last digit.
                let bits = match self {
                    Self::Binary32 => u64::from(text.parse::<f32>().unwrap().to_bits()),
                    Self::Binary64 => text.parse::<f64>().unwrap().to_bits(),
                };
                let positive_infinity = max_finite + 1;
                assert_eq!(bits, expected.unwrap_or(positive_infinity), "{name} {text}");
                let width = match self {
                    Self::Binary32 => 8,
                    Self::Binary64 => 16,
                };
                let answer =
                    expected.map_or_else(|| "overflow".into(), |b| format!("{b:0width$x}"));
                println!("{name}\t{answer}\t{text}");
            }
        }
    }
}

fn main() {
    Format::Binary32.generate();
    Format::Binary64.generate();
}
