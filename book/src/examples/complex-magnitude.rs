#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

const INFINITY: u32 = 0x7f80_0000;
const QUIET_NAN: u32 = 0x7fc0_0000;

fn widen(bits: u32) -> f64 {
    f64::from(f32::from_bits(bits))
}

fn midpoint_after(bits: u32) -> f64 {
    let next = if bits + 1 == INFINITY {
        f64::from_bits((1023 + 128) << 52) // 2^128, one spacing above the largest finite value
    } else {
        widen(bits + 1)
    };
    (widen(bits) + next) * 0.5
}

// Compare the exact sum with the squared midpoint. In the last case
// large <= threshold <= 2*large, so the subtraction is exact.
fn round_above(large: f64, small: f64, threshold: f64, odd_lower: bool) -> bool {
    if threshold < large {
        true
    } else if 2.0 * large < threshold {
        false
    } else {
        let remaining = threshold - large;
        small > remaining || (small == remaining && odd_lower)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn magnitude_bits(re: u32, im: u32) -> u32 {
    let a = re & 0x7fff_ffff;
    let b = im & 0x7fff_ffff;
    if a == INFINITY || b == INFINITY {
        return INFINITY;
    }
    if a > INFINITY || b > INFINITY {
        return QUIET_NAN;
    }
    let mut lo = a.max(b);
    let mut hi = INFINITY;
    let x = widen(lo);
    let y = widen(a.min(b));
    let large = x * x;
    let small = y * y;
    while lo < hi {
        let lower = lo + (hi - lo) / 2;
        let mid = midpoint_after(lower);
        if round_above(large, small, mid * mid, lower & 1 != 0) {
            lo = lower + 1;
        } else {
            hi = lower;
        }
    }
    lo
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::cmp::Ordering;

    // In units of 2^-149, a finite input is m << shift.
    fn parts(bits: u32) -> (u64, u32) {
        let exponent = bits >> 23;
        let fraction = u64::from(bits & 0x007f_ffff);
        if exponent == 0 {
            (fraction, 0)
        } else {
            (0x0080_0000 + fraction, exponent - 1)
        }
    }

    // Each limb array represents an exact square or sum in units of 2^-300.
    // Its largest possible input sum needs at most 557 bits.
    type Limbs = [u64; 9];

    fn add_shifted(limbs: &mut Limbs, term: u64, shift: u32) {
        let mut carry = u128::from(term) << (shift % 64);
        for limb in &mut limbs[(shift / 64) as usize..] {
            let sum = u128::from(*limb) + u128::from(carry as u64);
            *limb = sum as u64;
            carry = (carry >> 64) + (sum >> 64);
            if carry == 0 {
                return;
            }
        }
        assert_eq!(carry, 0);
    }

    fn midpoint_square(lower: u32) -> Limbs {
        let (m, shift) = parts(lower);
        let mut exact = [0; 9];
        add_shifted(&mut exact, (2 * m + 1).pow(2), 2 * shift);
        exact
    }

    fn check_finite(a: u32, b: u32) {
        let result = magnitude_bits(a, b);
        assert!(result <= INFINITY);
        let mut sum = [0; 9];
        for bits in [a, b] {
            let (m, shift) = parts(bits & 0x7fff_ffff);
            add_shifted(&mut sum, m * m, 2 * shift + 2);
        }
        let compare = |lower| sum.iter().rev().cmp(midpoint_square(lower).iter().rev());
        let tie = result & 1 == 0;
        if result > 0 {
            let side = compare(result - 1);
            assert!(
                side == Ordering::Greater || (tie && side == Ordering::Equal),
                "below lower boundary: {a:08x}, {b:08x} -> {result:08x}"
            );
        }
        if result < INFINITY {
            let side = compare(result);
            assert!(
                side == Ordering::Less || (tie && side == Ordering::Equal),
                "above upper boundary: {a:08x}, {b:08x} -> {result:08x}"
            );
        }
    }

    #[test]
    fn ties_and_exceptional_values() {
        for (a, b, expected) in [
            (0, 0, 0),
            (1, 1, 1),
            (3, 4, 5),
            (0x0080_0000, 0, 0x0080_0000),
            (0x7180_0000, 0x7180_0000, 0x71b5_04f3),
            (0x4b19_999f, 0x4b4c_ccd4, 0x4b80_0004),
            (0x4b19_99a5, 0x4b4c_ccdc, 0x4b80_000a),
            (0x3f80_010f, 0x39b5_05b3, 0x3f80_010f),
            (0x3f80_0138, 0x39b5_05d0, 0x3f80_0139),
            (0x7eb8_807e, 0x7f6e_ccf8, INFINITY - 1),
            (0x7eb8_807f, 0x7f6e_ccf8, INFINITY),
            (INFINITY - 1, 1, INFINITY - 1),
            (INFINITY - 1, INFINITY - 1, INFINITY),
            (INFINITY, 0x7f80_0001, INFINITY),
            (0x7fc1_2345, 0, QUIET_NAN),
        ] {
            for (left, right) in [(a, b), (b, a)] {
                for sign_a in [0, 1 << 31] {
                    for sign_b in [0, 1 << 31] {
                        let x = left | sign_a;
                        let y = right | sign_b;
                        assert_eq!(magnitude_bits(x, y), expected);
                        if a < INFINITY && b < INFINITY {
                            check_finite(x, y);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn every_pair_of_finite_exponent_fields() {
        let mut state = 0x91c7_2a53_u32;
        let mut sample = |exp| {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            (exp << 23) | (state & 0x007f_ffff)
        };
        for a in 0u32..255 {
            for b in 0u32..255 {
                check_finite(sample(a), sample(b));
                check_finite((a << 23) | 0x007f_ffff, b << 23);
            }
        }
    }
}
