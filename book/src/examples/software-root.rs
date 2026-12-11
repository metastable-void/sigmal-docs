#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// Consume the low base-four digit after finding the root of the higher digits.
fn root_rem(n: u64) -> (u64, u64) {
    if n == 0 {
        return (0, 0);
    }
    let (root, remainder) = root_rem(n >> 2);
    let even = 2 * root;
    let available = 4 * remainder + (n & 3);
    let cost = 2 * even + 1;
    if available >= cost {
        (even + 1, available - cost)
    } else {
        (even, available)
    }
}

// The test ABI returns zero for an input outside the positive finite domain.
#[unsafe(no_mangle)]
pub extern "C" fn positive_root_bits(bits: u32) -> u32 {
    const HIDDEN: u32 = 1 << 23;
    if bits == 0 || bits >= 0x7f80_0000 {
        return 0;
    }
    let fraction = bits & (HIDDEN - 1);
    let biased = bits >> 23;
    let (mut m, mut e) = if biased == 0 {
        let shift = fraction.leading_zeros() - HIDDEN.leading_zeros();
        (fraction << shift, -126 - shift as i32)
    } else {
        (HIDDEN + fraction, biased as i32 - 127)
    };
    if e % 2 != 0 {
        m *= 2;
        e -= 1;
    }
    let (q, r) = root_rem(u64::from(m) << 23);
    let significand = (q + u64::from(r > q)) as u32;
    let exponent = (e / 2 + 127) as u32;
    (exponent << 23) | (significand - HIDDEN)
}

#[cfg(test)]
mod tests {
    use super::{positive_root_bits, root_rem};

    #[test]
    fn integer_root_and_remainder() {
        for n in (0..=65535).chain([u64::MAX - 1, u64::MAX]) {
            let (q, r) = root_rem(n);
            assert_eq!(u128::from(q).pow(2) + u128::from(r), u128::from(n));
            assert!(r <= 2 * q);
        }
    }

    // A midpoint of adjacent normal binary32 values has at most 25 significant
    // bits. Its square is exact in binary64 throughout the output range here.
    fn check_rounding(bits: u32) {
        let result = positive_root_bits(bits);
        assert!((0x0080_0000..0x7f80_0000).contains(&result));
        let value = |word| f64::from(f32::from_bits(word));
        let lower = (value(result - 1) + value(result)) * 0.5;
        let upper = (value(result) + value(result + 1)) * 0.5;
        let x = value(bits);
        assert!(
            lower * lower < x && x < upper * upper,
            "input {bits:08x}, result {result:08x}"
        );
    }

    #[test]
    fn subnormals_and_both_exponent_parities() {
        for bits in 1..0x0080_0000 {
            check_rounding(bits);
        }
        for bits in 0x3f80_0000..0x4080_0000 {
            check_rounding(bits);
        }
    }

    #[test]
    #[ignore = "checks all 2,139,095,039 positive finite binary32 inputs"]
    fn every_positive_finite_input() {
        for bits in 1..0x7f80_0000 {
            check_rounding(bits);
        }
    }

    #[test]
    fn exponent_boundaries_and_excluded_inputs() {
        for biased in 1..=254 {
            for fraction in [0, 1, 0x0040_0000, 0x007f_fffe, 0x007f_ffff] {
                check_rounding((biased << 23) | fraction);
            }
        }
        for bits in [
            0,
            0x8000_0000,
            0xbf80_0000,
            0x7f80_0000,
            0xff80_0000,
            0x7f80_0001,
            0xffc1_2345,
        ] {
            assert_eq!(positive_root_bits(bits), 0);
        }
    }
}
