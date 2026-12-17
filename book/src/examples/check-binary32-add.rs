#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

const SIGN: u32 = 1 << 31;
const INF: u32 = 0x7f80_0000;
const NAN: u32 = 0x7fc0_0000;
const HIDDEN: u32 = 1 << 23;

fn fields(bits: u32) -> (i32, i64) {
    let exponent = ((bits >> 23) & 255) as i32;
    let fraction = bits & (HIDDEN - 1);
    let significand = i64::from(if exponent == 0 {
        fraction
    } else {
        HIDDEN | fraction
    });
    (
        exponent.max(1),
        if bits & SIGN == 0 {
            significand
        } else {
            -significand
        },
    )
}

// The integer represents magnitude × 2^(exponent - 150).
fn round_magnitude(mut magnitude: u64, mut exponent: i32) -> u32 {
    let length = 64 - magnitude.leading_zeros() as i32;
    if length > 24 {
        let shift = length - 24;
        let half = 1 << (shift - 1);
        let tail = magnitude & ((1 << shift) - 1);
        magnitude >>= shift;
        if tail > half || (tail == half && magnitude & 1 != 0) {
            magnitude += 1;
        }
        exponent += shift;
        if magnitude == 1 << 24 {
            magnitude >>= 1;
            exponent += 1;
        }
    } else {
        let shift = (24 - length).min(exponent - 1);
        magnitude <<= shift;
        exponent -= shift;
    }
    if exponent >= 255 {
        INF
    } else if magnitude < u64::from(HIDDEN) {
        magnitude as u32
    } else {
        ((exponent as u32) << 23) | (magnitude as u32 - HIDDEN)
    }
}

fn reference(left: u32, right: u32) -> u32 {
    let (a, b) = if (left & !SIGN) >= (right & !SIGN) {
        (left, right)
    } else {
        (right, left)
    };
    let mag = a & !SIGN;
    if mag > INF || (mag == INF && b == (a ^ SIGN)) {
        return NAN;
    }
    if mag == INF {
        return a;
    }
    if mag == 0 {
        return (a & b) & SIGN;
    }
    let (large_exp, large) = fields(a);
    let (small_exp, small) = fields(b);
    let distance = large_exp - small_exp;
    // Below one quarter of the larger operand’s unit, even at a power of two.
    if distance >= 26 {
        return a;
    }
    // With at most 25 places to align, the exact signed sum fits in i64.
    let sum = (large << distance) + small;
    if sum == 0 {
        0
    } else {
        let sign = if sum < 0 { SIGN } else { 0 };
        sign | round_magnitude(sum.unsigned_abs(), small_exp)
    }
}

// A hosted caller links the export. The kernel supplies its address at run time.
pub fn check_pairs(add: impl Fn(u32, u32) -> u32) -> u32 {
    let cases = [
        (0, SIGN, 0),
        (SIGN, SIGN, SIGN),
        (0x3f80_0000, 0xbf80_0000, 0),
        (0x3f80_0000, 0x3380_0000, 0x3f80_0000),
        (0x3f80_0001, 0x3380_0000, 0x3f80_0002),
        (0x3f80_0000, 0xb37f_ffff, 0x3f7f_ffff),
        (0x3f80_0000, 0xb300_0000, 0x3f80_0000),
        (0x0080_0000, 0x807f_ffff, 1),
        (0x007f_ffff, 1, 0x0080_0000),
        (0x7f7f_ffff, 0x72ff_ffff, 0x7f7f_ffff),
        (0x7f7f_ffff, 0x7300_0000, INF),
        (0x7f7f_ffff, 0x7f7f_ffff, INF),
        (INF, INF, INF),
        (INF, INF | SIGN, NAN),
        (0x7f80_0001, 0, NAN),
        (0xffc1_2345, 0x3f80_0000, NAN),
    ];
    for (i, (a, b, expected)) in cases.into_iter().enumerate() {
        if reference(a, b) != expected || add(a, b) != expected || add(b, a) != expected {
            return i as u32 + 1;
        }
    }

    // Cover every pair of exponent fields, with both signs and varied significands.
    let mut state = 1_u32;
    for ea in 0..256 {
        for eb in 0..256 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let a = (ea << 23) | (state & (HIDDEN - 1));
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let b = (eb << 23) | (state & (HIDDEN - 1));
            for sa in [0, SIGN] {
                for sb in [0, SIGN] {
                    let x = a | sa;
                    let y = b | sb;
                    if add(x, y) != reference(x, y) {
                        return 0x10000 + (ea << 8) + eb;
                    }
                }
            }
        }
    }
    0
}

#[cfg(not(target_os = "none"))]
#[unsafe(no_mangle)]
pub extern "C" fn check_addition() -> u32 {
    unsafe extern "C" {
        fn add_binary32(left: u32, right: u32) -> u32;
    }
    check_pairs(|a, b| unsafe { add_binary32(a, b) })
}

#[cfg(not(any(target_arch = "wasm32", target_os = "none")))]
fn main() {
    assert_eq!(check_addition(), 0);
}
