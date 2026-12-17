#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

unsafe extern "C" {
    fn mul_binary32(a: u32, b: u32) -> u32;
    fn product_bits(a: u32, b: u32, c: u32, d: u32) -> u64;
}

const SIGN: u32 = 0x8000_0000;
const INF: u32 = 0x7f80_0000;
const NAN: u32 = 0x7fc0_0000;
const ONE: u32 = 0x3f80_0000;

fn bits(value: f32) -> u32 {
    if value.is_nan() {
        NAN
    } else {
        value.to_bits()
    }
}

fn complex(a: u32, b: u32, c: u32, d: u32) -> u64 {
    let [a, b, c, d] = [a, b, c, d].map(f32::from_bits);
    // Each product rounds to binary32 before the final operation.
    let re = bits(a * c - b * d);
    let im = bits(a * d + b * c);
    u64::from(re) | (u64::from(im) << 32)
}

#[unsafe(no_mangle)]
pub extern "C" fn check_products() -> u32 {
    let boundaries = [
        (1, 0x3f00_0000, 0),
        (1 | SIGN, 0x3f00_0000, SIGN),
        (1, 0x3f00_0001, 1),
        (3, 0x3f00_0000, 2),
        (0x0080_0000, 0x3f7f_ffff, 0x0080_0000),
        (0x0080_0000, 0x3f7f_fffe, 0x007f_ffff),
        (1, 0x7f00_0000, 0x3480_0000),
        (ONE + 1, 0x3fc0_0000, 0x3fc0_0002),
        (ONE + 3, 0x3fc0_0000, 0x3fc0_0004),
        (ONE + 1, ONE - 2, ONE),
        (INF - 1, ONE, INF - 1),
        (INF - 1, ONE + 1, INF),
        (SIGN, ONE, SIGN),
        (SIGN, SIGN, 0),
        (INF | SIGN, 0, NAN),
        (INF, INF | SIGN, INF | SIGN),
        (INF | SIGN, ONE | SIGN, INF),
        (INF + 1, 0, NAN),
        (0xffc1_2345, ONE, NAN),
    ];
    for (i, (a, b, expected)) in boundaries.into_iter().enumerate() {
        if bits(f32::from_bits(a) * f32::from_bits(b)) != expected
            || unsafe { mul_binary32(a, b) } != expected
            || unsafe { mul_binary32(b, a) } != expected
        {
            return 1 + i as u32;
        }
    }

    // Sample both significands at every pair of exponents and all four signs.
    let mut seed = 7u32;
    let mut next = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        seed
    };
    for ea in 0..256 {
        for eb in 0..256 {
            let a = (ea << 23) | (next() & 0x007f_ffff);
            let b = (eb << 23) | (next() & 0x007f_ffff);
            for x in [a, a | SIGN] {
                for y in [b, b | SIGN] {
                    if unsafe { mul_binary32(x, y) } != bits(f32::from_bits(x) * f32::from_bits(y))
                    {
                        return 0x10000 + (ea << 8) + eb;
                    }
                }
            }
        }
    }

    for (i, (a, b, c, d, expected)) in [
        (
            ONE,
            2f32.to_bits(),
            3f32.to_bits(),
            4f32.to_bits(),
            0x4120_0000_c0a0_0000,
        ),
        (ONE + 1, ONE, ONE - 2, ONE, 0x4000_0000_0000_0000),
        (0, SIGN, ONE | SIGN, ONE, 0),
        (INF, INF, ONE, ONE, 0x7f80_0000_7fc0_0000),
        (INF, 0, 0, ONE, 0x7f80_0000_7fc0_0000),
    ]
    .into_iter()
    .enumerate()
    {
        if complex(a, b, c, d) != expected || unsafe { product_bits(a, b, c, d) } != expected {
            return 0x20000 + i as u32;
        }
    }
    for i in 0..4096 {
        let [a, b, c, d] = [next(), next(), next(), next()];
        if unsafe { product_bits(a, b, c, d) } != complex(a, b, c, d) {
            return 0x30000 + i;
        }
    }
    0
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    assert_eq!(check_products(), 0);

    // Test every positive subnormal natively. Probe the half-unit tie,
    // both sides of one, and the large shifts back into the normal range.
    for b in [
        0x3f00_0000,
        0x3f00_0001,
        ONE - 1,
        ONE + 1,
        0x7f00_0000,
        0xff7f_ffff,
    ] {
        for a in 1..0x0080_0000 {
            let expected = bits(f32::from_bits(a) * f32::from_bits(b));
            assert_eq!(unsafe { mul_binary32(a, b) }, expected, "{a:08x} * {b:08x}");
        }
    }
}
