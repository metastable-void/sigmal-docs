#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

macro_rules! check_word {
    ($name:ident, $t:ty) => {{
        unsafe extern "C" {
            fn $name(op: u32, part: u32, x: $t, y: $t) -> $t;
        }
        let half = <$t>::BITS / 2;
        let base: $t = 1 << half;
        let (min, max) = (<$t>::MIN, <$t>::MAX);
        let edges = [
            min,
            min + 1,
            max - 1,
            max,
            0,
            1,
            2,
            3,
            base - 1,
            base,
            base + 1,
            base / 2,
            base / 2 + 1,
            base.wrapping_neg(),
            (base + 1).wrapping_neg(),
            (1 as $t).wrapping_neg(),
            (2 as $t).wrapping_neg(),
            min / 2,
            max / 2,
            max / 2 + 1,
        ];
        for x in edges {
            for y in edges {
                let zero: $t = 0;
                let cases = [
                    (x.checked_add(y), x.wrapping_add(y), x.saturating_add(y)),
                    (x.checked_sub(y), x.wrapping_sub(y), x.saturating_sub(y)),
                    (x.checked_mul(y), x.wrapping_mul(y), x.saturating_mul(y)),
                    (
                        zero.checked_sub(x),
                        zero.wrapping_sub(x),
                        zero.saturating_sub(x),
                    ),
                ];
                for (op, (checked, wrapped, clamped)) in cases.into_iter().enumerate() {
                    let status = match checked {
                        Some(_) => 0,
                        None if clamped == min => 2,
                        None => 1,
                    };
                    let expected = [checked.unwrap_or(0), status, wrapped, clamped];
                    for (part, want) in expected.into_iter().enumerate() {
                        let got = unsafe { $name(op as u32, part as u32, x, y) };
                        if got != want {
                            #[cfg(not(target_arch = "wasm32"))]
                            eprintln!(
                                "{}({op}, {part}, {x}, {y}) returned {got}, expected {want}",
                                stringify!($name)
                            );
                            return 1;
                        }
                    }
                }
            }
        }
    }};
}

#[unsafe(no_mangle)]
pub extern "C" fn check_words() -> u32 {
    check_word!(arith_i16, i16);
    check_word!(arith_u16, u16);
    check_word!(arith_i32, i32);
    check_word!(arith_u32, u32);
    check_word!(arith_i64, i64);
    check_word!(arith_u64, u64);
    0
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    assert_eq!(check_words(), 0);
}
