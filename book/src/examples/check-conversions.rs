#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

macro_rules! pair {
    ($src:ident, $dst:ident) => {{
        unsafe extern "C" {
            #[link_name = concat!("convert_", stringify!($src), "_", stringify!($dst))]
            fn convert(status: u32, x: $src) -> $dst;
        }
        let probe = |x: $src| {
            let want = $dst::try_from(x);
            let status = match want {
                Ok(_) => 0,
                Err(_) if (x as i128) < 0 => 1,
                Err(_) => 2,
            };
            let got = unsafe { (convert(0, x), convert(1, x)) };
            if got != (want.unwrap_or(0), status) {
                #[cfg(not(target_arch = "wasm32"))]
                eprintln!(
                    "{} to {} at {x} returned {got:?}, expected {want:?} with status {status}",
                    stringify!($src),
                    stringify!($dst)
                );
                return false;
            }
            true
        };
        if $src::BITS <= 16 {
            for x in $src::MIN..=$src::MAX {
                if !probe(x) {
                    return 1;
                }
            }
        } else {
            for n in [
                $src::MIN as i128,
                $src::MAX as i128,
                $dst::MIN as i128,
                $dst::MAX as i128,
                0,
                1 << 31,
                1 << 32,
                1 << 63,
            ] {
                for x in (n - 1)..=(n + 1) {
                    if let Ok(x) = $src::try_from(x) {
                        if !probe(x) {
                            return 1;
                        }
                    }
                }
            }
        }
    }};
}

macro_rules! row {
    ($t:ident) => {{
        pair!($t, u8);
        pair!($t, i8);
        pair!($t, u16);
        pair!($t, i16);
        pair!($t, u32);
        pair!($t, i32);
        pair!($t, u64);
        pair!($t, i64);
    }};
}

#[unsafe(no_mangle)]
pub extern "C" fn check_conversions() -> u32 {
    row!(u8);
    row!(i8);
    row!(u16);
    row!(i16);
    row!(u32);
    row!(i32);
    row!(u64);
    row!(i64);
    0
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    assert_eq!(check_conversions(), 0);
}
