#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

fn agrees(report: u32, checked: Option<u8>, wrapping: u8, saturating: u8) -> bool {
    (report & 511) == checked.map_or(256, u32::from)
        && ((report >> 9) & 255) == u32::from(wrapping)
        && (report >> 17) == u32::from(saturating)
}

fn signed(report: u32, op: u32, a: i8, b: i8) -> bool {
    let (checked, wrapping, saturating) = match op {
        0 => (a.checked_add(b), a.wrapping_add(b), a.saturating_add(b)),
        1 => (a.checked_sub(b), a.wrapping_sub(b), a.saturating_sub(b)),
        2 => (a.checked_mul(b), a.wrapping_mul(b), a.saturating_mul(b)),
        3 => (a.checked_neg(), a.wrapping_neg(), a.saturating_neg()),
        _ => return false,
    };
    agrees(
        report,
        checked.map(|x| x as u8),
        wrapping as u8,
        saturating as u8,
    )
}

fn unsigned(report: u32, op: u32, a: u8, b: u8) -> bool {
    let (checked, wrapping, saturating) = match op {
        0 => (a.checked_add(b), a.wrapping_add(b), a.saturating_add(b)),
        1 => (a.checked_sub(b), a.wrapping_sub(b), a.saturating_sub(b)),
        2 => (a.checked_mul(b), a.wrapping_mul(b), a.saturating_mul(b)),
        3 => (
            0u8.checked_sub(a),
            0u8.wrapping_sub(a),
            0u8.saturating_sub(a),
        ),
        _ => return false,
    };
    agrees(report, checked, wrapping, saturating)
}

// Zero means success. The large codes identify the wire-format checks.
// Other failures encode the domain, opcode, and input bytes, plus one.
pub fn check_pairs(
    signed_byte: impl Fn(u32, u32, u32) -> u32,
    unsigned_byte: impl Fn(u32, u32, u32) -> u32,
) -> u32 {
    // Signed negation of the minimum and unsigned zero minus one both overflow.
    // Only the low octet of each argument belongs to the test operand.
    if signed_byte(3, 0x10080, 255) != 0x00ff_0100 {
        return 0x10_0000;
    }
    if unsigned_byte(1, 0x100, 0xffff_ff01) != 0x0001_ff00 {
        return 0x10_0001;
    }

    if signed_byte(4, 1, 2) != u32::MAX || unsigned_byte(u32::MAX, 1, 2) != u32::MAX {
        return 0x10_0002;
    }

    for op in 0..4 {
        let last_right = if op == 3 { 0 } else { u8::MAX };
        for left in 0..=u8::MAX {
            for right in 0..=last_right {
                let (x, y) = (u32::from(left), u32::from(right));
                let input = (op << 16) | (x << 8) | y;
                if !signed(signed_byte(op, x, y), op, left as i8, right as i8) {
                    return 1 + input;
                }
                if !unsigned(unsigned_byte(op, x, y), op, left, right) {
                    return 1 + (1 << 18) + input;
                }
            }
        }
    }
    0
}

#[cfg(not(target_os = "none"))]
#[unsafe(no_mangle)]
pub extern "C" fn check_arithmetic() -> u32 {
    unsafe extern "C" {
        fn signed_byte(op: u32, left: u32, right: u32) -> u32;
        fn unsigned_byte(op: u32, left: u32, right: u32) -> u32;
    }
    check_pairs(
        |op, a, b| unsafe { signed_byte(op, a, b) },
        |op, a, b| unsafe { unsigned_byte(op, a, b) },
    )
}

#[cfg(not(any(target_arch = "wasm32", target_os = "none")))]
fn main() {
    assert_eq!(check_arithmetic(), 0);
}
