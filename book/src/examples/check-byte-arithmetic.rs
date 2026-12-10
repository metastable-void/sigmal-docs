#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

unsafe extern "C" {
    fn signed_byte(op: u32, left: u32, right: u32) -> u32;
    fn unsigned_byte(op: u32, left: u32, right: u32) -> u32;
}

fn agrees(report: u32, checked: Option<u8>, wrapping: u8, saturating: u8) -> bool {
    (report & 511) == checked.map_or(256, u32::from)
        && ((report >> 9) & 255) == u32::from(wrapping)
        && (report >> 17) == u32::from(saturating)
}

fn signed(op: u32, a: i8, b: i8) -> bool {
    let (checked, wrapping, saturating) = match op {
        0 => (a.checked_add(b), a.wrapping_add(b), a.saturating_add(b)),
        1 => (a.checked_sub(b), a.wrapping_sub(b), a.saturating_sub(b)),
        2 => (a.checked_mul(b), a.wrapping_mul(b), a.saturating_mul(b)),
        3 => (a.checked_neg(), a.wrapping_neg(), a.saturating_neg()),
        _ => return false,
    };
    let report = unsafe { signed_byte(op, u32::from(a as u8), u32::from(b as u8)) };
    agrees(
        report,
        checked.map(|x| x as u8),
        wrapping as u8,
        saturating as u8,
    )
}

fn unsigned(op: u32, a: u8, b: u8) -> bool {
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
    let report = unsafe { unsigned_byte(op, u32::from(a), u32::from(b)) };
    agrees(report, checked, wrapping, saturating)
}

// Zero means success. The two large codes identify the wire-format checks.
// Other failures encode the domain, opcode, and input bytes, plus one.
#[no_mangle]
pub extern "C" fn check_arithmetic() -> u32 {
    // Signed negation of the minimum and unsigned zero minus one both overflow.
    // Only the low octet of each argument belongs to the test operand.
    if unsafe { signed_byte(3, 0x10080, 255) } != 0x00ff_0100 {
        return 0x10_0000;
    }
    if unsafe { unsigned_byte(1, 0x100, 0xffff_ff01) } != 0x0001_ff00 {
        return 0x10_0001;
    }

    for op in 0..4 {
        let last_right = if op == 3 { 0 } else { u8::MAX };
        for left in 0..=u8::MAX {
            for right in 0..=last_right {
                let input = (op << 16) | (u32::from(left) << 8) | u32::from(right);
                if !signed(op, left as i8, right as i8) {
                    return 1 + input;
                }
                if !unsigned(op, left, right) {
                    return 1 + (1 << 18) + input;
                }
            }
        }
    }
    0
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    assert_eq!(check_arithmetic(), 0);
}
