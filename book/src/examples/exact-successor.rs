#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sign {
    Nonnegative,
    Negative,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Failure {
    InvalidPayload,
    NoSpace,
}

use Failure::{InvalidPayload, NoSpace};
use Sign::{Negative, Nonnegative};

// Words are ordered by significance. A negative tag with payload n denotes -(n + 1).
fn successor(words: &mut [u32], used: usize, sign: Sign) -> Result<(Sign, usize), Failure> {
    let digits = words.get(..used).ok_or(InvalidPayload)?;
    if digits.last() == Some(&0) {
        return Err(InvalidPayload);
    }

    match sign {
        Nonnegative => {
            let carry_end = digits.iter().position(|&word| word != u32::MAX);
            if let Some(i) = carry_end {
                words[..i].fill(0);
                words[i] += 1;
                Ok((Nonnegative, used))
            } else if used < words.len() {
                words[..used].fill(0);
                words[used] = 1;
                Ok((Nonnegative, used + 1))
            } else {
                Err(NoSpace)
            }
        }
        Negative => {
            let Some(i) = digits.iter().position(|&word| word != 0) else {
                return Ok((Nonnegative, 0)); // -1 becomes zero.
            };
            words[..i].fill(u32::MAX);
            words[i] -= 1;
            let trimmed = usize::from(words[used - 1] == 0);
            Ok((Negative, used - trimmed))
        }
    }
}

// Compare to exact i128 arithmetic for inputs whose payload fits two words.
fn small_cases() -> bool {
    let inputs = [
        0,
        1,
        2,
        255,
        u32::MAX as u64 - 1,
        u32::MAX as u64,
        1 << 32,
        (1 << 32) + 1,
        1 << 63,
        u64::MAX,
    ];
    for payload in core::hint::black_box(inputs) {
        let used = if payload == 0 {
            0
        } else if payload >> 32 == 0 {
            1
        } else {
            2
        };
        for sign in [Nonnegative, Negative] {
            let mut words = [payload as u32, (payload >> 32) as u32, 0xdeadbeef];
            let input = match sign {
                Nonnegative => i128::from(payload),
                Negative => -1 - i128::from(payload),
            };
            let Ok((result_sign, len)) = successor(&mut words, used, sign) else {
                return false;
            };
            if len > words.len() || (len > 0 && words[len - 1] == 0) {
                return false;
            }
            let magnitude = words[..len]
                .iter()
                .rev()
                .fold(0_i128, |n, &word| (n << 32) + i128::from(word));
            let result = match result_sign {
                Nonnegative => magnitude,
                Negative => -1 - magnitude,
            };
            if result != input + 1 {
                return false;
            }
        }
    }
    true
}

#[no_mangle]
pub extern "C" fn check_successor() -> u32 {
    if !small_cases() {
        return 1;
    }

    // Retry the same 256-bit input with a ninth word. The failed call must preserve it.
    let mut words = core::hint::black_box([u32::MAX; 9]);
    if successor(&mut words[..8], 8, Nonnegative) != Err(NoSpace) || words != [u32::MAX; 9] {
        return 2;
    }
    if successor(&mut words, 8, Nonnegative) != Ok((Nonnegative, 9))
        || words[..8] != [0; 8]
        || words[8] != 1
    {
        return 3;
    }

    // With a negative tag, the same payload represents -(2^256 + 1).
    if successor(&mut words, 9, Negative) != Ok((Negative, 8)) || words[..8] != [u32::MAX; 8] {
        return 4;
    }
    if successor(&mut [], 0, Negative) != Ok((Nonnegative, 0))
        || successor(&mut [], 0, Nonnegative) != Err(NoSpace)
    {
        return 5;
    }

    // A full buffer can still absorb a carry in an existing high word.
    let mut full = core::hint::black_box([u32::MAX, 7]);
    if successor(&mut full, 2, Nonnegative) != Ok((Nonnegative, 2)) || full != [0, 8] {
        return 6;
    }

    let mut twice = core::hint::black_box([u32::MAX; 9]);
    twice[0] -= 1;
    let Ok((sign, len)) = successor(&mut twice[..8], 8, Nonnegative) else {
        return 7;
    };
    if (sign, len) != (Nonnegative, 8)
        || successor(&mut twice[..8], len, sign) != Err(NoSpace)
        || twice[..8] != [u32::MAX; 8]
        || successor(&mut twice, len, sign) != Ok((Nonnegative, 9))
        || twice[..8] != [0; 8]
        || twice[8] != 1
    {
        return 7;
    }

    let mut invalid = core::hint::black_box([1, 0]);
    if successor(&mut invalid, 2, Negative) != Err(InvalidPayload)
        || successor(&mut invalid, 3, Nonnegative) != Err(InvalidPayload)
        || invalid != [1, 0]
    {
        return 8;
    }
    0
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    assert_eq!(check_successor(), 0);
}
