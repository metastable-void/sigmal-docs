#![cfg_attr(any(target_arch = "wasm32", target_os = "none"), no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

#[derive(Clone, Copy)]
enum Sign {
    Nonnegative,
    Negative,
}

#[derive(Debug, PartialEq, Eq)]
enum Error {
    ZeroWidth,
    InvalidPayload,
    NoSpace,
}

// A negative tag with payload n denotes -(n + 1). Byte zero is least significant.
fn write_low_bits(
    sign: Sign,
    payload: &[u8],
    width: usize,
    output: &mut [u8],
) -> Result<usize, Error> {
    if width == 0 {
        return Err(Error::ZeroWidth);
    }
    if payload.last() == Some(&0) {
        return Err(Error::InvalidPayload);
    }
    let len = width.div_ceil(8);
    let bytes = output.get_mut(..len).ok_or(Error::NoSpace)?;
    for (i, slot) in bytes.iter_mut().enumerate() {
        let digit = payload.get(i).copied().unwrap_or(0);
        *slot = match sign {
            Sign::Nonnegative => digit,
            Sign::Negative => !digit,
        };
    }
    let extra = width % 8;
    if extra != 0 {
        bytes[len - 1] &= (1u8 << extra) - 1;
    }
    Ok(len)
}

fn check_remainders() {
    let inputs = [0u64, 1, 31, 32, 255, 256, 0x0123_4567_89ab_cdef, u64::MAX];
    for n in core::hint::black_box(inputs) {
        let payload = n.to_le_bytes();
        let used = payload.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1);
        for sign in [Sign::Nonnegative, Sign::Negative] {
            let x = match sign {
                Sign::Nonnegative => i128::from(n),
                Sign::Negative => -1 - i128::from(n),
            };
            for width in 1..=97 {
                let mut output = [0xa5; 16];
                let len = write_low_bits(sign, &payload[..used], width, &mut output).unwrap();
                let expected = x.rem_euclid(1i128 << width).to_le_bytes();
                assert_eq!(len, (width - 1) / 8 + 1);
                assert_eq!(output[..len], expected[..len]);
                assert!(output[len..].iter().all(|&b| b == 0xa5));
            }
        }
    }
}

fn check_wide() {
    let mut payload = [0; 33];
    let mut output = [0xa5; 35];
    for (top, sign, low, high) in [
        (1, Sign::Nonnegative, 0, 1),
        (1, Sign::Negative, 255, 0),
        (2, Sign::Nonnegative, 0, 0),
        (2, Sign::Negative, 255, 1),
    ] {
        payload[32] = top; // n = top * 2^256
        output.fill(0xa5);
        assert_eq!(write_low_bits(sign, &payload, 257, &mut output), Ok(33));
        assert!(output[..32].iter().all(|&b| b == low));
        assert_eq!(output[32..], [high, 0xa5, 0xa5]);
    }
    payload[32] = 1;
    assert_eq!(
        write_low_bits(Sign::Negative, &payload, 265, &mut output),
        Ok(34)
    );
    assert!(output[..32].iter().all(|&b| b == 255));
    assert_eq!(output[32..], [0xfe, 1, 0xa5]);
}

fn check_failure() {
    let mut output = [0xa5; 2];
    for (input, width, error) in [
        (&[][..], 0, Error::ZeroWidth),
        (&[7, 0], 1, Error::InvalidPayload),
        (&[7], 17, Error::NoSpace),
        (&[], usize::MAX, Error::NoSpace),
    ] {
        assert_eq!(
            write_low_bits(Sign::Negative, input, width, &mut output),
            Err(error)
        );
        assert_eq!(output, [0xa5; 2]);
    }
    if let Ok(width) = usize::try_from((1u64 << 32) + 8) {
        assert_eq!(
            write_low_bits(Sign::Nonnegative, &[7], width, &mut output),
            Err(Error::NoSpace)
        );
        assert_eq!(output, [0xa5; 2]);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn check_low_bits() -> u32 {
    check_remainders();
    check_wide();
    check_failure();
    0
}

#[cfg(not(any(target_arch = "wasm32", target_os = "none")))]
fn main() {
    assert_eq!(check_low_bits(), 0);
}
