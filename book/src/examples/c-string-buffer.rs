use std::ffi::{CStr, c_char, c_int};
use std::ptr;

unsafe extern "C" {
    fn snprintf(dst: *mut c_char, size: usize, format: *const c_char, ...) -> c_int;
}

#[derive(Debug, PartialEq)]
enum WriteError {
    ForeignError,
    Truncated,
}

fn format_three(dst: &mut [u8], octets: [u8; 3]) -> Result<&[u8], WriteError> {
    let address = if dst.is_empty() {
        ptr::null_mut()
    } else {
        dst.as_mut_ptr().cast()
    };
    let [a, b, c] = octets.map(c_int::from);
    // Each %c takes a promoted int. The output grant lasts through this call.
    let reported = unsafe { snprintf(address, dst.len(), c"%c%c%c".as_ptr(), a, b, c) };
    let payload_len = usize::try_from(reported).map_err(|_| WriteError::ForeignError)?;
    if payload_len >= dst.len() {
        return Err(WriteError::Truncated);
    }
    Ok(&dst[..=payload_len])
}

fn main() {
    for expected in [b"".as_slice(), b"\0", b"A\0", b"A\0\0"] {
        let mut storage = [0xa5; 6];
        let capacity = expected.len();
        assert_eq!(
            format_three(&mut storage[..capacity], *b"A\0B"),
            Err(WriteError::Truncated)
        );
        assert_eq!(&storage[..capacity], expected);
        assert!(storage[capacity..].iter().all(|&b| b == 0xa5));
    }

    let mut storage = [0xa5; 6];
    for capacity in 4..=6 {
        let written = format_three(&mut storage[..capacity], *b"A\0B").unwrap();
        assert_eq!(written, b"A\0B\0");
        let first = CStr::from_bytes_until_nul(written).unwrap();
        assert_eq!(first, c"A");
        let suffix = &written[first.to_bytes_with_nul().len()..];
        assert_eq!(CStr::from_bytes_with_nul(suffix).unwrap(), c"B");
        assert!(CStr::from_bytes_with_nul(written).is_err());
        assert!(CStr::from_bytes_until_nul(&written[..1]).is_err());
    }
    assert_eq!(&storage[4..], &[0xa5; 2]);

    let written = format_three(&mut storage, [0xff, 0x41, 0x42]).unwrap();
    let value = CStr::from_bytes_with_nul(written).unwrap();
    assert_eq!(value.to_bytes(), &[0xff, 0x41, 0x42]);
    assert!(value.to_str().is_err());
}
