#![no_std]

/// # Safety
/// At length two, the caller must lend two readable, initialized bytes for the call.
#[no_mangle]
pub unsafe extern "C" fn decode_option(input: *const u8, len: usize) -> u32 {
    if len != 2 {
        return 258;
    }
    let tag = unsafe { input.read() };
    let payload = unsafe { input.add(1).read() };
    match (tag, payload) {
        (0, 0) => 256,
        (1, byte) => u32::from(byte),
        _ => 257,
    }
}

/// # Safety
/// For values through 256, the caller must lend two writable bytes for the call.
#[no_mangle]
pub unsafe extern "C" fn encode_option(value: u32, out: *mut u8) -> u32 {
    let (tag, payload) = match value {
        0..=255 => (1, value as u8),
        256 => (0, 0),
        _ => return 0,
    };
    unsafe {
        out.write(tag);
        out.add(1).write(payload);
    }
    2
}
