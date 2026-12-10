#![no_std]
#![crate_type = "lib"]

use core::ffi::c_void;

#[repr(C)]
struct Context {
    bias: u32,
    calls: u32,
}

/// # Safety
///
/// The caller lends an aligned, initialized C context for this invocation
/// and excludes overlapping accesses until the callback returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn map_with_context(byte: u8, context: *mut c_void) -> u32 {
    let state = unsafe { &mut *context.cast::<Context>() };
    state.calls = state.calls.wrapping_add(1);
    state.bias.wrapping_add(u32::from(byte))
}
