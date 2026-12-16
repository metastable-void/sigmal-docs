// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use alloc::{string::String, vec::Vec};
use core::{ffi::c_void, slice};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    Wasm32,
    X86_64,
}

type Receive = unsafe extern "C" fn(*mut c_void, *const u8, usize);

unsafe extern "C" {
    fn sigmal_emit_object(
        wasm: bool,
        ir: *const u8,
        length: usize,
        context: *mut c_void,
        receive: Receive,
    ) -> bool;

    fn sigmal_link_object(
        wasm: bool,
        object: *const u8,
        length: usize,
        export: *const u8,
        export_length: usize,
        context: *mut c_void,
        receive: Receive,
    ) -> bool;
}

pub(crate) fn object(ir: &str, target: Target) -> Result<Vec<u8>, String> {
    collect(|context| {
        // Both input and receiver live until the synchronous call returns.
        unsafe {
            sigmal_emit_object(
                target == Target::Wasm32,
                ir.as_ptr(),
                ir.len(),
                context,
                receive,
            )
        }
    })
}

pub(crate) fn link(object: &[u8], target: Target, export: &str) -> Result<Vec<u8>, String> {
    collect(|context| {
        // Both inputs and the receiver live until the synchronous call returns.
        unsafe {
            sigmal_link_object(
                target == Target::Wasm32,
                object.as_ptr(),
                object.len(),
                export.as_ptr(),
                export.len(),
                context,
                receive,
            )
        }
    })
}

fn collect(run: impl FnOnce(*mut c_void) -> bool) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::<u8>::new();
    if run((&mut bytes as *mut Vec<u8>).cast()) {
        Ok(bytes)
    } else {
        Err(String::from_utf8_lossy(&bytes).into_owned())
    }
}

unsafe extern "C" fn receive(context: *mut c_void, data: *const u8, size: usize) {
    // The adapter passes a temporary byte slice and the Vec borrowed by collect.
    let bytes = unsafe { &mut *context.cast::<Vec<u8>>() };
    if size != 0 {
        bytes.extend_from_slice(unsafe { slice::from_raw_parts(data, size) });
    }
}
