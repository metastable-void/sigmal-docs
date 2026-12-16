// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use crate::{Diagnostic, ErrorKind, Target, backend_error, validate_export};
use alloc::{string::String, vec::Vec};
use core::{ffi::c_void, slice};

/// An ordered link input. A missing key and a present zero-byte object differ.
#[derive(Clone, Copy, Debug)]
pub struct LinkInput<'a> {
    pub key: &'a str,
    pub bytes: Option<&'a [u8]>,
}

#[repr(C)]
struct ObjectBuffer {
    data: *const u8,
    size: usize,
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

    fn sigmal_link_objects(
        wasm: bool,
        byte_fold: bool,
        objects: *const ObjectBuffer,
        count: usize,
        export: *const u8,
        export_length: usize,
        failed: *mut usize,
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

/// Link the entry object and its dependencies from a single snapshot.
/// The first input must define the exported function.
///
/// # Safety
/// Use inputs from trusted toolchains only. LLVM and LLD parse native object
/// formats in process. Their format checks do not make arbitrary bytes safe.
pub unsafe fn link_objects(
    target: Target,
    export: &str,
    inputs: &[LinkInput<'_>],
) -> crate::Result<Vec<u8>> {
    unsafe { link(target, export, inputs, false) }
}

// The input trust requirement is the same as for link_objects.
pub(crate) unsafe fn link(
    target: Target,
    export: &str,
    inputs: &[LinkInput<'_>],
    byte_fold: bool,
) -> crate::Result<Vec<u8>> {
    validate_export(export, 0)?;
    if inputs.is_empty() {
        return Err(Diagnostic::unsupported("missing entry object in link plan"));
    }
    let mut objects = Vec::with_capacity(inputs.len());
    for input in inputs {
        let bytes = input.bytes.ok_or_else(|| Diagnostic {
            kind: ErrorKind::InputMissing,
            unit: Some(input.key.into()),
            ..Diagnostic::new(0..0, "required object is missing")
        })?;
        objects.push(ObjectBuffer {
            data: bytes.as_ptr(),
            size: bytes.len(),
        });
    }
    let mut failed = inputs.len();
    // All names and buffers live until this synchronous call returns.
    collect(|context| unsafe {
        sigmal_link_objects(
            target == Target::Wasm32,
            byte_fold,
            objects.as_ptr(),
            objects.len(),
            export.as_ptr(),
            export.len(),
            &mut failed,
            context,
            receive,
        )
    })
    .map_err(|message| Diagnostic {
        unit: inputs.get(failed).map(|input| input.key.into()),
        ..backend_error(message)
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
