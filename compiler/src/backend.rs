// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use crate::{Artifact, Diagnostic, ErrorKind, Target, backend_error, validate_export};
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

type Receive = unsafe extern "C" fn(*mut c_void, *const u8, usize) -> bool;
type Allocate = unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut u8;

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
        allocate: Allocate,
    ) -> bool;
}

pub(crate) fn object(ir: &str, target: Target) -> Result<Vec<u8>, String> {
    let output = run_backend(|context| {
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
    })?;
    if output.reply.is_empty() {
        return Err("backend returned no object".into());
    }
    Ok(output.reply)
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
    unsafe { Artifact::link_objects(target, export, inputs) }.map(Artifact::into_vec)
}

impl Artifact {
    /// Link saved objects and keep the buffer LLD wrote.
    ///
    /// # Safety
    /// All objects must come from trusted toolchains, as for [`link_objects`].
    pub unsafe fn link_objects(
        target: Target,
        export: &str,
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Self> {
        unsafe { link(target, export, inputs, false) }
    }
}

// The input trust requirement is the same as for link_objects.
pub(crate) unsafe fn link(
    target: Target,
    export: &str,
    inputs: &[LinkInput<'_>],
    byte_fold: bool,
) -> crate::Result<Artifact> {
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
            allocate,
        )
    })
    .map_err(|message| Diagnostic {
        unit: inputs.get(failed).map(|input| input.key.into()),
        ..backend_error(message)
    })
}

#[derive(Default)]
struct Output {
    image: Artifact,
    reply: Vec<u8>,
    reply_failed: bool,
}

fn run_backend(run: impl FnOnce(*mut c_void) -> bool) -> Result<Output, String> {
    let mut output = Output::default();
    let success = run((&raw mut output).cast());
    if output.reply_failed {
        return Err("cannot allocate backend reply".into());
    }
    if success {
        return Ok(output);
    }
    drop(output.image);
    if output.reply.is_empty() {
        Err("backend returned no diagnostic".into())
    } else {
        Err(String::from_utf8_lossy(&output.reply).into_owned())
    }
}

fn collect(run: impl FnOnce(*mut c_void) -> bool) -> Result<Artifact, String> {
    let output = run_backend(run)?;
    if output.image.as_bytes().is_empty() || !output.reply.is_empty() {
        return Err("backend returned no complete link image".into());
    }
    Ok(output.image)
}

// A byte vector may start at an odd address. Lend LLD an aligned range
// inside it and retain the original base for the allocator.
unsafe extern "C" fn allocate(context: *mut c_void, size: usize, align: usize) -> *mut u8 {
    let image = unsafe { &mut (*context.cast::<Output>()).image };
    if !image.storage.is_empty() || size == 0 || !align.is_power_of_two() {
        return core::ptr::null_mut();
    }
    let Some(capacity) = size.checked_add(align - 1) else {
        return core::ptr::null_mut();
    };
    if image.storage.try_reserve_exact(capacity).is_err() {
        return core::ptr::null_mut();
    }
    image.start = image.storage.as_ptr().addr().wrapping_neg() & (align - 1);
    // Zero padding as well as section contents before exposing the buffer.
    image.storage.resize(image.start + size, 0);
    unsafe { image.storage.as_mut_ptr().add(image.start) }
}

unsafe extern "C" fn receive(context: *mut c_void, data: *const u8, size: usize) -> bool {
    // LLVM lends its object until return. Keep any diagnostic separate
    // from an image LLD may already have started writing.
    let output = context.cast::<Output>();
    let bytes = unsafe { &mut (*output).reply };
    bytes.clear();
    if size == 0 {
        return false;
    }
    if bytes.try_reserve_exact(size).is_err() {
        unsafe { (*output).reply_failed = true };
        return false;
    }
    bytes.extend_from_slice(unsafe { slice::from_raw_parts(data, size) });
    true
}

// A successful link must leave the allocation lent to LLD in the returned
// artifact. A callback that copies a finished image would fail this test.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compiler;

    unsafe extern "C" fn no_buffer(_: *mut c_void, _: usize, _: usize) -> *mut u8 {
        core::ptr::null_mut()
    }

    unsafe extern "C" fn no_copy(_: *mut c_void, _: *const u8, _: usize) -> bool {
        false
    }

    #[test]
    fn an_incomplete_link_cannot_publish_its_image() {
        let wrong_kind = collect(|ctx| unsafe { receive(ctx, b"x".as_ptr(), 1) });
        assert_eq!(
            wrong_kind.unwrap_err(),
            "backend returned no complete link image"
        );
        let error = collect(|ctx| unsafe {
            for (n, align) in [(0, 1), (1, 0), (1, 3), (usize::MAX, 2)] {
                assert!(allocate(ctx, n, align).is_null());
            }
            let p = allocate(ctx, 16, 64);
            assert!(!p.is_null());
            assert_eq!(p.addr() % 64, 0);
            assert_eq!(slice::from_raw_parts(p, 16), [0; 16]);
            p.write(42);
            assert!(allocate(ctx, 16, 64).is_null());
            assert!(receive(ctx, b"failed".as_ptr(), 6));
            assert_eq!(p.read(), 42);
            false
        })
        .unwrap_err();
        assert_eq!(error, "failed");
    }

    #[test]
    fn link_in_place_after_refusing_the_first_output_buffer() {
        let unit = Compiler::new().check(b"x : .machine.U32 = 42; x").unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            let object = unit.object("answer", 0, target).unwrap();
            let input = ObjectBuffer {
                data: object.as_ptr(),
                size: object.len(),
            };
            let link = |context, receive, allocate| {
                let mut failed = 1;
                unsafe {
                    sigmal_link_objects(
                        target == Target::Wasm32,
                        false,
                        &input,
                        1,
                        b"answer".as_ptr(),
                        6,
                        &mut failed,
                        context,
                        receive,
                        allocate,
                    )
                }
            };
            let error =
                collect(|ctx| link(ctx, receive as Receive, no_buffer as Allocate)).unwrap_err();
            assert!(error.contains("cannot allocate link output"), "{error}");

            let mut address = core::ptr::null();
            let artifact = collect(|ctx| {
                let ok = link(ctx, no_copy, allocate);
                address = unsafe { &*ctx.cast::<Output>() }.image.as_bytes().as_ptr();
                ok
            })
            .unwrap();
            assert_eq!(artifact.as_bytes().as_ptr(), address);
            assert_eq!(artifact.as_bytes(), unit.link("answer", 0, target).unwrap());
        }
    }
}
