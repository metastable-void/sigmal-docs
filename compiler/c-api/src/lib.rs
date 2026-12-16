// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![cfg_attr(target_os = "none", no_std)]

extern crate alloc;
#[cfg(target_os = "none")]
mod freestanding;

use alloc::{borrow::ToOwned, string::String, vec::Vec};
use core::{ffi::c_void, mem, slice, str};
#[cfg(not(target_os = "none"))]
use std::panic::{AssertUnwindSafe, catch_unwind};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Bytes {
    ptr: *const u8,
    len: usize,
}
#[repr(C)]
pub struct Unit {
    name: Bytes,
    source: Bytes,
}
type Receiver = unsafe extern "C" fn(*mut c_void, i32, Bytes, Bytes, Bytes, usize, usize);
fn bytes(s: &[u8]) -> Bytes {
    Bytes {
        ptr: if s.is_empty() {
            core::ptr::null()
        } else {
            s.as_ptr()
        },
        len: s.len(),
    }
}
unsafe fn read<'a>(b: Bytes) -> Result<&'a [u8], &'static str> {
    if b.len == 0 {
        return Ok(&[]);
    }
    if b.ptr.is_null() || b.len > isize::MAX as usize {
        return Err("invalid byte range");
    }
    Ok(unsafe { slice::from_raw_parts(b.ptr, b.len) })
}
type Failure = (i32, String, Option<String>, usize, usize);

unsafe fn run(
    source: Bytes,
    units: *const Unit,
    count: usize,
    operation: i32,
    export: Bytes,
    arity: usize,
    target: i32,
) -> Result<Vec<u8>, Failure> {
    let invalid = |s: &str| (5, s.to_owned(), None, 0, 0);
    if !matches!(operation, 0..=3) || (matches!(operation, 2 | 3) && !matches!(target, 0 | 1)) {
        return Err(invalid("invalid operation or target"));
    }
    let source = unsafe { read(source) }.map_err(invalid)?;
    let units = if count == 0 {
        &[]
    } else {
        if units.is_null()
            || !(units as usize).is_multiple_of(mem::align_of::<Unit>())
            || count > isize::MAX as usize / mem::size_of::<Unit>()
        {
            return Err(invalid("invalid unit table"));
        }
        unsafe { slice::from_raw_parts(units, count) }
    };
    let mut compiler = sigmal::Compiler::new();
    let diag = |d: sigmal::Diagnostic| {
        (
            match d.kind {
                sigmal::ErrorKind::Invalid => 1,
                sigmal::ErrorKind::Limit => 2,
                sigmal::ErrorKind::InputMissing => 3,
                sigmal::ErrorKind::Unsupported | sigmal::ErrorKind::Backend => 5,
            },
            d.message,
            d.unit,
            d.span.start,
            d.span.end,
        )
    };
    let export = if operation == 0 {
        ""
    } else {
        let name = str::from_utf8(unsafe { read(export) }.map_err(invalid)?)
            .map_err(|_| invalid("invalid export name"))?;
        sigmal::validate_export(name, arity).map_err(diag)?;
        name
    };
    for unit in units {
        let name = str::from_utf8(unsafe { read(unit.name) }.map_err(invalid)?)
            .map_err(|_| invalid("invalid unit name"))?;
        compiler
            .add_unit(name, unsafe { read(unit.source) }.map_err(invalid)?)
            .map_err(|d| match d.kind {
                sigmal::ErrorKind::Invalid => (5, d.message, d.unit, 0, 0),
                _ => diag(d),
            })?;
    }
    let checked = compiler.check(source).map_err(diag)?;
    if operation == 0 {
        return Ok(Vec::new());
    }
    if operation == 1 {
        return checked
            .llvm_ir(export, arity)
            .map(String::into_bytes)
            .map_err(diag);
    }
    #[cfg(not(feature = "llvm"))]
    {
        Err(invalid("this output requires the llvm feature"))
    }
    #[cfg(feature = "llvm")]
    {
        let target = if target == 0 {
            sigmal::Target::Wasm32
        } else {
            sigmal::Target::X86_64
        };
        if operation == 2 {
            checked.object(export, arity, target).map_err(diag)
        } else {
            checked.link(export, arity, target).map_err(diag)
        }
    }
}
/// Runs one synchronous request.
///
/// # Safety
/// All ranges and the unit table must meet the requirements in sigmal.h.
/// The callback and context must remain valid until this function returns.
/// The callback must return normally and must not retain borrowed ranges.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_compile(
    source: Bytes,
    units: *const Unit,
    count: usize,
    operation: i32,
    export: Bytes,
    arity: usize,
    target: i32,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let Some(receiver) = receiver else { return 5 };
    let request = || unsafe { run(source, units, count, operation, export, arity, target) };
    #[cfg(target_os = "none")]
    let result = request();
    #[cfg(not(target_os = "none"))]
    let result = catch_unwind(AssertUnwindSafe(request))
        .unwrap_or_else(|_| Err((5, "compiler panic".into(), None, 0, 0)));
    match result {
        Ok(output) => {
            unsafe { receiver(ctx, 0, bytes(&output), bytes(&[]), bytes(&[]), 0, 0) };
            0
        }
        Err((status, message, unit, start, end)) => {
            unsafe {
                receiver(
                    ctx,
                    status,
                    bytes(&[]),
                    bytes(message.as_bytes()),
                    bytes(unit.as_deref().unwrap_or("").as_bytes()),
                    start,
                    end,
                )
            };
            status
        }
    }
}
