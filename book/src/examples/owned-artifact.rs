#![no_std]

use core::cell::Cell;
use core::ffi::{c_int, c_void};
use core::marker::PhantomData;
use core::ptr::{self, NonNull};
use core::slice;

#[repr(C)]
#[derive(Clone, Copy)]
struct Slots {
    available: usize,
}

unsafe extern "C" {
    fn fixture_take_answer(pool: *mut Slots, fail_probe: c_int, out: *mut *mut c_void) -> c_int;
    fn sigmal_artifact_view(artifact: *const c_void, length: *mut usize) -> *const u8;
    fn sigmal_artifact_release(artifact: *mut c_void);
}

struct Host {
    slots: Cell<Slots>,
}

impl Host {
    fn new() -> Self {
        Self {
            slots: Cell::new(Slots { available: 1 }),
        }
    }

    fn take(&self, fail_probe: bool) -> Option<Artifact<'_>> {
        let mut raw = ptr::null_mut();
        // The single-threaded adapter updates the slots through Cell. Its input
        // table lives inside this call. Only successful handles retain the pool.
        let status = unsafe {
            fixture_take_answer(self.slots.as_ptr(), c_int::from(fail_probe), &raw mut raw)
        };
        if status != 0 {
            return None;
        }
        Some(Artifact {
            raw: NonNull::new(raw)?,
            host: PhantomData,
        })
    }
}

pub struct Artifact<'host> {
    raw: NonNull<c_void>,
    host: PhantomData<&'host Host>,
}

impl Artifact<'_> {
    pub fn as_bytes(&self) -> &[u8] {
        let mut length = 0;
        // This owner holds the handle and calls the originating library.
        let data = unsafe { sigmal_artifact_view(self.raw.as_ptr(), &raw mut length) };
        if length == 0 {
            return &[];
        }
        // The hosted adapter uses one immutable allocation, readable until
        // release, whose length fits isize. The view borrows this owner.
        unsafe { slice::from_raw_parts(data, length) }
    }
}

impl Drop for Artifact<'_> {
    fn drop(&mut self) {
        // This move-only handle borrows the pool used by its release operation.
        unsafe { sigmal_artifact_release(self.raw.as_ptr()) }
    }
}

// The fixture calls this on its linking thread with a live, nonempty baseline.
#[unsafe(no_mangle)]
unsafe extern "C" fn check_owned_artifacts(expected: *const u8, size: usize) -> c_int {
    let expected = unsafe { slice::from_raw_parts(expected, size) };
    let a = Host::new();
    let b = Host::new();
    let Some(first) = a.take(false) else { return 1 };
    if first.as_bytes() != expected || a.take(false).is_some() || b.take(true).is_some() {
        return 2;
    }
    let Some(second) = b.take(false) else {
        return 3;
    };
    let view = second.as_bytes();
    let address = view.as_ptr();
    drop(first);
    if a.slots.get().available != 1 || b.slots.get().available != 0 {
        return 4;
    }
    let Some(retry) = a.take(false) else { return 5 };
    if retry.as_bytes() != expected || view != expected || second.as_bytes().as_ptr() != address {
        return 6;
    }
    drop(retry);
    drop(second);
    c_int::from(a.slots.get().available != 1 || b.slots.get().available != 1)
}
