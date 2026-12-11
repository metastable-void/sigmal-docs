#![no_std]

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::mem::align_of;
use core::ptr;
use core::sync::atomic::{AtomicUsize, Ordering};

const CAPACITY: usize = 256 * 1024;

#[repr(C, align(4096))]
struct Arena {
    bytes: UnsafeCell<[u8; CAPACITY]>,
    remaining: AtomicUsize,
}

// The cursor reserves disjoint ranges. The test never reuses a range.
unsafe impl Sync for Arena {}

unsafe impl GlobalAlloc for Arena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<Arena>() {
            return ptr::null_mut();
        }
        let mut free = self.remaining.load(Ordering::Relaxed);
        loop {
            let Some(start) = free.checked_sub(layout.size()) else {
                return ptr::null_mut();
            };
            let offset = start & !(layout.align() - 1);
            match self.remaining.compare_exchange_weak(
                free,
                offset,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    // The first field starts at the aligned arena address.
                    return unsafe { self.bytes.get().cast::<u8>().add(offset) };
                }
                Err(available) => free = available,
            }
        }
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
static HEAP: Arena = Arena {
    bytes: UnsafeCell::new([0; CAPACITY]),
    remaining: AtomicUsize::new(CAPACITY),
};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

extern "C" {
    fn check_identity_reader(input: *const u8, len: usize, term: *const u8, term_len: usize)
        -> i32;
}

const SOURCE: &[u8] = include_bytes!("closed-identity.sigmal");
const ORACLE: &[u8] = include_bytes!(env!("SIGMAL_READER_ORACLE"));

#[no_mangle]
pub extern "C" fn check_reader(api: u32, change: u32) -> i32 {
    let mut input = SOURCE.to_vec();
    // The hosted command appends one line ending to its returned term.
    let mut expected = ORACLE.strip_suffix(b"\n").unwrap().to_vec();
    match change {
        0 => {}
        1 => input[0] ^= 0x80,
        2 => expected[0] ^= 1,
        _ => return -1,
    }
    match api {
        0 => match sigmal_reader::read(&input) {
            Ok(term) => i32::from(term.as_bytes() != expected),
            Err(e) if e.range == (0..1) && e.message == "invalid UTF-8" => 2,
            Err(_) => -1,
        },
        // Both buffers stay live for the entire synchronous C test.
        1 => unsafe {
            check_identity_reader(
                input.as_ptr(),
                input.len(),
                expected.as_ptr(),
                expected.len(),
            )
        },
        _ => -1,
    }
}
