#![no_std]

extern crate alloc;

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

#[no_mangle]
pub extern "C" fn check_units() -> i32 {
    use levels::{Cause, Input, LookupFailure::Missing};

    let id = include_str!("level-identity.sigmal");
    let api = include_str!("level-api.sigmal");
    let client = include_str!("level-client.sigmal");
    let expected = include_str!(env!("SIGMAL_LEVEL_ORACLE"));

    // Only the producer changes. The last call must resolve all three keys again.
    for (i, source) in [Some(id), None, Some(".api.id"), Some("missing"), Some(id)]
        .into_iter()
        .enumerate()
    {
        let mut keys = ["std", "api", "id"].into_iter();
        let root = |key: &str| {
            assert_eq!(keys.next(), Some(key));
            match key {
                "std" => Ok(Input::Standard),
                "api" => Ok(Input::Source(api.as_bytes())),
                "id" => source.map(|s| Input::Source(s.as_bytes())).ok_or(Missing),
                _ => Err(Missing),
            }
        };
        let result = levels::read(root, client, false);
        assert!(keys.next().is_none());
        let ok = match (i, result) {
            (0 | 4, Ok(unit)) => unit.finite(None).unwrap() == expected,
            // The missing producer points at the second id in &{ id = .id; }.
            (1, Err(e)) => {
                e.cause
                    == Cause::Lookup {
                        key: "id".into(),
                        failure: Missing,
                    }
                    && e.unit.as_deref() == Some("api")
                    && e.range == (9..11)
            }
            (2, Err(e)) => {
                e.cause == Cause::Rejected && e.unit.as_deref() == Some("id") && e.range == (1..4)
            }
            (3, Err(e)) => {
                e.cause == Cause::Rejected && e.unit.as_deref() == Some("id") && e.range == (0..7)
            }
            _ => false,
        };
        if !ok {
            return 1 + i as i32;
        }
    }
    0
}

#[no_mangle]
pub extern "C" fn check_rows() {
    use alloc::vec::Vec;
    use core::cell::OnceCell;
    use levels::{Cause, Input, LookupFailure::*};

    let api = include_bytes!("level-api.sigmal");
    let id = concat!("\u{feff}", include_str!("level-identity.sigmal")).as_bytes();
    let client = include_str!("level-client.sigmal");
    let expected = include_str!(env!("SIGMAL_LEVEL_ORACLE"));
    let mut slot = [0; 5];

    let lookup = |key: &str, failure| Cause::Lookup {
        key: key.into(),
        failure,
    };
    let failed_api = (lookup("api", ProviderFailed), None, 49..52);
    let id_error = |failure| (lookup("id", failure), Some("api"), 9..11);
    let incomplete_bom = (Cause::Rejected, Some("id"), 0..2);
    // Each request checks the cause, the unit owning the span, and its byte range.
    for (width, api_status, producer, id_status, expected_error) in [
        (5, 0, Some(id), 0, None),
        (5, 4, Some(id), 0, Some(failed_api)),
        (5, 0, None, 0, Some(id_error(Missing))),
        (1, 0, Some(&id[..2]), 0, Some(incomplete_bom)),
        (1, 0, Some(&id[..2]), 4, Some(id_error(ProviderFailed))),
        (1, 0, Some(id), 4, Some(id_error(ProviderFailed))),
        (1, 0, Some(id), 0, None),
    ] {
        let wrapper = OnceCell::new();
        let original = OnceCell::new();
        let mut keys = ["std", "api", "id"].into_iter();
        let root = |key: &str| {
            assert_eq!(keys.next(), Some(key));
            let (cell, bytes, status) = match key {
                "std" => return Ok(Input::Standard),
                "api" => (&wrapper, api.as_slice(), api_status),
                "id" => (&original, producer.ok_or(Missing)?, id_status),
                _ => unreachable!(),
            };
            let mut copy = Vec::with_capacity(bytes.len());
            let rc = delivery::visit_attempt(&mut slot[..width], bytes, status, &mut |chunk| {
                copy.extend_from_slice(chunk);
                0
            });
            assert_eq!(copy, bytes);
            assert!(slot[..width].iter().all(|b| *b == 0xa5));
            if rc != 0 {
                return Err(ProviderFailed);
            }
            assert!(cell.set(copy).is_ok());
            Ok(Input::Source(cell.get().unwrap()))
        };
        let result = levels::read(root, client, false);
        assert_eq!(keys.next(), (api_status != 0).then_some("id"));
        if let Some(expected) = expected_error {
            let e = result.err().unwrap();
            assert_eq!((e.cause, e.unit.as_deref(), e.range), expected);
        } else {
            assert_eq!(result.unwrap().finite(None).unwrap(), expected);
        }
    }
}
