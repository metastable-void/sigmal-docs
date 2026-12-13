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
    use levels::Input;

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
                "std" => Some(Input::Standard),
                "api" => Some(Input::Source(api)),
                "id" => source.map(Input::Source),
                _ => None,
            }
        };
        let result = levels::read(root, client, false);
        assert!(keys.next().is_none());
        let ok = match (i, result) {
            (0 | 4, Ok(unit)) => unit.finite(None).unwrap() == expected,
            // The missing producer points at the second id in &{ id = .id; }.
            (1, Err(e)) => e.unit.as_deref() == Some("api") && e.range == (9..11),
            (2, Err(e)) => e.unit.as_deref() == Some("id") && e.range == (1..4),
            (3, Err(e)) => e.unit.as_deref() == Some("id") && e.range == (0..7),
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
    use alloc::{string::String, vec::Vec};
    use core::cell::OnceCell;
    use levels::Input;

    #[derive(Debug, PartialEq)]
    enum Failure {
        Missing,
        Provider,
        Encoding,
    }
    use Failure::*;

    let api = include_bytes!("level-api.sigmal");
    let id = concat!("\u{feff}", include_str!("level-identity.sigmal")).as_bytes();
    let client = include_str!("level-client.sigmal");
    let expected = include_str!(env!("SIGMAL_LEVEL_ORACLE"));
    let mut slot = [0; 5];

    // The provider can fail after delivering every byte. One-byte chunks split the BOM.
    for (width, api_status, producer, id_status, expected_failure) in [
        (5, 0, Some(id), 0, None),
        (5, 4, Some(id), 0, Some(("api", Provider))),
        (5, 0, None, 0, Some(("id", Missing))),
        (1, 0, Some(&id[..2]), 0, Some(("id", Encoding))),
        (1, 0, Some(id), 4, Some(("id", Provider))),
        (1, 0, Some(id), 0, None),
    ] {
        let wrapper = OnceCell::new();
        let original = OnceCell::new();
        let mut failure = None;
        let mut keys = ["std", "api", "id"].into_iter();
        let root = |key: &str| {
            assert_eq!(keys.next(), Some(key));
            let (name, cell, row, status) = match key {
                "std" => return Some(Input::Standard),
                "api" => ("api", &wrapper, Some(api.as_slice()), api_status),
                "id" => ("id", &original, producer, id_status),
                _ => unreachable!(),
            };
            let result = row.ok_or(Missing).and_then(|bytes| {
                let mut copy = Vec::with_capacity(bytes.len());
                let rc = delivery::visit_attempt(&mut slot[..width], bytes, status, &mut |chunk| {
                    copy.extend_from_slice(chunk);
                    0
                });
                assert_eq!(copy, bytes);
                assert!(slot[..width].iter().all(|b| *b == 0xa5));
                if rc != 0 {
                    return Err(Provider);
                }
                String::from_utf8(copy).map_err(|_| Encoding)
            });
            match result {
                Ok(text) => {
                    assert!(cell.set(text).is_ok());
                    Some(Input::Source(cell.get().unwrap()))
                }
                Err(e) => {
                    failure = Some((name, e));
                    None
                }
            }
        };
        let result = levels::read(root, client, false);
        assert_eq!(keys.next(), (api_status != 0).then_some("id"));
        assert_eq!(failure, expected_failure);
        if failure.is_some() {
            assert!(result.is_err());
        } else {
            assert_eq!(result.unwrap().finite(None).unwrap(), expected);
        }
    }
}
