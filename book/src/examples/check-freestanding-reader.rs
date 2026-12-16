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
    fn check_identity_replay(
        input: *const u8,
        len: usize,
        bad: *const u8,
        bad_len: usize,
        pair: *const u8,
        pair_len: usize,
    ) -> i32;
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
pub extern "C" fn check_proof() {
    use sigmal_reader::replay::{check, Endpoint::*, Failure::*};

    let bad = include_str!("closed-identity.sigmal")
        .replace(") Unary.Zero =", ") (Unary.Next Unary.Zero) =");
    assert_eq!(check(SOURCE, Zero, 0), Err(Incomplete));
    assert_eq!(check(bad.as_bytes(), Zero, 1024), Err(IllTyped));
    assert_eq!(check(SOURCE, Successor, 1024), Err(WrongClaim));
    let pair = check(SOURCE, Zero, 1024).unwrap();
    let inline = include_str!("lambda-proof.sigmal");
    assert!(check(inline.as_bytes(), Zero, 1024).is_ok());
    let shifted = inline.replace("= x;", "= Unary.Next x;");
    assert_eq!(check(shifted.as_bytes(), Zero, 1024), Err(IllTyped));
    let quoted = include_str!("closed-identity.sigmal").replacen("Zero", r"`\u{5a}ero`", 1);
    assert_eq!(check(quoted.as_bytes(), Zero, 1024).unwrap(), pair);
    assert_eq!(
        pair.as_bytes().strip_prefix(ORACLE).unwrap(),
        b"(App (App (App (var 1) (var 4)) (var 3)) (var 3))"
    );
    assert_eq!(
        unsafe {
            check_identity_replay(
                SOURCE.as_ptr(),
                SOURCE.len(),
                bad.as_ptr(),
                bad.len(),
                pair.as_ptr(),
                pair.len(),
            )
        },
        0
    );
}

fn check_call(source: &str) {
    let reading = sigmal_reader::read(source.as_bytes()).unwrap();
    assert_eq!(
        unsafe {
            check_identity_reader(
                source.as_ptr(),
                source.len(),
                reading.as_ptr(),
                reading.len(),
            )
        },
        0
    );
}

#[no_mangle]
pub extern "C" fn check_calls() {
    let qualified = include_str!("qualified-constructors.sigmal");
    check_call(qualified);
    check_call(include_str!("computed-receiver.sigmal"));
    check_call(include_str!("projected-constructors.sigmal"));
    let indexed = qualified.replace("J.Mark z", "(J z).Mark");
    let error = sigmal_reader::read(indexed.as_bytes()).unwrap_err();
    assert_eq!(&indexed[error.range], "Mark");
}

#[no_mangle]
pub extern "C" fn check_records() {
    for source in [
        include_str!("record-factory.sigmal"),
        include_str!("record-inference.sigmal"),
        include_str!("nested-factory.sigmal"),
        include_str!("empty-record.sigmal"),
        include_str!("inline-factory.sigmal"),
        include_str!("return-factory.sigmal"),
        include_str!("nested-initializer.sigmal"),
        include_str!("forward-initializer.sigmal"),
    ] {
        check_call(source);
    }
}

#[no_mangle]
pub extern "C" fn check_levels() {
    use sigmal_reader::replay::{check, Endpoint::Zero, Failure::*};

    let mixed = include_bytes!("ordered-family.sigmal");
    let reading = sigmal_reader::read(mixed).unwrap();
    assert_eq!(reading.matches("(define ").count(), 2);
    assert_eq!(reading.matches("(Let ").count(), 1);
    assert_eq!(check(mixed, Zero, 1024), Err(Declarations));

    let (binding, _) = include_str!("wide-universe.sigmal")
        .split_once(';')
        .unwrap();
    let unit = include_str!("closed-identity.sigmal")
        .replace("proof :", &alloc::format!("{binding}; proof :"));
    let run = |s: &str| check(s.as_bytes(), Zero, 1024);
    assert!(run(&unit).is_ok());
    assert_eq!(
        run(&unit.replace("18446744073709551616", "0")),
        Err(IllTyped)
    );
    assert_eq!(
        run(&unit.replace("18446744073709551616", "1e640")),
        Err(FixtureLimit)
    );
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

#[no_mangle]
pub extern "C" fn check_resume() {
    use alloc::vec::Vec;
    use levels::{Cause, Input, LookupFailure::*};

    let pinned = b"&{ id = .id; }\n";
    let selected = include_bytes!("level-api.sigmal");
    let live = b"&{ id = .xy; }\n";
    let client = include_str!("level-client.sigmal");
    let mut slot = [0; 3];

    // Interrupt the offer between the two letters of the dependency name.
    for (first, second, dependency) in [
        (selected, live, "iy"),
        (live, selected, "xd"),
        (selected, selected, "id"),
    ] {
        let mut bytes = Vec::new();
        let mut copy = |chunk: &[u8]| {
            bytes.extend_from_slice(chunk);
            0
        };
        assert_eq!(
            delivery::visit_attempt(&mut slot, &first[..10], 4, &mut copy),
            4
        );
        let status = delivery::visit_attempt(&mut slot, &second[10..], 0, &mut copy);
        assert_eq!(slot, [0xa5; 3]);
        assert_eq!(bytes.len(), pinned.len());

        // The host has no more retries. Offer only the revision this request selected.
        let read = |pin: &[u8], next: Option<&str>| {
            let mut keys = ["std", "api"].into_iter().chain(next);
            let result = levels::read(
                |key| {
                    assert_eq!(keys.next(), Some(key));
                    match key {
                        "std" => Ok(Input::Standard),
                        "api" if status == 0 && bytes == pin => Ok(Input::Source(&bytes)),
                        "api" => Err(ProviderFailed),
                        "id" => Ok(Input::Source(include_bytes!("level-identity.sigmal"))),
                        _ => Err(Missing),
                    }
                },
                client,
                false,
            );
            assert_eq!(keys.next(), None);
            result
        };

        let result = read(pinned, (dependency == "id").then_some("id"));
        if dependency == "id" {
            assert_eq!(
                result.unwrap().finite(None).unwrap(),
                include_str!(env!("SIGMAL_LEVEL_ORACLE"))
            );
        } else {
            let lookup = |key: &str, failure| Cause::Lookup {
                key: key.into(),
                failure,
            };
            let e = result.err().unwrap();
            assert_eq!(e.cause, lookup("api", ProviderFailed));
            assert_eq!((e.unit, e.range), (None, 49..52));

            // A separate request selects these exact bytes. The reader now follows the name.
            let mut control = *pinned;
            control[9..11].copy_from_slice(dependency.as_bytes());
            let e = read(&control, Some(dependency)).err().unwrap();
            assert_eq!(e.cause, lookup(dependency, Missing));
            assert_eq!((e.unit.as_deref(), e.range), (Some("api"), 9..11));
        }
    }
}
