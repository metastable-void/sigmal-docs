#![no_std]

use core::ffi::{c_int, c_void};
use core::slice;

type Visitor = unsafe extern "C" fn(*mut c_void, *const u8, usize) -> c_int;

unsafe extern "C" {
    fn read_fixture_row(
        slot: *mut u8,
        capacity: usize,
        row: *const u8,
        length: usize,
        context: *mut c_void,
        visit: Visitor,
    ) -> c_int;
}

unsafe extern "C" fn visit<F>(context: *mut c_void, data: *const u8, len: usize) -> c_int
where
    F: FnMut(&[u8]) -> c_int,
{
    // The provider passes back the live, exclusively borrowed closure.
    let consume = unsafe { &mut *context.cast::<F>() };
    let bytes = if len == 0 {
        &[]
    } else {
        // The C provider copied len bytes into the slot and leaves it intact
        // until this call returns. Its capacity came from a Rust slice.
        unsafe { slice::from_raw_parts(data, len) }
    };
    consume(bytes)
}

pub fn with_row<F>(slot: &mut [u8], row: &[u8], mut consume: F) -> c_int
where
    F: for<'row> FnMut(&'row [u8]) -> c_int,
{
    // The provider may call visit synchronously and retains no pointers.
    unsafe {
        read_fixture_row(
            slot.as_mut_ptr(),
            slot.len(),
            row.as_ptr(),
            row.len(),
            (&raw mut consume).cast(),
            visit::<F>,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::c_uint;

    #[repr(C)]
    struct Destination {
        bytes: *mut u8,
        capacity: usize,
        calls: c_uint,
        offered: usize,
    }

    unsafe extern "C" {
        fn receive_fixture_output(dest: *mut Destination, bytes: *const u8, len: usize) -> c_int;
        fn visit_fixture_input(
            slot: *mut u8,
            capacity: usize,
            row: *const u8,
            offered: usize,
            final_status: c_int,
            context: *mut c_void,
            visit: Visitor,
        ) -> c_int;
    }

    #[test]
    fn keep_the_copy_across_slot_reuse() {
        let mut slot = [0; 3];
        let mut saved = [0; 3];
        let mut dest = Destination {
            bytes: saved.as_mut_ptr(),
            capacity: saved.len(),
            calls: 0,
            offered: 0,
        };
        let status = with_row(&mut slot, &[17, 0, 42], |bytes| {
            // saved is separate from the live row and has dest.capacity slots.
            unsafe { receive_fixture_output(&raw mut dest, bytes.as_ptr(), bytes.len()) }
        });
        assert_eq!(status, 0);
        assert_eq!((dest.calls, dest.offered), (1, 3));
        assert_eq!(slot, [0xa5; 3]);
        assert_eq!(saved, [17, 0, 42]);

        dest.capacity = 2;
        let status = with_row(&mut slot, &[1, 2, 3], |bytes| unsafe {
            receive_fixture_output(&raw mut dest, bytes.as_ptr(), bytes.len())
        });
        assert_ne!(status, 0);
        assert_eq!((dest.calls, dest.offered), (2, 3));
        assert_eq!(slot, [0xa5; 3]);
        assert_eq!(saved, [17, 0, 42]);
    }

    #[test]
    fn empty_row_and_failed_offer() {
        let mut last_len = None;
        let mut calls = 0;
        let mut consume = |bytes: &[u8]| {
            last_len = Some(bytes.len());
            calls += 1;
            0
        };
        let mut slot = [7];
        assert_eq!(with_row(&mut slot, &[], &mut consume), 0);
        assert_ne!(with_row(&mut slot, &[1, 2], &mut consume), 0);
        assert_eq!(calls, 1);
        assert_eq!(last_len, Some(0));
        assert_eq!(slot, [7]);
    }

    fn visit_attempt<F>(slot: &mut [u8], bytes: &[u8], status: c_int, consume: &mut F) -> c_int
    where
        F: for<'row> FnMut(&'row [u8]) -> c_int,
    {
        // The C provider offers only the supplied bytes and returns status
        // after the last callback. It retains neither the slot nor the visitor.
        unsafe {
            visit_fixture_input(
                slot.as_mut_ptr(),
                slot.len(),
                bytes.as_ptr(),
                bytes.len(),
                status,
                (consume as *mut F).cast(),
                visit::<F>,
            )
        }
    }

    #[test]
    fn retry_a_source_read_inside_a_scalar() {
        let pinned = "\"µA\"".as_bytes();
        let live = "\"éB\"".as_bytes();

        for (first, retry, expected, matches_pin) in [
            (pinned, pinned, "\"µA\"", true),
            (pinned, live, "\"©B\"", false),
            (live, pinned, "\"õA\"", false),
        ] {
            let mut candidate = [0; 5];
            let mut used = 0;
            let mut slot = [0; 1];
            let mut save = |chunk: &[u8]| {
                if chunk.len() > candidate.len() - used {
                    return 1;
                }
                let end = used + chunk.len();
                candidate[used..end].copy_from_slice(chunk);
                used = end;
                0
            };

            assert_ne!(visit_attempt(&mut slot, &first[..2], 1, &mut save), 0);
            assert_eq!(visit_attempt(&mut slot, &retry[2..], 0, &mut save), 0);
            let source = &candidate[..used];
            assert_eq!(core::str::from_utf8(source), Ok(expected));
            assert_eq!(source == pinned, matches_pin);
            assert_eq!(slot, [0xa5]);
        }
    }
}
