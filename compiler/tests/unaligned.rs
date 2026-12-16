// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![cfg(feature = "llvm")]

use sigmal::{Compiler, Target};
use std::alloc::{GlobalAlloc, Layout, System};

// A byte vector is entitled to alignment one. Return an odd address every
// time to exercise the linker on a host with that allocation policy.
struct Odd;

fn padded(layout: Layout) -> Option<Layout> {
    Layout::from_size_align(layout.size().checked_add(1)?, 2).ok()
}

unsafe impl GlobalAlloc for Odd {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() != 1 {
            return unsafe { System.alloc(layout) };
        }
        let Some(inner) = padded(layout) else {
            return std::ptr::null_mut();
        };
        let p = unsafe { System.alloc(inner) };
        if p.is_null() { p } else { unsafe { p.add(1) } }
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if layout.align() == 1 {
            // The corresponding allocation already validated this layout.
            unsafe { System.dealloc(p.sub(1), padded(layout).unwrap_unchecked()) }
        } else {
            unsafe { System.dealloc(p, layout) }
        }
    }
}

#[global_allocator]
static ALLOCATOR: Odd = Odd;

#[test]
fn link_with_byte_aligned_storage() {
    let unit = Compiler::new()
        .check(b"answer : .machine.U32 = 42; answer")
        .unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        let owner = unit.link_artifact("answer", 0, target).unwrap();
        let image = unit.link("answer", 0, target).unwrap();
        let magic = if target == Target::Wasm32 {
            b"\0asm"
        } else {
            b"\x7fELF"
        };
        assert!(owner.as_bytes().starts_with(magic));
        assert_eq!(owner.as_bytes().as_ptr().addr() % 2, 0);
        assert_eq!(owner.as_bytes(), image);
        assert_eq!(owner.into_vec(), image);
        assert_eq!(image.as_ptr().addr() % 2, 1);
    }
}
