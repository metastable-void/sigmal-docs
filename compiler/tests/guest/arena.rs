// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Shared by the single-threaded Wasm and bare x86-64 test hosts.
use super::log;
use core::{
    alloc::{GlobalAlloc, Layout},
    cell::UnsafeCell,
    ptr,
};

const SIZE: usize = 8 << 20;
#[repr(align(4096))]
struct Heap([u8; SIZE]);
static mut HEAP: Heap = Heap([0; SIZE]);

// Each list holds freed blocks of one power-of-two size.
const CLASSES: usize = SIZE.ilog2() as usize + 1;
struct State {
    end: usize,
    live: usize,
    free: [*mut u8; CLASSES],
}

struct Arena(UnsafeCell<State>);
// The kernel runs on one CPU with interrupts disabled. The Wasm module
// has no shared memory or host imports. Neither host can reenter the
// allocator, so each method has exclusive access to State.
unsafe impl Sync for Arena {}
#[global_allocator]
static ARENA: Arena = Arena(UnsafeCell::new(State {
    end: SIZE,
    live: 0,
    free: [ptr::null_mut(); CLASSES],
}));

// A freed block holds the next pointer in its first word.
fn block_size(layout: Layout) -> usize {
    layout
        .size()
        .max(layout.align())
        .max(size_of::<*mut u8>())
        .next_power_of_two()
}

// DECISION(2026-12-21): Keep both allocator methods out of line. Why: inlining the free-list code at each call bloats the guest image.
unsafe impl GlobalAlloc for Arena {
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<Heap>() {
            log(b"unsupported alignment\n");
            return ptr::null_mut();
        }
        let state = unsafe { &mut *self.0.get() };
        let size = block_size(layout);
        let class = size.ilog2() as usize;
        if size > SIZE {
            return ptr::null_mut();
        }
        if state.free[class].is_null()
            && let Some(start) = state.end.checked_sub(size)
        {
            // A later allocation in this class may need stronger alignment.
            let align = size.min(align_of::<Heap>());
            state.end = start & !(align - 1);
            state.live += 1;
            return unsafe { (&raw mut HEAP.0).cast::<u8>().add(state.end) };
        }

        // Once fresh space runs out, split the smallest free block that fits.
        let Some(found) = (class..CLASSES).find(|&i| !state.free[i].is_null()) else {
            log(b"arena exhausted\n");
            return ptr::null_mut();
        };
        let block = state.free[found];
        state.free[found] = unsafe { block.cast::<*mut u8>().read() };
        for i in (class..found).rev() {
            // The search skipped only empty lists. Keep the upper half in each.
            let spare = unsafe { block.add(1 << i) };
            unsafe { spare.cast::<*mut u8>().write(ptr::null_mut()) };
            state.free[i] = spare;
        }
        state.live += 1;
        block
    }

    #[inline(never)]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let size = block_size(layout);
        let state = unsafe { &mut *self.0.get() };
        state.live -= 1;
        if state.live == 0 {
            // A new request can reuse the whole arena, including split blocks.
            state.end = SIZE;
            state.free.fill(ptr::null_mut());
            return;
        }
        let head = &mut state.free[size.ilog2() as usize];
        unsafe { block.cast::<*mut u8>().write(*head) };
        *head = block;
    }
}
