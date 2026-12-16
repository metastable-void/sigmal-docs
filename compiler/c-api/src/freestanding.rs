// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use core::alloc::{GlobalAlloc, Layout};

unsafe extern "C" {
    fn sigmal_alloc(size: usize, alignment: usize) -> *mut u8;
    fn sigmal_free(ptr: *mut u8, size: usize, alignment: usize);
    fn sigmal_abort() -> !;
}

#[global_allocator]
static HEAP: Host = Host;
struct Host;

// The freestanding C host provides the allocation contract in sigmal.h.
unsafe impl GlobalAlloc for Host {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { sigmal_alloc(layout.size(), layout.align()) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { sigmal_free(ptr, layout.size(), layout.align()) }
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { sigmal_abort() }
}
