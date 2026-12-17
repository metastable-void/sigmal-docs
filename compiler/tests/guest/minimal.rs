// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Boot the compiler front end without a C or C++ runtime.
#![no_std]
#![no_main]
mod input;

use core::{
    alloc::{GlobalAlloc, Layout},
    arch::{asm, global_asm},
    panic::PanicInfo,
    ptr,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
use sigmal::Compiler;

// Use the application stack from boot.S. Any system call fails the test.
global_asm!(
    include_str!("boot.S"),
    ".text",
    "start_runtime:",
    "mov $app_top, %rsp",
    "call run",
    "ud2",
    options(att_syntax)
);

const SIZE: usize = 8 << 20;
#[repr(align(4096))]
struct Heap([u8; SIZE]);
static mut HEAP: Heap = Heap([0; SIZE]);

struct Arena(AtomicUsize);
#[global_allocator]
static ARENA: Arena = Arena(AtomicUsize::new(SIZE));

// The guest exits after one test. Allocate down from the aligned end
// of HEAP and never reuse a byte while the compiler is running.
unsafe impl GlobalAlloc for Arena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<Heap>() {
            log(b"unsupported alignment\n");
            return ptr::null_mut();
        }
        let mask = !(layout.align() - 1);
        let mut end = self.0.load(Relaxed);
        while let Some(start) = end.checked_sub(layout.size()) {
            let aligned = start & mask;
            match self.0.compare_exchange_weak(end, aligned, Relaxed, Relaxed) {
                Ok(_) => return unsafe { (&raw mut HEAP.0).cast::<u8>().add(aligned) },
                Err(next) => end = next,
            }
        }
        log(b"arena exhausted\n");
        ptr::null_mut()
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

fn log(bytes: &[u8]) {
    write(0xe9, bytes);
}

fn write(port: u16, bytes: &[u8]) {
    for &byte in bytes {
        unsafe { asm!("out dx, al", in("dx") port, in("al") byte) };
    }
}

fn exit(code: u32) -> ! {
    unsafe {
        asm!("out dx, eax", "2: hlt", "jmp 2b", in("dx") 0xf4u16, in("eax") code, options(noreturn))
    }
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    log(b"kernel panic\n");
    exit(1)
}

#[unsafe(no_mangle)]
extern "C" fn host_call() -> ! {
    log(b"unexpected system call\n");
    exit(1)
}

#[unsafe(no_mangle)]
extern "C" fn run() -> ! {
    log(b"Sigmal bare Rust guest\n");
    if input::run(None) {
        exit(42);
    }
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "carry",
            include_bytes!("../../../book/src/examples/dependent-lengths.sigmal"),
        )
        .unwrap();
    let proof = compiler
        .check(b".carry")
        .unwrap()
        .into_proof_package()
        .unwrap();
    Compiler::new()
        .replay(
            &proof,
            include_bytes!("../../../book/src/examples/dependent-lengths-claim.sigmal"),
        )
        .unwrap();
    log(b"Vector proof replayed\n");
    compiler
        .add_unit(
            "sum",
            include_bytes!("../../../book/src/examples/dependent-lengths-client.sigmal"),
        )
        .unwrap();
    let ir = compiler.check(b".sum").unwrap().llvm_ir("sum", 2).unwrap();
    log(ir.as_bytes());
    let answer = compiler.check(b".sum 17 25").unwrap().as_u32().unwrap();
    assert_eq!(answer, 42);
    log(b"Payload sum is 42\n");
    exit(answer)
}
