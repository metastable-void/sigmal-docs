// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Boot the compiler front end without a C or C++ runtime.
#![no_std]
#![no_main]
mod input;

use core::{
    alloc::{GlobalAlloc, Layout},
    arch::{asm, global_asm},
    cell::UnsafeCell,
    panic::PanicInfo,
    ptr,
};
use sigmal::Compiler;

// Use the application stack from boot.S. Any system call fails the test.
global_asm!(
    include_str!("../../native/boot.S"),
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

// Each list holds freed blocks of one power-of-two size.
const CLASSES: usize = SIZE.ilog2() as usize + 1;
struct State {
    end: usize,
    free: [*mut u8; CLASSES],
}

struct Arena(UnsafeCell<State>);
// Only the boot CPU runs. Interrupts stay disabled and neither allocator
// method makes an allocating call, so each has exclusive access to State.
unsafe impl Sync for Arena {}
#[global_allocator]
static ARENA: Arena = Arena(UnsafeCell::new(State {
    end: SIZE,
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

unsafe impl GlobalAlloc for Arena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.align() > align_of::<Heap>() {
            log(b"unsupported alignment\n");
            return ptr::null_mut();
        }
        let state = unsafe { &mut *self.0.get() };
        let size = block_size(layout);
        let Some(head) = state.free.get_mut(size.ilog2() as usize) else {
            return ptr::null_mut();
        };
        let block = *head;
        if !block.is_null() {
            *head = unsafe { block.cast::<*mut u8>().read() };
            return block;
        }
        // A later allocation in this class may need stronger alignment.
        let align = size.min(align_of::<Heap>());
        let Some(start) = state.end.checked_sub(size) else {
            log(b"arena exhausted\n");
            return ptr::null_mut();
        };
        state.end = start & !(align - 1);
        unsafe { (&raw mut HEAP.0).cast::<u8>().add(state.end) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let size = block_size(layout);
        let state = unsafe { &mut *self.0.get() };
        let head = &mut state.free[size.ilog2() as usize];
        unsafe { block.cast::<*mut u8>().write(*head) };
        *head = block;
    }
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
    if input::run() {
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
