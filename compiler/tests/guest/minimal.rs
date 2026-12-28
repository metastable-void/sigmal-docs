// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Boot the compiler front end without a C or C++ runtime.
#![no_std]
#![no_main]
mod arena;
mod input;

use core::{
    arch::{asm, global_asm},
    panic::PanicInfo,
};
use sigmal::Compiler;

// Use the application stack from boot.S. Any system call fails the test.
global_asm!(
    include_str!("../../native/boot.S"),
    ".set guest_mib, 16",
    include_str!("handoff.S"),
    ".text",
    "start_runtime:",
    "mov $app_top, %rsp",
    "call run",
    "ud2",
    options(att_syntax)
);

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
    // The second check needs the large buffers that the first one split.
    for _ in 0..2 {
        let source = "_ = \"abcdefghijklmnopqrstuvwxyzABCD\";\n".repeat(8192);
        Compiler::new().check(source.as_bytes()).unwrap();
    }
    log(b"Checked 8192 bindings twice\n");
    assert_eq!(
        Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-reverse.sigmal"
            ))
            .unwrap()
            .eval_program(&[7, 1, 9])
            .unwrap()
            .unwrap(),
        [9, 1, 7]
    );
    log(b"Evaluated byte reversal\n");
    assert_eq!(
        Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-word-argument.sigmal"
            ))
            .unwrap()
            .eval_program_with_words(&[7, 1, 9], &[1])
            .unwrap()
            .unwrap(),
        [8, 2, 10]
    );
    log(b"Evaluated caller word\n");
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
