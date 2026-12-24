// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A single-core test kernel. Boot and syscall entry live in boot.S.
#![no_std]
extern crate sigmal_c_api as _;
mod input;
mod native;
mod runtime;

use core::{
    arch::asm,
    ptr,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
};
use sigmal::{
    Compiler, Export, LinkInput, LinkOptions, Lookup, Operation, ProviderError, Scalar, Target,
    link_objects,
};

#[repr(C)]
struct Bytes {
    ptr: *const u8,
    len: usize,
}

unsafe extern "C" {
    fn posix_memalign(out: *mut *mut u8, align: usize, bytes: usize) -> i32;
    fn free(ptr: *mut u8);
    fn check_machine(target: i32, cases: *const Bytes) -> i32;
    fn check_reports(target: i32, source: Bytes, report: Bytes, image: Bytes) -> i32;
    fn check_log(target: i32, source: Bytes, image: Bytes, entry: *const u8) -> i32;
    #[cfg(feature = "llvm-uefi")]
    fn check_uefi(source: Bytes, image: Bytes, console: i32) -> i32;
    fn check_scalar(target: i32, cases: *const Bytes, entry: *const u8) -> i32;
    fn check_transfer(target: i32, cases: *const Bytes) -> i32;
    fn check_checksum(target: i32, cases: *const Bytes) -> i32;
    fn check_external(target: i32, cases: *const Bytes, refuse: extern "C" fn()) -> i32;
    fn check_object_failure(target: i32, source: *const Bytes) -> i32;
    fn check_handle_failure() -> i32;
    fn check_producer(
        source: Bytes,
        expected: Bytes,
        claim: Bytes,
        library: Bytes,
        reference: Bytes,
    ) -> i32;
    fn check_replay(package: Bytes, claim: Bytes, client: Bytes, library: Bytes) -> i32;
    fn check_missing_target(target: i32) -> i32;
    fn check_output_failure(target: i32, entry: *const Bytes, other: *const Bytes) -> i32;
    fn check_c(source: *const u8, size: usize, target: i32, expected: *const u8, len: usize)
    -> i32;
}

static REFUSE_ALLOCATIONS: AtomicBool = AtomicBool::new(false);
static REFUSE_SIZE: AtomicUsize = AtomicUsize::new(0);
static LIVE_ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

extern "C" fn refuse_allocations() {
    REFUSE_ALLOCATIONS.store(true, Relaxed);
}

// The static C runtime allocates from this kernel's heap and anonymous pages.
#[unsafe(no_mangle)]
extern "C" fn sigmal_alloc(size: usize, alignment: usize) -> *mut u8 {
    if REFUSE_ALLOCATIONS.load(Relaxed) {
        return ptr::null_mut();
    }
    if size != 0 && REFUSE_SIZE.load(Relaxed) == size {
        REFUSE_SIZE.store(0, Relaxed);
        return ptr::null_mut();
    }
    let mut p = ptr::null_mut();
    let align = alignment.max(size_of::<*mut u8>());
    // Force byte vectors to start at odd addresses so every LLD image
    // needs an aligned subrange, including those returned to C.
    let offset = usize::from(alignment == 1);
    if unsafe { posix_memalign(&mut p, align, size + offset) } == 0 {
        LIVE_ALLOCATIONS.fetch_add(1, Relaxed);
        unsafe { p.add(offset) }
    } else {
        ptr::null_mut()
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sigmal_free(p: *mut u8, _: usize, alignment: usize) {
    LIVE_ALLOCATIONS.fetch_sub(1, Relaxed);
    unsafe { free(p.sub(usize::from(alignment == 1))) }
}

fn write(port: u16, bytes: &[u8]) {
    for &byte in bytes {
        unsafe { asm!("out dx, al", in("dx") port, in("al") byte) };
    }
}

fn exit(code: u32) -> ! {
    unsafe { asm!("out dx, eax", in("dx") 0xf4u16, in("eax") code) };
    loop {
        unsafe { asm!("hlt") }
    }
}

#[unsafe(no_mangle)]
extern "C" fn sigmal_abort() -> ! {
    write(0xe9, b"kernel panic\n");
    exit(1)
}

fn check_examples() -> (sigmal::Checked, sigmal::Checked, sigmal::Checked) {
    macro_rules! example {
        ($name:literal) => {
            include_bytes!(concat!("../../../book/src/examples/", $name, ".sigmal"))
        };
    }
    let units: &[(&str, &[u8])] = &[
        ("Add", example!("add-dictionary")),
        ("binary32", example!("binary32-add")),
        ("report", example!("byte-arithmetic")),
        ("size", example!("checked-size")),
        ("numbers", example!("nat-profile")),
        ("flags", example!("bool-unit-profile")),
        ("vector", example!("vector-family")),
        ("carry", example!("dependent-lengths")),
        ("packetSum", example!("dependent-lengths-client")),
        ("lookupWord", example!("vector-lookup-word")),
        ("repack", example!("repack")),
        ("repacked", example!("repack-lookup")),
        ("laws", example!("vector-lookup-proof")),
        ("entries", example!("indexed-entry")),
        ("stack", example!("typed-stack")),
        ("transfer", example!("port-transfer")),
        ("countdown", example!("countdown")),
        ("delta", example!("store-delta")),
        ("patch", example!("fold-patch")),
        ("second", example!("read-second")),
        ("bits", example!("word-shifts")),
        ("reader", example!("read-word")),
        ("repeated", example!("repeated-index")),
        ("id", example!("level-identity")),
        ("context", example!("refined-defaults-context")),
        ("choose", example!("refined-defaults")),
        ("expanded", example!("refined-defaults-explicit")),
        ("right", example!("fold-right")),
        ("join", example!("join-block")),
        ("left", example!("fold-left")),
        ("append", example!("fold-digits")),
        ("revInto", example!("vector-reverse")),
        ("reverseDigits", example!("reverse-digits")),
        ("map", example!("vector-map")),
        ("addTwo", example!("map-add-two")),
        ("io", example!("write-types")),
        ("writes", example!("short-writes")),
        ("wire", example!("c-string")),
    ];
    let mut compiler = Compiler::new();
    for &(key, source) in units {
        compiler.add_unit(key, source).unwrap();
    }
    {
        let converted = compiler.check(example!("base-profile-client")).unwrap();
        let head = compiler.check(example!("constructor-default")).unwrap();
        let tail = compiler.check(example!("inferred-subject")).unwrap();
        let adjacent = compiler.check(example!("adjacent-lengths")).unwrap();
        assert_eq!(head.as_u32(), Some(42));
        assert_eq!(tail.as_u32(), Some(42));
        assert_eq!(adjacent.as_u32(), Some(42));
        let direct = compiler.check(example!("answer")).unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            if target.require_backend().is_ok() {
                let expected = direct.object("answer", 0, target).unwrap();
                assert_eq!(converted.object("answer", 0, target).unwrap(), expected);
                assert_eq!(head.object("answer", 0, target).unwrap(), expected);
                assert_eq!(tail.object("answer", 0, target).unwrap(), expected);
                assert_eq!(adjacent.object("answer", 0, target).unwrap(), expected);
            }
        }
        assert_eq!(
            compiler.check(b"$ { .numbers.one }").unwrap_err().kind,
            sigmal::ErrorKind::Invalid
        );
    }
    write(0xe9, b"Verified standard brands and explicit conversions\n");
    write(
        0xe9,
        b"Three vector readers matched their proofs and compiled to 42\n",
    );
    {
        let sum = compiler.check(b".packetSum").unwrap();
        let direct = compiler.check(b".machine.wrapAdd").unwrap();
        assert_eq!(
            compiler.check(b".packetSum 17 25").unwrap().as_u32(),
            Some(42)
        );
        for target in [Target::Wasm32, Target::X86_64] {
            if target.require_backend().is_ok() {
                assert_eq!(
                    sum.object("sum", 2, target).unwrap(),
                    direct.object("sum", 2, target).unwrap()
                );
            }
        }
    }
    write(0xe9, b"Two payload words compiled to direct addition\n");
    let package = include_bytes!("../../../book/src/examples/closed-identity.cbor");
    let claim = example!("identity-claim");
    assert_eq!(package.len(), 195);
    compiler.replay(package, claim).unwrap();
    assert_eq!(
        compiler.replay(package, b"$ { 0 }").unwrap_err().kind,
        sigmal::ErrorKind::Invalid
    );
    let range = |b: &[u8]| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    };
    for (source, request) in [
        (example!("closed-identity").as_slice(), claim.as_slice()),
        (
            example!("captured-list").as_slice(),
            example!("captured-list-claim").as_slice(),
        ),
        (
            example!("predecessor-proof").as_slice(),
            example!("predecessor-claim").as_slice(),
        ),
        (
            example!("computed-length").as_slice(),
            example!("computed-length-claim").as_slice(),
        ),
        (
            example!("dependent-lengths").as_slice(),
            example!("dependent-lengths-claim").as_slice(),
        ),
        (
            example!("repack").as_slice(),
            example!("repack-claim").as_slice(),
        ),
    ] {
        let generated = compiler
            .check(source)
            .unwrap()
            .into_proof_package()
            .unwrap();
        compiler.replay(&generated, request).unwrap();
        let library = compiler
            .check(source)
            .unwrap()
            .into_proof_library()
            .unwrap();
        let reference = compiler
            .check(request)
            .unwrap()
            .into_proof_reference(&library)
            .unwrap();
        assert_eq!(
            unsafe {
                check_producer(
                    range(source),
                    range(&generated),
                    range(request),
                    range(&library),
                    range(&reference),
                )
            },
            1
        );
    }
    write(
        0xe9,
        b"Rust and C replayed identity, list, predecessor, vector and record proofs\n",
    );
    let client = include_bytes!("../../../book/src/examples/identity-client.cbor");
    let library = include_bytes!("../../../book/src/examples/identity-library.cbor");
    compiler
        .replay_with(client, claim, |_, offer| {
            for chunk in library.chunks(7) {
                offer(chunk)?;
            }
            Ok(())
        })
        .unwrap();
    let e = compiler
        .replay_with(client, claim, |_, offer| offer(package))
        .unwrap_err();
    assert_eq!(e.kind, sigmal::ErrorKind::ProviderFailed);
    assert_eq!(
        unsafe { check_replay(range(package), range(claim), range(client), range(library)) },
        1
    );
    write(
        0xe9,
        b"Rust and C replayed 195 proof bytes and rejected a different claim\n",
    );
    write(
        0xe9,
        b"Rust and C checked a pinned proof import and refused changed bytes\n",
    );
    compiler.check(example!("refined-defaults-proof")).unwrap();
    let result = compiler.check(b".append 4 2").unwrap();
    assert_eq!(result.as_u32(), Some(42));
    assert_eq!(compiler.check(b".addTwo 40").unwrap().as_u32(), Some(42));
    write(0xe9, b"Vector proof checked, fold and map returned 42\n");
    assert_eq!(
        compiler.check(example!("infer-offset")).unwrap().as_nat(),
        Some(42)
    );
    compiler.check(example!("vector-reverse-proof")).unwrap();
    assert_eq!(
        compiler.check(b".reverseDigits 4 2").unwrap().as_u32(),
        Some(42)
    );
    {
        let append = compiler.check(b".append").unwrap();
        let reversed = compiler.check(b".reverseDigits").unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            if target.require_backend().is_ok() {
                assert_eq!(
                    reversed.link("append", 2, target).unwrap(),
                    append.link("append", 2, target).unwrap()
                );
            }
        }
    }
    write(0xe9, b"Vector reversal proved and linked digits matched\n");
    compiler.check(example!("shared-arrows")).unwrap();
    write(0xe9, b"Checked 4096 levels of shared function types\n");
    compiler.check(example!("shared-records")).unwrap();
    write(
        0xe9,
        b"Proved equality of reordered records at 4096 levels\n",
    );
    compiler.check(example!("list-proof")).unwrap();
    compiler.check(example!("keyed-list")).unwrap();
    write(0xe9, b"List and vector round trips and fold order proved\n");
    compiler.check(example!("deep-vector")).unwrap();
    write(
        0xe9,
        b"Compared all 4096 vector elements after substitution\n",
    );
    assert_eq!(
        compiler.check(example!("request-batch")).unwrap().as_nat(),
        Some(4096)
    );
    write(0xe9, b"Resumed 4096 requests through function fields\n");
    let join = compiler.check(b".join").unwrap();
    let value = compiler
        .check(b".join 4294967295 42")
        .unwrap()
        .as_u32()
        .unwrap();
    if Target::X86_64.require_backend().is_ok() {
        let image = join.link("joinBlock", 2, Target::X86_64).unwrap();
        unsafe { native::join(&image, value) };
        write(0x550, &image);
        write(
            0xe9,
            b"Block hash agreed with the vector proof and 256 byte steps\n",
        );
    }
    if Target::Wasm32.require_backend().is_ok() {
        write(0x551, &join.link("joinBlock", 2, Target::Wasm32).unwrap());
    }
    let position = compiler
        .check(b"^ .std.core.checkIndex 2048 2047 { Ok i => .laws.rank 2048 i; Err _ => 0; }")
        .unwrap();
    assert_eq!(position.as_nat(), Some(2047));
    drop(position);
    write(0xe9, b"Verified position 2047 at bound 2048\n");
    let sum = compiler.check(example!("binary32-add-bits")).unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        if target.require_backend().is_err() {
            continue;
        }
        let image = sum.link("add_binary32", 2, target).unwrap();
        if target == Target::X86_64 {
            unsafe { native::binary32(&image) };
            write(
                0xe9,
                b"Native binary32 addition matched the Rust reference\n",
            );
            write(0x56a, &image);
        } else {
            write(0x56b, &image);
        }
    }
    drop(sum);
    let packet = compiler.check(example!("inspected-default")).unwrap();
    assert_eq!(packet.as_nat(), Some(42));
    drop(packet);
    write(
        0xe9,
        b"Dependent fields agreed after selecting a Boolean default\n",
    );
    compiler.check(example!("low-bits-proof")).unwrap();
    write(
        0xe9,
        b"Checked arbitrary-width residues and the byte adapter\n",
    );
    compiler
        .check(example!("integer-conversion-proof"))
        .unwrap();
    write(0xe9, b"Checked integer conversion limits and round trips\n");
    compiler.check(example!("fixed-arithmetic-proof")).unwrap();
    for (source, expected) in [
        (".size 3 8", 40),
        (".size 4294967296 4294967296", 0),
        (".size 18446744073709551600 1", 0),
    ] {
        let value = compiler.check(source.as_bytes()).unwrap();
        assert_eq!(value.as_u64(), Some(expected));
    }
    write(0xe9, b"Checked 64-bit product limits and buffer sizes\n");
    {
        let source = example!("byte-exports");
        let reports = compiler.check(source).unwrap();
        let exports = sigmal::RecordExports::new(
            ["signed_byte", "unsigned_byte"]
                .into_iter()
                .map(|key| Export::new(key, 3).with_calls(&[]).unwrap())
                .collect(),
        )
        .unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            if target.require_backend().is_err() {
                continue;
            }
            let image = exports.link(&reports, target).unwrap();
            let tag = i32::from(target == Target::X86_64);
            // The three borrowed buffers stay live through the C build and comparison.
            let matched = unsafe {
                check_reports(
                    tag,
                    range(source),
                    range(example!("byte-arithmetic")),
                    range(&image),
                )
            };
            assert_eq!(matched, 1);
            if target == Target::X86_64 {
                // Both trusted exports take an opcode and two U32s and return U32.
                unsafe { native::byte_arithmetic(&image) };
                write(0xe9, b"All 393728 byte arithmetic cases matched Rust\n");
                write(0x56c, &image);
            } else {
                write(0x56d, &image);
            }
        }
    }
    let pick = compiler.check(example!("list-choice")).unwrap();
    let lookup = compiler.check(b".lookupWord").unwrap();
    let repacked = compiler.check(b".repacked").unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        if target.require_backend().is_ok() {
            let direct = lookup.link("lookupWord", 3, target).unwrap();
            assert_eq!(pick.link("lookupWord", 3, target).unwrap(), direct);
            assert_eq!(repacked.link("lookupWord", 3, target).unwrap(), direct);
        }
    }
    write(
        0xe9,
        b"List and repacked record selections matched vector lookup\n",
    );
    compiler.check(example!("byte-string-proof")).unwrap();
    assert_eq!(
        compiler.check(example!("byte-tag")).unwrap().as_nat(),
        Some(42)
    );
    compiler.check(example!("text-proof")).unwrap();
    assert_eq!(
        compiler
            .check(b"&{ Scalar; Holds; } = .std.core; Scalar.Make 0xD800 Holds.Yes")
            .unwrap_err()
            .kind,
        sigmal::ErrorKind::Invalid
    );
    compiler.check(example!("symbol-proof")).unwrap();
    let keyed = compiler.check(example!("symbol-choice")).unwrap();
    let text = compiler.check(example!("text-choice")).unwrap();
    compiler.check(example!("c-string-proof")).unwrap();
    let decoded = compiler.check(example!("c-string-choice")).unwrap();
    let choose = compiler.check(example!("byte-choice")).unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        if target.require_backend().is_err() {
            continue;
        }
        let image = decoded.link("chooseByte", 1, target).unwrap();
        assert_eq!(image, choose.link("chooseByte", 1, target).unwrap());
        assert_eq!(image, text.link("chooseByte", 1, target).unwrap());
        assert_eq!(image, keyed.link("chooseByte", 1, target).unwrap());
        if target == Target::X86_64 {
            unsafe { native::choose_byte(&image) };
            write(0x562, &image);
        } else {
            write(0x563, &image);
        }
    }
    write(0xe9, b"Symbol indices checked and chooseByte matched\n");
    write(0xe9, b"Text scalars checked and chooseByte matched\n");
    write(0xe9, b"Byte string proofs checked and chooseByte linked\n");
    write(
        0xe9,
        b"C string round trips proved and chooseByte matched\n",
    );
    let read_at = compiler.check(example!("vector-read-word")).unwrap();
    if Target::X86_64.require_backend().is_ok() {
        let image = read_at.link("readWordAt", 4, Target::X86_64).unwrap();
        unsafe { native::read_at(&image) };
        write(0x55a, &image);
        write(
            0xe9,
            b"Native checked lookup returned both words and the fallback\n",
        );
    }
    if Target::Wasm32.require_backend().is_ok() {
        write(
            0x55b,
            &read_at.link("readWordAt", 4, Target::Wasm32).unwrap(),
        );
    }
    for (call, want) in [
        (&b".lookupWord 0 17 42"[..], 17),
        (b".lookupWord 1 17 42", 42),
        (b".repacked 0 17 42", 17),
        (b".repacked 1 17 42", 42),
    ] {
        assert_eq!(compiler.check(call).unwrap().as_u32(), Some(want));
    }
    write(
        0xe9,
        b"Bounded vector lookup proved and both positions checked\n",
    );
    compiler.check(example!("port-proof")).unwrap();
    compiler.check(example!("countdown-proof")).unwrap();
    let mut bounded = Compiler::new();
    bounded
        .add_unit("countdown", example!("saturating-countdown"))
        .unwrap();
    bounded
        .add_unit("counts", example!("countdown-proof"))
        .unwrap();
    bounded
        .check(example!("saturating-countdown-proof"))
        .unwrap();
    write(
        0xe9,
        b"Both countdowns proved call counts for every reset value\n",
    );
    compiler.check(example!("machine-proof")).unwrap();
    compiler.check(example!("fold-patch-proof")).unwrap();
    compiler.check(example!("word-proof")).unwrap();
    compiler.check(example!("typed-stack-proof")).unwrap();
    let stacked = compiler.check(example!("stack-add-two")).unwrap();
    write(0xe9, b"Typed stack proofs and addTwo checked\n");
    compiler.check(example!("indexed-entry-proof")).unwrap();
    let stored = compiler
        .check(b".repeated.read 4 (.repeated.Reading2.Stored 0 5 42)")
        .unwrap();
    assert_eq!(stored.as_nat(), Some(42));
    write(
        0xe9,
        b"Entry proofs checked and repeated-index reader returned 42\n",
    );
    let next = compiler
        .check(b".repeated.readNext 41 (.repeated.Reading2.Stored 41 42 42)")
        .unwrap();
    assert_eq!(next.as_nat(), Some(42));
    let independent = compiler.check(
        br"N = .std.core.Nat;
           \ (n : N) (m : N) (r : .repeated.Reading2 n (N.S m)) -> N =
               ^ r { Stored _ _ x => x; }",
    );
    let err = independent.unwrap_err();
    assert_eq!(err.kind, sigmal::ErrorKind::Invalid);
    assert!(err.message.contains("Same"));
    write(
        0xe9,
        b"Successor proof checked and independent indices kept Same reachable\n",
    );
    let end = compiler.check(example!("page-end")).unwrap();
    assert_eq!(end.as_nat(), Some(42));
    write(
        0xe9,
        b"Open and literal indices checked by predecessor and distance\n",
    );
    compiler.check(example!("write-suffix")).unwrap();
    write(0xe9, b"Short write proved the remaining suffix is [42]\n");
    let gcd = compiler.check(example!("proved-euclid")).unwrap();
    assert_eq!(gcd.as_nat(), Some(3));
    write(
        0xe9,
        b"Euclid computed gcd(21, 15) = 3 with a decrease proof\n",
    );
    (
        stacked,
        compiler.check(b".addTwo").unwrap(),
        compiler.check(example!("indexed-packet")).unwrap(),
    )
}

fn machine(compiler: &Compiler, target: Target, tag: i32) {
    let ram = include_bytes!("../../../book/src/examples/store-delta.sigmal");
    let device = include_bytes!("../../../book/src/examples/read-second.sigmal");
    let store = Export::new("store_delta", 0)
        .with_operations(&[("load", Operation::LoadU8), ("store", Operation::StoreU8)])
        .unwrap();
    let read = Export::new("read_second", 0)
        .with_operations(&[("read", Operation::CallbackU32(0))])
        .unwrap();
    // No additional objects. The caller supplies both pointers in each case.
    let delta = unsafe { store.link(&compiler.check(ram).unwrap(), target, &[]) }.unwrap();
    let program = compiler.check(device).unwrap();
    let second = unsafe { read.link(&program, target, &[]) }.unwrap();
    let entry = read.object(&program, target).unwrap();
    let patch = include_bytes!("../../../book/src/examples/fold-patch.sigmal");
    let binding = Export::new("patchDelta", 3)
        .with_operations(&[("scan", Operation::FoldU8), ("store", Operation::StoreU8)])
        .unwrap();
    let patched = unsafe { binding.link(&compiler.check(patch).unwrap(), target, &[]) }.unwrap();
    let cases = [
        ram.as_slice(),
        device.as_slice(),
        &delta,
        &second,
        &entry,
        patch,
        &patched,
    ]
    .map(|b| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    });
    assert_eq!(unsafe { check_machine(tag, cases.as_ptr()) }, 1);
    let word = compiler
        .check(include_bytes!(
            "../../../book/src/examples/read-word.sigmal"
        ))
        .unwrap();
    let reader = Export::new("readWord", 4)
        .with_operations(&[
            ("load", Operation::LoadU8),
            ("fail", Operation::CallbackU32(1)),
        ])
        .unwrap();
    // The caller supplies both the readable view and the failure callback.
    let image = unsafe { reader.link(&word, target, &[]) }.unwrap();
    let selected = compiler
        .check(include_bytes!(
            "../../../book/src/examples/shift-word.sigmal"
        ))
        .unwrap();
    let shifts = unsafe { Export::new("shiftWord", 3).link(&selected, target, &[]) }.unwrap();
    let crc = compiler
        .check(include_bytes!("../../../book/src/examples/crc32.sigmal"))
        .unwrap()
        .link("crc32Words", 2, target)
        .unwrap();
    if target == Target::X86_64 {
        unsafe { native::machine(&delta, &second) };
        write(
            0xe9,
            b"Native store deltas 0 and 25, second read 42 at position 2\n",
        );
        write(0x540, &delta);
        write(0x541, &second);
        unsafe { native::read_word(&image) };
        write(
            0xe9,
            b"Native word decoder passed both byte orders, bounds and alignment\n",
        );
        write(0x544, &image);
        unsafe { native::shift_word(&shifts) };
        write(
            0xe9,
            b"Native shifts and rotations passed at variable counts\n",
        );
        write(0x546, &shifts);
        unsafe { native::crc32(&crc) };
        write(
            0xe9,
            b"Native CRC-32 passed for eight digits and eight zeros\n",
        );
        write(0x54a, &crc);
        unsafe { native::patch(&patched) };
        write(
            0xe9,
            b"Native byte folds saw deltas 25 and 0 across a store, empty range skipped\n",
        );
        write(0x54e, &patched);
    } else {
        write(0x545, &image);
        write(0x547, &shifts);
        write(0x54b, &crc);
        write(0x54f, &patched);
        write(0x542, &delta);
        write(0x543, &second);
    }
    let unit = compiler
        .check(include_bytes!(
            "../../../book/src/examples/bounded-zero-scan.sigmal"
        ))
        .unwrap();
    let scan = Export::new("scanZero", 2)
        .with_operations(&[("load", Operation::LoadU8), ("again", Operation::Repeat)])
        .unwrap();
    let image = unsafe { scan.link(&unit, target, &[]) }.unwrap();
    write(if target == Target::Wasm32 { 0x573 } else { 0x572 }, &image);
}

fn countdown(compiler: &Compiler, target: Target) {
    let wrapping = include_bytes!("../../../book/src/examples/countdown.sigmal");
    let saturating = include_bytes!("../../../book/src/examples/saturating-countdown.sigmal");
    for (name, source, port, bounded) in [
        ("countdown", wrapping.as_slice(), 0x566, false),
        ("saturatingCountdown", saturating.as_slice(), 0x568, true),
    ] {
        let unit = compiler.check(source).unwrap();
        let binding = Export::new(name, 1)
            .with_operations(&[
                ("nextWord", Operation::CallbackU32(0)),
                ("mix", Operation::CallbackU32(2)),
            ])
            .unwrap();
        // Both callback addresses and counters come from the caller.
        let image = unsafe { binding.link(&unit, target, &[]) }.unwrap();
        if target == Target::X86_64 {
            unsafe { native::countdown(&image, bounded) };
            write(port, &image);
        } else {
            write(port + 1, &image);
        }
    }
    if target == Target::X86_64 {
        write(
            0xe9,
            b"Both countdowns matched callback counts for 256 inputs\n",
        );
    }
}

fn transfer(compiler: &Compiler, target: Target, tag: i32) {
    let source = include_bytes!("../../../book/src/examples/port-transfer.sigmal");
    let unit = compiler.check(source).unwrap();
    let (object, port): (&[u8], _) = match target {
        Target::Wasm32 => (
            include_bytes!(concat!(env!("WIRE_OBJECTS"), "/ports.wasm.o")),
            0xec,
        ),
        Target::X86_64 => (
            include_bytes!(concat!(env!("WIRE_OBJECTS"), "/ports.elf.o")),
            0xed,
        ),
        Target::WindowsX86_64 => unreachable!("guest test uses Wasm or ELF"),
    };
    let binding = Export::new("transfer", 2)
        .with_calls(&[("samplePort", 1), ("sendWord", 2), ("finishTransfer", 0)])
        .unwrap();
    let provider = LinkInput {
        key: "ports",
        bytes: Some(object),
    };
    // The host compiled this provider from the fixture for the selected target.
    let image = unsafe { binding.link(&unit, target, &[provider]) }.unwrap();
    let cases = [source.as_slice(), object, &image].map(|b| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    });
    assert_eq!(unsafe { check_transfer(tag, cases.as_ptr()) }, 1);
    write(port, &image);
}

fn link_scalar(
    compiler: &Compiler,
    target: Target,
    source: &[u8],
    name: &str,
    parameters: &[Scalar],
    result: Scalar,
) -> sigmal::Artifact {
    let unit = compiler.check(source).unwrap();
    let binding = Export::new(name, parameters.len())
        .with_scalars(parameters, result)
        .unwrap();
    // The only object comes from the embedded compiler.
    unsafe { binding.link_artifact(&unit, target, &[]) }.unwrap()
}

fn add_pair(compiler: &Compiler, target: Target) {
    use Scalar::{U8, U16};
    let source = include_bytes!("../../../book/src/examples/add-pair.sigmal");
    let artifact = link_scalar(compiler, target, source, "addPair", &[U16, U8, U8], U16);
    if target == Target::X86_64 {
        // This trusted leaf takes a U16 and two U8s and returns a U16.
        unsafe { native::add_pair(artifact.as_bytes()) };
        write(
            0xe9,
            b"Native addPair folded every byte pair at three starting sums\n",
        );
        write(0x55e, artifact.as_bytes());
    } else {
        write(0x55f, artifact.as_bytes());
    }
}

fn flags(compiler: &Compiler) {
    use Scalar::*;
    let unit = compiler
        .check(include_bytes!(
            "../../../book/src/examples/flag-bindings.sigmal"
        ))
        .unwrap();
    let entries = [
        ("from_bool", Bool, U32),
        ("decode_byte", U8, U32),
        ("decode_word", U32, U32),
        ("invert", Bool, Bool),
    ];
    let exports = sigmal::RecordExports::new(
        entries
            .into_iter()
            .map(|(name, arg, result)| Export::new(name, 1).with_scalars(&[arg], result).unwrap())
            .collect(),
    )
    .unwrap();
    let image = exports.link(&unit, Target::X86_64).unwrap();
    // The four trusted leaves use the signatures above and have no imports.
    unsafe { native::flags(&image) };
    write(0xe9, b"Native Boolean, byte and word flags matched Rust\n");
}

fn checked_byte(compiler: &Compiler, target: Target) {
    let artifact = link_scalar(
        compiler,
        target,
        include_bytes!("../../../book/src/examples/checked-byte.sigmal"),
        "checkedByte",
        &[Scalar::I64],
        Scalar::U16,
    );
    let image = artifact.as_bytes();
    if target == Target::X86_64 {
        // This trusted leaf maps one signed 64-bit input to a byte or a U16 status.
        unsafe { native::checked_byte(image) };
        write(
            0xe9,
            b"Native checkedByte distinguished 256 bytes and both range errors\n",
        );
        write(0x570, image);
    } else {
        write(0x571, image);
    }
}

fn sat_add_i8(compiler: &Compiler, target: Target) {
    let source = include_bytes!("../../../book/src/examples/saturating-add-i8.sigmal");
    let artifact = link_scalar(
        compiler,
        target,
        source,
        "satAddI8",
        &[Scalar::I8, Scalar::I8],
        Scalar::I8,
    );
    let image = artifact.as_bytes();
    if target == Target::X86_64 {
        // This trusted leaf takes two signed bytes and returns a signed byte.
        unsafe { native::sat_add_i8(image) };
        write(0xe9, b"Native satAddI8 matched Rust for all 65536 pairs\n");
        write(0x560, image);
    } else {
        write(0x561, image);
    }
}

fn sat_add8(compiler: &Compiler, target: Target) {
    let source = include_bytes!("../../../book/src/examples/saturating-add8.sigmal");
    let artifact = link_scalar(
        compiler,
        target,
        source,
        "satAdd8",
        &[Scalar::U8, Scalar::U8],
        Scalar::U8,
    );
    let image = artifact.as_bytes();
    if target == Target::X86_64 {
        // This trusted leaf takes two bytes and returns one byte.
        unsafe { native::sat_add8(image) };
        write(0xe9, b"Native satAdd8 matched Rust for all 65536 pairs\n");
        write(0x55c, image);
    } else {
        write(0x55d, image);
    }
}

fn sat_add(compiler: &Compiler, target: Target) {
    let source = include_bytes!("../../../book/src/examples/saturating-add64.sigmal");
    let artifact = link_scalar(
        compiler,
        target,
        source,
        "satAdd64",
        &[Scalar::U64, Scalar::U64],
        Scalar::U64,
    );
    let image = artifact.as_bytes();
    if target == Target::X86_64 {
        // This trusted leaf takes two U64s and returns one U64.
        unsafe { native::sat_add(image) };
        write(0xe9, b"Native satAdd64 matched Rust for 64 pairs\n");
        write(0x556, image);
    } else {
        write(0x557, image);
    }
}

fn log_sample(compiler: &Compiler, target: Target, tag: i32) {
    use Scalar::*;
    let source = include_bytes!("../../../book/src/examples/log-sample.sigmal");
    let unit = compiler.check(source).unwrap();
    let binding = Export::new("logSample", 3)
        .with_scalars(&[U32, I8, U16], I16)
        .unwrap()
        .with_callback("readSample", &[I8, U16], Float64)
        .unwrap()
        .with_callback("lastSample", &[I8], Float64)
        .unwrap()
        .with_callback("record", &[U16, Float64], I16)
        .unwrap();
    // No external objects. The C caller supplies all three callback pairs.
    let image = unsafe { binding.link(&unit, target, &[]) }.unwrap();
    let (entry, port) = match target {
        Target::Wasm32 => (ptr::null(), 0x56f),
        Target::X86_64 => (unsafe { native::log_sample(&image) }, 0x56e),
        Target::WindowsX86_64 => unreachable!("guest test uses Wasm or ELF"),
    };
    let range = |b: &[u8]| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    };
    // The C side handles the hard-float ABI of the trusted native fixture.
    assert_eq!(
        unsafe { check_log(tag, range(source), range(&image), entry) },
        1
    );
    if target == Target::X86_64 {
        write(
            0xe9,
            b"Native logSample preserved both replies across typed callbacks\n",
        );
    }
    write(port, &image);
}

fn scalar(compiler: &Compiler, target: Target, tag: i32) {
    use Scalar::*;
    let source = include_bytes!("../../../book/src/examples/sample-or.sigmal");
    let artifact = link_scalar(
        compiler,
        target,
        source,
        "sampleOr",
        &[U32, U64, Float64],
        Float64,
    );
    let image = artifact.as_bytes();
    let entry = match target {
        Target::Wasm32 => ptr::null(),
        // This trusted leaf takes two integers and a double and returns a double.
        Target::X86_64 => unsafe { native::sample_or(image) },
        Target::WindowsX86_64 => unreachable!("guest test uses Wasm or ELF"),
    };
    let cases = [source.as_slice(), image].map(|data| Bytes {
        ptr: data.as_ptr(),
        len: data.len(),
    });
    // The GNU C caller handles the floating-point argument and result.
    assert_eq!(unsafe { check_scalar(tag, cases.as_ptr(), entry) }, 1);
    write(
        if target == Target::Wasm32 {
            0x555
        } else {
            0x554
        },
        image,
    );
}

fn external(compiler: &Compiler, target: Target, tag: i32) {
    let source = include_bytes!("../../../book/src/examples/return-word.sigmal");
    let continuation = compiler.check(source).unwrap();
    let binding = Export {
        name: "answer",
        arity: 0,
        import_u32: Some("other"),
    };
    let entry = binding.object(&continuation, target).unwrap();
    let provider = compiler
        .check(include_bytes!("../../../book/src/examples/answer.sigmal"))
        .unwrap();
    let wide = compiler
        .check(include_bytes!(
            "../../../book/src/examples/wide-naturals.sigmal"
        ))
        .unwrap();
    let good = wide.object("other", 0, target).unwrap();
    assert_eq!(good, provider.object("other", 0, target).unwrap());
    let packet = compiler
        .check(include_bytes!(
            "../../../book/src/examples/byte-packet.sigmal"
        ))
        .unwrap();
    assert_eq!(good, packet.object("other", 0, target).unwrap());
    let unrelated = provider.object("unrelated", 0, target).unwrap();
    let binding = binding.with_calls(&[]).unwrap();
    let link = |bytes: Option<&[u8]>| {
        // All present inputs were compiled in this guest.
        unsafe {
            binding.link_artifact(
                &continuation,
                target,
                &[LinkInput {
                    key: "provider",
                    bytes,
                }],
            )
        }
    };
    let result = link(Some(&good)).unwrap();
    let image = result.as_bytes();
    let error = link(Some(&unrelated)).unwrap_err();
    assert!(error.message.contains("other"));
    assert_eq!(
        link(None).unwrap_err().kind,
        sigmal::ErrorKind::InputMissing
    );
    link(Some(&good))
        .unwrap()
        .deliver(|bytes| (bytes == image).then_some(()).ok_or("different image"))
        .unwrap();
    let saved = [
        LinkInput {
            key: "entry",
            bytes: Some(&entry),
        },
        LinkInput {
            key: "provider",
            bytes: Some(&good),
        },
    ];
    assert_eq!(
        image,
        unsafe { link_objects(target, "answer", &saved) }.unwrap()
    );

    // An undersized link budget must stop the request before Rust tries
    // to reserve the output image, even on a deliberately unaligned heap.
    let before = LIVE_ALLOCATIONS.load(Relaxed);
    REFUSE_SIZE.store(image.len() + 15, Relaxed);
    let short = LinkOptions {
        output_bytes: image.len() - 1,
        ..Default::default()
    };
    let error = unsafe { short.link_objects(target, "answer", &saved) }.unwrap_err();
    assert_eq!(REFUSE_SIZE.swap(0, Relaxed), image.len() + 15);
    assert_eq!(error.kind, sigmal::ErrorKind::Backend);
    assert!(error.message.contains("output byte limit"));
    drop(error);
    let mut read = |key: &str, offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
        assert_eq!(key, "provider");
        for chunk in good.chunks(11) {
            offer(chunk)?;
        }
        Ok(())
    };
    let opts = LinkOptions {
        provider: Some(&mut read),
        provider_bytes: good.len(),
        output_bytes: image.len(),
    };
    let plan = [
        saved[0],
        LinkInput {
            key: "provider",
            bytes: None,
        },
    ];
    // Both objects were emitted in the guest for this target.
    let retry = unsafe { opts.link_objects(target, "answer", &plan) }.unwrap();
    assert_eq!(retry.as_bytes(), image);
    drop(retry);
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);

    let cases = [source.as_slice(), &entry, &good, &unrelated, image].map(|b| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    });
    let before = LIVE_ALLOCATIONS.load(Relaxed);
    REFUSE_SIZE.store(entry.len(), Relaxed);
    let failed = unsafe { check_object_failure(tag, &cases[0]) };
    assert_eq!(REFUSE_SIZE.swap(0, Relaxed), 0);
    assert_eq!(failed, 1);
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);
    // LLD reserves the image plus up to max_align_t - 1 bytes on x86-64.
    REFUSE_SIZE.store(image.len() + 15, Relaxed);
    let failed = unsafe { check_output_failure(tag, &cases[1], &cases[2]) };
    assert_eq!(REFUSE_SIZE.swap(0, Relaxed), 0);
    assert_eq!(failed, 1);
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);
    let passed = unsafe { check_external(tag, cases.as_ptr(), refuse_allocations) };
    assert!(REFUSE_ALLOCATIONS.swap(false, Relaxed));
    assert_eq!(passed, 1);
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);
    write(if target == Target::Wasm32 { 0xe6 } else { 0xe5 }, image);
}

fn checksum(compiler: &Compiler, target: Target, tag: i32) {
    let source = include_bytes!("../../../book/src/examples/checksum.sigmal");
    let inputs = include_bytes!("../../../book/src/examples/checksum-inputs.sigmal");
    let fold = compiler.check(source).unwrap();
    let image = fold.link_byte_fold("checksum", target).unwrap();
    if target == Target::X86_64 {
        unsafe { native::checksum(&image) };
        write(
            0xe9,
            b"Native checksum returned 314 and empty input returned 0\n",
        );
    }
    let update = include_bytes!("../../../book/src/examples/crc32-update.sigmal");
    let unit = compiler.check(update).unwrap();
    let incremental = Export::new("crcUpdate", 1)
        .link_byte_fold(&unit, target)
        .unwrap();
    if target == Target::X86_64 {
        unsafe { native::update(&incremental) };
        write(
            0xe9,
            b"Native CRC-32 matched at every split of nine digits\n",
        );
    }
    write(
        if target == Target::Wasm32 {
            0x54d
        } else {
            0x54c
        },
        &incremental,
    );
    let status = compiler
        .check(include_bytes!(
            "../../../book/src/examples/c-string-status.sigmal"
        ))
        .unwrap()
        .link_byte_fold("cStringStatus", target)
        .unwrap();
    if target == Target::X86_64 {
        unsafe { native::c_string_status(&status) };
        write(0xe9, b"Native cStringStatus checked all 65536 byte pairs\n");
        write(0x564, &status);
    } else {
        write(0x565, &status);
    }
    let digest = include_bytes!("../../../book/src/examples/byte-digest.sigmal");
    let selected = Export::new("byteDigest", 2)
        .link_byte_fold(&compiler.check(digest).unwrap(), target)
        .unwrap();
    if target == Target::X86_64 {
        unsafe { native::digest(&selected) };
        write(
            0xe9,
            b"Native byteDigest selected the loop and empty seed\n",
        );
    }
    write(
        if target == Target::Wasm32 {
            0x559
        } else {
            0x558
        },
        &selected,
    );
    let cases = [
        source.as_slice(),
        inputs,
        &image,
        update,
        &incremental,
        digest,
        &selected,
    ]
    .map(|b| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    });
    assert_eq!(unsafe { check_checksum(tag, cases.as_ptr()) }, 1);
    write(if target == Target::Wasm32 { 0xe4 } else { 0xe3 }, &image);
}

fn division(compiler: &Compiler, target: Target) {
    let operation = |name, source: &[u8]| {
        let unit = compiler.check(source).unwrap();
        Export::new(name, 2)
            .with_operations(&[("fail", Operation::CallbackU32(1))])
            .unwrap()
            .object(&unit, target)
            .unwrap()
    };
    // The host compiles the direct quotient. Here the value comes from
    // the dependent record, so the byte comparison also checks erasure.
    let quotient = operation("wordQuotient", b".entry (.proofs.checkedQuotient)");
    let remainder = operation("wordRemainder", b".entry (.division.remainder)");
    let shift = compiler
        .check(b".machine.shiftLeft")
        .unwrap()
        .object("shiftLeft", 2, target)
        .unwrap();
    let (caller, port): (&[u8], _) = match target {
        Target::Wasm32 => (
            include_bytes!(concat!(env!("WIRE_OBJECTS"), "/division.wasm.o")),
            0x549,
        ),
        Target::X86_64 => (
            include_bytes!(concat!(env!("WIRE_OBJECTS"), "/division.elf.o")),
            0x548,
        ),
        Target::WindowsX86_64 => unreachable!("guest test uses Wasm or ELF"),
    };
    let input = |key, bytes| LinkInput {
        key,
        bytes: Some(bytes),
    };
    let objects = [
        input("quotient", &quotient),
        input("remainder", &remainder),
        input("shift", &shift),
        input("caller", caller),
    ];
    let entry = compiler
        .check(include_bytes!(
            "../../../book/src/examples/return-word.sigmal"
        ))
        .unwrap();
    let binding = Export {
        name: "checkSigned",
        arity: 0,
        import_u32: Some("runWords"),
    };
    // Our own compiler produced the arithmetic. The caller is a test fixture in the image.
    let image = unsafe { binding.link(&entry, target, &objects) }.unwrap();
    write(port, &image);
}

fn option(compiler: &Compiler, target: Target) {
    let decode = compiler.check(b".words.decodePair").unwrap();
    let encode = compiler.check(b".words.encodePair").unwrap();
    let decoder = decode.object("decodePair", 2, target).unwrap();
    let input = |key, bytes| LinkInput {
        key,
        bytes: Some(bytes),
    };
    // Only our own compiler and the C compiler building this kernel supply objects.
    match target {
        Target::X86_64 => {
            let adapter = include_bytes!(concat!(env!("WIRE_OBJECTS"), "/adapter.elf.o"));
            let objects = [input("decode", &decoder), input("adapter", adapter)];
            let binding = Export::new("encodePair", 1);
            let image = unsafe { binding.link(&encode, target, &objects) }.unwrap();
            write(0xe1, &image);
        }
        Target::Wasm32 => {
            let encoder = encode.object("encodePair", 1, target).unwrap();
            let adapter = include_bytes!(concat!(env!("WIRE_OBJECTS"), "/adapter.wasm.o"));
            let caller = include_bytes!(concat!(env!("WIRE_OBJECTS"), "/caller.wasm.o"));
            let objects = [
                input("decode", &decoder),
                input("encode", &encoder),
                input("adapter", adapter),
                input("caller", caller),
            ];
            let entry = compiler
                .check(include_bytes!(
                    "../../../book/src/examples/return-word.sigmal"
                ))
                .unwrap();
            let binding = Export {
                name: "runWire",
                arity: 0,
                import_u32: Some("runCaller"),
            };
            let image = unsafe { binding.link(&entry, target, &objects) }.unwrap();
            write(0xe2, &image);
        }
        Target::WindowsX86_64 => unreachable!("guest test uses Wasm or ELF"),
    }
}

#[cfg(feature = "llvm-uefi")]
fn firmware() {
    let source = include_bytes!("../../../book/src/examples/firmware-status.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("run", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap();
    let link = |output_bytes| {
        LinkOptions {
            output_bytes,
            ..Default::default()
        }
        .link_program(sigmal::Startup::Uefi, &entry, &unit)
    };
    let image = link(usize::MAX).unwrap();
    let bytes = image.as_bytes();
    assert!(bytes.starts_with(b"MZ"));
    let before = LIVE_ALLOCATIONS.load(Relaxed);
    // At one byte short the allocator must never see the request. At the
    // exact limit, refuse the image once and retry in the same kernel.
    let allocation = bytes.len() + 15;
    REFUSE_SIZE.store(allocation, Relaxed);
    let short = link(bytes.len() - 1).unwrap_err();
    assert_eq!(REFUSE_SIZE.load(Relaxed), allocation);
    assert!(short.message.contains("output byte limit"));
    drop(short);
    let failed = link(bytes.len()).unwrap_err();
    assert_eq!(REFUSE_SIZE.swap(0, Relaxed), 0);
    assert!(failed.message.contains("cannot allocate link output"));
    drop(failed);
    assert_eq!(link(bytes.len()).unwrap().as_bytes(), bytes);
    let range = |b: &[u8]| Bytes {
        ptr: b.as_ptr(),
        len: b.len(),
    };
    assert_eq!(unsafe { check_uefi(range(source), range(bytes), 0) }, 1);
    {
        let source = include_bytes!("../../../book/src/examples/firmware-console.sigmal");
        let unit = Compiler::new().check(source).unwrap();
        let console = Export::new("run", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_callback("outputChar", &[Scalar::U32], Scalar::U64)
            .unwrap();
        let app = LinkOptions::default()
            .link_program(sigmal::Startup::Uefi, &console, &unit)
            .unwrap();
        assert_ne!(app.as_bytes(), bytes);
        assert_eq!(
            unsafe { check_uefi(range(source), range(app.as_bytes()), 1) },
            1
        );
    }
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);
    write(
        0xe9,
        b"Rust and C linked EFI after refusing the output buffer\n",
    );
}

// The static runtime calls main after setting up TLS and C++ constructors.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    write(0xe9, b"Sigmal kernel ready\n");
    runtime::start_compilation();
    if input::run() {
        return 0;
    }
    let before = LIVE_ALLOCATIONS.load(Relaxed);
    refuse_allocations();
    let rejected = unsafe { check_handle_failure() };
    REFUSE_ALLOCATIONS.store(false, Relaxed);
    assert_eq!(rejected, 1);
    assert_eq!(LIVE_ALLOCATIONS.load(Relaxed), before);
    #[cfg(feature = "llvm-uefi")]
    firmware();
    let (stacked, mapped, indexed) = check_examples();
    let mut compiler = Compiler::new();
    let source = include_bytes!("../../../book/src/examples/default-add.sigmal");
    let entry = br#".@{ .std.core.BytesSym b"add\x00two" }"#;
    let mut interrupted = true;
    let mut provider =
        |query: Lookup<'_>, offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
            match query {
                Lookup::Bytes(b"add\0two") => offer(b"addTwo")?,
                Lookup::Read("addTwo") if interrupted => {
                    offer(b"42")?;
                    interrupted = false;
                    return Err(ProviderError::Failed);
                }
                Lookup::Read("addTwo") => {
                    for chunk in source.chunks(7) {
                        offer(chunk)?;
                    }
                }
                _ => return Err(ProviderError::Missing),
            }
            Ok(())
        };
    assert_eq!(
        compiler
            .check_with(entry, None, &mut provider)
            .unwrap_err()
            .kind,
        sigmal::ErrorKind::ProviderFailed
    );
    let resolved = compiler.check_with(entry, None, provider).unwrap();
    compiler.add_unit("加算", source).unwrap();
    compiler
        .add_unit(
            "bits",
            include_bytes!("../../../book/src/examples/word-shifts.sigmal"),
        )
        .unwrap();
    assert!(compiler.check(b".missing").is_err());
    let checked = compiler.check("⊕ = .加算; ⊕".as_bytes()).unwrap();
    compiler
        .add_unit(
            "free",
            include_bytes!("../../../book/src/examples/free.sigmal"),
        )
        .unwrap();
    let handled = compiler
        .check(include_bytes!(
            "../../../book/src/examples/two-offers.sigmal"
        ))
        .unwrap();
    compiler
        .add_unit(
            "checksumInputs",
            include_bytes!("../../../book/src/examples/checksum-inputs.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "wireInputs",
            include_bytes!("../../../book/src/examples/option-inputs.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "codec",
            include_bytes!("../../../book/src/examples/option-codec.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "words",
            include_bytes!("../../../book/src/examples/option-words.sigmal"),
        )
        .unwrap();
    compiler.add_unit("types", b".wireInputs").unwrap();
    compiler
        .add_unit(
            "division",
            include_bytes!("../../../book/src/examples/word-division.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "entry",
            include_bytes!("../../../book/src/examples/division-entry.sigmal"),
        )
        .unwrap();
    compiler
        .add_unit(
            "proofs",
            include_bytes!("../../../book/src/examples/division-proof.sigmal"),
        )
        .unwrap();
    // A different tag for Some must fail at the corresponding proof arm.
    let bad = include_bytes!(concat!(env!("WIRE_OBJECTS"), "/bad-tag.sigmal"));
    let error = compiler.check(bad).unwrap_err();
    assert_eq!(error.kind, sigmal::ErrorKind::Invalid);
    assert_eq!(&bad[error.span], b"Eq.Refl Out (ok (some b))");
    let packet = compiler
        .check(include_bytes!(
            "../../../book/src/examples/read-packet.sigmal"
        ))
        .unwrap();
    compiler
        .add_unit(
            "copy",
            include_bytes!("../../../book/src/examples/captured-list.sigmal"),
        )
        .unwrap();
    let copied = compiler
        .check(include_bytes!(
            "../../../book/src/examples/captured-list-client.sigmal"
        ))
        .unwrap();
    let listed = compiler
        .check(include_bytes!(
            "../../../book/src/examples/list-add-two.sigmal"
        ))
        .unwrap();
    let tree_edit = compiler
        .check(include_bytes!(
            "../../../book/src/examples/tree-change.sigmal"
        ))
        .unwrap();
    let injected = compiler
        .check(include_bytes!(
            "../../../book/src/examples/injected-name.sigmal"
        ))
        .unwrap();
    let floats = compiler
        .check(include_bytes!(
            "../../../book/src/examples/float-literals.sigmal"
        ))
        .unwrap();
    assert_eq!(
        compiler
            .check(b"x : .machine.Float64 = 3e-324; x")
            .unwrap()
            .as_f64_bits(),
        Some(1)
    );
    for (target, port) in [(Target::Wasm32, 0xe8), (Target::X86_64, 0xe7)] {
        let tag = i32::from(target == Target::X86_64);
        if target.require_backend().is_err() {
            let err = stacked.link("addTwo", 1, target).unwrap_err();
            assert_eq!(err.kind, sigmal::ErrorKind::Unsupported);
            assert_eq!(unsafe { check_missing_target(tag) }, 1);
            continue;
        }
        let bytes = stacked.link("addTwo", 1, target).unwrap();
        assert_eq!(bytes, mapped.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, listed.link("addTwo", 1, target).unwrap());
        let bits = compiler
            .check(include_bytes!(
                "../../../book/src/examples/low-bits-add.sigmal"
            ))
            .unwrap();
        assert_eq!(bytes, bits.link("addTwo", 1, target).unwrap());
        drop(bits);
        let step = compiler
            .check(include_bytes!(
                "../../../book/src/examples/inspected-field.sigmal"
            ))
            .unwrap();
        assert_eq!(bytes, step.link("addTwo", 1, target).unwrap());
        drop(step);
        assert_eq!(bytes, copied.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, tree_edit.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, injected.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, checked.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, resolved.link("addTwo", 1, target).unwrap());
        assert_eq!(bytes, handled.link("addTwo", 1, target).unwrap());
        assert!(!bytes.is_empty());
        let ok = unsafe {
            check_c(
                source.as_ptr(),
                source.len(),
                tag,
                bytes.as_ptr(),
                bytes.len(),
            )
        };
        assert_eq!(ok, 1);
        let reader = indexed.link("readPacket", 1, target).unwrap();
        assert_eq!(reader, packet.link("readPacket", 1, target).unwrap());
        if target == Target::X86_64 {
            // Each image contains a trusted U32 -> U32 leaf with no imports.
            unsafe { native::check(&bytes, &reader) };
            write(0xe9, b"Native addTwo(40) returned 42 in the guest\n");
            write(
                0xe9,
                b"Native readPacket(298) returned 42 and both widths passed\n",
            );
            write(0xea, &reader);
        } else {
            write(0xeb, &reader);
        }
        write(port, &bytes);
        let abs = floats.link("absBits", 1, target).unwrap();
        if target == Target::X86_64 {
            // This trusted leaf takes and returns one U32.
            unsafe { native::abs_bits(&abs) };
            flags(&compiler);
            write(
                0xe9,
                b"Native absBits cleared signs and preserved NaN payloads\n",
            );
            write(0x552, &abs);
        } else {
            write(0x553, &abs);
        }
        scalar(&compiler, target, tag);
        log_sample(&compiler, target, tag);
        add_pair(&compiler, target);
        checked_byte(&compiler, target);
        sat_add8(&compiler, target);
        sat_add_i8(&compiler, target);
        sat_add(&compiler, target);
        external(&compiler, target, tag);
        transfer(&compiler, target, tag);
        countdown(&compiler, target);
        machine(&compiler, target, tag);
        checksum(&compiler, target, tag);
        option(&compiler, target);
        division(&compiler, target);
    }
    if Target::X86_64.require_backend().is_err() {
        write(0xe9, b"Rust and C linked Wasm and rejected x86_64\n");
        return 0;
    }
    if Target::Wasm32.require_backend().is_err() {
        write(0xe9, b"Rust and C linked ELF and rejected wasm32\n");
        return 0;
    }
    write(
        0xe9,
        b"Checked signed division proofs and linked both arithmetic callers\n",
    );
    write(
        0xe9,
        b"Checked the Option proof and linked the two-byte codec\n",
    );
    write(0xe9, b"Rust and C compiled checksum for Wasm and ELF\n");
    write(
        0xe9,
        b"Two handled requests compiled to addTwo on both targets\n",
    );
    write(
        0xe9,
        b"Port proofs checked and Rust and C linked conditional calls\n",
    );
    write(
        0xe9,
        b"Rust and C retried a failed source read and linked addTwo\n",
    );
    write(
        0xe9,
        b"Owned artifacts survived relinking, allocation refusal and declined delivery\n",
    );
    write(
        0xe9,
        b"Wide naturals produced identical provider objects on both targets\n",
    );
    write(
        0xe9,
        b"Native sampleOr preserved binary64 payloads from both arguments\n",
    );
    write(
        0xe9,
        b"Rust and C linked streamed objects at the exact byte limit\n",
    );
    write(0xe9, b"Rust and C agree on Wasm and ELF\n");
    0
}
