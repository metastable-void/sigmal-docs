// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Each trusted ELF image supplies one executable section for one code page.
use crate::runtime;
use core::mem::transmute;

fn half(bytes: &[u8], at: usize) -> usize {
    u16::from_le_bytes(bytes[at..][..2].try_into().unwrap()) as usize
}

fn word(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..][..4].try_into().unwrap()) as usize
}

fn address(bytes: &[u8], at: usize) -> usize {
    usize::from_le_bytes(bytes[at..][..8].try_into().unwrap())
}

// Resolve the trusted fixture's exports by name. Keep their relative positions
// when copying the section, regardless of dynamic symbol table order.
fn text<'a, const N: usize>(elf: &'a [u8], names: [&[u8]; N]) -> (&'a [u8], [usize; N]) {
    assert_eq!(&elf[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!((half(elf, 16), half(elf, 18)), (3, 62)); // ET_DYN, x86-64
    assert_eq!(half(elf, 58), 64);
    let table = &elf[address(elf, 40)..][..64 * half(elf, 60)];
    let section = |i: usize| &table[64 * i..][..64];
    let contents = |s: &[u8]| &elf[address(s, 24)..][..address(s, 32)];
    let mut symbols = None;
    for s in table.chunks_exact(64) {
        match word(s, 4) {
            11 => assert!(symbols.replace(s).is_none()), // SHT_DYNSYM
            4 | 9 | 19 => panic!("unexpected relocations"),
            _ => {}
        }
    }
    let syms = symbols.unwrap();
    assert_eq!(address(syms, 56), 24);
    let entries = contents(syms);
    assert_eq!(entries.len(), 24 * (N + 1));
    assert_eq!(&entries[..24], &[0; 24]); // Null symbol.
    let functions = &entries[24..];
    let strings = contents(section(word(syms, 40)));
    let index = half(functions, 6);
    assert_ne!(index, 0);
    let section_names = contents(section(half(elf, 62)));
    for (i, s) in table.chunks_exact(64).enumerate() {
        // A resolved reference to a constant table might have no relocation.
        if i != index && address(s, 8) & 2 != 0 && matches!(word(s, 4), 1 | 8) {
            let name = &section_names[word(s, 0)..];
            assert!(name.starts_with(b".eh_frame\0") || name.starts_with(b".relro_padding\0"));
        }
    }
    let text = section(index);
    assert_eq!(word(text, 4), 1); // SHT_PROGBITS
    assert_eq!(address(text, 8), 6); // SHF_ALLOC | SHF_EXECINSTR
    let code = contents(text);
    let ranges = names.map(|name| {
        let symbol = functions
            .chunks_exact(24)
            .find(|s| strings[word(s, 0)..].starts_with(name))
            .unwrap();
        assert_eq!(symbol[4], 0x12); // STB_GLOBAL, STT_FUNC
        assert_eq!(half(symbol, 6), index);
        let start = address(symbol, 8).checked_sub(address(text, 16)).unwrap();
        let end = start.checked_add(address(symbol, 16)).unwrap();
        assert!(start < end && end <= code.len());
        start..end
    });
    for (i, range) in ranges.iter().enumerate() {
        assert!(
            ranges[..i]
                .iter()
                .all(|r| r.end <= range.start || range.end <= r.start)
        );
    }
    if N == 1 {
        assert_eq!(ranges[0], 0..code.len());
    }
    (code, ranges.map(|r| r.start))
}

fn code<'a>(elf: &'a [u8], name: &[u8]) -> &'a [u8] {
    text(elf, [name]).0
}

// Safety for these tests: supply only the named trusted fixtures with
// the stated ABI while interrupts are off. The section checks cannot prove
// the calling convention or that the section can move independently.
pub unsafe fn check(add: &[u8], packet: &[u8]) {
    type Unary = unsafe extern "C" fn(u32) -> u32;
    let add_two: Unary = unsafe { transmute(runtime::install(0, code(add, b"addTwo\0"))) };
    let read: Unary = unsafe { transmute(runtime::install(1, code(packet, b"readPacket\0"))) };
    assert_eq!(unsafe { add_two(40) }, 42);
    assert_eq!(unsafe { add_two(u32::MAX) }, 1);
    for (x, expected) in [(0, 0), (298, 42), (511, 255), (512, 513), (u32::MAX, 0)] {
        assert_eq!(unsafe { read(x) }, expected);
    }
}

pub unsafe fn flags(elf: &[u8]) {
    let (code, [flag, byte, word, invert]) = text(
        elf,
        [
            b"from_bool\0",
            b"decode_byte\0",
            b"decode_word\0",
            b"invert\0",
        ],
    );
    let base = unsafe { runtime::install(27, code) };
    let flag: unsafe extern "C" fn(bool) -> u32 = unsafe { transmute(base.add(flag)) };
    let byte: unsafe extern "C" fn(u8) -> u32 = unsafe { transmute(base.add(byte)) };
    let word: unsafe extern "C" fn(u32) -> u32 = unsafe { transmute(base.add(word)) };
    let invert: unsafe extern "C" fn(bool) -> bool = unsafe { transmute(base.add(invert)) };
    for n in (0..=258u32).chain([1 << 31, u32::MAX]) {
        let low = n as u8;
        assert_eq!(unsafe { flag(n != 0) }, u32::from(n != 0));
        assert_eq!(unsafe { invert(n != 0) }, n == 0);
        assert_eq!(unsafe { byte(low) }, u32::from(low).min(2));
        assert_eq!(unsafe { word(n) }, n.min(2));
    }
}

pub unsafe fn log_sample(elf: &[u8]) -> *const u8 {
    unsafe { runtime::install(26, code(elf, b"logSample\0")) }
}

pub unsafe fn sample_or(elf: &[u8]) -> *const u8 {
    unsafe { runtime::install(12, code(elf, b"sampleOr\0")) }
}

#[path = "../../../book/src/examples/check-binary32-add.rs"]
mod binary32_reference;

pub unsafe fn binary32(elf: &[u8]) {
    type Add = unsafe extern "C" fn(u32, u32) -> u32;
    let add: Add = unsafe { transmute(runtime::install(23, code(elf, b"add_binary32\0"))) };
    assert_eq!(
        binary32_reference::check_pairs(|a, b| unsafe { add(a, b) }),
        0
    );
}

#[path = "../../../book/src/examples/check-byte-arithmetic.rs"]
mod byte_reference;

pub unsafe fn byte_arithmetic(elf: &[u8]) {
    type Report = unsafe extern "C" fn(u32, u32, u32) -> u32;
    let (code, [signed, unsigned]) = text(elf, [b"signed_byte\0", b"unsigned_byte\0"]);
    let base = unsafe { runtime::install(24, code) };
    let signed: Report = unsafe { transmute(base.add(signed)) };
    let unsigned: Report = unsafe { transmute(base.add(unsigned)) };
    let result = byte_reference::check_pairs(
        |op, a, b| unsafe { signed(op, a, b) },
        |op, a, b| unsafe { unsigned(op, a, b) },
    );
    assert_eq!(result, 0);
}

pub unsafe fn add_pair(elf: &[u8]) {
    type Add = unsafe extern "C" fn(u16, u8, u8) -> u16;
    let add: Add = unsafe { transmute(runtime::install(17, code(elf, b"addPair\0"))) };
    for pair in 0..=u16::MAX {
        let [hi, lo] = pair.to_be_bytes();
        for acc in [0, 0x8000, u16::MAX] {
            let sum = u32::from(acc) + u32::from(pair);
            let expected = (sum & 0xffff) + (sum >> 16);
            assert_eq!(unsafe { add(acc, hi, lo) }, expected as u16);
        }
    }
}

pub unsafe fn checked_byte(elf: &[u8]) {
    type Convert = unsafe extern "C" fn(i64) -> u16;
    let convert: Convert = unsafe { transmute(runtime::install(25, code(elf, b"checkedByte\0"))) };
    for x in -1..=256 {
        let expected = u8::try_from(x)
            .map(u16::from)
            .unwrap_or(if x < 0 { 256 } else { 257 });
        assert_eq!(unsafe { convert(x) }, expected);
    }
    assert_eq!(unsafe { convert(i64::MIN) }, 256);
    assert_eq!(unsafe { convert(i64::MAX) }, 257);
}

pub unsafe fn sat_add_i8(elf: &[u8]) {
    type Add = unsafe extern "C" fn(i8, i8) -> i8;
    let add: Add = unsafe { transmute(runtime::install(18, code(elf, b"satAddI8\0"))) };
    for a in i8::MIN..=i8::MAX {
        for b in i8::MIN..=i8::MAX {
            assert_eq!(unsafe { add(a, b) }, a.saturating_add(b));
        }
    }
}

pub unsafe fn sat_add8(elf: &[u8]) {
    type Add = unsafe extern "C" fn(u8, u8) -> u8;
    let add: Add = unsafe { transmute(runtime::install(16, code(elf, b"satAdd8\0"))) };
    for a in 0..=u8::MAX {
        for b in 0..=u8::MAX {
            assert_eq!(unsafe { add(a, b) }, a.saturating_add(b));
        }
    }
}

pub unsafe fn sat_add(elf: &[u8]) {
    type Add = unsafe extern "C" fn(u64, u64) -> u64;
    let add: Add = unsafe { transmute(runtime::install(13, code(elf, b"satAdd64\0"))) };
    let words = [
        0,
        1,
        42,
        u32::MAX as u64,
        1 << 32,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    for a in words {
        for b in words {
            assert_eq!(unsafe { add(a, b) }, a.saturating_add(b));
        }
    }
}

pub unsafe fn abs_bits(elf: &[u8]) {
    type Unary = unsafe extern "C" fn(u32) -> u32;
    let abs: Unary = unsafe { transmute(runtime::install(11, code(elf, b"absBits\0"))) };
    for bits in [0, 1, 0x3f80_0000, 0x7f80_0000, 0x7f80_1234, 0x7fc0_5678] {
        assert_eq!(unsafe { abs(bits) }, bits);
        assert_eq!(unsafe { abs(bits | 0x8000_0000) }, bits);
    }
}

pub unsafe fn checksum(elf: &[u8]) {
    type Sum = unsafe extern "C" fn(*const u8, usize) -> u32;
    let sum: Sum = unsafe { transmute(runtime::install(2, code(elf, b"checksum\0"))) };
    let bytes = [17, 42, 255];
    assert_eq!(unsafe { sum(bytes.as_ptr(), bytes.len()) }, 314);
    assert_eq!(unsafe { sum(core::ptr::null(), 0) }, 0);
}

unsafe extern "C" fn consume(position: *mut u32) -> u32 {
    // The caller grants exclusive access to one initialized counter.
    unsafe {
        let i = *position;
        *position = i + 1;
        match i {
            0 => 17,
            1 => 42,
            _ => u32::MAX,
        }
    }
}

pub unsafe fn countdown(elf: &[u8], bounded: bool) {
    type Next = unsafe extern "C" fn(*mut u32) -> u32;
    type Mix = unsafe extern "C" fn(*mut u32, u32, u32) -> u32;
    type Run = unsafe extern "C" fn(Next, *mut u32, Mix, *mut u32, u32) -> u32;
    unsafe extern "C" fn next(calls: *mut u32) -> u32 {
        unsafe { *calls += 1 };
        7
    }
    unsafe extern "C" fn mix(calls: *mut u32, x: u32, y: u32) -> u32 {
        unsafe { *calls += 1 };
        x.wrapping_sub(y)
    }

    let (slot, name): (_, &[u8]) = if bounded {
        (22, b"saturatingCountdown\0")
    } else {
        (21, b"countdown\0")
    };
    let run: Run = unsafe { transmute(runtime::install(slot, code(elf, name))) };
    for start in 0..256u32 {
        let mut resets = 0;
        let mut subtractions = 0;
        let result = unsafe { run(next, &mut resets, mix, &mut subtractions, start) };
        let mut n = start;
        let mut zeros = 0;
        let mut calls = 0;
        for _ in 0..24 {
            if n == 0 {
                n = 7;
                zeros += 1;
            } else if bounded {
                calls += if n == 1 { 1 } else { 2 };
                n = n.saturating_sub(3);
            } else {
                calls += 2;
                n = n.wrapping_sub(3);
            }
        }
        assert_eq!((result, resets, subtractions), (n, zeros, calls));
    }
}

pub unsafe fn machine(ram: &[u8], device: &[u8]) {
    type Delta = unsafe extern "C" fn(*const u8, *mut u8) -> u32;
    type Read = unsafe extern "C" fn(unsafe extern "C" fn(*mut u32) -> u32, *mut u32) -> u32;
    let delta: Delta = unsafe { transmute(runtime::install(3, code(ram, b"store_delta\0"))) };
    let read: Read = unsafe { transmute(runtime::install(4, code(device, b"read_second\0"))) };

    let mut bytes = [0, 0, 0, 0, 17, 0];
    let parent = bytes.as_mut_ptr();
    assert_eq!(unsafe { delta(parent, parent.add(5)) }, 0);
    assert_eq!(bytes, [0, 0, 0, 0, 17, 42]);
    assert_eq!(unsafe { delta(parent, parent.add(4)) }, 25);
    assert_eq!(bytes, [0, 0, 0, 0, 42, 42]);

    let mut position = 0;
    assert_eq!(unsafe { read(consume, &mut position) }, 42);
    assert_eq!(position, 2);
}

pub unsafe fn read_word(elf: &[u8]) {
    type Fail = unsafe extern "C" fn(*mut u32, u32) -> u32;
    type Read = unsafe extern "C" fn(*const u8, Fail, *mut u32, u32, u32, u32, u32) -> u32;
    unsafe extern "C" fn fail(state: *mut u32, code: u32) -> u32 {
        unsafe { *state = (*state << 4) | code };
        7
    }
    let read: Read = unsafe { transmute(runtime::install(5, code(elf, b"readWord\0"))) };
    #[repr(align(4))]
    struct Buffer([u8; 5]);
    let bytes = Buffer([0, 0x44, 0x33, 0x22, 0x11]);
    let base = bytes.0.as_ptr();
    let mut state = 0;
    assert_eq!(
        unsafe { read(base, fail, &mut state, 5, 1, 0, 0) },
        0x1122_3344
    );
    assert_eq!(
        unsafe { read(base, fail, &mut state, 5, 1, 1, 0) },
        0x4433_2211
    );
    assert_eq!(state, 0);
    assert_eq!(unsafe { read(base, fail, &mut state, 5, 1, 0, 1) }, 7);
    assert_eq!(
        unsafe { read(base, fail, &mut state, 5, u32::MAX, 0, 0) },
        7
    );
    assert_eq!(state, 0x21);
}

pub unsafe fn shift_word(elf: &[u8]) {
    type Shift = unsafe extern "C" fn(u32, u32, u32) -> u32;
    let shift: Shift = unsafe { transmute(runtime::install(6, code(elf, b"shiftWord\0"))) };
    let x = 0x8123_4567u32;
    for n in [0, 31, 32, 33, u32::MAX] {
        let k = n % 32;
        let expected = [
            x << k,
            x >> k,
            ((x as i32) >> k) as u32,
            x.rotate_left(k),
            x.rotate_right(k),
        ];
        for (op, value) in expected.into_iter().enumerate() {
            assert_eq!(unsafe { shift(op as u32, x, n) }, value);
        }
    }
}

pub unsafe fn update(elf: &[u8]) {
    type Update = unsafe extern "C" fn(*const u8, usize, u32) -> u32;
    let update: Update = unsafe { transmute(runtime::install(8, code(elf, b"crcUpdate\0"))) };
    let data = b"123456789";
    for split in 0..=data.len() {
        let (a, b) = data.split_at(split);
        let crc = unsafe { update(a.as_ptr(), a.len(), 0) };
        assert_eq!(unsafe { update(core::ptr::null(), 0, crc) }, crc);
        assert_eq!(unsafe { update(b.as_ptr(), b.len(), crc) }, 0xcbf4_3926);
    }
}

pub unsafe fn c_string_status(elf: &[u8]) {
    type Status = unsafe extern "C" fn(*const u8, usize) -> u32;
    let status: Status = unsafe { transmute(runtime::install(20, code(elf, b"cStringStatus\0"))) };
    assert_eq!(unsafe { status(core::ptr::null(), 0) }, 0);
    for bits in 0..=u16::MAX {
        let data = bits.to_le_bytes();
        let expected = match data {
            [0, _] => 2,
            [_, 0] => 1,
            _ => 0,
        };
        assert_eq!(unsafe { status(data.as_ptr(), data.len()) }, expected);
    }
}

pub unsafe fn choose_byte(elf: &[u8]) {
    type Choose = unsafe extern "C" fn(u32) -> u32;
    let choose: Choose = unsafe { transmute(runtime::install(19, code(elf, b"chooseByte\0"))) };
    for (flag, expected) in [(0, 255), (1, 42), (u32::MAX, 42)] {
        assert_eq!(unsafe { choose(flag) }, expected);
    }
}

pub unsafe fn read_at(elf: &[u8]) {
    type ReadAt = unsafe extern "C" fn(u32, u32, u32, u32) -> u32;
    let read: ReadAt = unsafe { transmute(runtime::install(15, code(elf, b"readWordAt\0"))) };
    for (index, expected) in [(0, 17), (1, 42), (2, 99), (u32::MAX, 99)] {
        assert_eq!(unsafe { read(index, 17, 42, 99) }, expected);
    }
}

pub unsafe fn digest(elf: &[u8]) {
    type Digest = unsafe extern "C" fn(*const u8, usize, u32, u32) -> u32;
    let digest: Digest = unsafe { transmute(runtime::install(14, code(elf, b"byteDigest\0"))) };
    let data = [0x80, 0xff, 1];
    for (factor, expected) in [(0, 126), (1, 426), (256, 0x2a80_ff01)] {
        assert_eq!(
            unsafe { digest(data.as_ptr(), data.len(), factor, 42) },
            expected
        );
        assert_eq!(
            unsafe { digest(core::ptr::null(), 0, factor, 42) },
            if factor == 0 { 0 } else { 42 }
        );
    }
}

pub unsafe fn join(elf: &[u8], checked: u32) {
    type Join = unsafe extern "C" fn(u32, u32) -> u32;
    let join: Join = unsafe { transmute(runtime::install(10, code(elf, b"joinBlock\0"))) };
    assert_eq!(unsafe { join(u32::MAX, 42) }, checked);
    let scan = |seed| (0..=255u32).fold(seed, |h: u32, b| h.wrapping_mul(257).wrapping_add(b));
    let right = scan(0);
    for left in [0, 1, 0x1234_5678, u32::MAX] {
        assert_eq!(unsafe { join(left, right) }, scan(left));
    }
}

pub unsafe fn patch(elf: &[u8]) {
    type Patch = unsafe extern "C" fn(*const u8, *mut u8, u32, u32, u32) -> u32;
    let patch: Patch = unsafe { transmute(runtime::install(9, code(elf, b"patchDelta\0"))) };
    let mut long = [255u8; 68];
    let p = long.as_mut_ptr();
    assert_eq!(
        unsafe { patch(p, p.add(67), 1, 67, 42) },
        42u32.wrapping_sub(255)
    );
    assert_eq!(long[67], 42);
    assert!(long[..67].iter().all(|&b| b == 255));
    for (slot, delta) in [(2, 25), (3, 0)] {
        let mut bytes = [0, 7, 17, 0];
        let p = bytes.as_mut_ptr();
        assert_eq!(unsafe { patch(p, p.add(slot), 1, 2, 0x12a) }, delta);
        let mut expected = [0, 7, 17, 0];
        expected[slot] = 42;
        assert_eq!(bytes, expected);
    }
    assert_eq!(
        unsafe { patch(core::ptr::null(), core::ptr::null_mut(), u32::MAX, 0, 42) },
        0
    );
}

pub unsafe fn crc32(elf: &[u8]) {
    type Checksum = unsafe extern "C" fn(u32, u32) -> u32;
    let crc: Checksum = unsafe { transmute(runtime::install(7, code(elf, b"crc32Words\0"))) };
    assert_eq!(unsafe { crc(0x3433_3231, 0x3837_3635) }, 0x9ae0_daaf);
    assert_eq!(unsafe { crc(0, 0) }, 0x6522_df69);
}
