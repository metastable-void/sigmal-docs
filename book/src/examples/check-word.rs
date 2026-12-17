// Run each native function and give the same arguments and expected results
// to the Wasm interpreter. The linked modules have the names used below.
type Fail = unsafe extern "C" fn(*mut u32, u32) -> u32;

unsafe extern "C" {
    fn readWord(
        base: *const u8,
        fail: Fail,
        state: *mut u32,
        len: u32,
        at: u32,
        order: u32,
        aligned: u32,
    ) -> u32;
    fn patchDelta(read: *const u8, write: *mut u8, start: u32, len: u32, value: u32) -> u32;
    fn joinBlock(left: u32, right: u32) -> u32;
    fn crc32Words(lo: u32, hi: u32) -> u32;
    fn crcUpdate(data: *const u8, len: usize, previous: u32) -> u32;
    fn byteDigest(data: *const u8, len: usize, factor: u32, seed: u32) -> u32;
    fn chooseByte(flag: u32) -> u32;
    fn cStringStatus(data: *const u8, len: usize) -> u32;
    fn readWordAt(index: u32, x: u32, y: u32, fallback: u32) -> u32;
    fn shiftWord(op: u32, x: u32, n: u32) -> u32;
}

unsafe extern "C" fn record(state: *mut u32, code: u32) -> u32 {
    unsafe { *state = (*state << 4) | code };
    u32::MAX
}

// Scan bytes from the high end of the register. Sigmal uses the reflected
// polynomial and shifts right, so this also checks the bit order.
fn checksum(bytes: &[u8], previous: u32) -> u32 {
    let mut crc = !previous.reverse_bits();
    for byte in bytes {
        crc ^= u32::from(byte.reverse_bits()) << 24;
        for _ in 0..8 {
            let high = crc >> 31;
            crc = (crc << 1) ^ (high * 0x04c1_1db7);
        }
    }
    (!crc).reverse_bits()
}

// Place the final byte at the end of the Wasm page. An empty tail
// starts at 65536. Native calls use null for every empty chunk.
fn chunks() {
    let bytes = b"123456789\x00\x80\xff";
    let call = |start: usize, end: usize, previous: u32| {
        let data = &bytes[start..end];
        let ptr = if data.is_empty() {
            core::ptr::null()
        } else {
            data.as_ptr()
        };
        let actual = unsafe { crcUpdate(ptr, data.len(), previous) };
        let expected = checksum(data, previous);
        assert_eq!(actual, expected, "{start}..{end} after {previous:#x}");
        let offset = 65536 - bytes.len() + start;
        println!(
            "(assert_return (invoke $update \"crcUpdate\" (i32.const {offset}) \
            (i32.const {}) (i32.const {previous})) (i32.const {expected}))",
            data.len()
        );
        actual
    };
    assert_eq!(call(0, 9, 0), 0xcbf4_3926);
    for seed in [0, 0x8000_0000, 0xdead_beef, u32::MAX] {
        for end in 0..=bytes.len() {
            let whole = call(0, end, seed);
            for split in 0..=end {
                let prefix = call(0, split, seed);
                assert_eq!(call(split, end, prefix), whole);
            }
        }
    }
}

// Use every suffix, including an empty slice just past the last Wasm byte.
fn digests() {
    let bytes = [0u8, 128, 255, 1, 2, 3, 4];
    for start in 0..=bytes.len() {
        let data = &bytes[start..];
        let ptr = if data.is_empty() {
            core::ptr::null()
        } else {
            data.as_ptr()
        };
        let offset = 65536 - data.len();
        for factor in [0, 1, 2, 256, 257, u32::MAX] {
            for seed in [0u32, 42, 0x8000_0000, u32::MAX] {
                let expected = if factor == 0 {
                    data.iter().fold(0, |s, &b| s ^ u32::from(b))
                } else {
                    data.iter().fold(seed, |s, &b| {
                        s.wrapping_mul(factor).wrapping_add(u32::from(b))
                    })
                };
                let actual = unsafe { byteDigest(ptr, data.len(), factor, seed) };
                assert_eq!(actual, expected, "{start} {factor} {seed}");
                println!(
                    "(assert_return (invoke $digest \"byteDigest\" (i32.const {offset}) \
                    (i32.const {}) (i32.const {factor}) (i32.const {seed})) (i32.const {expected}))",
                    data.len()
                );
            }
        }
    }
}

// Compare the delta and the entire buffer for every window and store slot.
fn patches() {
    let initial = [0u8, 7, 17, 0, 255, 128, 1, 2];
    for start in 0..=initial.len() {
        for end in start..=initial.len() {
            let len = end - start;
            for slot in 0..initial.len() {
                for value in [0u32, 0x12a, u32::MAX] {
                    let mut bytes = initial;
                    let p = bytes.as_mut_ptr();
                    let delta =
                        unsafe { patchDelta(p, p.add(slot), start as u32, len as u32, value) };
                    let mut expected = initial;
                    if len != 0 {
                        expected[slot] = value as u8;
                    }
                    let change = if (start..end).contains(&slot) {
                        u32::from(expected[slot]).wrapping_sub(u32::from(initial[slot]))
                    } else {
                        0
                    };
                    assert_eq!(
                        (delta, bytes),
                        (change, expected),
                        "{start}..{end} at {slot}"
                    );
                    println!(
                        "(assert_return (invoke $patcher \"patch\" (i32.const {start}) \
                        (i32.const {len}) (i32.const {slot}) (i32.const {value})) \
                        (i32.const {change}) (i64.const {}))",
                        u64::from_le_bytes(expected)
                    );
                }
            }
        }
    }
    assert_eq!(
        unsafe { patchDelta(core::ptr::null(), core::ptr::null_mut(), u32::MAX, 0, 42) },
        0
    );
}

// The right-hand block starts at zero. A direct scan of the same bytes
// from the left-hand state must give the combined hash.
fn joins() {
    for pattern in 0..=255u8 {
        let block: [u8; 256] = core::array::from_fn(|i| pattern.wrapping_mul(i as u8));
        let scan = |seed| {
            block.iter().fold(seed, |h: u32, &b| {
                h.wrapping_mul(257).wrapping_add(u32::from(b))
            })
        };
        let right = scan(0);
        for left in [0, 1, 0x1234_5678, u32::MAX] {
            let expected = scan(left);
            assert_eq!(unsafe { joinBlock(left, right) }, expected);
            println!(
                "(assert_return (invoke $join \"joinBlock\" (i32.const {left}) \
                (i32.const {right})) (i32.const {expected}))"
            );
        }
    }
}

fn c_strings() {
    let bytes = b"A\0B\0\xff\0\0\x80";
    for start in 0..=bytes.len() {
        for end in start..=bytes.len() {
            let data = &bytes[start..end];
            let expected = if core::ffi::CStr::from_bytes_with_nul(data).is_ok() {
                1
            } else if data.contains(&0) {
                2
            } else {
                0
            };
            let ptr = if data.is_empty() {
                core::ptr::null()
            } else {
                data.as_ptr()
            };
            assert_eq!(
                unsafe { cStringStatus(ptr, data.len()) },
                expected,
                "{start}..{end}"
            );
            let offset = 65536 - bytes.len() + start;
            println!(
                "(assert_return (invoke $terminated \"cStringStatus\" (i32.const {offset}) \
                (i32.const {})) (i32.const {expected}))",
                data.len()
            );
        }
    }
}

fn lookups() {
    for index in [0, 1, 2, 3, 1 << 31, u32::MAX] {
        let first = if index == 0 { 255 } else { 42 };
        assert_eq!(unsafe { chooseByte(index) }, first);
        println!(
            "(assert_return (invoke $choice \"chooseByte\" (i32.const {index})) (i32.const {first}))"
        );
        for (x, y, fallback) in [(17, 42, 99), (u32::MAX, 0, 1), (0, 1 << 31, u32::MAX)] {
            let expected = [x, y].get(index as usize).copied().unwrap_or(fallback);
            assert_eq!(unsafe { readWordAt(index, x, y, fallback) }, expected);
            println!(
                "(assert_return (invoke $index \"readWordAt\" (i32.const {index}) \
                (i32.const {x}) (i32.const {y}) (i32.const {fallback})) (i32.const {expected}))"
            );
        }
    }
}

fn main() {
    c_strings();
    lookups();
    joins();
    chunks();
    digests();
    patches();
    // The decoder in check-machine.wast uses the same nine bytes.
    #[repr(align(4))]
    struct Data([u8; 9]);
    let bytes = Data([0, 0x44, 0x33, 0x22, 0x11, 255, 255, 255, 255]);
    for len in 0..=9u32 {
        for i in (0..=9u32).chain([u32::MAX - 2, u32::MAX]) {
            for (order, aligned) in [
                (0, 0),
                (1, 0),
                (0, 1),
                (1, 1),
                (2, 0),
                (0x100, 2),
                (0, 0x8000_0000),
                (0x8000_0000, 0x100),
            ] {
                let (word, code) = if u64::from(i) + 4 > u64::from(len) {
                    (u32::MAX, 1)
                } else if aligned != 0 && i % 4 != 0 {
                    (u32::MAX, 2)
                } else {
                    let b = bytes.0[i as usize..][..4].try_into().unwrap();
                    (
                        if order == 0 {
                            u32::from_le_bytes(b)
                        } else {
                            u32::from_be_bytes(b)
                        },
                        0,
                    )
                };
                let mut state = 0;
                let value = unsafe {
                    let ptr = if len == 0 {
                        core::ptr::null()
                    } else {
                        bytes.0.as_ptr()
                    };
                    readWord(ptr, record, &mut state, len, i, order, aligned)
                };
                assert_eq!((value, state), (word, code));
                println!(
                    "(assert_return (invoke $decoder \"read\" (i32.const {len}) (i32.const {i}) \
                    (i32.const {order}) (i32.const {aligned})) (i32.const {word}) (i32.const {code}))"
                );
            }
        }
    }

    for x in [0u32, 1, 0x7fff_ffff, 0x8000_0000, 0x8123_4567, u32::MAX] {
        for n in (0..=64u32).chain([0x8000_0000, u32::MAX]) {
            let k = n % 32;
            let expected = [
                x << k,
                x >> k,
                ((x as i32) >> k) as u32,
                x.rotate_left(k),
                x.rotate_right(k),
            ];
            for (op, answer) in expected.into_iter().enumerate() {
                assert_eq!(
                    unsafe { shiftWord(op as u32, x, n) },
                    answer,
                    "{op}({x}, {n})"
                );
                println!(
                    "(assert_return (invoke $shifts \"shiftWord\" (i32.const {op}) \
                    (i32.const {x}) (i32.const {n})) (i32.const {answer}))"
                );
            }
        }
    }

    let samples = [
        0,
        u64::MAX,
        u64::from_le_bytes(*b"12345678"),
        u64::from_le_bytes(*b"87654321"),
    ];
    for n in samples.into_iter().chain((0..64).map(|i| 1u64 << i)) {
        let lo = n as u32;
        let hi = (n >> 32) as u32;
        let expected = checksum(&n.to_le_bytes(), 0);
        assert_eq!(unsafe { crc32Words(lo, hi) }, expected, "{n:#018x}");
        println!(
            "(assert_return (invoke $crc \"crc32Words\" (i32.const {lo}) (i32.const {hi})) \
            (i32.const {expected}))"
        );
    }
}
