unsafe extern "C" {
    fn binary32_bits(value: f32) -> u32;
    fn binary32_from_bits(bits: u32) -> f32;
    fn binary64_bits(value: f64) -> u64;
    fn binary64_from_bits(bits: u64) -> f64;
    fn checked_add8(a: i32, b: i32) -> i32;
    fn wrapping_add8(a: i32, b: i32) -> i32;
    fn saturating_add8(a: i32, b: i32) -> i32;
    fn store_delta(parent: *mut u8, view: *mut u8) -> i32;
    fn read_second(read: extern "C" fn(&mut u32) -> i32, state: &mut u32) -> i32;
}

extern "C" fn consume(position: &mut u32) -> i32 {
    let i = *position;
    *position += 1;
    match i {
        0 => 17,
        1 => 42,
        _ => -1,
    }
}

fn main() {
    for a in -128..=127 {
        for b in -128..=127 {
            let sum: i32 = a + b;
            let checked = if (-128..=127).contains(&sum) {
                sum
            } else {
                128
            };
            let wrapped = (sum + 128).rem_euclid(256) - 128;
            unsafe {
                assert_eq!(checked_add8(a, b), checked, "checked {a} + {b}");
                assert_eq!(wrapping_add8(a, b), wrapped, "wrapping {a} + {b}");
                assert_eq!(
                    saturating_add8(a, b),
                    sum.clamp(-128, 127),
                    "saturating {a} + {b}"
                );
            }
        }
    }

    for bits in [
        0,
        0x8000_0000,
        1,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_0001,
        0x7fc0_0002,
        0xffc0_0001,
        0xbfa0_0000,
        0x7f80_0001,
    ] {
        unsafe {
            assert_eq!(binary32_bits(f32::from_bits(bits)), bits);
            assert_eq!(binary32_from_bits(bits).to_bits(), bits);
        }
    }

    for bits in [
        0,
        0x8000_0000_0000_0000,
        1,
        0x7ff0_0000_0000_0000,
        0xfff0_0000_0000_0000,
        0x7ff8_0000_0000_0001,
        0x7ff8_0000_0000_0002,
        0xfff8_0000_0000_0001,
        0xbff4_0000_0000_0000,
        0x7ff0_0000_0000_0001,
    ] {
        unsafe {
            assert_eq!(binary64_bits(f64::from_bits(bits)), bits);
            assert_eq!(binary64_from_bits(bits).to_bits(), bits);
        }
    }

    let mut ram = [0, 0, 0, 0, 17, 0];
    let parent = ram.as_mut_ptr();
    unsafe {
        assert_eq!(store_delta(parent, parent.add(5)), 0);
        assert_eq!(ram, [0, 0, 0, 0, 17, 42]);
        assert_eq!(store_delta(parent, parent.add(4)), 25);
        assert_eq!(ram, [0, 0, 0, 0, 42, 42]);
    }

    let mut position = 0;
    assert_eq!(unsafe { read_second(consume, &mut position) }, 42);
    assert_eq!(position, 2);
}
