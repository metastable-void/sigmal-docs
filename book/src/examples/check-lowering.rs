unsafe extern "C" {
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
