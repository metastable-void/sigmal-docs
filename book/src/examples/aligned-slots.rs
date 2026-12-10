#![no_std]
#![forbid(unsafe_code)]

use core::alloc::Layout;
use core::mem::{self, MaybeUninit};
use core::num::NonZeroUsize;

type Byte = MaybeUninit<u8>;

// Carve whole slots, including each slot's trailing padding, from an exclusive suffix.
pub fn take_slots<'a>(
    remaining: &mut &'a mut [Byte],
    layout: Layout,
    count: NonZeroUsize,
) -> Option<&'a mut [Byte]> {
    let stride = NonZeroUsize::new(layout.pad_to_align().size())?;
    let extent = stride.get().checked_mul(count.get())?;
    let padding = remaining.as_ptr().align_offset(layout.align());
    if extent > remaining.len().checked_sub(padding)? {
        return None;
    }

    let (_, aligned) = mem::take(remaining).split_at_mut(padding);
    let (slots, suffix) = aligned.split_at_mut(extent);
    *remaining = suffix;
    Some(slots)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[repr(C, align(16))]
    struct Storage([Byte; 16]);

    // Find the first aligned start by visiting positions in the original backing block.
    #[test]
    fn check_subregions() {
        let mut storage = Storage([Byte::uninit(); 16]);
        let base = storage.0.as_ptr().addr();
        for start in 0..=16 {
            for end in start..=16 {
                for align in [1, 2, 4, 8, 16] {
                    for size in 1..=5 {
                        let layout = Layout::from_size_align(size, align).unwrap();
                        let stride = (size..).find(|n| n % align == 0).unwrap();
                        for count in 1..=5 {
                            let extent = count * stride;
                            let expected =
                                (start..end).find(|pos| pos % align == 0 && pos + extent <= end);
                            let mut remaining = &mut storage.0[start..end];
                            let result =
                                take_slots(&mut remaining, layout, count.try_into().unwrap());
                            assert_eq!(
                                result.map(|slots| (slots.as_ptr().addr() - base, slots.len())),
                                expected.map(|pos| (pos, extent))
                            );
                            let cursor = expected.map_or(start, |pos| pos + extent);
                            assert_eq!(remaining.as_ptr().addr() - base, cursor);
                            assert_eq!(remaining.len(), end - cursor);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn grants_survive_the_next_request() {
        let mut storage = Storage([Byte::uninit(); 16]);
        let layout = Layout::from_size_align(3, 4).unwrap();
        let mut remaining = &mut storage.0[1..12];
        let overflow = NonZeroUsize::new(usize::MAX / 4 + 1).unwrap();
        assert!(take_slots(&mut remaining, layout, overflow).is_none());
        assert!(take_slots(&mut remaining, layout, 3.try_into().unwrap()).is_none());

        let first = take_slots(&mut remaining, layout, NonZeroUsize::MIN).unwrap();
        let second = take_slots(&mut remaining, layout, NonZeroUsize::MIN).unwrap();
        assert!(remaining.is_empty());

        // Both grants can be used after the second allocation.
        let left = first[0].write(17);
        let right = second[0].write(42);
        assert_eq!((*left, *right), (17, 42));
    }
}
