#![no_std]

#[derive(Clone, Copy)]
struct Bytes<S> {
    base: S,
    len: usize,
}

#[derive(Clone, Copy)]
struct Fold<S> {
    step: fn(u32, u8) -> u32,
    seed: u32,
    input: Bytes<S>,
}

impl<S> Fold<S> {
    fn run(self, mut read: impl FnMut(&S, usize) -> u8) -> u32 {
        let mut acc = self.seed;
        for i in 0..self.input.len {
            acc = (self.step)(acc, read(&self.input.base, i));
        }
        acc
    }
}

/// The caller lends a stable, readable range in one live allocation for the
/// whole call. A zero length requires no storage and may have a null base.
#[no_mangle]
pub unsafe extern "C" fn checksum(base: *const u8, len: usize) -> u32 {
    make(Bytes { base, len }).run(|p, i| unsafe { *p.wrapping_add(i) })
}
