// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![no_std]

unsafe extern "C" {
    fn sum(data: *const u8, len: usize) -> u32;
    fn update(data: *const u8, len: usize, seed: u32) -> u32;
    fn combine(left: u32, right: u32) -> u32;
}

#[unsafe(no_mangle)]
pub extern "C" fn run() -> u32 {
    let bytes = [17, 42, 255];
    let (first, rest) = bytes.split_at(1);
    // The linked folds borrow each slice only for the duration of the call.
    unsafe {
        let total = sum(bytes.as_ptr(), bytes.len());
        let seed = sum(first.as_ptr(), first.len());
        let resumed = update(rest.as_ptr(), rest.len(), seed);
        let combined = combine(seed, sum(rest.as_ptr(), rest.len()));
        if total == 314 && resumed == total && combined == total {
            42
        } else {
            0
        }
    }
}
