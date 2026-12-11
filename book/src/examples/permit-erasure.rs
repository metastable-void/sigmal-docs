#![no_std]

struct LeftPermit;
struct RightPermit;

struct Pair {
    left: LeftPermit,
    right: RightPermit,
}

const _: () = assert!(core::mem::size_of::<Pair>() == 0);

enum Kept {
    Left(LeftPermit),
    Right(RightPermit),
}

// The C caller supplies the handler state and records each event.
unsafe extern "C" {
    fn return_left(state: &mut u32);
    fn return_right(state: &mut u32);
    fn mark(state: &mut u32);
}

fn give_left(_: LeftPermit, state: &mut u32) {
    // Each callback borrows the live state for this invocation only.
    unsafe { return_left(state) }
}

fn give_right(_: RightPermit, state: &mut u32) {
    unsafe { return_right(state) }
}

fn choose(keep_left: bool, pair: Pair, state: &mut u32) -> Kept {
    if keep_left {
        give_right(pair.right, state);
        Kept::Left(pair.left)
    } else {
        give_left(pair.left, state);
        Kept::Right(pair.right)
    }
}

fn finish(kept: Kept, state: &mut u32) {
    match kept {
        Kept::Left(permit) => give_left(permit, state),
        Kept::Right(permit) => give_right(permit, state),
    }
}

fn pair() -> Pair {
    Pair {
        left: LeftPermit,
        right: RightPermit,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn reference(first: bool, second: bool, reverse: bool, state: &mut u32) {
    let a = choose(first, pair(), state);
    let b = choose(second, pair(), state);
    unsafe { mark(state) };
    let (next, last) = if reverse { (b, a) } else { (a, b) };
    finish(next, state);
    finish(last, state);
}

#[unsafe(no_mangle)]
pub extern "C" fn choose_tag(keep_left: bool, state: &mut u32) -> bool {
    if keep_left {
        unsafe { return_right(state) };
    } else {
        unsafe { return_left(state) };
    }
    keep_left
}

#[unsafe(no_mangle)]
pub extern "C" fn finish_tag(left: bool, state: &mut u32) {
    if left {
        unsafe { return_left(state) };
    } else {
        unsafe { return_right(state) };
    }
}
