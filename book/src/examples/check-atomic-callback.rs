use std::ffi::c_void;
use std::sync::Barrier;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

unsafe extern "C" {
    fn ticket(next: unsafe extern "C" fn(*mut c_void) -> u32, state: *mut c_void) -> u32;
}

unsafe extern "C" fn next(state: *mut c_void) -> u32 {
    // SAFETY: request passes a live AtomicU32 and waits for ticket to return.
    let counter = unsafe { &*state.cast::<AtomicU32>() };
    counter.fetch_add(1, Ordering::Relaxed)
}

fn request(counter: &AtomicU32) -> u32 {
    unsafe { ticket(next, counter as *const AtomicU32 as *mut c_void) }
}

fn main() {
    let counter = AtomicU32::new(u32::MAX);
    assert_eq!(request(&counter), u32::MAX);
    assert_eq!(counter.load(Ordering::Relaxed), 0);
    let _ = request(&counter);
    assert_eq!(counter.load(Ordering::Relaxed), 1);

    const PER_CALLER: u32 = 4096;
    let counter = AtomicU32::new(0);
    let ready = Barrier::new(2);
    let mut tickets = thread::scope(|scope| {
        let run = || {
            ready.wait();
            (0..PER_CALLER)
                .map(|_| request(&counter))
                .collect::<Vec<_>>()
        };
        let first = scope.spawn(run);
        let second = scope.spawn(run);
        let mut tickets = first.join().unwrap();
        tickets.extend(second.join().unwrap());
        tickets
    });
    tickets.sort_unstable();
    assert!(tickets.into_iter().eq(0..2 * PER_CALLER));
    assert_eq!(counter.load(Ordering::Relaxed), 2 * PER_CALLER);
}
