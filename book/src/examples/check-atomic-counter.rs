use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

unsafe extern "C" {
    fn next_ticket(counter: *mut u32) -> u32;
    fn advance_ticket(counter: *mut u32);
}

fn main() {
    let counter = AtomicU32::new(u32::MAX);
    assert_eq!(unsafe { next_ticket(counter.as_ptr()) }, u32::MAX);
    assert_eq!(counter.load(Ordering::Relaxed), 0);
    unsafe { advance_ticket(counter.as_ptr()) };
    assert_eq!(counter.load(Ordering::Relaxed), 1);

    const PER_CALLER: u32 = 4096;
    let counter = AtomicU32::new(0);
    let mut tickets = thread::scope(|scope| {
        let run = || {
            (0..PER_CALLER)
                .map(|_| unsafe { next_ticket(counter.as_ptr()) })
                .collect::<Vec<_>>()
        };
        let first = scope.spawn(run);
        let second = scope.spawn(run);
        let mut tickets = first.join().unwrap();
        let remaining = second.join().unwrap();
        assert!(tickets.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(remaining.windows(2).all(|pair| pair[0] < pair[1]));
        tickets.extend(remaining);
        tickets
    });
    tickets.sort_unstable();
    assert!(tickets.into_iter().eq(0..2 * PER_CALLER));
    assert_eq!(counter.load(Ordering::Relaxed), 2 * PER_CALLER);
}
