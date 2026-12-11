use core::cell::Cell;

const IDS: [u8; 4] = [17, 42, 91, 128];

struct Handle(u8);

#[derive(Debug, Eq, PartialEq)]
enum Error {
    Allocation,
    CapacityOverflow,
    Acquire(usize),
}

#[derive(Debug, Eq, PartialEq)]
enum Event {
    Reserve(&'static str, usize),
    Acquire(usize),
    Close(u8),
    ReleaseStorage(&'static str, usize),
}

// Each pool can lend one block and accept it back. The two pools use the same code.
struct Pool<'s> {
    name: &'static str,
    free: Cell<Option<&'s mut [Option<Handle>]>>,
}

impl<'s> Pool<'s> {
    fn new(name: &'static str, slots: Option<&'s mut [Option<Handle>]>) -> Self {
        Self {
            name,
            free: Cell::new(slots),
        }
    }

    fn allocate(&self, required: usize, trace: &mut Vec<Event>) -> Option<Grant<'_, 's>> {
        trace.push(Event::Reserve(self.name, required));
        let slots = self.free.take()?;
        if slots.len() < required {
            self.free.set(Some(slots));
            return None;
        }
        assert!(slots.iter().all(Option::is_none));
        Some(Grant {
            issuer: self,
            slots,
        })
    }
}

struct Grant<'p, 's> {
    issuer: &'p Pool<'s>,
    slots: &'s mut [Option<Handle>],
}

impl Grant<'_, '_> {
    fn retire(self, trace: &mut Vec<Event>) {
        assert!(self.slots.iter().all(Option::is_none));
        trace.push(Event::ReleaseStorage(self.issuer.name, self.slots.len()));
        assert!(self.issuer.free.replace(Some(self.slots)).is_none());
    }
}

struct Buffer<'p, 's> {
    grant: Grant<'p, 's>,
    len: usize,
}

impl<'p, 's> Buffer<'p, 's> {
    fn reserve<'r>(
        self,
        additional: usize,
        pool: &'r Pool<'s>,
        trace: &mut Vec<Event>,
    ) -> Result<Buffer<'r, 's>, (Error, Self)>
    where
        'p: 'r,
    {
        let Some(required) = self.len.checked_add(additional) else {
            return Err((Error::CapacityOverflow, self));
        };
        if required <= self.grant.slots.len() {
            return Ok(self);
        }
        let Some(new) = pool.allocate(required, trace) else {
            return Err((Error::Allocation, self));
        };
        for (old_slot, new_slot) in self.grant.slots[..self.len]
            .iter_mut()
            .zip(new.slots.iter_mut())
        {
            *new_slot = old_slot.take();
        }
        self.grant.retire(trace);
        Ok(Buffer {
            grant: new,
            len: self.len,
        })
    }

    fn release(mut self, trace: &mut Vec<Event>) {
        while self.len > 0 {
            self.len -= 1;
            let handle = self.grant.slots[self.len].take().unwrap();
            trace.push(Event::Close(handle.0));
        }
        self.grant.retire(trace);
    }
}

// A grant supplies four vacant slots. Each successful acquisition transfers
// one handle. The test handler completes every close and release synchronously.
fn build<'p, 's>(
    pool: &'p Pool<'s>,
    fail_at: Option<usize>,
    trace: &mut Vec<Event>,
) -> Result<Buffer<'p, 's>, Error> {
    let grant = pool.allocate(IDS.len(), trace).ok_or(Error::Allocation)?;
    let mut buffer = Buffer { grant, len: 0 };
    for (index, id) in IDS.into_iter().enumerate() {
        trace.push(Event::Acquire(index));
        if fail_at == Some(index) {
            buffer.release(trace);
            return Err(Error::Acquire(index));
        }
        buffer.grant.slots[index] = Some(Handle(id));
        buffer.len += 1;
    }
    Ok(buffer)
}

fn check_reserve(first: u8, second: u8) {
    let mut old = [const { None }; 4];
    let mut replacement = [const { None }; 8];
    let original = old.as_ptr();
    let new_address = replacement.as_ptr();
    let a = Pool::new("A", Some(&mut old));
    let b = Pool::new("B", Some(&mut replacement));
    let mut trace = Vec::new();
    let grant = a.allocate(4, &mut trace).unwrap();
    grant.slots[0] = Some(Handle(first));
    grant.slots[1] = Some(Handle(second));
    let buffer = Buffer { grant, len: 2 };
    let occupied = b.allocate(1, &mut trace).unwrap();
    trace.clear();

    let buffer = buffer
        .reserve(2, &b, &mut trace)
        .unwrap_or_else(|_| panic!("the two spare slots suffice"));
    let Err((Error::CapacityOverflow, buffer)) = buffer.reserve(usize::MAX, &b, &mut trace) else {
        panic!("the required capacity exceeds usize");
    };
    assert!(trace.is_empty());

    let Err((Error::Allocation, buffer)) = buffer.reserve(3, &b, &mut trace) else {
        panic!("the allocator declined");
    };
    assert_eq!(buffer.grant.slots.as_ptr(), original);
    assert_eq!((buffer.len, buffer.grant.slots.len()), (2, 4));
    assert_eq!(buffer.grant.slots[0].as_ref().unwrap().0, first);
    assert_eq!(buffer.grant.slots[1].as_ref().unwrap().0, second);
    assert_eq!(trace, [Event::Reserve("B", 5)]);
    assert!(core::ptr::eq(buffer.grant.issuer, &a));

    occupied.retire(&mut trace);
    trace.clear();
    let buffer = buffer
        .reserve(3, &b, &mut trace)
        .unwrap_or_else(|_| panic!("the replacement grant fits"));
    assert_eq!(buffer.grant.slots.as_ptr(), new_address);
    assert_eq!((buffer.len, buffer.grant.slots.len()), (2, 8));
    assert!(buffer.grant.slots[buffer.len..].iter().all(Option::is_none));
    assert_eq!(
        trace,
        [Event::Reserve("B", 5), Event::ReleaseStorage("A", 4)]
    );

    buffer.release(&mut trace);
    assert_eq!(
        &trace[2..],
        [
            Event::Close(second),
            Event::Close(first),
            Event::ReleaseStorage("B", 8)
        ]
    );
    let returned_a = a.allocate(4, &mut trace).unwrap();
    let returned_b = b.allocate(8, &mut trace).unwrap();
    assert_eq!(returned_a.slots.as_ptr(), original);
    assert_eq!(returned_b.slots.as_ptr(), new_address);
    returned_a.retire(&mut trace);
    returned_b.retire(&mut trace);
}

fn main() {
    check_reserve(17, 42);
    check_reserve(9, 9);

    let mut trace = Vec::new();
    assert!(matches!(
        build(&Pool::new("A", None), None, &mut trace),
        Err(Error::Allocation)
    ));
    assert_eq!(trace, [Event::Reserve("A", 4)]);

    let mut storage = [const { None }; IDS.len()];
    let pool = Pool::new("A", Some(&mut storage));
    for failed in 0..IDS.len() {
        trace.clear();
        assert!(matches!(
            build(&pool, Some(failed), &mut trace),
            Err(Error::Acquire(index)) if index == failed
        ));
        let mut expected = vec![Event::Reserve("A", 4)];
        expected.extend((0..=failed).map(Event::Acquire));
        expected.extend(IDS[..failed].iter().rev().copied().map(Event::Close));
        expected.push(Event::ReleaseStorage("A", IDS.len()));
        assert_eq!(trace, expected);
    }

    trace.clear();
    let buffer = build(&pool, None, &mut trace).unwrap();
    let mut expected = vec![Event::Reserve("A", 4)];
    expected.extend((0..IDS.len()).map(Event::Acquire));
    assert_eq!(trace, expected);
    assert_eq!(buffer.len, IDS.len());
    for (slot, id) in buffer.grant.slots.iter().zip(IDS) {
        assert_eq!(slot.as_ref().unwrap().0, id);
    }
    // The error returns the original buffer, which can outlive this allocator.
    let buffer = {
        let temporary = Pool::new("temporary", None);
        let Err((Error::Allocation, original)) = buffer.reserve(1, &temporary, &mut trace) else {
            panic!("the temporary pool has no storage");
        };
        original
    };
    expected.push(Event::Reserve("temporary", IDS.len() + 1));
    buffer.release(&mut trace);
    expected.extend(IDS.into_iter().rev().map(Event::Close));
    expected.push(Event::ReleaseStorage("A", IDS.len()));
    assert_eq!(trace, expected);
    assert!(storage.iter().all(Option::is_none));
}
