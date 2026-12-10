const IDS: [u8; 4] = [17, 42, 91, 128];

struct Handle(u8);
type Storage = [Option<Handle>; IDS.len()];

#[derive(Debug, Eq, PartialEq)]
enum Error {
    Allocation,
    CapacityOverflow,
    Acquire(usize),
}

#[derive(Debug, Eq, PartialEq)]
enum Event {
    Reserve,
    Acquire(usize),
    Close(u8),
    ReleaseStorage(usize),
}

struct Buffer<'a> {
    slots: &'a mut [Option<Handle>],
    len: usize,
}

fn retire(slots: &mut [Option<Handle>], trace: &mut Vec<Event>) {
    assert!(slots.iter().all(Option::is_none));
    trace.push(Event::ReleaseStorage(slots.len()));
}

impl<'a> Buffer<'a> {
    fn reserve(
        self,
        additional: usize,
        allocate: impl FnOnce(usize) -> Option<&'a mut [Option<Handle>]>,
        trace: &mut Vec<Event>,
    ) -> Result<Self, (Error, Self)> {
        let Some(required) = self.len.checked_add(additional) else {
            return Err((Error::CapacityOverflow, self));
        };
        if required <= self.slots.len() {
            return Ok(self);
        }
        trace.push(Event::Reserve);
        let Some(new) = allocate(required) else {
            return Err((Error::Allocation, self));
        };
        // The fixture allocator grants at least the requested number of vacant slots.
        assert!(new.len() >= required && new.iter().all(Option::is_none));
        for (old_slot, new_slot) in self.slots[..self.len].iter_mut().zip(new.iter_mut()) {
            *new_slot = old_slot.take();
        }
        retire(self.slots, trace);
        Ok(Buffer {
            slots: new,
            len: self.len,
        })
    }

    fn release(mut self, trace: &mut Vec<Event>) {
        while self.len > 0 {
            self.len -= 1;
            let handle = self.slots[self.len].take().unwrap();
            trace.push(Event::Close(handle.0));
        }
        retire(self.slots, trace);
    }
}

// A grant supplies four vacant slots. Each successful acquisition transfers
// one handle. The test handler completes every close and release synchronously.
fn build<'a>(
    grant: Option<&'a mut Storage>,
    fail_at: Option<usize>,
    trace: &mut Vec<Event>,
) -> Result<Buffer<'a>, Error> {
    trace.push(Event::Reserve);
    let slots = grant.ok_or(Error::Allocation)?;
    let mut buffer = Buffer { slots, len: 0 };
    for (index, id) in IDS.into_iter().enumerate() {
        trace.push(Event::Acquire(index));
        if fail_at == Some(index) {
            buffer.release(trace);
            return Err(Error::Acquire(index));
        }
        buffer.slots[index] = Some(Handle(id));
        buffer.len += 1;
    }
    Ok(buffer)
}

fn check_reserve(first: u8, second: u8) {
    let mut old = [Some(Handle(first)), Some(Handle(second)), None, None];
    let original = old.as_ptr();
    let buffer = Buffer {
        slots: &mut old,
        len: 2,
    };
    let mut trace = Vec::new();
    let should_not_allocate = |_| panic!("the existing allocation suffices or the count overflows");

    let buffer = buffer
        .reserve(2, should_not_allocate, &mut trace)
        .unwrap_or_else(|_| panic!("the two spare slots suffice"));
    let Err((Error::CapacityOverflow, buffer)) =
        buffer.reserve(usize::MAX, should_not_allocate, &mut trace)
    else {
        panic!("the required capacity exceeds usize");
    };
    assert!(trace.is_empty());

    let Err((Error::Allocation, buffer)) = buffer.reserve(3, |_| None, &mut trace) else {
        panic!("the allocator declined");
    };
    assert_eq!(buffer.slots.as_ptr(), original);
    assert_eq!((buffer.len, buffer.slots.len()), (2, 4));
    assert_eq!(buffer.slots[0].as_ref().unwrap().0, first);
    assert_eq!(buffer.slots[1].as_ref().unwrap().0, second);
    assert_eq!(trace, [Event::Reserve]);

    let mut replacement = [const { None }; 8];
    let new_address = replacement.as_ptr();
    let buffer = buffer
        .reserve(
            3,
            |required| {
                assert_eq!(required, 5);
                Some(&mut replacement)
            },
            &mut trace,
        )
        .unwrap_or_else(|_| panic!("the replacement grant fits"));
    assert_eq!(buffer.slots.as_ptr(), new_address);
    assert_eq!((buffer.len, buffer.slots.len()), (2, 8));
    assert!(buffer.slots[buffer.len..].iter().all(Option::is_none));
    assert_eq!(
        trace,
        [Event::Reserve, Event::Reserve, Event::ReleaseStorage(4)]
    );

    buffer.release(&mut trace);
    assert_eq!(
        &trace[3..],
        [
            Event::Close(second),
            Event::Close(first),
            Event::ReleaseStorage(8)
        ]
    );
    assert!(old.iter().chain(&replacement).all(Option::is_none));
}

fn main() {
    check_reserve(17, 42);
    check_reserve(9, 9);

    let mut trace = Vec::new();
    assert!(matches!(
        build(None, None, &mut trace),
        Err(Error::Allocation)
    ));
    assert_eq!(trace, [Event::Reserve]);

    let mut storage = [const { None }; IDS.len()];
    for failed in 0..IDS.len() {
        trace.clear();
        assert!(matches!(
            build(Some(&mut storage), Some(failed), &mut trace),
            Err(Error::Acquire(index)) if index == failed
        ));
        let mut expected = vec![Event::Reserve];
        expected.extend((0..=failed).map(Event::Acquire));
        expected.extend(IDS[..failed].iter().rev().copied().map(Event::Close));
        expected.push(Event::ReleaseStorage(IDS.len()));
        assert_eq!(trace, expected);
        assert!(storage.iter().all(Option::is_none));
    }

    trace.clear();
    let buffer = build(Some(&mut storage), None, &mut trace).unwrap();
    let mut expected = vec![Event::Reserve];
    expected.extend((0..IDS.len()).map(Event::Acquire));
    assert_eq!(trace, expected);
    assert_eq!(buffer.len, IDS.len());
    for (slot, id) in buffer.slots.iter().zip(IDS) {
        assert_eq!(slot.as_ref().unwrap().0, id);
    }
    buffer.release(&mut trace);
    expected.extend(IDS.into_iter().rev().map(Event::Close));
    expected.push(Event::ReleaseStorage(IDS.len()));
    assert_eq!(trace, expected);
    assert!(storage.iter().all(Option::is_none));
}
