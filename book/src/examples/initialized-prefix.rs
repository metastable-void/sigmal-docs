const IDS: [u8; 4] = [17, 42, 91, 128];

struct Handle(u8);
type Storage = [Option<Handle>; IDS.len()];

#[derive(Debug, Eq, PartialEq)]
enum Error {
    Allocation,
    Acquire(usize),
}

#[derive(Debug, Eq, PartialEq)]
enum Event {
    Reserve,
    Acquire(usize),
    Close(u8),
    ReleaseStorage,
}

struct Buffer<'a> {
    slots: &'a mut Storage,
    len: usize,
}

impl Buffer<'_> {
    fn release(mut self, trace: &mut Vec<Event>) {
        while self.len > 0 {
            self.len -= 1;
            let handle = self.slots[self.len].take().unwrap();
            trace.push(Event::Close(handle.0));
        }
        trace.push(Event::ReleaseStorage);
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

fn main() {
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
        expected.push(Event::ReleaseStorage);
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
    expected.push(Event::ReleaseStorage);
    assert_eq!(trace, expected);
    assert!(storage.iter().all(Option::is_none));
}
