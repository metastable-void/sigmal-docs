use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;
use std::task::Poll;

type Answer = Result<Option<u8>, ErrorKind>;

struct Next<'a, R>(&'a mut R);

enum Attempt<'a, R> {
    Waiting(Next<'a, R>),
    Complete(Answer),
}

impl<'a, R: Read> Next<'a, R> {
    fn attempt(self) -> Attempt<'a, R> {
        let mut byte = [0];
        match self.0.read(&mut byte) {
            Ok(1) => Attempt::Complete(Ok(Some(byte[0]))),
            Ok(0) => Attempt::Complete(Ok(None)),
            Ok(_) => panic!("reader exceeded its one-byte grant"),
            Err(e) if e.kind() == ErrorKind::WouldBlock => Attempt::Waiting(self),
            Err(e) => Attempt::Complete(Err(e.kind())),
        }
    }
}

// The comparison also checks whether the caller owes another poll of this request.
fn compare<'a, R>(actual: Attempt<'a, R>, expected: Poll<Answer>) -> Option<Next<'a, R>> {
    match (actual, expected) {
        (Attempt::Waiting(next), Poll::Pending) => Some(next),
        (Attempt::Complete(got), Poll::Ready(want)) => {
            assert_eq!(got, want);
            None
        }
        (Attempt::Waiting(_), Poll::Ready(want)) => panic!("still waiting for {want:?}"),
        (Attempt::Complete(got), Poll::Pending) => panic!("completed early with {got:?}"),
    }
}

struct Queue<'a> {
    unread: &'a [u8],
    writers: usize,
}

impl Queue<'_> {
    fn next(&mut self) -> Poll<Answer> {
        if let Some((&byte, rest)) = self.unread.split_first() {
            self.unread = rest;
            Poll::Ready(Ok(Some(byte)))
        } else if self.writers == 0 {
            Poll::Ready(Ok(None))
        } else {
            Poll::Pending
        }
    }
}

// A deterministic failure followed by one successful read on the same handle.
struct FailingOnce(Option<ErrorKind>);

impl Read for FailingOnce {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() {
            return Ok(0);
        }
        if let Some(error) = self.0.take() {
            return Err(error.into());
        }
        out[0] = 42;
        Ok(1)
    }
}

fn main() -> io::Result<()> {
    let (mut reader, writer) = UnixStream::pair()?;
    reader.set_nonblocking(true)?;
    let mut last_writer = writer.try_clone()?;
    let mut queue = Queue {
        unread: &[],
        writers: 2,
    };

    // This adapter has no registered wakeup or in-flight read between attempts.
    {
        let _cancelled = compare(Next(&mut reader).attempt(), queue.next()).expect("empty queue");
    }
    last_writer.write_all(&[99])?;
    queue.unread = &[99];
    assert!(compare(Next(&mut reader).attempt(), queue.next()).is_none());

    let pending = compare(Next(&mut reader).attempt(), queue.next()).expect("live writers");
    drop(writer);
    queue.writers -= 1;
    let pending = compare(pending.attempt(), queue.next()).expect("one writer remains");

    let bytes = [17, 0, 42];
    last_writer.write_all(&bytes)?;
    queue.unread = &bytes;
    drop(last_writer);
    queue.writers -= 1;

    assert!(compare(pending.attempt(), queue.next()).is_none());
    for _ in 1..bytes.len() {
        assert!(compare(Next(&mut reader).attempt(), queue.next()).is_none());
    }
    let end = queue.next();
    assert_eq!(end, Poll::Ready(Ok(None)));
    assert!(compare(Next(&mut reader).attempt(), end).is_none());

    for error in [ErrorKind::PermissionDenied, ErrorKind::Interrupted] {
        let mut source = FailingOnce(Some(error));
        let failed = Next(&mut source).attempt();
        assert!(compare(failed, Poll::Ready(Err(error))).is_none());
        let retry = Next(&mut source).attempt();
        assert!(compare(retry, Poll::Ready(Ok(Some(42)))).is_none());
    }
    Ok(())
}
