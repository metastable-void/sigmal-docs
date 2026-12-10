#![cfg_attr(target_arch = "wasm32", no_std)]

use core::iter::{from_fn, Peekable};
use core::ops::Range;
use core::str;

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Error {
    Delivery,
    Utf8,
    Unterminated,
    PositionTooLarge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Colon,
    Line,
    DocLine,
    Block,
    DocBlock,
}

// Decode across chunks. The provider ends the stream with None and reports failure with Err.
fn scalars(
    mut bytes: impl Iterator<Item = Result<u8, Error>>,
) -> impl Iterator<Item = Result<char, Error>> {
    from_fn(move || {
        let mut buf = [0_u8; 4];
        for i in 0..buf.len() {
            buf[i] = match bytes.next() {
                Some(Ok(byte)) => byte,
                Some(Err(error)) => return Some(Err(error)),
                None if i == 0 => return None,
                None => return Some(Err(Error::Utf8)),
            };
            match str::from_utf8(&buf[..=i]) {
                Ok(text) => return text.chars().next().map(Ok),
                Err(error) if error.error_len().is_some() => return Some(Err(Error::Utf8)),
                Err(_) => {} // A subsequent byte can complete this scalar.
            }
        }
        Some(Err(Error::Utf8))
    })
}

struct Source<I: Iterator<Item = Result<char, Error>>> {
    chars: Peekable<I>,
    offset: usize,
}

impl<I: Iterator<Item = Result<char, Error>>> Source<I> {
    fn peek(&mut self) -> Result<Option<char>, Error> {
        self.chars.peek().copied().transpose()
    }

    fn take(&mut self) -> Result<Option<char>, Error> {
        let next = self.chars.next().transpose()?;
        if let Some(c) = next {
            self.offset = self
                .offset
                .checked_add(c.len_utf8())
                .ok_or(Error::PositionTooLarge)?;
        }
        Ok(next)
    }

    fn eat(&mut self, c: char) -> Result<bool, Error> {
        if self.peek()? == Some(c) {
            self.take()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn run(&mut self, c: char) -> Result<usize, Error> {
        let start = self.offset;
        while self.eat(c)? {}
        Ok((self.offset - start) / c.len_utf8())
    }

    // Called at a colon outside a quoted form. Leave the next token or line ending buffered.
    fn at_colon(&mut self) -> Result<(Kind, Range<usize>), Error> {
        let opening = self.offset;
        let width = self.run(':')?;
        assert!(width > 0, "expected a colon at this position");
        if width == 1 {
            return Ok((Kind::Colon, opening..self.offset));
        }
        if !self.eat('[')? {
            let start = self.offset;
            while !matches!(self.peek()?, None | Some('\r' | '\n')) {
                self.take()?;
            }
            let kind = if width == 3 {
                Kind::DocLine
            } else {
                Kind::Line
            };
            return Ok((kind, start..self.offset));
        }

        let doc = width == 2 && self.eat('[')?;
        let brackets = if doc { 2 } else { 1 };
        let start = self.offset;
        loop {
            match self.peek()? {
                None => return Err(Error::Unterminated),
                Some(']') => {
                    let count = self.run(']')?;
                    let after_brackets = self.offset;
                    if count >= brackets && self.run(':')? == width {
                        let kind = if doc { Kind::DocBlock } else { Kind::Block };
                        return Ok((kind, start..after_brackets - brackets));
                    }
                }
                Some(_) => {
                    self.take()?;
                }
            }
        }
    }
}

fn source<'a>(
    chunks: impl Iterator<Item = &'a [u8]> + 'a,
    failed: bool,
) -> Source<impl Iterator<Item = Result<char, Error>> + 'a> {
    let bytes = chunks
        .flatten()
        .copied()
        .map(Ok)
        .chain(failed.then_some(Err(Error::Delivery)));
    Source {
        chars: scalars(bytes).peekable(),
        offset: 0,
    }
}

fn check<I: Iterator<Item = Result<char, Error>>>(
    text: &str,
    kind: Kind,
    body: &str,
    rest: &str,
    mut src: Source<I>,
) {
    let (actual, span) = src.at_colon().unwrap();
    assert_eq!(actual, kind);
    assert_eq!(&text[span], body);
    assert_eq!(&text[src.offset..], rest);
    for c in rest.chars() {
        assert_eq!(src.take(), Ok(Some(c)));
    }
    assert_eq!(src.take(), Ok(None));
}

fn sample(text: &str, kind: Kind, body: &str, rest: &str) {
    let data = text.as_bytes();
    for cut in 0..=data.len() {
        let src = source([&data[..cut], &[], &data[cut..]].into_iter(), false);
        check(text, kind, body, rest, src);
    }
    check(text, kind, body, rest, source(data.chunks(1), false));
}

fn failure(data: &[u8], failed: bool, expected: Error) {
    for cut in 0..=data.len() {
        let mut src = source([&data[..cut], &[], &data[cut..]].into_iter(), failed);
        assert_eq!(src.at_colon(), Err(expected));
    }
}

fn long_fence() {
    let width = 258;
    let fence = core::iter::repeat_n(b':', width);
    let bytes = fence
        .clone()
        .chain(*b"[a]::b]")
        .chain(fence)
        .chain([b'z'])
        .map(Ok);
    let mut src = Source {
        chars: scalars(bytes).peekable(),
        offset: 0,
    };
    assert_eq!(src.at_colon(), Ok((Kind::Block, width + 1..width + 6)));
    assert_eq!(src.take(), Ok(Some('z')));
}

#[cfg_attr(target_arch = "wasm32", no_mangle)]
pub extern "C" fn check_comments() {
    use Kind::*;
    sample(":T", Colon, ":", "T");
    sample("::", Line, "", "");
    sample("::::[α]::::é", Block, "α", "é");
    sample(
        ":::note\u{2028}more\r\nx",
        DocLine,
        "note\u{2028}more",
        "\r\nx",
    );
    sample("::::line\u{85}end", Line, "line\u{85}end", "");
    sample(":: [note]", Line, " [note]", "");
    sample("::[note]::", Block, "note", "");
    sample("::[note]::42", Block, "note", "42");
    sample("::[note]:::continued]::7", Block, "note]:::continued", "7");
    sample(
        "::[note]:::\ncontinued]::x",
        Block,
        "note]:::\ncontinued",
        "x",
    );
    sample("::[x]::::[y]::", Block, "x]::::[y", "");
    sample(":::[[x]:::z", Block, "[x", "z");
    sample("::[[a]::b]]]::z", DocBlock, "a]::b]", "z");

    long_fence();

    let mut later_error = source(b"::[x]::z".chunks(1), true);
    assert_eq!(later_error.at_colon(), Ok((Block, 3..4)));
    assert_eq!(later_error.take(), Ok(Some('z')));
    assert_eq!(later_error.take(), Err(Error::Delivery));

    failure(b"::[note]:::", false, Error::Unterminated);
    failure(b"::[[a]::", false, Error::Unterminated);
    failure(b"::[note]::", true, Error::Delivery);
    failure(b":::note", true, Error::Delivery);
    failure(b"::[unfinished", true, Error::Delivery);
    failure(b"::\xc2", false, Error::Utf8);
    failure(b"::\xc2", true, Error::Delivery);
    failure(b"::[\xc0\xaf]::", false, Error::Utf8);
}

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    check_comments();
}
