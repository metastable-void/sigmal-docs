#![cfg_attr(target_arch = "wasm32", no_std)]

#[path = "comment-scanner.rs"]
mod comments;

#[path = "quoted-token.rs"]
mod quotes;

use comments::{Kind, Source};
use core::str;
use quotes::{scalars, source, Error, Quote};

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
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

fn check_quote<I: Iterator<Item = Result<char, Error>>>(
    mut src: Source<I>,
    form: Quote,
    expected: Result<&[u8], Error>,
    rest: &str,
) {
    let first = src.take().unwrap().unwrap();
    assert_eq!(src.quote_after(first), Ok(Some(form)));
    let mut bytes = expected.unwrap_or_default().iter().copied();
    let outcome = src.quoted(form, |byte| {
        if expected.is_ok() {
            assert_eq!(bytes.next(), Some(byte));
        }
    });
    assert_eq!(outcome, expected.map(|_| ()));
    if outcome.is_ok() {
        assert_eq!(bytes.next(), None);
        for c in rest.chars() {
            assert_eq!(src.take(), Ok(Some(c)));
        }
        assert_eq!(src.take(), Ok(None));
    }
}

fn quoted_sample(data: &[u8], form: Quote, expected: Result<&[u8], Error>, rest: &str) {
    for cut in 0..=data.len() {
        let chunks = [&data[..cut], &[], &data[cut..]];
        check_quote(source(chunks.into_iter(), false), form, expected, rest);
    }
    check_quote(source(data.chunks(1), false), form, expected, rest);
    if let Ok(text) = str::from_utf8(data) {
        let decoded = Source {
            chars: text.chars().map(Ok).peekable(),
            offset: 0,
        };
        check_quote(decoded, form, expected, rest);
    }
}

#[cfg_attr(target_arch = "wasm32", no_mangle)]
pub extern "C" fn check_quotes() {
    use Error::{Escape, InteriorNul, NonAsciiByte, Utf8};
    use Quote::{Bytes, Name, Text, C};

    let key = b"a`::\r\n";
    quoted_sample(b"`a\\u{60}::\r\n`;", Name, Ok(key), ";");
    quoted_sample(br#"`a\u{60}::\r\n`"#, Name, Ok(key), "");
    quoted_sample(br#""a`::\r\n""#, Text, Ok(key), "");
    quoted_sample(b"`a\\`::\n`", Name, Ok(b"a`::\n"), "");
    quoted_sample(br#""\u{22}\u{5c}n"::x"#, Text, Ok(b"\"\\n"), "::x");
    quoted_sample(b"``", Name, Ok(b""), "");
    quoted_sample(br#"b"\x4142\x00\xFF""#, Bytes, Ok(b"A42\0\xff"), "");
    quoted_sample(br#"c"\xe9""#, C, Ok(b"\xe9\0"), "");
    quoted_sample(br#"c"\x41""#, C, Ok(b"A\0"), "");
    quoted_sample(br#"c"\u{0000e9}""#, C, Ok(b"\xc3\xa9\0"), "");
    quoted_sample("c\"é\"".as_bytes(), C, Ok(b"\xc3\xa9\0"), "");
    quoted_sample("c\"\u{feff}\"".as_bytes(), C, Ok(b"\xef\xbb\xbf\0"), "");
    quoted_sample(b"b\"\r\n\"", Bytes, Ok(b"\r\n"), "");
    quoted_sample(b"\"\r\n\"", Text, Ok(b"\r\n"), "");
    quoted_sample(b"c\"\r\n\"", C, Ok(b"\r\n\0"), "");
    quoted_sample(br#""\u{10ffff}""#, Text, Ok(b"\xf4\x8f\xbf\xbf"), "");

    quoted_sample(br#"c"\0""#, C, Err(InteriorNul), "");
    quoted_sample(br#"c"\x00""#, C, Err(InteriorNul), "");
    quoted_sample(br#"c"\u{0}""#, C, Err(InteriorNul), "");
    quoted_sample(br#"b"\u{41}""#, Bytes, Err(Escape), "");
    quoted_sample("b\"é\"".as_bytes(), Bytes, Err(NonAsciiByte), "");
    quoted_sample(br#"`\x41`"#, Name, Err(Escape), "");
    quoted_sample(br#""\u{0000041}""#, Text, Err(Escape), "");
    quoted_sample(br#""\u{d800}""#, Text, Err(Escape), "");
    quoted_sample(br#""\u{110000}""#, Text, Err(Escape), "");
    quoted_sample(br#"c"\x4"#, C, Err(Escape), "");
    quoted_sample(br#"c"\u{e"#, C, Err(Escape), "");
    quoted_sample(b"b\"\xff\"", Bytes, Err(Utf8), "");
    quoted_sample(b"c\"\xc3", C, Err(Utf8), "");
    quoted_sample(b"\"\\\r\n\"", Text, Err(Escape), "");

    // A failed read leaves open both a scalar escape and a UTF-8 sequence.
    for prefix in [&b"c\"\\u{e"[..], &b"c\"\\x4"[..], &b"c\"\xc3"[..]] {
        check_quote(source(prefix.chunks(1), true), C, Err(Error::Delivery), "");
    }

    let mut src = source(br#"b::[note]::"::[""#.chunks(1), false);
    let first = src.take().unwrap().unwrap();
    assert_eq!(src.quote_after(first), Ok(None));
    assert_eq!(src.at_colon(), Ok((Kind::Block, 4..8)));
    check_quote(src, Text, Ok(b"::["), "");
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

fn doc_location<I: Iterator<Item = Result<char, Error>>>(mut src: Source<I>) {
    assert!(src.eat('\u{feff}').unwrap());
    assert_eq!(src.at_colon(), Ok((Kind::DocLine, 6..12)));
    assert!(src.eat('\r').unwrap() && src.eat('\n').unwrap());
    assert_eq!(src.offset, 14);
}

#[cfg_attr(target_arch = "wasm32", no_mangle)]
pub extern "C" fn check_comments() {
    let doc = "\u{feff}:::µ🦀\r\n";
    for cut in 0..=doc.len() {
        let (left, right) = doc.as_bytes().split_at(cut);
        doc_location(source([left, &[], right].into_iter(), false));
    }
    doc_location(Source {
        chars: doc.chars().map(Ok).peekable(),
        offset: 0,
    });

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
    check_quotes();
}
