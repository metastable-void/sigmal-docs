// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Source tokens use Unicode 17.0.0, independent of the compiler host.
use crate::syntax::Literal;
use alloc::{string::String, vec::Vec};
use core::ops::Range;
use quoted::Quote;
#[path = "lexer/comments.rs"]
mod comments;
#[path = "lexer/quoted.rs"]
mod quoted;
#[path = "lexer/stream.rs"]
mod stream;
#[path = "lexer/unicode.rs"]
mod unicode;
pub(crate) use stream::lex as lex_stream;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ReadError {
    InvalidUtf8(u64, u64),
    SourceLimit(u64),
    ProviderFailed(u64),
}

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub span: Range<usize>,
    pub kind: Kind,
}
#[derive(Clone, Eq, PartialEq, Debug)]
pub(crate) enum Kind {
    Literal(Literal),
    Name(String),
    Number(String),
    Punct(String),
    Eof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HighlightKind {
    Variable,
    Number,
    String,
    Comment,
    Operator,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HighlightSpan {
    pub span: Range<usize>,
    pub kind: HighlightKind,
}

fn digits(b: &[u8], i: &mut usize, base: u32) -> bool {
    let mut last = false;
    let mut valid = true;
    while let Some(&c) = b.get(*i) {
        if c == b'_' {
            valid &= last;
            last = false;
        } else if (c as char).is_digit(base) {
            last = true;
        } else {
            break;
        }
        *i += 1;
    }
    valid && last
}
fn number(s: &str, start: usize) -> Result<usize, crate::Diagnostic> {
    let b = s.as_bytes();
    let (base, mut i) = match b.get(..2) {
        Some(b"0b") => (2, 2),
        Some(b"0o") => (8, 2),
        Some(b"0x") => (16, 2),
        _ => (10, 0),
    };
    let mut valid = digits(b, &mut i, base);
    if valid && base == 10 {
        if b.get(i) == Some(&b'.') && b.get(i + 1).is_some_and(u8::is_ascii_digit) {
            i += 1;
            valid &= digits(b, &mut i, 10);
        }
        if valid && matches!(b.get(i), Some(b'e' | b'E')) {
            i += 1;
            if matches!(b.get(i), Some(b'+' | b'-')) {
                i += 1;
            }
            valid &= digits(b, &mut i, 10);
        }
    }
    let before = i;
    i += run_len(&s[i..], name_continue);
    if !valid || i != before {
        return Err(crate::Diagnostic::new(
            start..start + i,
            "malformed numeral",
        ));
    }
    Ok(i)
}

// Alternating inclusive starts and exclusive ends. An odd number of
// boundaries at or below c puts c inside a range.
fn contains(bounds: &[u32], c: char) -> bool {
    bounds.partition_point(|&n| n <= c as u32) % 2 == 1
}

fn name_start(c: char) -> bool {
    if c.is_ascii() {
        c.is_ascii_alphabetic() || c == '_'
    } else {
        contains(unicode::XID_START, c)
    }
}

fn name_continue(c: char) -> bool {
    if c.is_ascii() {
        c.is_ascii_alphanumeric() || c == '_'
    } else {
        contains(unicode::XID_CONTINUE, c)
    }
}

fn symbol(c: char) -> bool {
    if c.is_ascii() {
        b"!#$%&'*+,-/<=>?@[]^|~".contains(&(c as u8))
    } else {
        contains(unicode::SYMBOL, c)
    }
}

fn whitespace(c: char) -> bool {
    if c.is_ascii() {
        matches!(c, '\t'..='\r' | ' ')
    } else {
        contains(unicode::WHITE_SPACE, c)
    }
}

fn run_len(s: &str, accepts: impl Fn(char) -> bool) -> usize {
    s.find(|c| !accepts(c)).unwrap_or(s.len())
}

// DECISION(2026-12-31): Reserve at the old guest threshold before extending the token cap. Why: the 8 MiB guest still accepts 32,768 tokens and fails the next allocation cleanly. Rejected: changing only the cap (it moves the first large reserve and breaks that guest).
// shortcut: materialized tokens stop at 65,536; use checked storage before accepting unbounded source units.
const MAX_TOKENS: usize = 65_536;

fn reserve_token(tokens: &mut Vec<Token>, span: &Range<usize>) -> Result<(), crate::Diagnostic> {
    if tokens.len() >= MAX_TOKENS {
        return Err(crate::Diagnostic::limit("token limit exceeded").at(span));
    }
    let reserved = if matches!(tokens.len(), 16_384 | 32_768) {
        tokens.try_reserve_exact(tokens.len() + 1)
    } else {
        tokens.try_reserve(1)
    };
    reserved.map_err(|_| crate::Diagnostic::limit("cannot allocate tokens").at(span))
}

pub(crate) fn lex(input: &str) -> Result<Vec<Token>, crate::Diagnostic> {
    scan(input, false, |_| {})
}

/// Highlight lexemes in source order, skipping malformed numerals and invalid characters.
pub fn highlight(input: &str) -> Vec<HighlightSpan> {
    let mut spans = Vec::new();
    let _ = scan(input, true, |span| spans.push(span));
    spans
}

fn scan(
    input: &str,
    recover: bool,
    mut emit: impl FnMut(HighlightSpan),
) -> Result<Vec<Token>, crate::Diagnostic> {
    let mut out = Vec::new();
    let mut i = if input.starts_with('\u{feff}') { 3 } else { 0 };
    while i < input.len() {
        let start = i;
        let s = &input[i..];
        let c = s.chars().next().unwrap();
        if whitespace(c) {
            i += c.len_utf8();
            continue;
        }
        if s.starts_with("::") {
            let mut source = comments::Source::new(s.chars().map(Ok::<_, comments::FenceError>), i);
            source.at_colon().map_err(|_| {
                emit(HighlightSpan {
                    span: start..source.offset,
                    kind: HighlightKind::Comment,
                });
                crate::Diagnostic::new(start..source.offset, "unterminated block comment")
            })?;
            emit(HighlightSpan {
                span: start..source.offset,
                kind: HighlightKind::Comment,
            });
            i = source.offset;
            continue;
        }
        let kind = if let Some((form, len)) = Quote::prefix(s) {
            let mut source =
                comments::Source::new(s[len..].chars().map(Ok::<_, quoted::Error>), i + len);
            let mut bytes = Vec::new();
            if let Err(error) = source.quoted(form, |byte| {
                bytes
                    .try_reserve(1)
                    .map_err(|_| quoted::Error::Allocation)?;
                bytes.push(byte);
                Ok(())
            }) {
                drop(bytes);
                let span = start..source.offset;
                emit(HighlightSpan {
                    span: span.clone(),
                    kind: if form == Quote::Name {
                        HighlightKind::Variable
                    } else {
                        HighlightKind::String
                    },
                });
                let message = match error {
                    quoted::Error::Allocation => {
                        return Err(
                            crate::Diagnostic::limit("cannot allocate quoted token").at(&span)
                        );
                    }
                    quoted::Error::TokenLimit => {
                        return Err(crate::Diagnostic::limit("token byte limit exceeded").at(&span));
                    }
                    quoted::Error::Read(_) => unreachable!("slice lexer cannot fail to read"),
                    quoted::Error::PositionTooLarge => {
                        return Err(crate::Diagnostic::limit("source position too large").at(&span));
                    }
                    quoted::Error::InteriorNul => "interior NUL in C string",
                    quoted::Error::NonAsciiByte => "non-ASCII character in byte string",
                    quoted::Error::Escape => "invalid escape",
                    quoted::Error::Unterminated => "unterminated quoted token",
                };
                return Err(crate::Diagnostic::new(span, message));
            }
            i = source.offset;
            // Only byte and C strings admit raw byte escapes.
            match form {
                Quote::Name => Kind::Name(String::from_utf8(bytes).unwrap()),
                Quote::Text => Kind::Literal(Literal::Text(String::from_utf8(bytes).unwrap())),
                Quote::Bytes => Kind::Literal(Literal::Bytes(bytes.into())),
                Quote::C => Kind::Literal(Literal::CString(bytes.into())),
            }
        } else {
            let (kind, n): (fn(String) -> Kind, usize) = if s.starts_with("...") {
                (Kind::Punct, 3)
            } else if c.is_ascii_digit() {
                let n = match number(s, start) {
                    Ok(n) => n,
                    Err(error) if recover && error.span.end > i => {
                        i = error.span.end;
                        continue;
                    }
                    Err(error) => return Err(error),
                };
                (Kind::Number, n)
            } else if name_start(c) {
                let n = run_len(s, name_continue);
                (
                    if &s[..n] == "_" {
                        Kind::Punct
                    } else {
                        Kind::Name
                    },
                    n,
                )
            } else if symbol(c) {
                let n = run_len(s, symbol);
                (
                    if matches!(
                        &s[..n],
                        "=" | "->" | "=>" | "&" | "$" | "@" | "#" | "^" | "&@" | "#@"
                    ) {
                        Kind::Punct
                    } else {
                        Kind::Name
                    },
                    n,
                )
            } else if c.is_ascii() && b"\\.{}():;".contains(&(c as u8)) {
                (Kind::Punct, 1)
            } else {
                if recover {
                    i += c.len_utf8();
                    continue;
                }
                return Err(crate::Diagnostic::new(
                    i..i + c.len_utf8(),
                    "invalid source character",
                ));
            };
            i += n;
            let mut spelling = String::new();
            spelling.try_reserve_exact(n).map_err(|_| {
                crate::Diagnostic::limit("cannot allocate token spelling").at(&(start..i))
            })?;
            spelling.push_str(&s[..n]);
            kind(spelling)
        };
        reserve_token(&mut out, &(start..i))?;
        let highlight = match &kind {
            Kind::Literal(_) => Some(HighlightKind::String),
            Kind::Number(_) => Some(HighlightKind::Number),
            Kind::Name(_) if symbol(c) => Some(HighlightKind::Operator),
            Kind::Name(_) => Some(HighlightKind::Variable),
            Kind::Punct(p) if matches!(p.as_str(), "=" | "->" | "=>") => {
                Some(HighlightKind::Operator)
            }
            Kind::Punct(_) | Kind::Eof => None,
        };
        if let Some(kind) = highlight {
            emit(HighlightSpan {
                span: start..i,
                kind,
            });
        }
        out.push(Token {
            span: start..i,
            kind,
        });
    }
    out.try_reserve(1)
        .map_err(|_| crate::Diagnostic::limit("cannot allocate tokens"))?;
    out.push(Token {
        span: i..i,
        kind: Kind::Eof,
    });
    Ok(out)
}
#[cfg(test)]
impl Token {
    fn spelling(&self) -> &str {
        match &self.kind {
            Kind::Name(text) | Kind::Number(text) | Kind::Punct(text) => text,
            Kind::Eof => "",
            Kind::Literal(_) => panic!("expected a spelling"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn sigmal_token_seed_matches_ascii_syntax() {
        fn records(bytes: &[u8]) -> Vec<(u8, u64, u64)> {
            let (parts, remainder) = bytes.as_chunks::<17>();
            assert!(remainder.is_empty());
            parts
                .iter()
                .map(|part| {
                    (
                        part[0],
                        u64::from_le_bytes(part[1..9].try_into().unwrap()),
                        u64::from_le_bytes(part[9..17].try_into().unwrap()),
                    )
                })
                .collect()
        }
        fn expected(source: &str) -> Vec<(u8, u64, u64)> {
            lex(source)
                .unwrap()
                .into_iter()
                .map(|token| {
                    let kind = match token.kind {
                        Kind::Name(_) => {
                            if source.as_bytes()[token.span.start].is_ascii_alphabetic()
                                || source.as_bytes()[token.span.start] == b'_'
                            {
                                1
                            } else {
                                3
                            }
                        }
                        Kind::Number(_) => 2,
                        Kind::Literal(Literal::Bytes(_)) => 132,
                        Kind::Eof => 5,
                        Kind::Punct(punct) => match punct.as_str() {
                            "->" => 128,
                            "=>" => 129,
                            "&@" => 130,
                            "#@" => 131,
                            _ if punct.len() == 1 => punct.as_bytes()[0],
                            _ => panic!("unsupported source punctuation: {punct}"),
                        },
                        Kind::Literal(_) => panic!("unsupported literal in ASCII seed fixture"),
                    };
                    (kind, token.span.start as u64, token.span.end as u64)
                })
                .collect()
        }
        let mut compiler = crate::Compiler::new();
        compiler.limits.steps = 10_000_000;
        compiler.limits.nodes = 1_000_000;
        let seed = include_str!("../../book/src/examples/program-token-seed.sigmal");
        let checked = compiler.check(seed.as_bytes()).unwrap();
        let run = |pieces: Vec<&[u8]>| {
            let mut session = checked.session().unwrap();
            let mut output = Vec::new();
            for piece in pieces {
                let mut frame = vec![1];
                frame.extend_from_slice(piece);
                output.extend(session.step(&frame).unwrap().unwrap());
            }
            output.extend(session.step(&[0]).unwrap().unwrap());
            records(&output)
        };
        for fixture in [
            "->",
            "->>",
            "=>",
            "=->",
            "&@",
            "&@@",
            "((",
            "_",
            "_a",
            "x:T",
            ":",
            ":: note\r\nz",
            "\\ . { } ( ) : ;",
            "!~ < > [ ]",
            "a_1 12",
            "0 012 0b1010 0o777 0x10 0xCAFE",
            "0; (0b0) 0x1:T 0o7",
            "b b1 b_ b:T b.x bb",
            "b\"\" b\"x\" b\"x\"b\"y\"",
            "b\"::\" :: b\"x",
            "+b\"x\" b\"\\xAF\"",
            "=",
            "&",
            "$",
            "@",
            "#",
            "^",
            "#@",
            "-",
            "%",
            "'",
            "*",
            "+",
            ",",
            "/",
            "?",
            "|",
        ] {
            let wanted = expected(fixture);
            for split in 0..=fixture.len() {
                assert_eq!(
                    run(vec![
                        &fixture.as_bytes()[..split],
                        &fixture.as_bytes()[split..]
                    ]),
                    wanted,
                    "{fixture:?} split {split}"
                );
            }
            assert_eq!(
                run(fixture
                    .as_bytes()
                    .iter()
                    .map(core::slice::from_ref)
                    .collect()),
                wanted
            );
        }
        for source in [b"->".as_slice(), b":>".as_slice()] {
            let mut session = checked.session().unwrap();
            let mut output = session.step(&[1, source[0]]).unwrap().unwrap();
            assert_eq!(
                records(&session.step(&[2]).unwrap().unwrap_err()),
                [(251, 1, 1)]
            );
            output.extend(session.step(&[1, source[1]]).unwrap().unwrap());
            output.extend(session.step(&[0]).unwrap().unwrap());
            assert_eq!(
                records(&output),
                expected(core::str::from_utf8(source).unwrap())
            );
        }
        for (source, code, at) in [
            ("1.5", 250, 1),
            ("1_000", 248, 1),
            ("0xG", 248, 2),
            ("0b2", 248, 2),
            ("0o8", 248, 2),
            ("0x1g", 248, 3),
            ("0x;", 248, 2),
            ("0\"", 250, 1),
            ("0x1\"", 250, 3),
            ("0é", 250, 1),
            ("...", 250, 1),
            ("::[x]::", 250, 2),
            ("é", 250, 0),
            (":: café", 250, 6),
        ] {
            let mut session = checked.session().unwrap();
            let mut output = Vec::new();
            let mut rejected = false;
            for byte in source.as_bytes() {
                let frame = [1, *byte];
                match session.step(&frame).unwrap() {
                    Ok(bytes) => output.extend(bytes),
                    Err(bytes) => {
                        output.extend(bytes);
                        rejected = true;
                        break;
                    }
                }
            }
            assert!(rejected, "{source:?}");
            assert_eq!(records(&output), [(code, at, at)], "{source:?}");
        }
        for source in ["0b", "0o", "0x"] {
            let mut session = checked.session().unwrap();
            let mut frame = vec![1];
            frame.extend_from_slice(source.as_bytes());
            assert!(session.step(&frame).unwrap().unwrap().is_empty());
            assert_eq!(
                records(&session.step(&[0]).unwrap().unwrap_err()),
                [(248, source.len() as u64, source.len() as u64)]
            );
        }
        let snapshots = include_str!("../tests/token-source-hashes.h");
        for (source, prefix) in [
            (seed, "#define TOKEN_SEED_HASH UINT64_C("),
            (
                include_str!("../../book/src/examples/program-token-replay.sigmal"),
                "#define TOKEN_REPLAY_HASH UINT64_C(",
            ),
        ] {
            let expected_hash = snapshots
                .lines()
                .find_map(|line| line.trim().strip_prefix(prefix))
                .and_then(|number| number.strip_suffix(')'))
                .unwrap()
                .parse::<u64>()
                .unwrap();
            let hash = expected(source)
                .into_iter()
                .flat_map(|(kind, start, end)| {
                    [kind]
                        .into_iter()
                        .chain(start.to_le_bytes())
                        .chain(end.to_le_bytes())
                })
                .fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
                    (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
                });
            assert_eq!(hash, expected_hash);
        }
    }

    #[test]
    fn sigmal_token_seed_keeps_ranges_across_chunks_and_read_failures() {
        const BASE: u64 = 0xffff_fffc;
        fn records(bytes: &[u8]) -> Vec<(u8, u64, u64)> {
            let (parts, remainder) = bytes.as_chunks::<17>();
            assert!(remainder.is_empty());
            parts
                .iter()
                .map(|part| {
                    (
                        part[0],
                        u64::from_le_bytes(part[1..9].try_into().unwrap()),
                        u64::from_le_bytes(part[9..17].try_into().unwrap()),
                    )
                })
                .collect()
        }
        let mut compiler = crate::Compiler::new();
        compiler.limits.steps = 10_000_000;
        compiler.limits.nodes = 1_000_000;
        let seed = include_str!("../../book/src/examples/program-token-seed.sigmal");
        let checked = compiler
            .check(
                seed.replace(
                    "offset = 0 : U64; first = 0 : U64;",
                    "offset = 0xffff_fffc : U64; first = 0xffff_fffc : U64;",
                )
                .as_bytes(),
            )
            .unwrap();
        for target in [crate::Target::X86_64, crate::Target::Wasm32] {
            crate::Export::new("tokenSeed", 0)
                .retained_program_ir(&checked, target)
                .unwrap();
        }
        let run = |pieces: Vec<&[u8]>| {
            let mut session = checked.session().unwrap();
            let mut output = Vec::new();
            for piece in pieces {
                let mut frame = vec![1];
                frame.extend_from_slice(piece);
                output.extend(session.step(&frame).unwrap().unwrap());
            }
            output.extend(session.step(&[0]).unwrap().unwrap());
            records(&output)
        };
        for source in [
            b"ab 12 cd".as_slice(),
            b"".as_slice(),
            b"\t\n\x0b\x0c\r A1z 09 Zz9 ".as_slice(),
            b"b\"ab\\x00\\xff\"".as_slice(),
            b"b\"\\n\\r\\t\\0\\\\\\\"\"".as_slice(),
            b"b\"line\nbreak\" next".as_slice(),
        ] {
            let expected = lex(core::str::from_utf8(source).unwrap())
                .unwrap()
                .into_iter()
                .map(|token| {
                    let kind = match token.kind {
                        Kind::Name(_) => 1,
                        Kind::Number(_) => 2,
                        Kind::Literal(Literal::Bytes(_)) => 132,
                        Kind::Eof => 5,
                        _ => panic!("unexpected token in ASCII scanner fixture"),
                    };
                    (
                        kind,
                        BASE + token.span.start as u64,
                        BASE + token.span.end as u64,
                    )
                })
                .collect::<Vec<_>>();
            for split in 0..=source.len() {
                assert_eq!(run(vec![&source[..split], &source[split..]]), expected);
            }
            assert_eq!(
                run(source.iter().map(core::slice::from_ref).collect()),
                expected
            );
        }

        let mut session = checked.session().unwrap();
        assert!(session.step(&[1, b'a', b'b']).unwrap().unwrap().is_empty());
        assert_eq!(
            records(&session.step(&[2]).unwrap().unwrap_err()),
            [(251, BASE + 2, BASE + 2)]
        );
        assert_eq!(
            records(&session.step(&[1, b' ', b'c']).unwrap().unwrap()),
            [(1, BASE, BASE + 2)]
        );
        assert_eq!(
            records(&session.step(&[0]).unwrap().unwrap()),
            [(1, BASE + 3, BASE + 4), (5, BASE + 4, BASE + 4)]
        );
        let mut session = checked.session().unwrap();
        assert!(session.step(b"\x01b\"\\x").unwrap().unwrap().is_empty());
        assert_eq!(
            records(&session.step(&[2]).unwrap().unwrap_err()),
            [(251, BASE + 4, BASE + 4)]
        );
        assert_eq!(
            records(&session.step(b"\x0101\"").unwrap().unwrap()),
            [(132, BASE, BASE + 7)]
        );
        assert_eq!(
            records(&session.step(&[0]).unwrap().unwrap()),
            [(5, BASE + 7, BASE + 7)]
        );
        for (invalid, at) in [
            (b"b\"\\x0g\"".as_slice(), 5),
            (b"b\"\\xg0\"".as_slice(), 4),
            (b"b\"\\u{e9}\"".as_slice(), 3),
            (b"b\"\\'\"".as_slice(), 3),
            (b"b\"\x80\"".as_slice(), 2),
        ] {
            for split in 0..=invalid.len() {
                let mut session = checked.session().unwrap();
                let mut rejected = false;
                for piece in [&invalid[..split], &invalid[split..]] {
                    let mut frame = vec![1];
                    frame.extend_from_slice(piece);
                    if let Err(bytes) = session.step(&frame).unwrap() {
                        assert_eq!(records(&bytes), [(250, BASE + at, BASE + at)]);
                        rejected = true;
                        break;
                    }
                }
                assert!(rejected);
            }
        }
        for open in [
            b"b\"open".as_slice(),
            b"b\"\\".as_slice(),
            b"b\"\\x".as_slice(),
            b"b\"\\xf".as_slice(),
        ] {
            let mut session = checked.session().unwrap();
            let mut frame = vec![1];
            frame.extend_from_slice(open);
            assert!(session.step(&frame).unwrap().unwrap().is_empty());
            let end = BASE + open.len() as u64;
            assert_eq!(
                records(&session.step(&[0]).unwrap().unwrap_err()),
                [(250, end, end)]
            );
        }
        let invalid = b"a \"";
        for split in 0..=invalid.len() {
            let mut session = checked.session().unwrap();
            let mut output = Vec::new();
            let mut rejected = false;
            for piece in [&invalid[..split], &invalid[split..]] {
                let mut frame = vec![1];
                frame.extend_from_slice(piece);
                match session.step(&frame).unwrap() {
                    Ok(bytes) => output.extend(bytes),
                    Err(bytes) => {
                        output.extend(bytes);
                        rejected = true;
                        break;
                    }
                }
            }
            assert!(rejected);
            assert_eq!(
                records(&output),
                [(1, BASE, BASE + 1), (250, BASE + 2, BASE + 2)]
            );
        }
        let mut session = checked.session().unwrap();
        assert_eq!(
            records(&session.step(&[1, b'a', b'b', b'"']).unwrap().unwrap_err()),
            [(250, BASE + 2, BASE + 2)]
        );
        assert_eq!(
            records(&session.step(&[2]).unwrap().unwrap_err()),
            [(250, BASE + 2, BASE + 2)]
        );
        for source in [b"1a".as_slice(), b"1e5".as_slice()] {
            let mut session = checked.session().unwrap();
            assert_eq!(
                records(
                    &session
                        .step(&[1, source[0], source[1]])
                        .unwrap()
                        .unwrap_err()
                ),
                [(248, BASE + 1, BASE + 1)]
            );
        }
        let near_max = compiler
            .check(
                seed.replace(
                    "offset = 0 : U64; first = 0 : U64;",
                    "offset = 0xffff_ffff_ffff_fffe : U64; first = 0xffff_ffff_ffff_fffe : U64;",
                )
                .as_bytes(),
            )
            .unwrap();
        let mut session = near_max.session().unwrap();
        assert_eq!(
            records(&session.step(&[1, b'a', b'b']).unwrap().unwrap_err()),
            [(249, u64::MAX, u64::MAX)]
        );
        for frame in [
            b"".as_slice(),
            b"\0x".as_slice(),
            b"\x02x".as_slice(),
            b"\x03".as_slice(),
        ] {
            let mut session = checked.session().unwrap();
            assert_eq!(
                records(&session.step(frame).unwrap().unwrap_err()),
                [(253, BASE, BASE)]
            );
        }
        let mut session = checked.session().unwrap();
        session.step(&[0]).unwrap().unwrap();
        assert_eq!(
            records(&session.step(&[1, b'a']).unwrap().unwrap_err()),
            [(253, BASE, BASE)]
        );
    }

    #[test]
    fn boundaries() {
        let t = lex("\u{feff}foo :: hi\n &[x = `a\\n`]; 1.2e-3").unwrap();
        assert_eq!(
            t.iter().map(Token::spelling).collect::<Vec<_>>(),
            ["foo", "&[", "x", "=", "a\n", "]", ";", "1.2e-3", ""]
        );
        assert_eq!(t[0].span, 3..6);
    }
    #[test]
    fn comments_and_errors() {
        assert_eq!(lex("::[[ x ]]::a").unwrap()[0].spelling(), "a");
        assert!(lex("::[ oops").is_err());
        assert!(lex("0b102").is_err());
        assert!(lex("`\\z`").is_err());
    }

    #[test]
    fn highlighting_uses_lexer_boundaries_and_recovers_after_bad_tokens() {
        use HighlightKind as H;
        let source = "\u{feff}α + 0x10; :: note\r\n`+` = \"😀\"";
        assert_eq!(
            highlight(source)
                .into_iter()
                .map(|h| (String::from(&source[h.span]), h.kind))
                .collect::<Vec<_>>(),
            [
                ("α".into(), H::Variable),
                ("+".into(), H::Operator),
                ("0x10".into(), H::Number),
                (":: note".into(), H::Comment),
                ("`+`".into(), H::Variable),
                ("=".into(), H::Operator),
                ("\"😀\"".into(), H::String),
            ]
        );
        let source = "x ::[unfinished";
        assert_eq!(highlight(source).last().unwrap().span, 2..source.len());
        assert_eq!(highlight(source).last().unwrap().kind, H::Comment);
        let source = "x = \"unfinished";
        assert_eq!(highlight(source).last().unwrap().kind, H::String);
        for source in ["x = `unfinished", "`\\z`"] {
            assert_eq!(highlight(source).last().unwrap().kind, H::Variable);
        }
        let source = "x = 1; \u{7} z";
        assert_eq!(
            highlight(source)
                .iter()
                .map(|h| (&source[h.span.clone()], h.kind))
                .collect::<Vec<_>>(),
            [
                ("x", H::Variable),
                ("=", H::Operator),
                ("1", H::Number),
                ("z", H::Variable)
            ]
        );
        assert_eq!(lex(source).unwrap_err().span, 7..8);
        let source = "x = 0b102; y = 1;";
        assert_eq!(lex(source).unwrap_err().span, 4..9);
        assert_eq!(
            highlight(source)
                .iter()
                .map(|h| &source[h.span.clone()])
                .collect::<Vec<_>>(),
            ["x", "=", "y", "=", "1"]
        );
        for bad in ["0b1021", "0b12abc", "0x1G2", "1__2"] {
            assert!(highlight(bad).is_empty(), "{bad}");
        }
        for source in ["0b1é z", "1_日 z", "0x😀 z", "0x; z", "1e; z"] {
            let last = highlight(source).pop().unwrap();
            assert_eq!(last.kind, H::Variable);
            assert_eq!(&source[last.span], "z");
        }
    }
}

#[cfg(test)]
mod boundary_tests {
    use super::*;
    #[test]
    fn unicode_profile() {
        let mut counts = [0; 4];
        for c in (0..=0x10ffff).filter_map(char::from_u32) {
            let flags = [name_start(c), name_continue(c), symbol(c), whitespace(c)];
            assert!(!flags[0] || flags[1], "{c:?}");
            assert!(flags[1..].iter().filter(|&&v| v).count() <= 1, "{c:?}");
            for (count, yes) in counts.iter_mut().zip(flags) {
                *count += usize::from(yes);
            }
        }
        assert_eq!(counts, [145894, 149221, 8627, 25]); // Starts include '_'.
    }

    #[test]
    fn identifiers_take_priority_over_symbols() {
        let t = lex("a℘b+℘b+℮b ⊕≤ ->→ → +`->` _α x\u{fe0f} \u{16ea0}").unwrap();
        assert_eq!(
            t.iter().map(Token::spelling).collect::<Vec<_>>(),
            [
                "a℘b",
                "+",
                "℘b",
                "+",
                "℮b",
                "⊕≤",
                "->→",
                "→",
                "+",
                "->",
                "_α",
                "x\u{fe0f}",
                "\u{16ea0}",
                ""
            ]
        );
        assert!(
            t[..t.len() - 1]
                .iter()
                .all(|t| matches!(t.kind, Kind::Name(_)))
        );
    }

    #[test]
    fn unicode_offsets_and_quoted_punctuation() {
        let tokens = lex("\u{feff}:: µ\n`::}` `\\u{1f980}`").unwrap();
        assert_eq!(tokens[0].spelling(), "::}");
        assert!(matches!(tokens[0].kind, Kind::Name(_)));
        assert_eq!(tokens[0].span, 9..14);
        assert_eq!(tokens[1].spelling(), "🦀");
        assert_eq!(tokens[1].span, 15..26);
        assert_eq!(tokens[2].span, 26..26);
    }

    #[test]
    fn quoted_tokens_stop_when_the_receiver_refuses_a_byte() {
        for (form, input, stop, end) in [
            (Quote::Text, "aé\"", 0xc3, 3),
            (Quote::Name, "a\\q`", b'a', 1),
            (Quote::Bytes, "\\xff\"", 0xff, 4),
            (Quote::C, "a\"", 0, 2),
        ] {
            let mut source = comments::Source::new(input.chars().map(Ok::<_, quoted::Error>), 0);
            let result = source.quoted(form, |byte| {
                if byte == stop {
                    Err(quoted::Error::Allocation)
                } else {
                    Ok(())
                }
            });
            assert_eq!(result, Err(quoted::Error::Allocation));
            assert_eq!(source.offset, end);
        }
    }

    #[test]
    fn literal_prefixes_and_raw_bytes() {
        let tokens = lex("b\"\\xff\\x00\" c\"é\r\n\" c\"\" \"é\" b::[n]::\"A\"").unwrap();
        assert_eq!(
            tokens[0].kind,
            Kind::Literal(Literal::Bytes(alloc::vec![255, 0].into()))
        );
        assert_eq!(tokens[0].span, 0..11);
        assert_eq!(
            tokens[1].kind,
            Kind::Literal(Literal::CString(alloc::vec![0xc3, 0xa9, 13, 10, 0].into()))
        );
        assert_eq!(tokens[1].span, 12..19);
        assert_eq!(
            tokens[2].kind,
            Kind::Literal(Literal::CString(alloc::vec![0].into()))
        );
        assert_eq!(tokens[3].kind, Kind::Literal(Literal::Text("é".into())));
        assert_eq!(tokens[4].spelling(), "b");
        assert_eq!(tokens[5].kind, Kind::Literal(Literal::Text("A".into())));
    }

    #[test]
    fn comment_fences_consume_or_fail() {
        assert_eq!(
            lex("::[ ]::: ignored ]::next").unwrap()[0].spelling(),
            "next"
        );
        assert!(lex("::[[ ]:: ]:::").is_err());
        assert_eq!(lex(":::: comment\rname").unwrap()[0].spelling(), "name");
    }
    #[test]
    fn symbol_runs_are_maximal() {
        let t = lex("[ ] [] -> ->> = == &@ &@@ , ,, +,").unwrap();
        assert_eq!(
            t.iter().map(|x| x.kind.clone()).collect::<Vec<_>>(),
            [
                Kind::Name("[".into()),
                Kind::Name("]".into()),
                Kind::Name("[]".into()),
                Kind::Punct("->".into()),
                Kind::Name("->>".into()),
                Kind::Punct("=".into()),
                Kind::Name("==".into()),
                Kind::Punct("&@".into()),
                Kind::Name("&@@".into()),
                Kind::Name(",".into()),
                Kind::Name(",,".into()),
                Kind::Name("+,".into()),
                Kind::Eof
            ]
        );
        assert_eq!(
            lex("a,b a ,b (a,b)")
                .unwrap()
                .into_iter()
                .map(|t| String::from(t.spelling()))
                .collect::<Vec<_>>(),
            ["a", ",", "b", "a", ",", "b", "(", "a", ",", "b", ")", ""]
        );
    }
}
