// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! The initial reader accepts ASCII bare names; quoted names accept Unicode.
use crate::syntax::Literal;
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use core::ops::Range;
use quoted::Quote;
#[path = "lexer/comments.rs"]
mod comments;
#[path = "lexer/quoted.rs"]
mod quoted;

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub text: String,
    pub span: Range<usize>,
    pub kind: Kind,
}
#[derive(Clone, Eq, PartialEq, Debug)]
pub(crate) enum Kind {
    Literal(Literal),
    Name,
    Number,
    Punct,
    Eof,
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
    while b
        .get(i)
        .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
    {
        i += 1;
    }
    if !valid || i != before {
        return Err(crate::Diagnostic::new(
            start..start + i,
            "malformed numeral",
        ));
    }
    Ok(i)
}
fn symbol(c: u8) -> bool {
    b"!#$%&'*+-/<=>?@[]^|~".contains(&c)
}
pub(crate) fn lex(input: &str) -> Result<Vec<Token>, crate::Diagnostic> {
    let mut out = Vec::new();
    let mut i = if input.starts_with('\u{feff}') { 3 } else { 0 };
    while i < input.len() {
        let start = i;
        let s = &input[i..];
        let c = s.chars().next().unwrap();
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        if s.starts_with("::") {
            let mut source = comments::Source {
                chars: s.chars().map(Ok::<_, comments::FenceError>).peekable(),
                offset: i,
            };
            source.at_colon().map_err(|_| {
                crate::Diagnostic::new(start..source.offset, "unterminated block comment")
            })?;
            i = source.offset;
            continue;
        }
        let (kind, text) = if let Some((form, len)) = Quote::prefix(s) {
            let mut source = comments::Source {
                chars: s[len..].chars().map(Ok::<_, quoted::Error>).peekable(),
                offset: i + len,
            };
            let mut bytes = Vec::new();
            source
                .quoted(form, |byte| bytes.push(byte))
                .map_err(|error| {
                    let message = match error {
                        quoted::Error::InteriorNul => "interior NUL in C string",
                        quoted::Error::NonAsciiByte => "non-ASCII character in byte string",
                        quoted::Error::Escape => "invalid escape",
                        _ => "unterminated quoted token",
                    };
                    crate::Diagnostic::new(start..source.offset, message)
                })?;
            i = source.offset;
            // Only byte and C strings admit raw byte escapes.
            match form {
                Quote::Name => (Kind::Name, String::from_utf8(bytes).unwrap()),
                Quote::Text => (
                    Kind::Literal(Literal::Text(String::from_utf8(bytes).unwrap())),
                    String::new(),
                ),
                Quote::Bytes => (Kind::Literal(Literal::Bytes(bytes)), String::new()),
                Quote::C => (Kind::Literal(Literal::CString(bytes)), String::new()),
            }
        } else {
            let (kind, n) = if s.starts_with("...") {
                (Kind::Punct, 3)
            } else if c.is_ascii_digit() {
                (Kind::Number, number(s, start)?)
            } else if c.is_ascii_alphabetic() || c == '_' {
                let n = s
                    .bytes()
                    .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                    .count();
                (
                    if &s[..n] == "_" {
                        Kind::Punct
                    } else {
                        Kind::Name
                    },
                    n,
                )
            } else if c.is_ascii() && symbol(c as u8) {
                let n = s.bytes().take_while(|b| symbol(*b)).count();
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
            } else if c.is_ascii() && b"\\.{}():;,".contains(&(c as u8)) {
                (Kind::Punct, 1)
            } else {
                return Err(crate::Diagnostic {
                    span: i..i + c.len_utf8(),
                    ..crate::Diagnostic::unsupported(
                        "unsupported source character (bare names are ASCII only)",
                    )
                });
            };
            i += n;
            (kind, s[..n].to_string())
        };
        if out.len() >= 32768 {
            return Err(crate::Diagnostic {
                span: start..i,
                ..crate::Diagnostic::limit("token limit exceeded")
            });
        }
        out.push(Token {
            text,
            span: start..i,
            kind,
        });
    }
    out.push(Token {
        text: String::new(),
        span: i..i,
        kind: Kind::Eof,
    });
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn boundaries() {
        let t = lex("\u{feff}foo :: hi\n &[x = `a\\n`]; 1.2e-3").unwrap();
        assert_eq!(
            t.iter().map(|x| x.text.as_str()).collect::<Vec<_>>(),
            ["foo", "&[", "x", "=", "a\n", "]", ";", "1.2e-3", ""]
        );
        assert_eq!(t[0].span, 3..6);
    }
    #[test]
    fn comments_and_errors() {
        assert_eq!(lex("::[[ x ]]::a").unwrap()[0].text, "a");
        assert!(lex("::[ oops").is_err());
        assert!(lex("0b102").is_err());
        assert!(lex("`\\z`").is_err());
    }
}

#[cfg(test)]
mod boundary_tests {
    use super::*;
    #[test]
    fn unicode_offsets_and_quoted_punctuation() {
        let tokens = lex("\u{feff}:: µ\n`::}` `\\u{1f980}`").unwrap();
        assert_eq!(tokens[0].text, "::}");
        assert_eq!(tokens[0].kind, Kind::Name);
        assert_eq!(tokens[0].span, 9..14);
        assert_eq!(tokens[1].text, "🦀");
        assert_eq!(tokens[1].span, 15..26);
        assert_eq!(tokens[2].span, 26..26);
    }
    #[test]
    fn literal_prefixes_and_raw_bytes() {
        let tokens = lex("b\"\\xff\\x00\" c\"é\r\n\" c\"\" \"é\" b::[n]::\"A\"").unwrap();
        assert_eq!(
            tokens[0].kind,
            Kind::Literal(Literal::Bytes(alloc::vec![255, 0]))
        );
        assert_eq!(tokens[0].span, 0..11);
        assert_eq!(
            tokens[1].kind,
            Kind::Literal(Literal::CString(alloc::vec![0xc3, 0xa9, 13, 10, 0]))
        );
        assert_eq!(tokens[1].span, 12..19);
        assert_eq!(
            tokens[2].kind,
            Kind::Literal(Literal::CString(alloc::vec![0]))
        );
        assert_eq!(tokens[3].kind, Kind::Literal(Literal::Text("é".into())));
        assert_eq!(tokens[4].text, "b");
        assert_eq!(tokens[5].kind, Kind::Literal(Literal::Text("A".into())));
    }

    #[test]
    fn comment_fences_consume_or_fail() {
        assert_eq!(lex("::[ ]::: ignored ]::next").unwrap()[0].text, "next");
        assert!(lex("::[[ ]:: ]:::").is_err());
        assert_eq!(lex(":::: comment\rname").unwrap()[0].text, "name");
    }
    #[test]
    fn symbol_runs_are_maximal() {
        let t = lex("[ ] [] -> ->> = == &@ &@@").unwrap();
        assert_eq!(
            t.iter()
                .map(|x| (x.text.as_str(), x.kind.clone()))
                .collect::<Vec<_>>(),
            [
                ("[", Kind::Name),
                ("]", Kind::Name),
                ("[]", Kind::Name),
                ("->", Kind::Punct),
                ("->>", Kind::Name),
                ("=", Kind::Punct),
                ("==", Kind::Name),
                ("&@", Kind::Punct),
                ("&@@", Kind::Name),
                ("", Kind::Eof)
            ]
        );
    }
}
