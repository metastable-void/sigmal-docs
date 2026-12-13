use crate::comments::{FenceError, Kind, Source};
use alloc::{format, string::String, vec::Vec};
use core::ops::Range;

#[derive(Debug)]
pub struct Diagnostic {
    pub range: Range<usize>,
    pub message: String,
}

pub(crate) type Checked<T> = Result<T, Diagnostic>;

#[derive(Debug, Clone, Copy)]
pub(crate) struct Token<'a> {
    pub(crate) text: &'a str,
    pub(crate) start: usize,
}

impl Token<'_> {
    pub(crate) fn error(self, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            range: self.start..self.start + self.text.len(),
            message: message.into(),
        }
    }
}

fn symbol_byte(b: u8) -> bool {
    b"!#$%&'*+-/<=>?@[]^|~".contains(&b)
}

pub(crate) fn name(token: &str) -> bool {
    let Some(&first) = token.as_bytes().first() else {
        return false;
    };
    first.is_ascii_alphabetic()
        || (first == b'_' && token != "_")
        || (symbol_byte(first) && !matches!(token, "=" | "->" | "=>"))
}

pub(crate) fn tokens(input: &str) -> Checked<Vec<Token<'_>>> {
    scan(input, |_, _| {})
}

/// A doc comment precedes the token at the reported index, or the end of the unit.
pub(crate) fn scan(
    input: &str,
    mut doc: impl FnMut(usize, Range<usize>),
) -> Checked<Vec<Token<'_>>> {
    let mut out = Vec::new();
    let mut source = input.strip_prefix('\u{feff}').unwrap_or(input);
    while let Some(c) = source.chars().next() {
        let start = input.len() - source.len();
        if c.is_whitespace() {
            source = &source[c.len_utf8()..];
            continue;
        }
        if source.starts_with("::") {
            let mut comment = Source {
                chars: source.chars().map(Ok::<_, FenceError>).peekable(),
                offset: start,
            };
            let (kind, text) = comment.at_colon().map_err(|error| Diagnostic {
                range: start..comment.offset,
                message: match error {
                    FenceError::Unterminated => "unterminated block comment",
                    FenceError::PositionTooLarge => "source position exceeds reader range",
                }
                .into(),
            })?;
            if matches!(kind, Kind::DocLine | Kind::DocBlock) {
                doc(out.len(), text);
            }
            source = &input[comment.offset..];
            continue;
        }
        let n = if source.starts_with("...") {
            3
        } else if c.is_ascii_alphanumeric() || c == '_' {
            source
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count()
        } else if c.is_ascii() && symbol_byte(c as u8) {
            source.bytes().take_while(|b| symbol_byte(*b)).count()
        } else if c.is_ascii() && b"\\.{}():;,".contains(&(c as u8)) {
            1
        } else {
            return Err(Token {
                text: &source[..c.len_utf8()],
                start,
            }
            .error(format!("unsupported source character {c:?}")));
        };
        out.push(Token {
            text: &source[..n],
            start,
        });
        source = &source[n..];
    }
    Ok(out)
}

pub(crate) struct Parser<'a> {
    pub(crate) rest: &'a [Token<'a>],
    pub(crate) end: usize,
}

impl<'a> Parser<'a> {
    pub(crate) fn current(&self) -> Token<'a> {
        self.rest.first().copied().unwrap_or(Token {
            text: "",
            start: self.end,
        })
    }

    pub(crate) fn peek(&self) -> &'a str {
        self.current().text
    }

    pub(crate) fn eat(&mut self, token: &str) -> bool {
        if self.peek() != token {
            return false;
        }
        self.rest = &self.rest[1..];
        true
    }

    pub(crate) fn expect(&mut self, token: &str) -> Checked<()> {
        if self.eat(token) {
            Ok(())
        } else {
            Err(self
                .current()
                .error(format!("expected {token:?}, found {:?}", self.peek())))
        }
    }

    pub(crate) fn identifier(&mut self) -> Checked<Token<'a>> {
        let token = self.current();
        if !name(token.text) {
            return Err(token.error(format!("expected a name, found {:?}", token.text)));
        }
        self.rest = &self.rest[1..];
        Ok(token)
    }
}
