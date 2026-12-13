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

    /// Read a whole numeral in the bounded fragment used by the source fixtures.
    pub(crate) fn whole(&mut self, limit: u32) -> Checked<u32> {
        let token = self.current();
        let (base, digits) = match token.text.as_bytes() {
            [b'0', b'b', rest @ ..] => (2, rest),
            [b'0', b'o', rest @ ..] => (8, rest),
            [b'0', b'x', rest @ ..] => (16, rest),
            bytes @ [b'0'..=b'9', ..] => (10, bytes),
            _ => return Err(token.error("expected a whole numeral")),
        };
        let decimal = || token.error("this reader supports only whole numerals");
        let malformed = || token.error("malformed whole numeral");
        let mut after_digit = false;
        let mut value = Some(0u32);
        for &b in digits {
            if b == b'_' && after_digit {
                after_digit = false;
                continue;
            }
            if base == 10 && after_digit && matches!(b, b'e' | b'E') {
                return Err(decimal());
            }
            let digit = char::from(b).to_digit(base).ok_or_else(malformed)?;
            // Keep checking the spelling even after overflow.
            value = value.and_then(|n| n.checked_mul(base)?.checked_add(digit));
            after_digit = true;
        }
        if !after_digit {
            return Err(malformed());
        }
        if let [_, dot, next, ..] = self.rest {
            if base == 10
                && dot.text == "."
                && dot.start == token.start + token.text.len()
                && next.start == dot.start + 1
                && next.text.starts_with(|c: char| c.is_ascii_digit())
            {
                return Err(decimal());
            }
        }
        let n = value
            .filter(|&n| n <= limit)
            .ok_or_else(|| token.error(format!("numeral exceeds {limit} in this reader")))?;
        self.rest = &self.rest[1..];
        Ok(n)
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
