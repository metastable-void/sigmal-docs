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
    pub(crate) decoded_name: Option<&'a str>,
}

impl<'a> Token<'a> {
    pub(crate) fn is_name(self) -> bool {
        self.decoded_name.is_some() || name(self.text)
    }

    pub(crate) fn integer_parts(self) -> Checked<(u32, &'a str, i128)> {
        if !self.text.starts_with(|c: char| c.is_ascii_digit()) {
            return Err(self.error("expected a numeral"));
        }
        let (base, digits) = radix(self.text);
        let (coefficient, shift) = if self.is_decimal() {
            integral_parts(digits)
        } else {
            (digits, 0)
        };
        if shift < 0 {
            return Err(self.error("expected an exact integer"));
        }
        Ok((base, coefficient, shift))
    }

    pub(crate) fn is_decimal(self) -> bool {
        self.text.starts_with(|c: char| c.is_ascii_digit())
            && radix(self.text).0 == 10
            && self.text.contains(['.', 'e', 'E'])
    }

    pub(crate) fn error(self, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            range: self.start..self.start + self.text.len(),
            message: message.into(),
        }
    }
}

fn radix(s: &str) -> (u32, &str) {
    match s.as_bytes() {
        [b'0', b'b', ..] => (2, &s[2..]),
        [b'0', b'o', ..] => (8, &s[2..]),
        [b'0', b'x', ..] => (16, &s[2..]),
        _ => (10, s),
    }
}

// Consume the whole run even if a separator is misplaced.
fn digits(bytes: &[u8], i: &mut usize, base: u32) -> bool {
    let mut valid = true;
    let mut after_digit = false;
    while let Some(&b) = bytes.get(*i) {
        if b == b'_' {
            valid &= after_digit;
            after_digit = false;
        } else if char::from(b).is_digit(base) {
            after_digit = true;
        } else {
            break;
        }
        *i += 1;
    }
    valid && after_digit
}

fn numeral_len(source: &str, start: usize) -> Checked<usize> {
    let (base, body) = radix(source);
    let bytes = source.as_bytes();
    let mut i = source.len() - body.len();
    let mut valid = digits(bytes, &mut i, base);
    if valid && base == 10 {
        if bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
            i += 1;
            valid &= digits(bytes, &mut i, 10);
        }
        if valid && matches!(bytes.get(i), Some(b'e' | b'E')) {
            i += 1;
            if matches!(bytes.get(i), Some(b'+' | b'-')) {
                i += 1;
            }
            valid &= digits(bytes, &mut i, 10);
        }
    }
    // As with names, this reader handles the ASCII subset of XID_Continue.
    let joined = source[i..]
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    if !valid || joined != 0 {
        return Err(Token {
            text: &source[..i + joined],
            decoded_name: None,
            start,
        }
        .error("malformed numeral"));
    }
    Ok(i)
}

// Keep the significand intact when replaying a decimal at Rat.
pub(crate) fn decimal_parts(s: &str) -> (&str, i128) {
    let (mantissa, exponent) = s.split_once(['e', 'E']).unwrap_or((s, ""));
    let places = mantissa
        .split_once('.')
        .map_or(0, |(_, f)| f.bytes().filter(u8::is_ascii_digit).count());
    // A saturated exponent exceeds every possible correction from the input length.
    let magnitude = exponent
        .bytes()
        .filter(u8::is_ascii_digit)
        .fold(0i128, |v, b| {
            v.saturating_mul(10).saturating_add(i128::from(b - b'0'))
        });
    let e = if exponent.starts_with('-') {
        -magnitude
    } else {
        magnitude
    };
    (mantissa, e.saturating_sub(places as i128))
}

// Strip all factors of ten before testing integrality. The remaining
// coefficient is zero or ends in a nonzero digit.
fn integral_parts(s: &str) -> (&str, i128) {
    let (mantissa, shift) = decimal_parts(s);
    let kept = mantissa.trim_end_matches(['0', '.', '_']);
    if kept.is_empty() {
        return ("0", 0);
    }
    let zeros = mantissa[kept.len()..]
        .bytes()
        .filter(|&b| b == b'0')
        .count();
    (kept, shift.saturating_add(zeros as i128))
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

pub(crate) fn tokens(input: &(impl AsRef<[u8]> + ?Sized)) -> Checked<Vec<Token<'_>>> {
    scan(source_text(input.as_ref())?, |_, _| {}, |_, _| Ok(None))
}

pub(crate) fn source_text(input: &[u8]) -> Checked<&str> {
    core::str::from_utf8(input).map_err(|error| {
        let start = error.valid_up_to();
        let end = error.error_len().map_or(input.len(), |n| start + n);
        Diagnostic {
            range: start..end,
            message: "invalid UTF-8".into(),
        }
    })
}

/// A doc comment precedes the token at the reported index, or the end of the unit.
/// At a token boundary, `quoted_len` can consume one whole quoted form in bytes.
pub(crate) fn scan(
    input: &str,
    mut doc: impl FnMut(usize, Range<usize>),
    mut quoted_len: impl FnMut(&str, usize) -> Checked<Option<usize>>,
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
        let n = if let Some(len) = quoted_len(source, start)? {
            len
        } else if source.starts_with("...") {
            3
        } else if c.is_ascii_digit() {
            numeral_len(source, start)?
        } else if c.is_ascii_alphabetic() || c == '_' {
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
                decoded_name: None,
                start,
            }
            .error(format!("unsupported source character {c:?}")));
        };
        out.push(Token {
            text: &source[..n],
            decoded_name: None,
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
            decoded_name: None,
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

    // The source scanner has already checked the grammar. This reader has an
    // integer target, so no rounding or default type selection happens here.
    pub(crate) fn integer(&mut self, limit: u32) -> Checked<u32> {
        let token = self.current();
        let (base, coefficient, shift) = token.integer_parts()?;
        let too_large = || token.error(format!("numeral exceeds {limit} in this reader"));
        // A nonzero coefficient shifted ten places already exceeds u32.
        if shift > 9 {
            return Err(too_large());
        }
        let value = coefficient
            .chars()
            .filter(|&c| c != '_' && c != '.')
            .try_fold(0u32, |n, c| {
                n.checked_mul(base)?.checked_add(c.to_digit(base)?)
            });
        let n = value
            .and_then(|v| v.checked_mul(10u32.pow(shift as u32)))
            .filter(|&n| n <= limit)
            .ok_or_else(too_large)?;
        self.rest = &self.rest[1..];
        Ok(n)
    }

    pub(crate) fn identifier(&mut self) -> Checked<Token<'a>> {
        let token = self.current();
        if !token.is_name() {
            return Err(token.error(format!("expected a name, found {:?}", token.text)));
        }
        self.rest = &self.rest[1..];
        Ok(token)
    }
}
