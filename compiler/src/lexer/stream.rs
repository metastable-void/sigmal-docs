// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{
    Kind, ReadError, Token, comments, name_continue, name_start, number, quoted, reserve_token,
    symbol, whitespace,
};
use crate::{Diagnostic, ErrorKind, PinnedSource, syntax::Literal};
use alloc::{string::String, vec::Vec};
use core::ops::Range;

// shortcut: one item can still retain up to 16 MiB of spelling; use external
// token storage when the parser no longer requires a Vec<Token>.
const MAX_TOKEN_BYTES: usize = 16 * 1024 * 1024;
const READ_BYTES: usize = 4096;

struct Chars<'a> {
    source: &'a mut dyn PinnedSource,
    buffer: [u8; READ_BYTES],
    cursor: usize,
    length: usize,
    fetched: u64,
    consumed: u64,
    limit: u64,
    ended: bool,
}

impl<'a> Chars<'a> {
    fn new(source: &'a mut dyn PinnedSource, limit: usize) -> Self {
        Self {
            source,
            buffer: [0; READ_BYTES],
            cursor: 0,
            length: 0,
            fetched: 0,
            consumed: 0,
            limit: u64::try_from(limit).unwrap_or(u64::MAX),
            ended: false,
        }
    }

    fn byte(&mut self) -> Result<Option<u8>, ReadError> {
        if self.cursor == self.length {
            if self.ended {
                return Ok(None);
            }
            let count = self
                .limit
                .saturating_add(1)
                .saturating_sub(self.fetched)
                .min(READ_BYTES as u64) as usize;
            if count == 0 {
                return Err(ReadError::SourceLimit(self.consumed));
            }
            let position = self.consumed;
            let length = self
                .source
                .read_at(self.fetched, &mut self.buffer[..count])
                .map_err(|_| ReadError::ProviderFailed(position))?;
            let Some(length) = length else {
                self.ended = true;
                return Ok(None);
            };
            let length = length.get();
            if length > count {
                return Err(ReadError::ProviderFailed(position));
            }
            self.fetched = self
                .fetched
                .checked_add(length as u64)
                .ok_or(ReadError::SourceLimit(self.consumed))?;
            self.cursor = 0;
            self.length = length;
        }
        let value = self.buffer[self.cursor];
        self.cursor += 1;
        let position = self.consumed;
        self.consumed = self
            .consumed
            .checked_add(1)
            .ok_or(ReadError::SourceLimit(position))?;
        if self.consumed > self.limit {
            return Err(ReadError::SourceLimit(position));
        }
        Ok(Some(value))
    }

    fn character(&mut self) -> Result<Option<char>, ReadError> {
        let start = self.consumed;
        let Some(first) = self.byte()? else {
            return Ok(None);
        };
        let width = match first {
            0x00..=0x7f => 1,
            0xc2..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf4 => 4,
            _ => return Err(ReadError::InvalidUtf8(start, start + 1)),
        };
        let mut bytes = [0; 4];
        bytes[0] = first;
        for index in 1..width {
            let Some(next) = self.byte()? else {
                let error = core::str::from_utf8(&bytes[..index]).unwrap_err();
                let first = start + error.valid_up_to() as u64;
                return Err(ReadError::InvalidUtf8(
                    first,
                    first
                        + error
                            .error_len()
                            .map_or(self.consumed - start, |n| n as u64),
                ));
            };
            bytes[index] = next;
            if let Err(error) = core::str::from_utf8(&bytes[..=index])
                && let Some(length) = error.error_len()
            {
                return Err(ReadError::InvalidUtf8(
                    start + error.valid_up_to() as u64,
                    start + error.valid_up_to() as u64 + length as u64,
                ));
            }
        }
        let scalar = core::str::from_utf8(&bytes[..width]).map_err(|error| {
            ReadError::InvalidUtf8(
                start + error.valid_up_to() as u64,
                start + error.valid_up_to() as u64 + error.error_len().unwrap_or(width) as u64,
            )
        })?;
        Ok(scalar.chars().next())
    }
}

impl Iterator for Chars<'_> {
    type Item = Result<char, quoted::Error>;

    fn next(&mut self) -> Option<Self::Item> {
        self.character().map_err(quoted::Error::Read).transpose()
    }
}

fn read_diagnostic(error: ReadError) -> Diagnostic {
    match error {
        ReadError::InvalidUtf8(first, end) => {
            let (Ok(first), Ok(end)) = (usize::try_from(first), usize::try_from(end)) else {
                return Diagnostic::limit("source position too large");
            };
            Diagnostic::new(first..end, "invalid UTF-8")
        }
        ReadError::SourceLimit(offset) => {
            let offset = usize::try_from(offset).unwrap_or(usize::MAX);
            Diagnostic::limit("source byte limit exceeded").at(&(offset..offset))
        }
        ReadError::ProviderFailed(offset) => {
            let offset = usize::try_from(offset).unwrap_or(usize::MAX);
            Diagnostic {
                kind: ErrorKind::ProviderFailed,
                ..Diagnostic::new(offset..offset, "source provider failed")
            }
        }
    }
}

fn diagnostic(error: quoted::Error, span: Range<usize>, comment: bool) -> Diagnostic {
    match error {
        quoted::Error::Read(error) => read_diagnostic(error),
        quoted::Error::PositionTooLarge => Diagnostic::limit("source position too large").at(&span),
        quoted::Error::Allocation => Diagnostic::limit("cannot allocate token").at(&span),
        quoted::Error::TokenLimit => Diagnostic::limit("token byte limit exceeded").at(&span),
        quoted::Error::Unterminated if comment => {
            Diagnostic::new(span, "unterminated block comment")
        }
        quoted::Error::Unterminated => Diagnostic::new(span, "unterminated quoted token"),
        quoted::Error::InteriorNul => Diagnostic::new(span, "interior NUL in C string"),
        quoted::Error::NonAsciiByte => Diagnostic::new(span, "non-ASCII character in byte string"),
        quoted::Error::Escape => Diagnostic::new(span, "invalid escape"),
    }
}

fn punctuation(text: &str, span: &Range<usize>) -> Result<Kind, Diagnostic> {
    let mut spelling = String::new();
    spelling
        .try_reserve_exact(text.len())
        .map_err(|_| Diagnostic::limit("cannot allocate token spelling").at(span))?;
    spelling.push_str(text);
    Ok(Kind::Punct(spelling))
}

fn emit(
    tokens: &mut Vec<Token>,
    on_token: &mut impl FnMut(&[u8]),
    span: Range<usize>,
    raw: &[u8],
    kind: Kind,
) -> Result<(), Diagnostic> {
    reserve_token(tokens, &span)?;
    on_token(raw);
    tokens.push(Token { span, kind });
    Ok(())
}

fn spelling(
    tokens: &mut Vec<Token>,
    on_token: &mut impl FnMut(&[u8]),
    span: Range<usize>,
    raw: Vec<u8>,
    classify: impl FnOnce(String) -> Kind,
) -> Result<(), Diagnostic> {
    reserve_token(tokens, &span)?;
    on_token(&raw);
    tokens.push(Token {
        span,
        kind: classify(String::from_utf8(raw).expect("validated source scalar")),
    });
    Ok(())
}

fn dots(
    source: &mut comments::Source<Chars<'_>>,
    start: usize,
    mut count: usize,
    tokens: &mut Vec<Token>,
    on_token: &mut impl FnMut(&[u8]),
) -> Result<(), Diagnostic> {
    while source
        .peek()
        .map_err(|e| diagnostic(e, start..source.offset, false))?
        == Some('.')
    {
        source
            .take()
            .map_err(|e| diagnostic(e, start..source.offset, false))?;
        count += 1;
    }
    let mut offset = start;
    while count >= 3 {
        let span = offset..offset + 3;
        emit(
            tokens,
            on_token,
            span.clone(),
            b"...",
            punctuation("...", &span)?,
        )?;
        offset += 3;
        count -= 3;
    }
    while count > 0 {
        let span = offset..offset + 1;
        emit(
            tokens,
            on_token,
            span.clone(),
            b".",
            punctuation(".", &span)?,
        )?;
        offset += 1;
        count -= 1;
    }
    Ok(())
}

fn quoted_kind(
    source: &mut comments::Source<Chars<'_>>,
    start: usize,
    form: quoted::Quote,
) -> Result<Kind, Diagnostic> {
    let mut bytes = Vec::new();
    source
        .quoted(form, |byte| {
            bytes
                .try_reserve(1)
                .map_err(|_| quoted::Error::Allocation)?;
            bytes.push(byte);
            Ok(())
        })
        .map_err(|e| diagnostic(e, start..source.offset, false))?;
    Ok(match form {
        quoted::Quote::Name => Kind::Name(String::from_utf8(bytes).expect("validated name")),
        quoted::Quote::Text => Kind::Literal(Literal::Text(
            String::from_utf8(bytes).expect("validated text"),
        )),
        quoted::Quote::Bytes => Kind::Literal(Literal::Bytes(bytes.into())),
        quoted::Quote::C => Kind::Literal(Literal::CString(bytes.into())),
    })
}

pub(crate) fn lex(
    reader: &mut dyn PinnedSource,
    limit: usize,
    mut on_token: impl FnMut(&[u8]),
) -> Result<(Vec<Token>, usize), Diagnostic> {
    let mut source = comments::Source::new(Chars::new(reader, limit), 0);
    let mut tokens = Vec::new();
    if source.peek().map_err(|e| diagnostic(e, 0..0, false))? == Some('\u{feff}') {
        source.take().map_err(|e| diagnostic(e, 0..0, false))?;
    }
    loop {
        let start = source.offset;
        let Some(c) = source
            .peek()
            .map_err(|e| diagnostic(e, start..start, false))?
        else {
            tokens
                .try_reserve(1)
                .map_err(|_| Diagnostic::limit("cannot allocate tokens"))?;
            tokens.push(Token {
                span: start..start,
                kind: Kind::Eof,
            });
            return Ok((tokens, start));
        };
        if whitespace(c) {
            source
                .take()
                .map_err(|e| diagnostic(e, start..source.offset, false))?;
            continue;
        }
        if c == ':' {
            let (kind, _) = source
                .at_colon()
                .map_err(|e| diagnostic(e, start..source.offset, true))?;
            if kind == comments::Kind::Colon {
                let span = start..source.offset;
                emit(
                    &mut tokens,
                    &mut on_token,
                    span.clone(),
                    b":",
                    punctuation(":", &span)?,
                )?;
            }
            continue;
        }
        source.start_token(MAX_TOKEN_BYTES + usize::from(c.is_ascii_digit()));
        source
            .take()
            .map_err(|e| diagnostic(e, start..source.offset, false))?;
        if c == '"' || c == '`' {
            let form = if c == '"' {
                quoted::Quote::Text
            } else {
                quoted::Quote::Name
            };
            let kind = quoted_kind(&mut source, start, form)?;
            let raw = source.end_token();
            emit(&mut tokens, &mut on_token, start..source.offset, &raw, kind)?;
        } else if c.is_ascii_digit() {
            while source
                .peek()
                .map_err(|e| diagnostic(e, start..source.offset, false))?
                .is_some_and(name_continue)
            {
                source
                    .take()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?;
            }
            let decimal = ![b"0b", b"0o", b"0x"]
                .iter()
                .any(|prefix| source.raw().starts_with(*prefix));
            let mut pending_dot = false;
            let whole_decimal = decimal
                && !source.raw().iter().any(|byte| matches!(byte, b'e' | b'E'))
                && number(
                    core::str::from_utf8(source.raw()).expect("validated source scalar"),
                    start,
                )
                .is_ok_and(|length| length == source.raw().len());
            if whole_decimal
                && source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    == Some('.')
            {
                source
                    .take()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?;
                if source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    .is_some_and(|next| next.is_ascii_digit())
                {
                    while source
                        .peek()
                        .map_err(|e| diagnostic(e, start..source.offset, false))?
                        .is_some_and(name_continue)
                    {
                        source
                            .take()
                            .map_err(|e| diagnostic(e, start..source.offset, false))?;
                    }
                } else {
                    pending_dot = true;
                }
            }
            let raw = source.raw();
            let sign = decimal && !pending_dot && matches!(raw.last(), Some(b'e' | b'E')) && {
                let prefix = &raw[..raw.len() - 1];
                !prefix.iter().any(|byte| matches!(byte, b'e' | b'E'))
                    && number(
                        core::str::from_utf8(prefix).expect("validated source scalar"),
                        start,
                    )
                    .is_ok_and(|length| length == prefix.len())
            };
            if sign
                && source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    .is_some_and(|next| next == '+' || next == '-')
            {
                source
                    .take()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?;
                while source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    .is_some_and(name_continue)
                {
                    source
                        .take()
                        .map_err(|e| diagnostic(e, start..source.offset, false))?;
                }
            }
            let mut raw = source.end_token();
            if pending_dot {
                raw.pop();
            }
            let end = start + raw.len();
            if raw.len() > MAX_TOKEN_BYTES {
                return Err(Diagnostic::limit("token byte limit exceeded").at(&(start..end)));
            }
            let parsed = number(
                core::str::from_utf8(&raw).expect("validated source scalar"),
                start,
            )?;
            if parsed != raw.len() {
                return Err(Diagnostic::new(start + parsed..end, "malformed numeral"));
            }
            spelling(&mut tokens, &mut on_token, start..end, raw, Kind::Number)?;
            if pending_dot {
                dots(&mut source, end, 1, &mut tokens, &mut on_token)?;
            }
        } else if name_start(c) {
            let form = if (c == 'b' || c == 'c')
                && source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    == Some('"')
            {
                source
                    .take()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?;
                Some(if c == 'b' {
                    quoted::Quote::Bytes
                } else {
                    quoted::Quote::C
                })
            } else {
                None
            };
            if let Some(form) = form {
                let kind = quoted_kind(&mut source, start, form)?;
                let raw = source.end_token();
                emit(&mut tokens, &mut on_token, start..source.offset, &raw, kind)?;
            } else {
                while source
                    .peek()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?
                    .is_some_and(name_continue)
                {
                    source
                        .take()
                        .map_err(|e| diagnostic(e, start..source.offset, false))?;
                }
                let raw = source.end_token();
                spelling(
                    &mut tokens,
                    &mut on_token,
                    start..source.offset,
                    raw,
                    |text| {
                        if text == "_" {
                            Kind::Punct(text)
                        } else {
                            Kind::Name(text)
                        }
                    },
                )?;
            }
        } else if symbol(c) {
            while source
                .peek()
                .map_err(|e| diagnostic(e, start..source.offset, false))?
                .is_some_and(symbol)
            {
                source
                    .take()
                    .map_err(|e| diagnostic(e, start..source.offset, false))?;
            }
            let raw = source.end_token();
            spelling(
                &mut tokens,
                &mut on_token,
                start..source.offset,
                raw,
                |text| {
                    if matches!(
                        text.as_str(),
                        "=" | "->" | "=>" | "&" | "$" | "@" | "#" | "^" | "&@" | "#@"
                    ) {
                        Kind::Punct(text)
                    } else {
                        Kind::Name(text)
                    }
                },
            )?;
        } else if c == '.' {
            source.end_token();
            dots(&mut source, start, 1, &mut tokens, &mut on_token)?;
        } else if c.is_ascii() && b"\\{}();".contains(&(c as u8)) {
            let raw = source.end_token();
            spelling(
                &mut tokens,
                &mut on_token,
                start..source.offset,
                raw,
                Kind::Punct,
            )?;
        } else {
            return Err(Diagnostic::new(
                start..source.offset,
                "invalid source character",
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ProviderError;

    struct Pieces<'a> {
        bytes: &'a [u8],
        chunk: usize,
        fail_at: Option<usize>,
    }

    impl PinnedSource for Pieces<'_> {
        fn read_at(
            &mut self,
            offset: u64,
            output: &mut [u8],
        ) -> Result<Option<core::num::NonZeroUsize>, ProviderError> {
            let offset = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
            if self.fail_at.is_some_and(|at| offset >= at) {
                return Err(ProviderError::Failed);
            }
            let available = self.bytes.len().saturating_sub(offset);
            let count = available.min(output.len()).min(self.chunk);
            output[..count].copy_from_slice(&self.bytes[offset..offset + count]);
            Ok(core::num::NonZeroUsize::new(count))
        }
    }

    #[test]
    fn both_lexers_accept_the_token_ceiling_and_reject_one_more() {
        let input = "x ".repeat(super::super::MAX_TOKENS);
        let slice = super::super::lex(&input).unwrap();
        let mut source = Pieces {
            bytes: input.as_bytes(),
            chunk: 4096,
            fail_at: None,
        };
        let (streamed, length) = lex(&mut source, input.len(), |_| {}).unwrap();
        assert_eq!(length, input.len());
        assert_eq!(slice.len(), super::super::MAX_TOKENS + 1);
        assert_eq!(streamed.len(), slice.len());

        let mut extra = input;
        extra.push('x');
        assert_eq!(
            super::super::lex(&extra).unwrap_err().message,
            "token limit exceeded"
        );
        let mut source = Pieces {
            bytes: extra.as_bytes(),
            chunk: 4096,
            fail_at: None,
        };
        assert_eq!(
            lex(&mut source, extra.len(), |_| {}).unwrap_err().message,
            "token limit exceeded"
        );
    }

    #[test]
    fn streamed_tokens_and_raw_spellings_match_slices() {
        for input in [
            "",
            "a = 1; a",
            "\u{feff}f::[µ]::x",
            "::: doc\r\n`e\\u{301}` = b\"\\xff\";",
            "0 0xCAFE 0b1010 1_000 1.5e-3 1e+3 1... 1..2",
            "! !! >= ->> &@{} #@{} ' ⊕≤ [x]",
            "c\"é\" \"a\\n\\u{1f600}\" ::[[ documentation ]]::",
            "::[ unterminated",
            "1e+",
            "0e5.5",
            "0e5.5zz",
            "1e5.5",
            "0e5.5e+3",
            "0xfacez",
            "\\",
        ] {
            let expected = super::super::lex(input);
            for chunk in [1, 2, 3, 13, 4096] {
                let mut source = Pieces {
                    bytes: input.as_bytes(),
                    chunk,
                    fail_at: None,
                };
                let mut raw = Vec::new();
                let actual = lex(&mut source, input.len(), |spelling| {
                    raw.push(spelling.to_vec())
                });
                match (expected.as_ref(), actual.as_ref()) {
                    (Ok(want), Ok((got, length))) => {
                        assert_eq!(*length, input.len(), "{input:?}, chunk {chunk}");
                        assert_eq!(want.len(), got.len(), "{input:?}, chunk {chunk}");
                        for (a, b) in want.iter().zip(got) {
                            assert_eq!(a.span, b.span, "{input:?}, chunk {chunk}");
                            assert_eq!(a.kind, b.kind, "{input:?}, chunk {chunk}");
                        }
                        assert_eq!(
                            raw,
                            want.iter()
                                .filter(|token| !matches!(token.kind, Kind::Eof))
                                .map(|token| input.as_bytes()[token.span.clone()].to_vec())
                                .collect::<Vec<_>>(),
                            "{input:?}, chunk {chunk}"
                        );
                    }
                    (Err(want), Err(got)) => {
                        assert_eq!(want.kind, got.kind, "{input:?}, chunk {chunk}");
                        assert_eq!(want.span, got.span, "{input:?}, chunk {chunk}");
                        assert_eq!(want.message, got.message, "{input:?}, chunk {chunk}");
                    }
                    (want, got) => panic!(
                        "different results for {input:?}, chunk {chunk}: {want:?} != {got:?}"
                    ),
                }
            }
        }
    }

    #[test]
    fn invalid_utf8_failed_read_and_byte_limit_are_distinct() {
        for (bytes, limit, fail_at, kind, span) in [
            (b"\xc2".as_slice(), 10, None, ErrorKind::Invalid, 0..1),
            (b"a\xc2 ", 10, None, ErrorKind::Invalid, 1..2),
            (b"\xe0\x80", 10, None, ErrorKind::Invalid, 0..1),
            (b"\xf4\x90", 10, None, ErrorKind::Invalid, 0..1),
            (b"\xe2 ", 10, None, ErrorKind::Invalid, 0..1),
            (b"\xf0\x90A", 10, None, ErrorKind::Invalid, 0..2),
            (b"a = 1;", 10, Some(3), ErrorKind::ProviderFailed, 3..3),
            (b"a = 1;", 3, None, ErrorKind::Limit, 3..3),
        ] {
            let mut source = Pieces {
                bytes,
                chunk: 1,
                fail_at,
            };
            let error = lex(&mut source, limit, |_| {}).unwrap_err();
            assert_eq!(error.kind, kind);
            assert_eq!(error.span, span);
        }
    }

    #[test]
    fn short_numeric_boundaries_match_the_slice_lexer() {
        const ALPHABET: &[u8] = b"01exE+-._";
        for length in 0usize..=5 {
            for mut value in 0..ALPHABET.len().pow(length as u32) {
                let mut bytes = alloc::vec![0; length];
                for byte in &mut bytes {
                    *byte = ALPHABET[value % ALPHABET.len()];
                    value /= ALPHABET.len();
                }
                let source = core::str::from_utf8(&bytes).unwrap();
                let expected = super::super::lex(source);
                let mut reader = Pieces {
                    bytes: &bytes,
                    chunk: 1,
                    fail_at: None,
                };
                let actual = lex(&mut reader, bytes.len(), |_| {});
                match (expected, actual) {
                    (Ok(want), Ok((got, _))) => {
                        assert_eq!(want.len(), got.len(), "{source:?}");
                        for (a, b) in want.iter().zip(&got) {
                            assert_eq!((&a.span, &a.kind), (&b.span, &b.kind), "{source:?}");
                        }
                    }
                    (Err(want), Err(got)) => {
                        assert_eq!(
                            (want.kind, want.span, want.message),
                            (got.kind, got.span, got.message),
                            "{source:?}"
                        );
                    }
                    (want, got) => panic!("different results for {source:?}: {want:?} != {got:?}"),
                }
            }
        }
    }

    #[test]
    fn mixed_short_inputs_match_the_slice_lexer() {
        const ALPHABET: &[char] = &[
            'a', 'b', 'c', '0', '1', 'e', '+', '-', '.', '_', ':', ';', '[', ']', '{', '}', '(',
            ')', '\\', '"', '`', '#', '@', '$', '^', ' ', '\n', 'é', '⊕',
        ];
        let mut state = 0x9e3779b97f4a7c15u64;
        for _ in 0..20_000 {
            state ^= state << 7;
            state ^= state >> 9;
            let length = (state % 25) as usize;
            let mut input = String::new();
            for _ in 0..length {
                state ^= state << 7;
                state ^= state >> 9;
                input.push(ALPHABET[(state as usize) % ALPHABET.len()]);
            }
            let expected = super::super::lex(&input);
            let mut reader = Pieces {
                bytes: input.as_bytes(),
                chunk: 1,
                fail_at: None,
            };
            let actual = lex(&mut reader, input.len(), |_| {});
            match (expected, actual) {
                (Ok(want), Ok((got, _))) => {
                    assert_eq!(want.len(), got.len(), "{input:?}");
                    for (a, b) in want.iter().zip(&got) {
                        assert_eq!((&a.span, &a.kind), (&b.span, &b.kind), "{input:?}");
                    }
                }
                (Err(want), Err(got)) => {
                    assert_eq!(
                        (want.kind, want.span, want.message),
                        (got.kind, got.span, got.message),
                        "{input:?}"
                    );
                }
                (want, got) => panic!("different results for {input:?}: {want:?} != {got:?}"),
            }
        }
    }
}
