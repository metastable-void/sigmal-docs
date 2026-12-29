// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
// PORTED(sigmal-docs@a55fb57:book/src/examples/quoted-token.rs): Decode a complete UTF-8 unit and stop on the first refused byte.
use super::{
    ReadError,
    comments::{FenceError, Source},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Error {
    Unterminated,
    PositionTooLarge,
    Escape,
    NonAsciiByte,
    InteriorNul,
    Allocation,
    TokenLimit,
    Read(ReadError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Quote {
    Text,
    Name,
    Bytes,
    C,
}

impl Quote {
    pub(super) fn prefix(s: &str) -> Option<(Self, usize)> {
        match s.as_bytes() {
            [b'`', ..] => Some((Self::Name, 1)),
            [b'"', ..] => Some((Self::Text, 1)),
            [b'b', b'"', ..] => Some((Self::Bytes, 2)),
            [b'c', b'"', ..] => Some((Self::C, 2)),
            _ => None,
        }
    }

    fn delimiter(self) -> char {
        if self == Self::Name { '`' } else { '"' }
    }
}

impl From<FenceError> for Error {
    fn from(error: FenceError) -> Self {
        match error {
            FenceError::PositionTooLarge => Self::PositionTooLarge,
            FenceError::Unterminated => Self::Unterminated,
            FenceError::Allocation => Self::Allocation,
            FenceError::TokenLimit => Self::TokenLimit,
        }
    }
}

impl<I: Iterator<Item = Result<char, Error>>> Source<I> {
    fn hex_digit(&mut self) -> Result<u32, Error> {
        self.take()?
            .and_then(|c| c.to_digit(16))
            .ok_or(Error::Escape)
    }

    fn scalar_escape(&mut self) -> Result<char, Error> {
        if !self.eat('{')? {
            return Err(Error::Escape);
        }
        let mut value = self.hex_digit()?;
        for _ in 1..6 {
            if self.peek()? == Some('}') {
                break;
            }
            value = (value << 4) | self.hex_digit()?;
        }
        if !self.eat('}')? {
            return Err(Error::Escape);
        }
        char::from_u32(value).ok_or(Error::Escape)
    }

    // Text and names are compared in their exact UTF-8 encoding. The sink
    // holds provisional bytes until the entire token has passed validation.
    pub(super) fn quoted(
        &mut self,
        form: Quote,
        mut emit: impl FnMut(u8) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut has_nul = false;
        loop {
            let raw = self.take()?.ok_or(Error::Unterminated)?;
            if raw == form.delimiter() {
                if form == Quote::C {
                    if has_nul {
                        return Err(Error::InteriorNul);
                    }
                    emit(0)?;
                }
                return Ok(());
            }
            let scalar = if raw == '\\' {
                match self.take()?.ok_or(Error::Escape)? {
                    '\\' => '\\',
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '0' => '\0',
                    c if c == form.delimiter() => c,
                    'u' if form != Quote::Bytes => self.scalar_escape()?,
                    'x' if matches!(form, Quote::C | Quote::Bytes) => {
                        let byte = ((self.hex_digit()? << 4) | self.hex_digit()?) as u8;
                        has_nul |= byte == 0;
                        emit(byte)?;
                        continue;
                    }
                    _ => return Err(Error::Escape),
                }
            } else {
                raw
            };
            if form == Quote::Bytes && !scalar.is_ascii() {
                return Err(Error::NonAsciiByte);
            }
            has_nul |= scalar == '\0';
            for byte in scalar.encode_utf8(&mut [0; 4]).bytes() {
                emit(byte)?;
            }
        }
    }
}
