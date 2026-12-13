use crate::comments::{FenceError, Source};
use core::iter::from_fn;
use core::str;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    Delivery,
    Utf8,
    Unterminated,
    PositionTooLarge,
    Escape,
    NonAsciiByte,
    InteriorNul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Quote {
    Text,
    Name,
    Bytes,
    C,
}

impl Quote {
    fn delimiter(self) -> char {
        if self == Self::Name {
            '`'
        } else {
            '"'
        }
    }
}

// Decode across chunks. The provider ends the stream with None and reports failure with Err.
pub(crate) fn scalars(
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

impl From<FenceError> for Error {
    fn from(error: FenceError) -> Self {
        match error {
            FenceError::PositionTooLarge => Self::PositionTooLarge,
            FenceError::Unterminated => Self::Unterminated,
        }
    }
}

impl<I: Iterator<Item = Result<char, Error>>> Source<I> {
    // The caller has consumed the first scalar at a token boundary. A bare b
    // or c starts a name unless an opening quote follows immediately.
    pub(crate) fn quote_after(&mut self, first: char) -> Result<Option<Quote>, Error> {
        Ok(match first {
            '"' => Some(Quote::Text),
            '`' => Some(Quote::Name),
            'b' if self.eat('"')? => Some(Quote::Bytes),
            'c' if self.eat('"')? => Some(Quote::C),
            _ => None,
        })
    }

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
    pub(crate) fn quoted(&mut self, form: Quote, mut emit: impl FnMut(u8)) -> Result<(), Error> {
        let mut has_nul = false;
        loop {
            let raw = self.take()?.ok_or(Error::Unterminated)?;
            if raw == form.delimiter() {
                if form == Quote::C {
                    if has_nul {
                        return Err(Error::InteriorNul);
                    }
                    emit(0);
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
                        emit(byte);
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
                emit(byte);
            }
        }
    }
}

pub(crate) fn source<'a>(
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
