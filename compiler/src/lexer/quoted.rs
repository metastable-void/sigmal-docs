// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::comments::{FenceError, Source};

#[derive(Clone, Copy, Debug)]
pub(super) enum Error {
    Unterminated,
    Escape,
    PositionTooLarge,
}
impl From<FenceError> for Error {
    fn from(e: FenceError) -> Self {
        match e {
            FenceError::Unterminated => Self::Unterminated,
            FenceError::PositionTooLarge => Self::PositionTooLarge,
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
    pub(super) fn quoted_name(&mut self, mut emit: impl FnMut(char)) -> Result<(), Error> {
        loop {
            let raw = self.take()?.ok_or(Error::Unterminated)?;
            if raw == '`' {
                return Ok(());
            }
            let scalar = if raw == '\\' {
                match self.take()?.ok_or(Error::Escape)? {
                    '\\' => '\\',
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '0' => '\0',
                    '`' => '`',
                    'u' => self.scalar_escape()?,
                    _ => return Err(Error::Escape),
                }
            } else {
                raw
            };
            emit(scalar);
        }
    }
}
