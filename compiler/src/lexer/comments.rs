// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use alloc::vec::Vec;
use core::iter::Peekable;
use core::ops::Range;

#[derive(Clone, Copy)]
pub(super) enum FenceError {
    PositionTooLarge,
    Unterminated,
    Allocation,
    TokenLimit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Colon,
    Line,
    DocLine,
    Block,
    DocBlock,
}

pub(super) struct Source<I: Iterator> {
    pub(super) chars: Peekable<I>,
    pub(super) offset: usize,
    raw: Vec<u8>,
    max_raw: usize,
    capturing: bool,
}

impl<E: Copy + From<FenceError>, I: Iterator<Item = Result<char, E>>> Source<I> {
    pub(super) fn new(chars: I, offset: usize) -> Self {
        Self {
            chars: chars.peekable(),
            offset,
            raw: Vec::new(),
            max_raw: usize::MAX,
            capturing: false,
        }
    }

    pub(super) fn start_token(&mut self, max_raw: usize) {
        self.raw.clear();
        self.max_raw = max_raw;
        self.capturing = true;
    }

    pub(super) fn end_token(&mut self) -> Vec<u8> {
        self.capturing = false;
        core::mem::take(&mut self.raw)
    }

    pub(super) fn raw(&self) -> &[u8] {
        &self.raw
    }

    pub(super) fn peek(&mut self) -> Result<Option<char>, E> {
        self.chars.peek().copied().transpose()
    }

    pub(super) fn take(&mut self) -> Result<Option<char>, E> {
        let next = self.chars.next().transpose()?;
        if let Some(c) = next {
            self.offset = self
                .offset
                .checked_add(c.len_utf8())
                .ok_or(FenceError::PositionTooLarge)?;
            if self.capturing {
                if c.len_utf8() > self.max_raw.saturating_sub(self.raw.len()) {
                    return Err(FenceError::TokenLimit.into());
                }
                self.raw
                    .try_reserve(c.len_utf8())
                    .map_err(|_| FenceError::Allocation)?;
                self.raw
                    .extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
            }
        }
        Ok(next)
    }

    pub(super) fn eat(&mut self, c: char) -> Result<bool, E> {
        if self.peek()? == Some(c) {
            self.take()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn run(&mut self, c: char) -> Result<usize, E> {
        let start = self.offset;
        while self.eat(c)? {}
        Ok((self.offset - start) / c.len_utf8())
    }

    // Called at a colon outside a quoted form. Leave the next token or line ending buffered.
    pub(super) fn at_colon(&mut self) -> Result<(Kind, Range<usize>), E> {
        let opening = self.offset;
        let width = self.run(':')?;
        assert!(width > 0, "expected a colon at this position");
        if width == 1 {
            return Ok((Kind::Colon, opening..self.offset));
        }
        if !self.eat('[')? {
            let start = self.offset;
            while !matches!(self.peek()?, None | Some('\r' | '\n')) {
                self.take()?;
            }
            let kind = if width == 3 {
                Kind::DocLine
            } else {
                Kind::Line
            };
            return Ok((kind, start..self.offset));
        }

        let doc = width == 2 && self.eat('[')?;
        let brackets = if doc { 2 } else { 1 };
        let start = self.offset;
        loop {
            match self.peek()? {
                None => return Err(FenceError::Unterminated.into()),
                Some(']') => {
                    let count = self.run(']')?;
                    let after_brackets = self.offset;
                    if count >= brackets && self.run(':')? == width {
                        let kind = if doc { Kind::DocBlock } else { Kind::Block };
                        return Ok((kind, start..after_brackets - brackets));
                    }
                }
                Some(_) => {
                    self.take()?;
                }
            }
        }
    }
}
