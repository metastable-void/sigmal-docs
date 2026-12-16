// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Sigmal's in-memory reference compiler. Source units are supplied by logical key.
#![no_std]

extern crate alloc;

use alloc::{collections::BTreeMap, string::String, vec::Vec};
use core::ops::Range;
use kernel::{Item, Kernel};

#[cfg(feature = "llvm")]
mod backend;
#[cfg(feature = "llvm")]
pub use backend::Target;

mod check;
mod emit;
mod kernel;
mod lexer;
mod parser;
mod syntax;

pub use emit::validate_export;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ErrorKind {
    Invalid,
    InputMissing,
    Unsupported,
    Limit,
    Backend,
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub kind: ErrorKind,
    pub unit: Option<String>,
    pub span: Range<usize>,
    pub message: String,
}

impl Diagnostic {
    fn new(span: Range<usize>, message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Invalid,
            unit: None,
            span,
            message: message.into(),
        }
    }

    fn unsupported(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Unsupported,
            ..Self::new(0..0, message)
        }
    }

    // Errors from a dependency already refer to that unit's own input.
    fn at(mut self, span: &Range<usize>) -> Self {
        if self.unit.is_none() && self.span == (0..0) {
            self.span = span.clone();
        }
        self
    }

    fn limit(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Limit,
            ..Self::new(0..0, message)
        }
    }
}

impl core::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "{}:{}..{}: {}",
            self.unit.as_deref().unwrap_or("<input>"),
            self.span.start,
            self.span.end,
            self.message
        )
    }
}

impl core::error::Error for Diagnostic {}

type Result<T> = core::result::Result<T, Diagnostic>;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub source_bytes: usize,
    pub nodes: usize,
    pub steps: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            source_bytes: 1024 * 1024,
            nodes: 131072,
            steps: 1000000,
        }
    }
}

/// One resolver snapshot. All compilation state belongs to an individual request.
#[derive(Default)]
pub struct Compiler {
    units: BTreeMap<String, Vec<u8>>,
    pub limits: Limits,
}

impl Compiler {
    pub fn new() -> Self {
        Self::default()
    }

    /// Install an immutable source unit under a key such as `id` for `.id`.
    pub fn add_unit(&mut self, key: &str, source: &[u8]) -> Result<()> {
        let error = if matches!(key, "std" | "machine") {
            Diagnostic::new(0..0, "reserved resolver key")
        } else if self.units.contains_key(key) {
            Diagnostic::new(0..0, "duplicate resolver key")
        } else if source.len() > self.limits.source_bytes {
            Diagnostic::limit("source byte limit exceeded")
        } else {
            self.units.insert(key.into(), source.to_vec());
            return Ok(());
        };
        Err(Diagnostic {
            unit: Some(key.into()),
            ..error
        })
    }

    /// Check the entry and all referenced units, including discarded definitions.
    pub fn check(&self, source: &[u8]) -> Result<Checked> {
        check::check(self, source)
    }
}

#[derive(Debug)]
pub struct Checked {
    kernel: Kernel,
    result: Item,
}

impl Checked {
    pub fn as_u32(&self) -> Option<u32> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Word(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_nat(&self) -> Option<u128> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Natural(n) => Some(*n),
            _ => None,
        }
    }

    /// Request a C-compatible export taking exactly `arity` U32 arguments and returning U32.
    pub fn llvm_ir(&self, export: &str, arity: usize) -> Result<String> {
        emit::llvm_ir(self, export, arity)
    }

    #[cfg(feature = "llvm")]
    pub fn object(&self, export: &str, arity: usize, target: Target) -> Result<Vec<u8>> {
        backend::object(&self.llvm_ir(export, arity)?, target).map_err(backend_error)
    }

    #[cfg(feature = "llvm")]
    pub fn link(&self, export: &str, arity: usize, target: Target) -> Result<Vec<u8>> {
        let obj = self.object(export, arity, target)?;
        backend::link(&obj, target, export).map_err(backend_error)
    }
}

#[cfg(feature = "llvm")]
fn backend_error(message: String) -> Diagnostic {
    Diagnostic {
        kind: ErrorKind::Backend,
        ..Diagnostic::new(0..0, message)
    }
}
