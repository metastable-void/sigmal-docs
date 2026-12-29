// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use crate::{Diagnostic, ErrorKind, ProviderError, Result, check, kernel::Shared};
use alloc::{format, vec, vec::Vec};
use core::num::NonZeroUsize;

pub(crate) const CHUNK_BYTES: usize = 64 * 1024;
// shortcut: materializing a stored value is capped at 16 MiB; stream proof and object output before raising this cap.
const MAX_MATERIALIZE_BYTES: usize = 16 * 1024 * 1024;

/// An owned, replayable raw byte unit. Every read must return bytes from the
/// same immutable revision for as long as a checked value retains the store.
/// Short reads are allowed; `None` confirms the end at `len()`.
pub trait RawStore: Send + Sync + core::panic::RefUnwindSafe {
    fn len(&self) -> u64;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn read_at(
        &self,
        offset: u64,
        output: &mut [u8],
    ) -> core::result::Result<Option<NonZeroUsize>, ProviderError>;
}

pub(crate) fn failed(id: &str) -> Diagnostic {
    Diagnostic {
        kind: ErrorKind::ProviderFailed,
        unit: Some(id.into()),
        ..Diagnostic::new(
            0..0,
            format!("raw unit {id:?} changed or became unavailable"),
        )
    }
}

pub(crate) fn read_exact(
    source: &dyn RawStore,
    id: &str,
    mut offset: u64,
    output: &mut [u8],
) -> Result<()> {
    let mut filled = 0;
    while filled < output.len() {
        let part = &mut output[filled..];
        let Some(count) = source.read_at(offset, part).map_err(|_| failed(id))? else {
            return Err(failed(id));
        };
        let count = count.get();
        if count > part.len() {
            return Err(failed(id));
        }
        filled += count;
        offset = offset.checked_add(count as u64).ok_or_else(|| failed(id))?;
    }
    Ok(())
}

// DECISION(2026-12-29): Retain an owned range store and initial chunk digests with the literal. Why: checked values can outlive the compiler and must detect a changed reread. Rejected: borrowing a provider callback (it can expire before later normalization).
struct Backing {
    id: Shared<str>,
    source: Shared<dyn RawStore>,
    len: usize,
    chunks: Vec<[u8; 32]>,
}

#[derive(Clone)]
pub(crate) struct StoredBytes(Shared<Backing>);

impl core::fmt::Debug for StoredBytes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("StoredBytes")
            .field("id", &self.0.id)
            .field("len", &self.0.len)
            .finish()
    }
}

impl PartialEq for StoredBytes {
    fn eq(&self, other: &Self) -> bool {
        Shared::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for StoredBytes {}

impl StoredBytes {
    pub(crate) fn new(
        id: Shared<str>,
        source: Shared<dyn RawStore>,
        len: usize,
        chunks: Vec<[u8; 32]>,
    ) -> Self {
        Self(Shared::new(Backing {
            id,
            source,
            len,
            chunks,
        }))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len
    }

    fn chunk(&self, index: usize) -> Result<Vec<u8>> {
        if self.0.source.len() != self.len() as u64 {
            return Err(failed(&self.0.id));
        }
        let start = index * CHUNK_BYTES;
        let length = CHUNK_BYTES.min(self.len() - start);
        let mut bytes = vec![0; length];
        read_exact(self.0.source.as_ref(), &self.0.id, start as u64, &mut bytes)?;
        if check::digest(&bytes) != self.0.chunks[index] {
            return Err(failed(&self.0.id));
        }
        Ok(bytes)
    }

    pub(crate) fn byte_at(&self, index: usize) -> Result<u8> {
        if index >= self.len() {
            return Err(failed(&self.0.id));
        }
        Ok(self.chunk(index / CHUNK_BYTES)?[index % CHUNK_BYTES])
    }

    pub(crate) fn materialize(&self, limit: usize) -> Result<Vec<u8>> {
        if self.len() > limit.min(MAX_MATERIALIZE_BYTES) {
            return Err(Diagnostic::limit("raw byte materialization limit exceeded"));
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(self.len())
            .map_err(|_| Diagnostic::limit("cannot allocate raw byte value"))?;
        for index in 0..self.0.chunks.len() {
            bytes.extend_from_slice(&self.chunk(index)?);
        }
        Ok(bytes)
    }

    pub(crate) fn equals_slice(&self, other: &[u8]) -> Result<bool> {
        if self.len() != other.len() {
            return Ok(false);
        }
        for index in 0..self.0.chunks.len() {
            let start = index * CHUNK_BYTES;
            let chunk = self.chunk(index)?;
            if chunk != other[start..start + chunk.len()] {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn equals_stored(&self, other: &Self) -> Result<bool> {
        if self == other {
            return Ok(true);
        }
        if self.len() != other.len() {
            return Ok(false);
        }
        for index in 0..self.0.chunks.len() {
            if self.chunk(index)? != other.chunk(index)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    use core::sync::atomic::{AtomicBool, Ordering};

    const BOUNDARY: u64 = 1 << 31;

    struct Generated(AtomicBool);

    impl RawStore for Generated {
        fn len(&self) -> u64 {
            BOUNDARY + 17
        }

        fn read_at(
            &self,
            offset: u64,
            output: &mut [u8],
        ) -> core::result::Result<Option<NonZeroUsize>, ProviderError> {
            let count = output.len().min((self.len() - offset) as usize);
            output[..count].fill(if self.0.load(Ordering::Relaxed) {
                b'C'
            } else {
                b'B'
            });
            Ok(NonZeroUsize::new(count))
        }
    }

    #[test]
    fn a_range_above_two_gib_uses_its_full_offset_and_checks_a_reread() {
        let store = Shared::new(Generated(AtomicBool::new(false)));
        let mut chunks = vec![[0; 32]; 1 + (BOUNDARY as usize / CHUNK_BYTES)];
        chunks[BOUNDARY as usize / CHUNK_BYTES] = check::digest(&[b'B'; 17]);
        let bytes = StoredBytes::new(
            Shared::from("asset"),
            store.clone(),
            store.len() as usize,
            chunks,
        );
        assert_eq!(
            bytes.materialize(usize::MAX).unwrap_err().kind,
            ErrorKind::Limit
        );
        assert_eq!(bytes.byte_at(BOUNDARY as usize).unwrap(), b'B');
        store.0.store(true, Ordering::Relaxed);
        assert_eq!(
            bytes.byte_at(BOUNDARY as usize).unwrap_err().kind,
            ErrorKind::ProviderFailed
        );
    }
}
