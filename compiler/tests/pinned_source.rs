// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Lookup, PinnedSource, ProviderError, ProviderResult};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

struct TrackedAllocator;
static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);

#[global_allocator]
static ALLOCATOR: TrackedAllocator = TrackedAllocator;

unsafe impl GlobalAlloc for TrackedAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            let live = LIVE_BYTES.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let replacement = unsafe { System.realloc(pointer, layout, size) };
        if !replacement.is_null() {
            if size >= layout.size() {
                let extra = size - layout.size();
                let live = LIVE_BYTES.fetch_add(extra, Ordering::Relaxed) + extra;
                PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
            } else {
                LIVE_BYTES.fetch_sub(layout.size() - size, Ordering::Relaxed);
            }
        }
        replacement
    }
}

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
    ) -> Result<Option<std::num::NonZeroUsize>, ProviderError> {
        let offset = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
        if self.fail_at.is_some_and(|at| offset >= at) {
            return Err(ProviderError::Failed);
        }
        let count = self
            .bytes
            .len()
            .saturating_sub(offset)
            .min(output.len())
            .min(self.chunk);
        output[..count].copy_from_slice(&self.bytes[offset..offset + count]);
        Ok(std::num::NonZeroUsize::new(count))
    }
}

fn resolve(lookup: Lookup<'_>, offer: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
    match lookup {
        Lookup::Text("a") => offer(b"a"),
        Lookup::Read("a") => offer(b"x = 7; x"),
        _ => Err(ProviderError::Missing),
    }
}

fn no_import(_: &[u8; 32], _: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
    Err(ProviderError::Missing)
}

#[test]
fn pinned_chunks_match_slice_checks_and_saved_interfaces() {
    let compiler = Compiler::new();
    for source in [
        b"".as_slice(),
        b"x = 1; x",
        b"s = @{}; s",
        b"&@{} {}",
        b"1.5",
        b"\xef\xbb\xbf::[\xc2\xb5]:: x = b\"\\xff\"; x",
        b".a",
    ] {
        for entry_id in [None, Some("entry")] {
            let want = compiler
                .check_resolved(source, entry_id, resolve, no_import)
                .unwrap()
                .into_interface()
                .unwrap();
            for chunk in [1, 2, 13, 4096] {
                let mut reader = Pieces {
                    bytes: source,
                    chunk,
                    fail_at: None,
                };
                let got = compiler
                    .check_pinned(&mut reader, entry_id, resolve, no_import)
                    .unwrap()
                    .into_interface()
                    .unwrap();
                assert_eq!(
                    got, want,
                    "source {source:?}, entry {entry_id:?}, chunk {chunk}"
                );
            }
        }
    }
}

#[test]
fn pinned_source_reports_read_failure_utf8_and_limits() {
    let compiler = Compiler::new();
    let mut failed = Pieces {
        bytes: b"x = 7; x",
        chunk: 1,
        fail_at: Some(3),
    };
    let error = compiler
        .check_pinned(&mut failed, Some("entry"), resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);
    assert_eq!(error.unit.as_deref(), Some("entry"));

    let mut no_end = Pieces {
        bytes: b"x = 7; x",
        chunk: 1,
        fail_at: Some(b"x = 7; x".len()),
    };
    let error = compiler
        .check_pinned(&mut no_end, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);

    for (source, span) in [
        (b"\xc2".as_slice(), 0..1),
        (b"x\xc2 ", 1..2),
        (b"\xe2 ", 0..1),
        (b"\xf0\x90A", 0..2),
    ] {
        let mut reader = Pieces {
            bytes: source,
            chunk: 1,
            fail_at: None,
        };
        let error = compiler
            .check_pinned(&mut reader, None, resolve, no_import)
            .unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(error.span, span);
    }

    let mut bounded = Compiler::new();
    bounded.limits.source_bytes = 3;
    let mut reader = Pieces {
        bytes: b"x = 7; x",
        chunk: 1,
        fail_at: None,
    };
    let error = bounded
        .check_pinned(&mut reader, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.message, "source byte limit exceeded");

    let mut exact = Compiler::new();
    exact.limits.source_bytes = 1;
    let mut reader = Pieces {
        bytes: b"1",
        chunk: 1,
        fail_at: None,
    };
    assert_eq!(
        exact
            .check_pinned(&mut reader, None, resolve, no_import)
            .unwrap()
            .as_nat(),
        Some(1)
    );
    let mut reader = Pieces {
        bytes: "é".as_bytes(),
        chunk: 1,
        fail_at: None,
    };
    let error = exact
        .check_pinned(&mut reader, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);

    struct OversizedRead;
    impl PinnedSource for OversizedRead {
        fn read_at(
            &mut self,
            _: u64,
            output: &mut [u8],
        ) -> Result<Option<std::num::NonZeroUsize>, ProviderError> {
            Ok(std::num::NonZeroUsize::new(output.len() + 1))
        }
    }
    let error = compiler
        .check_pinned(&mut OversizedRead, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);
}

#[test]
fn pinned_buffer_boundary_and_number_dots() {
    let compiler = Compiler::new();
    let source = format!("{}::[é]:: x = 7; x", " ".repeat(4092));
    let mut large = Compiler::new();
    large.limits.source_bytes = source.len();
    let want = large
        .check(source.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let mut reader = Pieces {
        bytes: source.as_bytes(),
        chunk: 4096,
        fail_at: None,
    };
    let got = large
        .check_pinned(&mut reader, None, resolve, no_import)
        .unwrap()
        .into_interface()
        .unwrap();
    assert_eq!(got, want);

    let mut malformed = Pieces {
        bytes: b"0e5.5",
        chunk: 1,
        fail_at: None,
    };
    let error = compiler
        .check_pinned(&mut malformed, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    let expected = compiler.check(b"0e5.5").unwrap_err();
    assert_eq!(
        (error.span, error.message),
        (expected.span, expected.message)
    );

    let mut malformed = Pieces {
        bytes: b"0xfacez",
        chunk: 1,
        fail_at: None,
    };
    let error = compiler
        .check_pinned(&mut malformed, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.message, "malformed numeral");
}

#[test]
fn pinned_token_limit_matches_slice_limit() {
    let source = "1 ".repeat(32_769);
    let mut compiler = Compiler::new();
    compiler.limits.source_bytes = source.len();
    let expected = compiler.check(source.as_bytes()).unwrap_err();
    let mut reader = Pieces {
        bytes: source.as_bytes(),
        chunk: 4096,
        fail_at: None,
    };
    let error = compiler
        .check_pinned(&mut reader, None, resolve, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(
        (error.span, error.message),
        (expected.span, expected.message)
    );
}

#[cfg(target_pointer_width = "64")]
#[test]
#[ignore = "scans more than 2 GiB; run this release-mode storage gate explicitly"]
fn source_past_two_gib_checks_without_retaining_its_bytes() {
    const TAIL_START: u64 = (1u64 << 31) + 17;
    const TAIL: &[u8] = b"x=7; x";

    struct Generated;
    impl PinnedSource for Generated {
        fn read_at(
            &mut self,
            offset: u64,
            output: &mut [u8],
        ) -> Result<Option<std::num::NonZeroUsize>, ProviderError> {
            let total = TAIL_START + TAIL.len() as u64;
            let count = output.len().min(total.saturating_sub(offset) as usize);
            for (index, byte) in output[..count].iter_mut().enumerate() {
                let at = offset + index as u64;
                *byte = if at < 2 {
                    b':'
                } else if at == TAIL_START - 1 {
                    b'\n'
                } else if at >= TAIL_START {
                    TAIL[(at - TAIL_START) as usize]
                } else {
                    0
                };
            }
            Ok(std::num::NonZeroUsize::new(count))
        }
    }

    let mut compiler = Compiler::new();
    compiler.limits.source_bytes = (TAIL_START + TAIL.len() as u64) as usize;
    let want = compiler.check(TAIL).unwrap().into_interface().unwrap();
    let got = compiler
        .check_pinned(&mut Generated, None, resolve, no_import)
        .unwrap()
        .into_interface()
        .unwrap();
    assert_eq!(got, want);
    assert!(PEAK_BYTES.load(Ordering::Relaxed) < 128 * 1024 * 1024);
}
