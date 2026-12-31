// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Lookup, PinnedSource, ProviderError, ProviderResult, RawStore};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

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

fn select(lookup: Lookup<'_>, offer: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
    match lookup {
        Lookup::Text("a") => offer(b"a"),
        _ => Err(ProviderError::Missing),
    }
}

fn no_import(_: &[u8; 32], _: &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult {
    Err(ProviderError::Missing)
}

fn read_unit(
    id: &str,
    offset: u64,
    output: &mut [u8],
) -> Result<Option<std::num::NonZeroUsize>, ProviderError> {
    let bytes = match id {
        "a" => b"x = 7; x".as_slice(),
        _ => return Err(ProviderError::Missing),
    };
    let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
    let remaining = bytes.get(start..).unwrap_or_default();
    let count = remaining.len().min(output.len()).min(2);
    output[..count].copy_from_slice(&remaining[..count]);
    Ok(std::num::NonZeroUsize::new(count))
}

#[test]
fn a_deferred_bad_import_does_not_reread_a_forward_only_unit() {
    let source = b"&{ Nat; } = .std.core; r : &{ U : $ { 0 }; v : U; n : Nat; } = &{ v = 3; U = Nat; n = .bad; }; r";
    let mut entry = Pieces {
        bytes: source,
        chunk: 4096,
        fail_at: None,
    };
    let mut starts = 0;
    let error = Compiler::new()
        .check_pinned(
            &mut entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("bad") => offer(b"bad"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                assert_eq!(id, "bad");
                if offset == 0 {
                    starts += 1;
                    if starts > 1 {
                        return Err(ProviderError::Failed);
                    }
                }
                let bytes = b"missing";
                let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                let remaining = bytes.get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(std::num::NonZeroUsize::new(count))
            },
            no_import,
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(starts, 1);
}

#[test]
fn a_failed_import_in_a_computed_label_stays_a_provider_failure() {
    let source = b"&{ Sym; NatSym; } = .std.core; r : &{ T : $ { 0 }; k : T; @{ NatSym 0 } : T; } = &{ k = .key; @{ k } = NatSym 1; T = Sym; }; r";
    let mut entry = Pieces {
        bytes: source,
        chunk: 4096,
        fail_at: None,
    };
    let mut reads = 0;
    let error = Compiler::new()
        .check_pinned(
            &mut entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("key") => offer(b"key"),
                _ => Err(ProviderError::Missing),
            },
            |id, _, _| {
                assert_eq!(id, "key");
                reads += 1;
                Err(ProviderError::Failed)
            },
            no_import,
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);
    assert_eq!(reads, 1);
}

#[test]
fn an_unsupported_import_does_not_reread_a_forward_only_unit() {
    let source = b"&{ Nat; } = .std.core; r : &{ U : $ { 0 }; v : U; n : Nat; } = &{ v = 3; U = Nat; n = .bad; }; r";
    let mut entry = Pieces {
        bytes: source,
        chunk: 4096,
        fail_at: None,
    };
    let bad = b"N = .std.core.Nat; f = \\ (n : N) -> N = ^ (N.S n) { Zero => 0; S k => f k; }; f";
    let mut starts = 0;
    let error = Compiler::new()
        .check_pinned(
            &mut entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("bad") => offer(b"bad"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                assert_eq!(id, "bad");
                if offset == 0 {
                    starts += 1;
                    if starts > 1 {
                        return Err(ProviderError::Failed);
                    }
                }
                let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                let remaining = bad.get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(std::num::NonZeroUsize::new(count))
            },
            no_import,
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert_eq!(starts, 1);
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
                    .check_pinned(&mut reader, entry_id, select, read_unit, no_import)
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
fn pinned_replay_matches_slice_replay() {
    let package = Compiler::new()
        .check(b"42")
        .unwrap()
        .into_proof_package()
        .unwrap();
    for claim in [b".std.core.Nat".as_slice(), b".std.core.Int"] {
        let expected = Compiler::new().replay(&package, claim);
        for chunk in [1, 3, 4096] {
            let mut reader = Pieces {
                bytes: claim,
                chunk,
                fail_at: None,
            };
            let got = Compiler::new().replay_pinned(
                &package,
                &mut reader,
                None,
                select,
                read_unit,
                no_import,
            );
            match (&expected, got) {
                (Ok(_), Ok(checked)) => assert_eq!(
                    checked.into_interface().unwrap(),
                    Compiler::new()
                        .replay(&package, claim)
                        .unwrap()
                        .into_interface()
                        .unwrap()
                ),
                (Err(want), Err(error)) => {
                    assert_eq!(error.kind, want.kind);
                    assert_eq!(error.unit, want.unit);
                    assert_eq!(error.span, want.span);
                    assert_eq!(error.message, want.message);
                }
                _ => panic!("pinned replay disagrees with slice replay"),
            }
        }
    }
    let mut limited = Compiler::new();
    limited.limits.source_bytes = 1;
    let claim = b"\xff";
    let expected = limited.replay(&package, claim).unwrap_err();
    let mut reader = Pieces {
        bytes: claim,
        chunk: 1,
        fail_at: None,
    };
    let got = limited
        .replay_pinned(&package, &mut reader, None, select, read_unit, no_import)
        .unwrap_err();
    assert_eq!(got.unit, expected.unit);
    assert_eq!(got.span, expected.span);
    assert_eq!(got.message, expected.message);
}

#[test]
fn pinned_imports_share_aliases_and_preserve_interfaces() {
    let entry = b"r = &{ @{ .a } = 7; }; _ = .a; r.@{ .b }";
    let imported = b"k = @{}; k";
    let compiler = Compiler::new();
    let want = compiler
        .check_resolved(
            entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("a" | "b") => offer(b"Left"),
                Lookup::Read("Left") => offer(imported),
                _ => Err(ProviderError::Missing),
            },
            no_import,
        )
        .unwrap()
        .into_interface()
        .unwrap();

    for chunk in [1, 4096] {
        let mut entry_source = Pieces {
            bytes: entry,
            chunk,
            fail_at: None,
        };
        let mut selected = Vec::new();
        let mut offsets = Vec::new();
        let got = compiler
            .check_pinned(
                &mut entry_source,
                None,
                |lookup, offer| match lookup {
                    Lookup::Text("a" | "b") => {
                        selected.push(format!("{lookup:?}"));
                        offer(b"Left")
                    }
                    Lookup::Read(_) => panic!("selected imports use pinned reads"),
                    _ => Err(ProviderError::Missing),
                },
                |id, offset, output| {
                    assert_eq!(id, "Left");
                    offsets.push(offset);
                    let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                    let remaining = imported.get(start..).unwrap_or_default();
                    let count = remaining.len().min(output.len()).min(chunk);
                    output[..count].copy_from_slice(&remaining[..count]);
                    Ok(std::num::NonZeroUsize::new(count))
                },
                no_import,
            )
            .unwrap()
            .into_interface()
            .unwrap();
        assert_eq!(got, want);
        assert_eq!(selected, ["Text(\"a\")", "Text(\"b\")"]);
        assert_eq!(offsets.first(), Some(&0));
        assert_eq!(offsets.last(), Some(&(imported.len() as u64)));
    }
}

#[test]
fn pinned_imports_distinguish_failures_and_cycles() {
    let compiler = Compiler::new();
    for (bytes, fail_at, kind, unit, span) in [
        (
            b"42".as_slice(),
            Some(0),
            ErrorKind::ProviderFailed,
            "api",
            9..11,
        ),
        (b"42", Some(2), ErrorKind::ProviderFailed, "api", 9..11),
        (b"42\xff", None, ErrorKind::Invalid, "value", 2..3),
    ] {
        let mut entry = Pieces {
            bytes: b"&{ id = .id; }",
            chunk: 1,
            fail_at: None,
        };
        let error = compiler
            .check_pinned(
                &mut entry,
                Some("api"),
                |lookup, offer| match lookup {
                    Lookup::Text("id") => offer(b"value"),
                    _ => Err(ProviderError::Missing),
                },
                |id, offset, output| {
                    assert_eq!(id, "value");
                    let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                    if fail_at.is_some_and(|at| start >= at) {
                        return Err(ProviderError::Failed);
                    }
                    let remaining = bytes.get(start..).unwrap_or_default();
                    let count = remaining.len().min(output.len()).min(1);
                    output[..count].copy_from_slice(&remaining[..count]);
                    Ok(std::num::NonZeroUsize::new(count))
                },
                no_import,
            )
            .unwrap_err();
        assert_eq!(
            (error.kind, error.unit.as_deref(), error.span),
            (kind, Some(unit), span)
        );
    }

    let mut entry = Pieces {
        bytes: b".b",
        chunk: 1,
        fail_at: None,
    };
    let mut reads = Vec::new();
    let error = compiler
        .check_pinned(
            &mut entry,
            Some("A"),
            |lookup, offer| match lookup {
                Lookup::Text("b") => offer(b"B"),
                Lookup::Text("again") => offer(b"A"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                reads.push((id.to_owned(), offset));
                assert_eq!(id, "B");
                let remaining = b".again"
                    .get(usize::try_from(offset).map_err(|_| ProviderError::Failed)?..)
                    .unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(std::num::NonZeroUsize::new(count))
            },
            no_import,
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::DependencyCycle);
    assert_eq!(error.unit.as_deref(), Some("B"));
    assert!(error.message.contains("A -> B -> A"));
    assert_eq!(reads, [("B".to_owned(), 0), ("B".to_owned(), 6)]);
}

#[test]
fn pinned_imports_recheck_evidence_and_share_the_resolver_budget() {
    let original = b"k = @{}; &{ key = k; @{ k } = 42; }";
    let saved = Compiler::new()
        .check(original)
        .unwrap()
        .into_interface()
        .unwrap();
    let mut compiler = Compiler::new();
    compiler.add_interface("p", saved).unwrap();
    for (source, valid) in [
        (
            b":: prefix\n k = @{}; &{ key = k; @{ k } = 42; }".as_slice(),
            true,
        ),
        (b"k = @{}; &{ key = k; @{ k } = 43; }", false),
    ] {
        let mut entry = Pieces {
            bytes: b".p.@{ .p.key }",
            chunk: 1,
            fail_at: None,
        };
        let result = compiler.check_pinned(
            &mut entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("p") => offer(b"p"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                assert_eq!(id, "p");
                let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                let remaining = source.get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len()).min(3);
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(std::num::NonZeroUsize::new(count))
            },
            no_import,
        );
        if valid {
            assert_eq!(result.unwrap().as_nat(), Some(42));
        } else {
            assert_eq!(result.unwrap_err().kind, ErrorKind::Invalid);
        }
    }

    for (budget, succeeds) in [(3, true), (2, false)] {
        let mut compiler = Compiler::new();
        compiler.limits.resolver_bytes = budget;
        let mut entry = Pieces {
            bytes: b".a",
            chunk: 1,
            fail_at: None,
        };
        let result = compiler.check_pinned(
            &mut entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("a") => offer(b"U"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                assert_eq!(id, "U");
                let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                let remaining = b"42".get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(std::num::NonZeroUsize::new(count))
            },
            no_import,
        );
        if succeeds {
            assert_eq!(result.unwrap().as_nat(), Some(42));
        } else {
            let error = result.unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            assert_eq!(error.message, "resolver input byte limit exceeded");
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
        .check_pinned(&mut failed, Some("entry"), select, read_unit, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::ProviderFailed);
    assert_eq!(error.unit.as_deref(), Some("entry"));

    let mut no_end = Pieces {
        bytes: b"x = 7; x",
        chunk: 1,
        fail_at: Some(b"x = 7; x".len()),
    };
    let error = compiler
        .check_pinned(&mut no_end, None, select, read_unit, no_import)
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
            .check_pinned(&mut reader, None, select, read_unit, no_import)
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
        .check_pinned(&mut reader, None, select, read_unit, no_import)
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
            .check_pinned(&mut reader, None, select, read_unit, no_import)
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
        .check_pinned(&mut reader, None, select, read_unit, no_import)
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
        .check_pinned(&mut OversizedRead, None, select, read_unit, no_import)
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
        .check_pinned(&mut reader, None, select, read_unit, no_import)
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
        .check_pinned(&mut malformed, None, select, read_unit, no_import)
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
        .check_pinned(&mut malformed, None, select, read_unit, no_import)
        .unwrap_err();
    assert_eq!(error.message, "malformed numeral");
}

#[test]
fn pinned_token_limit_matches_slice_limit() {
    let source = "1 ".repeat(65_537);
    let mut compiler = Compiler::new();
    compiler.limits.source_bytes = source.len();
    let expected = compiler.check(source.as_bytes()).unwrap_err();
    let mut reader = Pieces {
        bytes: source.as_bytes(),
        chunk: 4096,
        fail_at: None,
    };
    let error = compiler
        .check_pinned(&mut reader, None, select, read_unit, no_import)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert_eq!(error.message, "token limit exceeded");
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
    compiler.limits.resolver_bytes = compiler.limits.source_bytes + 3;
    let want = compiler.check(TAIL).unwrap().into_interface().unwrap();
    let got = compiler
        .check_pinned(&mut Generated, None, select, read_unit, no_import)
        .unwrap()
        .into_interface()
        .unwrap();
    assert_eq!(got, want);

    let entry = b".big";
    let want = compiler
        .check_resolved(
            entry,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("big") => offer(b"Big"),
                Lookup::Read("Big") => offer(TAIL),
                _ => Err(ProviderError::Missing),
            },
            no_import,
        )
        .unwrap()
        .into_interface()
        .unwrap();
    let mut entry_source = Pieces {
        bytes: entry,
        chunk: 1,
        fail_at: None,
    };
    let mut imported = Generated;
    let got = compiler
        .check_pinned(
            &mut entry_source,
            None,
            |lookup, offer| match lookup {
                Lookup::Text("big") => offer(b"Big"),
                _ => Err(ProviderError::Missing),
            },
            |id, offset, output| {
                assert_eq!(id, "Big");
                imported.read_at(offset, output)
            },
            no_import,
        )
        .unwrap()
        .into_interface()
        .unwrap();
    assert_eq!(got, want);
    assert!(PEAK_BYTES.load(Ordering::Relaxed) < 128 * 1024 * 1024);
}

#[cfg(target_pointer_width = "64")]
#[test]
#[ignore = "hashes more than 2 GiB; run this release-mode storage gate explicitly"]
fn raw_past_two_gib_checks_without_retaining_its_bytes() {
    const BOUNDARY: u64 = 1 << 31;
    const LENGTH: u64 = BOUNDARY + 17;

    struct Generated(std::sync::Arc<AtomicBool>);
    impl RawStore for Generated {
        fn len(&self) -> u64 {
            LENGTH
        }

        fn read_at(
            &self,
            offset: u64,
            output: &mut [u8],
        ) -> Result<Option<std::num::NonZeroUsize>, ProviderError> {
            let count = output.len().min(LENGTH.saturating_sub(offset) as usize);
            output[..count].fill(b'A');
            if offset <= BOUNDARY && BOUNDARY < offset + count as u64 {
                output[(BOUNDARY - offset) as usize] = b'B';
                self.0.store(true, Ordering::Relaxed);
            }
            Ok(std::num::NonZeroUsize::new(count))
        }
    }

    let crossed = std::sync::Arc::new(AtomicBool::new(false));
    let mut compiler = Compiler::new();
    compiler.limits.resolver_bytes = LENGTH as usize;
    compiler
        .add_raw_store("asset", Generated(crossed.clone()))
        .unwrap();
    let checked = compiler.check(b".std.core.bytes.length (.asset)").unwrap();
    assert_eq!(checked.as_nat(), Some(LENGTH as u128));
    assert!(crossed.load(Ordering::Relaxed));
    assert!(PEAK_BYTES.load(Ordering::Relaxed) < 128 * 1024 * 1024);
}
