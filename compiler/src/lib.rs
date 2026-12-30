// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Sigmal's in-memory reference compiler. Source units are supplied by logical key.
#![no_std]

extern crate alloc;

use alloc::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
    string::String,
    vec::Vec,
};
use core::ops::Range;
use kernel::{Item, Kernel, Shared};

#[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
mod backend;
#[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
pub use backend::{ExecutableExports, LinkInput, LinkOptions, ObjectProvider, link_objects};

mod check;
mod emit;
mod kernel;
mod lexer;
mod navigation;
mod parser;
mod raw;
mod syntax;

pub use emit::{RetainedSession, validate_export};
pub use lexer::{HighlightKind, HighlightSpan, highlight};
pub use raw::RawStore;

/// An explicitly named definition in a source unit. Ranges are UTF-8 byte offsets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceDefinition {
    pub name: String,
    pub span: Range<usize>,
}

/// Parse complete leading definitions for editor outlines, even if later source is invalid.
/// This does not resolve imports or check types.
pub fn source_definitions(source: &str) -> Result<Vec<SourceDefinition>> {
    let parsed = parse_complete_prefix(source, parser::parse)?;
    let syntax::Form::Block(bindings, _) = parsed.kind else {
        return Ok(Vec::new());
    };
    Ok(bindings
        .into_iter()
        .filter_map(|binding| {
            let syntax::Binding::Define(Some(key), _, _) = binding else {
                return None;
            };
            let syntax::Identity::Text(name) = key.name else {
                return None;
            };
            Some(SourceDefinition {
                name,
                span: key.span,
            })
        })
        .collect())
}

/// Find a written text compile unit root under a UTF-8 byte offset.
/// The result is syntax-only and does not imply that the root resolves.
pub fn source_root_at(source: &str, byte: usize) -> Result<Option<String>> {
    Ok(parse_complete_prefix(source, parser::text_roots)?
        .into_iter()
        .find(|(_, span)| span.contains(&byte))
        .map(|(name, _)| name))
}

/// Find an explicit lexical definition or a literal record field under a UTF-8 byte offset.
/// Unknown computed binders and fields leave no answer rather than guessing a target.
pub fn source_definition_at(source: &str, byte: usize) -> Result<Option<Range<usize>>> {
    let parsed = parse_complete_prefix(source, parser::parse)?;
    Ok(navigation::definition_at(&parsed, byte))
}

fn parse_complete_prefix<T>(source: &str, parse: impl Fn(&str) -> Result<T>) -> Result<T> {
    let mut cut = source.len();
    loop {
        match parse(&source[..cut]) {
            Ok(parsed) => return Ok(parsed),
            // DECISION(2026-12-24): Recover leading editor syntax only after invalid syntax. Why: A resource-limit failure must remain an error instead of a truncated success.
            Err(error) if error.kind == ErrorKind::Invalid => {
                let Some(prefix) = source.get(..error.span.start) else {
                    return Err(error);
                };
                let Ok(tokens) = lexer::lex(prefix) else {
                    return Err(error);
                };
                let (mut depth, mut end) = (0usize, 0);
                for token in tokens {
                    match &token.kind {
                        lexer::Kind::Punct(text) if text == "(" || text == "{" => depth += 1,
                        lexer::Kind::Punct(text) if text == ")" || text == "}" => {
                            depth = depth.saturating_sub(1)
                        }
                        lexer::Kind::Punct(text) if text == ";" && depth == 0 => {
                            end = token.span.end
                        }
                        _ => {}
                    }
                }
                if end == 0 || end >= cut {
                    return Err(error);
                }
                cut = end;
            }
            Err(error) => return Err(error),
        }
    }
}

#[repr(u32)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    Wasm32 = 0,
    X86_64 = 1,
    WindowsX86_64 = 2,
    AArch64 = 3,
}

impl Target {
    /// Check that this build can emit and link objects for this target.
    /// Source checking and IR generation work without either backend.
    pub fn require_backend(self) -> Result<()> {
        match self {
            Self::Wasm32 if !cfg!(feature = "llvm-wasm") => Err(Diagnostic::unsupported(
                "wasm32 backend unavailable (enable llvm-wasm or llvm)",
            )),
            Self::X86_64 if !cfg!(feature = "llvm-x86") => Err(Diagnostic::unsupported(
                "x86_64 backend unavailable (enable llvm-x86 or llvm)",
            )),
            Self::WindowsX86_64 if !cfg!(feature = "llvm-coff") => Err(Diagnostic::unsupported(
                "Windows x86_64 backend unavailable (enable llvm-coff or llvm-uefi)",
            )),
            Self::AArch64 if !cfg!(feature = "llvm-aarch64") => Err(Diagnostic::unsupported(
                "AArch64 backend unavailable (enable llvm-aarch64 or llvm)",
            )),
            _ => Ok(()),
        }
    }
}

/// Built-in startup code for an x86-64 executable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Startup {
    /// Exit with the result and write bytes to file descriptor 1.
    Linux,
    /// Boot via PVH and use QEMU's debug exit and debug console devices.
    QemuPvh,
    /// Read the EFI system table signature and optionally supply console output.
    Uefi,
}

impl Startup {
    /// The ELF adapters call `uint32_t run(void)` with an optional byte writer.
    /// EFI passes the system table signature to `run` and returns its U64 status.
    /// It can also supply the `outputChar` callback and its state.
    pub fn validate(self, entry: &BoundExport<'_>) -> Result<()> {
        if self == Self::Uefi {
            if entry.export.name != "run"
                || entry.export.import_u32.is_some()
                || entry.parameters != [Scalar::U64]
                || entry.result != Scalar::U64
            {
                return Err(Diagnostic::unsupported(
                    "UEFI startup requires run with signature U64->U64",
                ));
            }
            for (&name, binding) in &entry.imports {
                if !matches!((name, binding),
                    ("outputChar", Binding::Call {
                        parameters, result: Scalar::U64, callback: Some(0)
                    }) if parameters == &[Scalar::U32]
                ) {
                    return Err(Diagnostic::unsupported(
                        "UEFI startup only supplies the callback outputChar : U32 -> U64",
                    ));
                }
            }
            if !cfg!(feature = "llvm-uefi") {
                return Err(Diagnostic::unsupported(
                    "UEFI backend unavailable (enable llvm-uefi)",
                ));
            }
            return Ok(());
        }
        if entry.export.name != "run"
            || entry.export.import_u32.is_some()
            || !entry.parameters.is_empty()
            || entry.pointers != 0
            || entry.result != Scalar::U32
        {
            return Err(Diagnostic::unsupported(
                "built-in startup requires run with no arguments or pointers and a U32 result",
            ));
        }
        for (&name, binding) in &entry.imports {
            if !matches!((name, binding),
                ("emitByte", Binding::Call {
                    parameters, result: Scalar::U32, callback: None
                }) if parameters == &[Scalar::U32]
            ) {
                return Err(Diagnostic::unsupported(
                    "built-in startup only supplies the linked call emitByte : U32 -> U32",
                ));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ErrorKind {
    Invalid,
    DependencyCycle,
    InputMissing,
    ProviderFailed,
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
    /// Maximum size of one source unit, proof package or saved interface, including the root.
    pub source_bytes: usize,
    /// Total provider bytes and attached evidence used in one check.
    pub resolver_bytes: usize,
    pub nodes: usize,
    pub steps: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            source_bytes: 1024 * 1024,
            resolver_bytes: 16 * 1024 * 1024,
            nodes: 131072,
            steps: 1000000,
        }
    }
}

const MAX_ID_BYTES: usize = 4096;

/// A query within a caller-pinned snapshot. The key variants select a
/// nonempty UTF-8 unit ID. Only `Read` asks for that unit's source bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Lookup<'a> {
    Text(&'a str),
    Nat(u128),
    /// A natural above u128::MAX. The shortest unsigned little-endian
    /// encoding has at least 17 bytes and ends in a nonzero byte.
    WideNat(&'a [u8]),
    Bytes(&'a [u8]),
    /// An opaque structural path to a local introduction. An anonymous entry
    /// has no ID. A portable package asserts its path without producer source;
    /// scope persisted mappings to its pinned package bytes. For source units,
    /// scope them to the pinned source and dependency snapshot unless owner
    /// correspondence has been verified. A path alone proves no owner identity.
    /// Use the producer and path together; two producers may have equal paths.
    /// Rebuild mappings when the path encoding version changes.
    Local {
        producer: Option<&'a str>,
        site: &'a [u8],
    },
    Read(&'a str),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProviderError {
    /// The snapshot confirms the requested input is absent.
    Missing,
    /// The provider could not determine or deliver the complete answer.
    Failed,
}

/// Read one pinned source revision into caller-owned storage. A short read is
/// permitted; `None` confirms the end. The compiler requests successive offsets,
/// so a forward-only stream can implement this contract without seeking. Do not
/// change the selected bytes during a check.
pub trait PinnedSource {
    // DECISION(2026-12-29): A nonempty read and confirmed end have distinct results. Why: an empty nonfinal chunk must not silently truncate a checked unit.
    fn read_at(
        &mut self,
        offset: u64,
        output: &mut [u8],
    ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>;
}

/// Propagate a refused chunk to the caller with `offer(bytes)?`.
pub type ProviderResult = core::result::Result<(), ProviderError>;

/// Supply one package for the requested SHA-256 digest. Chunks are borrowed
/// until offer returns. Stop and propagate the first refusal.
pub type PackageProvider<'a> =
    dyn FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult + 'a;

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvidenceKind {
    Claim,
    Interface,
    Portable,
    Raw,
}

// DECISION(2026-12-29): Share input bytes with checked and cloned kernels. Why: repeated checks and sessions must not copy every raw asset. Rejected: cloning each Vec into the kernel (memory grows with checks).
struct Evidence {
    bytes: Shared<Vec<u8>>,
    kind: EvidenceKind,
    raw_store: Option<Shared<dyn RawStore>>,
}

/// One resolver snapshot. All compilation state belongs to an individual request.
#[derive(Default)]
pub struct Compiler {
    units: BTreeMap<String, Vec<u8>>,
    evidence: BTreeMap<String, Evidence>,
    pub limits: Limits,
}

impl Compiler {
    pub fn new() -> Self {
        Self::default()
    }

    /// Install an immutable source unit under a key such as `id` for `.id`.
    /// The key is also its nonempty unit ID, limited to 4096 UTF-8 bytes.
    pub fn add_unit(&mut self, key: &str, source: &[u8]) -> Result<()> {
        self.validate_unit(key, source.len())?;
        self.units.insert(key.into(), source.to_vec());
        Ok(())
    }

    /// Transfer a source buffer without copying it. The compiler keeps it for
    /// checks and diagnostics until the unit table is dropped.
    pub fn add_unit_owned(&mut self, key: &str, source: Vec<u8>) -> Result<()> {
        self.validate_unit(key, source.len())?;
        self.units.insert(key.into(), source);
        Ok(())
    }

    /// Return the exact registered source bytes for a unit ID.
    pub fn unit_source(&self, key: &str) -> Option<&[u8]> {
        self.units.get(key).map(Vec::as_slice)
    }

    fn validate_unit(&self, key: &str, source_len: usize) -> Result<()> {
        let error = if key.is_empty() || key.len() > MAX_ID_BYTES {
            Diagnostic::unsupported("invalid unit ID")
        } else if matches!(key, "std" | "machine") {
            Diagnostic::new(0..0, "reserved resolver key")
        } else if self.units.contains_key(key) {
            Diagnostic::new(0..0, "duplicate resolver key")
        } else if self
            .evidence
            .get(key)
            .is_some_and(|e| matches!(e.kind, EvidenceKind::Portable | EvidenceKind::Raw))
        {
            Diagnostic::unsupported("value unit cannot also have producer source")
        } else if source_len > self.limits.source_bytes {
            Diagnostic::limit("source byte limit exceeded")
        } else {
            return Ok(());
        };
        Err(Diagnostic {
            unit: Some(key.into()),
            ..error
        })
    }

    /// Pair a resolved unit ID with a proof package. Its source now
    /// specifies the required type. Replay the package on first use in each
    /// request, sharing that request's budgets and kernel. Aliases share a value.
    /// Pass an owned buffer to transfer it or a slice to copy its bytes.
    pub fn add_evidence<'a>(&mut self, id: &str, package: impl Into<Cow<'a, [u8]>>) -> Result<()> {
        self.attach(id, package.into(), EvidenceKind::Claim)
    }

    /// Require a source unit to reproduce a saved [Checked::into_interface] encoding.
    /// Version 6 pins the checked judgment and dependencies. Supported local
    /// owners can survive unrelated sibling edits; imported sites are pinned by
    /// dependency transcripts. Other local sites and ownership contracts require
    /// the exact source tokens.
    /// Check on first use of the resolved ID. The source supplies all local identities.
    pub fn add_interface<'a>(&mut self, id: &str, bytes: impl Into<Cow<'a, [u8]>>) -> Result<()> {
        self.attach(id, bytes.into(), EvidenceKind::Interface)
    }

    /// Add a checked proof package as a compile unit. In resolver mode,
    /// its ID takes precedence over source lookup for the whole request.
    /// The built-in `.std` and `.machine` roots still take precedence over
    /// matching text keys; another key may select either ID.
    /// Its checked claim supplies the type. Version 8 packages can introduce
    /// their own local sites under this ID. Version 9 packages can cite sites
    /// from another registered portable producer by ID and exact digest.
    /// Ownership contracts still need separate evidence.
    pub fn add_portable_package<'a>(
        &mut self,
        id: &str,
        package: impl Into<Cow<'a, [u8]>>,
    ) -> Result<()> {
        self.attach(id, package.into(), EvidenceKind::Portable)
    }

    /// Add raw bytes as an immutable `ByteString` compile unit. The bytes are
    /// never parsed as source. This in-memory path is bounded by `resolver_bytes`.
    pub fn add_raw_unit<'a>(&mut self, id: &str, bytes: impl Into<Cow<'a, [u8]>>) -> Result<()> {
        self.attach(id, bytes.into(), EvidenceKind::Raw)
    }

    /// Register a raw unit in caller-owned external storage. The store must
    /// remain readable and pinned while a checked value retains its bytes.
    /// The compiler verifies and charges the complete unit when first imported;
    /// an unused store consumes no resolver byte budget.
    /// Proof writing and code generation currently materialize at most 16 MiB.
    pub fn add_raw_store(&mut self, id: &str, store: impl RawStore + 'static) -> Result<()> {
        let too_large = || Diagnostic {
            unit: Some(id.into()),
            ..Diagnostic::limit("raw unit byte limit exceeded")
        };
        // DECISION(2026-12-29): Charge stored raw bytes on import. Why: an unused external asset must not spend the resolver budget. Rejected: registration-time charge (it rejects unrelated checks).
        usize::try_from(store.len()).map_err(|_| too_large())?;
        self.attach(id, Cow::Borrowed(&[]), EvidenceKind::Raw)?;
        self.evidence
            .get_mut(id)
            .expect("registered raw unit")
            .raw_store = Some(Shared::new(store));
        Ok(())
    }

    fn attach(&mut self, id: &str, package: Cow<'_, [u8]>, kind: EvidenceKind) -> Result<()> {
        if id.is_empty() || id.len() > MAX_ID_BYTES {
            return Err(Diagnostic::unsupported("invalid unit ID"));
        }
        let at_id = |e| Diagnostic {
            unit: Some(id.into()),
            ..e
        };
        if self.evidence.contains_key(id) {
            return Err(at_id(Diagnostic::unsupported(
                "only one attachment is allowed per unit ID",
            )));
        }
        if matches!(kind, EvidenceKind::Portable | EvidenceKind::Raw) && self.units.contains_key(id)
        {
            return Err(at_id(Diagnostic::unsupported(
                "value unit cannot also have producer source",
            )));
        }
        if package.len()
            > if kind == EvidenceKind::Raw {
                self.limits.resolver_bytes
            } else {
                self.limits.source_bytes
            }
        {
            return Err(at_id(Diagnostic::limit(if kind == EvidenceKind::Raw {
                "raw unit byte limit exceeded"
            } else {
                "package byte limit exceeded"
            })));
        }
        let bytes = match package {
            Cow::Owned(bytes) => bytes,
            Cow::Borrowed(data) => {
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(data.len())
                    .map_err(|_| at_id(Diagnostic::limit("cannot allocate unit input")))?;
                bytes.extend_from_slice(data);
                bytes
            }
        };
        self.evidence.insert(
            id.into(),
            Evidence {
                bytes: Shared::new(bytes),
                kind,
                raw_store: None,
            },
        );
        Ok(())
    }

    fn require_claims(&self) -> Result<()> {
        for (id, evidence) in &self.evidence {
            if matches!(id.as_str(), "std" | "machine") {
                return Err(Diagnostic {
                    unit: Some(id.clone()),
                    ..Diagnostic::unsupported("built-in root cannot select this unit in table mode")
                });
            }
            if !matches!(evidence.kind, EvidenceKind::Portable | EvidenceKind::Raw)
                && !self.units.contains_key(id)
            {
                return Err(Diagnostic {
                    unit: Some(id.clone()),
                    ..Diagnostic::unsupported(if evidence.kind == EvidenceKind::Interface {
                        "unit interface requires producer source"
                    } else {
                        "unit evidence requires a claim source"
                    })
                });
            }
        }
        Ok(())
    }

    /// Check the entry and all referenced units, including discarded definitions.
    pub fn check(&self, source: &[u8]) -> Result<Checked> {
        self.check_with_packages(source, |_, _| Err(ProviderError::Missing))
    }

    /// Check using the unit table. Supply digest-pinned imports of the
    /// registered evidence on demand, once per digest per package graph.
    pub fn check_with_packages(
        &self,
        source: &[u8],
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.require_claims()?;
        check::check(
            self,
            check::Entry::Bytes(source.into()),
            None,
            |_, _| Err(ProviderError::Missing),
            None::<check::PinnedReadFn>,
            imports,
            None,
        )
    }

    /// Replay a closed proof package against a caller-supplied Sigmal type.
    /// Accept version 1 and experimental versions 2 through 9 under the first profile.
    /// Versions 8 and 9 need a selected unit ID for any sites they introduce;
    /// version 9 can cite registered portable producers without introducing one.
    /// The unit table resolves references in the requested type only.
    /// Success returns the checked evidence.
    pub fn replay(&self, package: &[u8], expected_type: &[u8]) -> Result<Checked> {
        self.replay_with(package, expected_type, |_, _| Err(ProviderError::Missing))
    }

    /// Replay the root with its pinned imports. Each unit's evidence and
    /// the final proof start separate graphs. Each graph requests a digest
    /// once in first-visit order. The provider must support repeated reads.
    pub fn replay_with(
        &self,
        package: &[u8],
        expected_type: &[u8],
        provider: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.require_claims()?;
        check::check(
            self,
            check::Entry::Bytes(expected_type.into()),
            None,
            |_, _| Err(ProviderError::Missing),
            None::<check::PinnedReadFn>,
            provider,
            Some(package),
        )
    }

    /// Resolve the requested type from a source snapshot and replay the
    /// proof with its own digest-pinned imports. The source resolver follows
    /// [Self::check_with] and the package reader follows [Self::replay_with].
    /// Offered unit IDs, source bytes and package bytes share one byte limit.
    pub fn replay_resolved(
        &self,
        package: &[u8],
        expected_type: &[u8],
        entry_id: Option<&str>,
        resolve: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.require_empty_table()?;
        check::check(
            self,
            check::Entry::Bytes(expected_type.into()),
            entry_id,
            resolve,
            None::<check::PinnedReadFn>,
            imports,
            Some(package),
        )
    }

    /// Check against one caller-supplied snapshot. Leave the source unit table empty.
    /// Name the entry to detect references back to it. IDs occupy 1..=4096 bytes.
    /// The provider lends chunks in order, returning Ok only for a complete
    /// answer. Each chunk may be reused as soon as the offer returns.
    pub fn check_with(
        &self,
        source: &[u8],
        entry_id: Option<&str>,
        provider: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.check_resolved(source, entry_id, provider, |_, _| {
            Err(ProviderError::Missing)
        })
    }

    /// As in [Self::check_with], with a separate reader for imports of
    /// [Self::add_evidence] packages. The two callbacks can alternate but
    /// never overlap. As in [Self::replay_with], pin both stores per request.
    pub fn check_resolved(
        &self,
        source: &[u8],
        entry_id: Option<&str>,
        resolve: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.require_empty_table()?;
        check::check(
            self,
            check::Entry::Bytes(source.into()),
            entry_id,
            resolve,
            None::<check::PinnedReadFn>,
            imports,
            None,
        )
    }

    /// Check a source supplied by a pinned reader without keeping its complete
    /// byte image. Reads advance from offset zero and may be short. The token
    /// and checked-term limits still apply, so memory can grow with live syntax
    /// and definitions. `resolve` selects logical IDs; `read_unit` supplies
    /// selected source units from pinned storage. Registered raw and portable
    /// evidence keeps its ordinary meaning.
    pub fn check_pinned(
        &self,
        source: &mut dyn PinnedSource,
        entry_id: Option<&str>,
        resolve: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        read_unit: impl FnMut(
            &str,
            u64,
            &mut [u8],
        )
            -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>,
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.check_pinned_with_proof(source, entry_id, resolve, read_unit, imports, None)
    }

    /// Replay a proof against a claim delivered by pinned source readers.
    /// The proof package remains a complete byte slice, as in [Self::replay_with].
    pub fn replay_pinned(
        &self,
        package: &[u8],
        claim: &mut dyn PinnedSource,
        entry_id: Option<&str>,
        resolve: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        read_unit: impl FnMut(
            &str,
            u64,
            &mut [u8],
        )
            -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>,
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Checked> {
        self.check_pinned_with_proof(claim, entry_id, resolve, read_unit, imports, Some(package))
    }

    fn check_pinned_with_proof(
        &self,
        source: &mut dyn PinnedSource,
        entry_id: Option<&str>,
        resolve: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        read_unit: impl FnMut(
            &str,
            u64,
            &mut [u8],
        )
            -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>,
        imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
        proof: Option<&[u8]>,
    ) -> Result<Checked> {
        self.require_empty_table()?;
        if let Some(id) = entry_id {
            if id.is_empty() || id.len() > MAX_ID_BYTES {
                return Err(Diagnostic::unsupported("invalid entry unit ID"));
            }
            if self.evidence.contains_key(id) {
                return Err(Diagnostic::unsupported(
                    "the entry cannot supply unit evidence",
                ));
            }
        }
        if let Some(package) = proof.filter(|bytes| bytes.len() > self.limits.source_bytes) {
            return Err(Diagnostic {
                unit: Some("<proof>".into()),
                span: 0..package.len(),
                ..Diagnostic::limit("package byte limit exceeded")
            });
        }
        let source = check::scan_entry(source, self.limits.source_bytes).map_err(|mut error| {
            if let Some(id) = entry_id {
                error.unit = Some(id.into());
            }
            error
        })?;
        check::check(
            self,
            source,
            entry_id,
            resolve,
            Some(read_unit),
            imports,
            proof,
        )
    }

    fn require_empty_table(&self) -> Result<()> {
        if !self.units.is_empty() {
            return Err(Diagnostic::unsupported(
                "choose a unit table or a resolver callback",
            ));
        }
        Ok(())
    }
}

/// An immutable output backed by the library's global allocator. The owner
/// can outlive the compiler. Dropping it releases the original allocation.
#[derive(Debug, Default)]
pub struct Artifact {
    storage: Vec<u8>,
    start: usize,
}

impl From<Vec<u8>> for Artifact {
    fn from(storage: Vec<u8>) -> Self {
        Self { storage, start: 0 }
    }
}

impl Artifact {
    pub fn as_bytes(&self) -> &[u8] {
        &self.storage[self.start..]
    }

    /// Reuse the allocation. If LLD needed an aligned subrange, move the
    /// image to the start of the vector before returning it.
    pub fn into_vec(mut self) -> Vec<u8> {
        if self.start != 0 {
            self.storage.copy_within(self.start.., 0);
            self.storage.truncate(self.storage.len() - self.start);
        }
        self.storage
    }

    /// Lend the result once, release it and pass the receiver's error through.
    pub fn deliver<E>(
        self,
        accept: impl FnOnce(&[u8]) -> core::result::Result<(), E>,
    ) -> core::result::Result<(), E> {
        accept(self.as_bytes())
    }
}

/// Bind a field of a continuation-based entry to a target operation.
/// The target caller supplies pointers in descriptor order, before the
/// ordinary scalar inputs. Its memory grants must cover every reached access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// A linked function taking this many U32 arguments and returning U32.
    CallU32(usize),
    /// A function pointer followed by a state pointer. The callback takes
    /// the state first, then this many U32 arguments, and returns U32.
    CallbackU32(usize),
    /// One readable RAM pointer. Load a U8 at a U32 byte offset.
    LoadU8,
    /// One writable RAM pointer. Store a U8 at a U32 byte offset, returning Unit.
    StoreU8,
    /// One x86-64 mapped device base. Read one aligned volatile U32 register
    /// at a U32 byte offset. The caller supplies mapping attributes that
    /// preserve access width, count, and order.
    ReadRegisterU32,
    /// One x86-64 mapped device base. Write one aligned volatile U32 register
    /// at a U32 byte offset under the same mapping contract.
    WriteRegisterU32,
    /// One RAM base. Fold a U32 count of bytes from a U32 offset using
    /// a pure step and seed. Each offset must fit in U32. Grant stable,
    /// initialized RAM for this request. An empty fold permits a null base.
    FoldU8,
    /// Start the next step with new values for all scalar arguments.
    /// This terminal field takes no continuation or ABI slots. Other
    /// bindings and their grants stay live until the export returns.
    Repeat,
}

#[derive(Debug)]
enum Binding<'a> {
    Call {
        parameters: Vec<Scalar>,
        result: Scalar,
        // The callback pointer and state occupy consecutive slots.
        callback: Option<usize>,
    },
    RecordCall {
        parameters: Vec<CAbiType<'a>>,
        fields: Vec<(String, Scalar)>,
    },
    LoadU8(usize),
    StoreU8(usize),
    ReadRegisterU32(usize),
    WriteRegisterU32(usize),
    FoldU8(usize),
}

/// A signature tag shared by the x86-64 and Wasm export adapters.
/// Integer and floating-point slots of equal width have different ABIs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scalar {
    U32,
    U64,
    Float32,
    Float64,
    /// C `uint8_t`. A Wasm caller must supply a zero-extended `i32`.
    U8,
    /// C `uint16_t`. A Wasm caller must supply a zero-extended `i32`.
    U16,
    /// C `int8_t`. A Wasm caller must supply a sign-extended `i32`.
    I8,
    /// C `int16_t`. A Wasm caller must supply a sign-extended `i32`.
    I16,
    I32,
    I64,
    /// Standard Sigmal `Bool`. C uses `_Bool` and Wasm uses `i32` zero or one.
    Bool,
    /// Result only. Standard Sigmal `Unit` corresponds to C `void` and no Wasm result.
    Unit,
}

/// A field in a caller-supplied node of one checked inductive family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VariantField {
    Scalar(Scalar),
    /// An ordinal of an earlier node of the same family.
    Child,
}

/// An x86-64 System V or wasm32 C argument or result. Fields are in C declaration
/// order; their text keys identify fields in the Sigmal record. The first
/// record profile admits full-width fields, one 32-bit field, or two 32-bit integer fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CAbiType<'a> {
    Scalar(Scalar),
    Record(&'a [(&'a str, Scalar)]),
}

/// A pure checked function exposed through an explicit target C ABI.
#[derive(Debug)]
pub struct BoundCExport<'a> {
    export: Export<'a>,
    parameters: Vec<CAbiType<'a>>,
    result: CAbiType<'a>,
}

fn validate_parameters(parameters: &[Scalar]) -> Result<()> {
    if parameters.contains(&Scalar::Unit) {
        return Err(Diagnostic::unsupported("Unit is only valid as a result"));
    }
    Ok(())
}

/// Host binding for an exported function of `arity` machine words.
/// If present, call the named nullary function once and pass its U32 result
/// to the checked continuation before the ordinary exported arguments.
#[derive(Clone, Copy, Debug)]
pub struct Export<'a> {
    pub name: &'a str,
    pub arity: usize,
    pub import_u32: Option<&'a str>,
}

impl<'a> Export<'a> {
    pub fn new(name: &'a str, arity: usize) -> Self {
        Self {
            name,
            arity,
            import_u32: None,
        }
    }

    pub fn validate(self) -> Result<()> {
        validate_export(self.name, self.arity)?;
        if let Some(symbol) = self.import_u32 {
            validate_export(symbol, 0)?;
            if symbol == self.name {
                return Err(Diagnostic::unsupported(
                    "import and export names must differ",
                ));
            }
        }
        Ok(())
    }

    /// A borrowed slice occupies two ABI slots before any U32 arguments.
    pub fn validate_byte_fold(self) -> Result<()> {
        self.validate()?;
        if self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a byte fold cannot import a function",
            ));
        }
        if self.arity > 62 {
            return Err(Diagnostic::unsupported(
                "export arity including the slice exceeds 64",
            ));
        }
        Ok(())
    }

    /// A pure one- or two-argument Nat export uses caller-owned byte buffers.
    pub fn validate_nat(self) -> Result<()> {
        self.validate()?;
        if !(1..=2).contains(&self.arity) || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a Nat export needs one or two arguments and no import",
            ));
        }
        Ok(())
    }

    /// A pure List U8 producer has one buffered input, up to 59 U32 words,
    /// and no imports.
    /// ByteString may be converted through the checked standard bytes.toList view.
    pub fn validate_list(self) -> Result<()> {
        self.validate()?;
        // DECISION(2026-12-27): Cap caller words at 59. Why: Five buffer slots plus 59 words fit the 64-slot C export limit.
        if self.arity > 59 || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a byte-list export permits at most 59 U32 arguments and no imports",
            ));
        }
        Ok(())
    }

    /// A structural pure program takes one list argument, up to 57 U32 words, and no import.
    pub fn validate_program(self) -> Result<()> {
        self.validate()?;
        // DECISION(2026-12-28): Cap pure-program words at 57. Why: Seven buffer slots plus 57 words fit the 64-slot C export limit.
        if self.arity > 57 || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a pure program export permits at most 57 U32 arguments and no imports",
            ));
        }
        Ok(())
    }

    /// A checked pure Nat program takes one or two caller-owned canonical byte inputs.
    pub fn validate_nat_program(self) -> Result<()> {
        self.validate()?;
        if !matches!(self.arity, 1 | 2) || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a Nat program needs one or two arguments and no import",
            ));
        }
        Ok(())
    }

    /// A checked pure Int program takes one or two caller-owned tagged byte inputs.
    pub fn validate_int_program(self) -> Result<()> {
        self.validate()?;
        if !matches!(self.arity, 1 | 2) || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "an Int program needs one or two arguments and no import",
            ));
        }
        Ok(())
    }

    /// A retained pure program has one byte-list input and no scalar words or imports.
    pub fn validate_retained_program(self) -> Result<()> {
        self.validate()?;
        if self.arity != 0 || self.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "a retained program needs zero scalar arguments and no import",
            ));
        }
        Ok(())
    }

    /// Emit a bounded C entry for a checked List U8 result from List U8 or ByteString.
    pub fn list_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_list()?;
        emit::list_ir(unit, self.name, self.arity, target)
    }

    /// A checked List U8 function returns a list, Nat, Result of two lists,
    /// or Result of Nat and a list error.
    pub fn program_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_program()?;
        emit::program_ir(unit, self.name, self.arity, target)
    }

    /// Lower a checked Nat -> Nat or Nat -> Nat -> Nat function through the pure program VM.
    pub fn nat_program_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_nat_program()?;
        emit::nat_program_ir(unit, self.name, self.arity, target)
    }

    /// Lower a checked Int -> Int or Int -> Int -> Int function through the pure program VM.
    pub fn int_program_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_int_program()?;
        emit::int_program_ir(unit, self.name, self.arity, target)
    }

    /// Emit a pure program that keeps checked state in caller-owned scratch between calls.
    pub fn retained_program_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_retained_program()?;
        emit::retained_program_ir(unit, self.name, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn nat_program_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        let object = backend::program_object(&self.nat_program_ir(unit, target)?, target)
            .map_err(backend_error)?;
        if target == Target::WindowsX86_64 {
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            unsafe { LinkOptions::default().link_objects(target, self.name, &inputs) }?;
        }
        Ok(object)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn int_program_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        let object = backend::program_object(&self.int_program_ir(unit, target)?, target)
            .map_err(backend_error)?;
        if target == Target::WindowsX86_64 {
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            unsafe { LinkOptions::default().link_objects(target, self.name, &inputs) }?;
        }
        Ok(object)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn program_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        let object = backend::program_object(&self.program_ir(unit, target)?, target)
            .map_err(backend_error)?;
        if target == Target::WindowsX86_64 {
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            // The generated object is a trusted link input.
            unsafe { LinkOptions::default().link_objects(target, self.name, &inputs) }?;
        }
        Ok(object)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn retained_program_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        let object = backend::program_object(&self.retained_program_ir(unit, target)?, target)
            .map_err(backend_error)?;
        if target == Target::WindowsX86_64 {
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            unsafe { LinkOptions::default().link_objects(target, self.name, &inputs) }?;
        }
        Ok(object)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn list_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        let object =
            backend::object(&self.list_ir(unit, target)?, target).map_err(backend_error)?;
        if target == Target::WindowsX86_64 {
            // DECISION(2026-12-27): Link-check Windows list objects before returning them. Why: large emitted frames can introduce an unresolved __chkstk call.
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            // The object was emitted by this compiler, so it is a trusted link input.
            unsafe { LinkOptions::default().link_objects(target, self.name, &inputs) }?;
        }
        Ok(object)
    }

    /// Fold caller-supplied child-before-parent nodes to a checked U32 result.
    /// Tags follow the requested constructor-key order, starting at zero.
    /// The C entry returns zero, one for invalid input, or two for short scratch.
    pub fn variant_ir(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<String> {
        self.variant_scalar_ir(unit, cases, Scalar::U32, target)
    }

    /// Fold caller-supplied nodes to a checked machine scalar. Arity one adds
    /// one U32 parameter after the node count. The result pointer holds that
    /// scalar's C representation; Unit is not supported.
    pub fn variant_scalar_ir(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        result: Scalar,
        target: Target,
    ) -> Result<String> {
        self.validate()?;
        if unit.has_contracts || unit.package_evidence {
            return Err(Diagnostic::unsupported(
                "variant export needs explicit ownership grants for contract or package evidence",
            ));
        }
        if self.arity > 1 || self.import_u32.is_some() || cases.len() > 64 {
            return Err(Diagnostic::unsupported(
                "variant export permits at most one U32 argument, no imports, and at most 64 tags",
            ));
        }
        emit::variant_scalar_ir(unit, self.name, cases, result, self.arity, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn variant_object(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<Vec<u8>> {
        self.variant_scalar_object(unit, cases, Scalar::U32, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn variant_scalar_object(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        result: Scalar,
        target: Target,
    ) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(
            &self.variant_scalar_ir(unit, cases, result, target)?,
            target,
        )
        .map_err(backend_error)
    }

    /// Write a checked same-family variant result to caller-owned node storage.
    /// Scratch holds two words per input node. The entry returns zero, one for
    /// malformed input, two for short scratch, or three for short output.
    pub fn variant_result_ir(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<String> {
        self.validate()?;
        if unit.has_contracts || unit.package_evidence {
            return Err(Diagnostic::unsupported(
                "variant result export needs explicit ownership grants for contract or package evidence",
            ));
        }
        if self.arity != 0 || self.import_u32.is_some() || cases.len() > 64 {
            return Err(Diagnostic::unsupported(
                "variant result export needs no scalar arguments or imports and at most 64 tags",
            ));
        }
        emit::variant_result_ir(unit, self.name, cases, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn variant_result_object(
        self,
        unit: &Checked,
        cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.variant_result_ir(unit, cases, target)?, target)
            .map_err(backend_error)
    }

    /// Write a checked variant result in another closed family to caller storage.
    /// Input and output case tables independently define their node tags.
    pub fn variant_map_ir(
        self,
        unit: &Checked,
        input_cases: &[(&str, &[VariantField])],
        output_cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<String> {
        self.validate()?;
        if unit.has_contracts || unit.package_evidence {
            return Err(Diagnostic::unsupported(
                "variant map export needs explicit ownership grants for contract or package evidence",
            ));
        }
        if self.arity != 0
            || self.import_u32.is_some()
            || input_cases.len() > 64
            || output_cases.len() > 64
        {
            return Err(Diagnostic::unsupported(
                "variant map export needs no scalar arguments or imports and at most 64 tags per family",
            ));
        }
        emit::variant_map_ir(unit, self.name, input_cases, output_cases, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn variant_map_object(
        self,
        unit: &Checked,
        input_cases: &[(&str, &[VariantField])],
        output_cases: &[(&str, &[VariantField])],
        target: Target,
    ) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(
            &self.variant_map_ir(unit, input_cases, output_cases, target)?,
            target,
        )
        .map_err(backend_error)
    }

    /// Emit a buffered C entry for a checked constant, affine composition, product, subtraction, predecessor, or Nat choice.
    pub fn nat_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_nat()?;
        emit::nat_ir(unit, self.name, self.arity, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn nat_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.nat_ir(unit, target)?, target).map_err(backend_error)
    }

    /// Export Bytes, pure List U8, or ByteString followed by exactly `arity` U32 words.
    /// The result must describe a supported U32 fold over the whole input.
    pub fn byte_fold_ir(self, unit: &Checked, target: Target) -> Result<String> {
        self.validate_byte_fold()?;
        emit::byte_fold_ir(unit, self.name, self.arity, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn byte_fold_object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.byte_fold_ir(unit, target)?, target).map_err(backend_error)
    }

    /// Link a self-contained fold. Wasm callers own bytes 32768 through 65535.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link_byte_fold(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        self.link_byte_fold_artifact(unit, target)
            .map(Artifact::into_vec)
    }

    /// Keep the fold in the buffer LLD wrote.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link_byte_fold_artifact(self, unit: &Checked, target: Target) -> Result<Artifact> {
        LinkOptions::default().link_byte_fold(self, unit, target)
    }

    /// Declare every argument and the result of a pure scalar entry.
    /// Emission checks the exact types against the checked source.
    pub fn with_scalars(self, parameters: &[Scalar], result: Scalar) -> Result<BoundExport<'a>> {
        self.validate()?;
        if self.import_u32.is_some() || parameters.len() != self.arity {
            return Err(Diagnostic::unsupported(
                "a pure scalar export needs one type per argument and no import",
            ));
        }
        validate_parameters(parameters)?;
        Ok(BoundExport {
            export: self,
            imports: BTreeMap::new(),
            pointers: 0,
            repeat: None,
            parameters: parameters.to_vec(),
            result,
        })
    }

    /// Bind a target C signature with full-width records, one 32-bit field, or two 32-bit integer fields.
    /// Fields map to C members in declaration order.
    pub fn with_c_abi(
        self,
        parameters: &[CAbiType<'a>],
        result: CAbiType<'a>,
    ) -> Result<BoundCExport<'a>> {
        self.validate()?;
        if self.import_u32.is_some() || parameters.len() != self.arity {
            return Err(Diagnostic::unsupported(
                "a C ABI export needs one type per argument and no import",
            ));
        }
        for ty in parameters {
            validate_c_abi_type(*ty, false)?;
        }
        validate_c_abi_type(result, true)?;
        let fields = parameters.iter().map(CAbiType::flat_len).sum::<usize>();
        if fields > 64 {
            return Err(Diagnostic::unsupported(
                "C ABI export exceeds 64 flattened scalar inputs",
            ));
        }
        Ok(BoundCExport {
            export: self,
            parameters: parameters.to_vec(),
            result,
        })
    }

    /// Supply the complete set of word operations for a continuation-based
    /// entry. Each pair gives a symbol and its number of U32 arguments.
    /// An empty slice keeps the ordinary pure or single-import adapter.
    pub fn with_calls(self, calls: &[(&'a str, usize)]) -> Result<BoundExport<'a>> {
        self.bind(calls.iter().map(|&(name, n)| (name, Operation::CallU32(n))))
    }

    /// Bind exactly the operation record of a generic entry. RAM fields
    /// and callbacks take their pointers from the exported function's
    /// arguments. Linked calls add no arguments. The exported arity counts
    /// only the trailing U32 inputs.
    pub fn with_operations(self, operations: &[(&'a str, Operation)]) -> Result<BoundExport<'a>> {
        self.bind(operations.iter().copied())
    }

    fn bind(
        self,
        operations: impl Iterator<Item = (&'a str, Operation)>,
    ) -> Result<BoundExport<'a>> {
        self.validate()?;
        let mut bound = BoundExport {
            export: self,
            imports: BTreeMap::new(),
            pointers: 0,
            repeat: None,
            parameters: alloc::vec![Scalar::U32; self.arity],
            result: Scalar::U32,
        };
        for (name, operation) in operations {
            bound = bound.with_operation(name, operation)?;
        }
        Ok(bound)
    }

    pub fn llvm_ir(self, unit: &Checked) -> Result<String> {
        self.with_calls(&[])?.llvm_ir(unit)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn object(self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        self.with_calls(&[])?.object(unit, target)
    }

    /// # Safety
    /// As for [`link_objects`], all supplemental objects must come from trusted toolchains.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub unsafe fn link(
        self,
        unit: &Checked,
        target: Target,
        dependencies: &[LinkInput<'_>],
    ) -> Result<Vec<u8>> {
        unsafe { self.with_calls(&[])?.link(unit, target, dependencies) }
    }
}

impl CAbiType<'_> {
    fn flat_len(&self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Record(fields) => fields.len(),
        }
    }
}

fn validate_c_abi_type(ty: CAbiType<'_>, result: bool) -> Result<()> {
    let full_width = |ty| matches!(ty, Scalar::U64 | Scalar::I64 | Scalar::Float64);
    match ty {
        CAbiType::Scalar(Scalar::Unit) if !result => Err(Diagnostic::unsupported(
            "Unit is only valid as a C ABI result",
        )),
        CAbiType::Scalar(_) => Ok(()),
        CAbiType::Record(fields) if !fields.is_empty() && fields.len() <= 64 => {
            let narrow = word_pair(fields)
                || matches!(fields, [(_, Scalar::U32 | Scalar::I32 | Scalar::Float32)]);
            let mut names = BTreeSet::new();
            for &(name, field) in fields {
                if !names.insert(name) {
                    return Err(Diagnostic::unsupported("duplicate C record field key"));
                }
                if !narrow && !full_width(field) {
                    return Err(Diagnostic::unsupported(
                        "C records need full-width fields, one U32/I32/Float32 field, or two U32/I32 fields",
                    ));
                }
            }
            Ok(())
        }
        CAbiType::Record(_) => Err(Diagnostic::unsupported(
            "C ABI records need one to 64 fields",
        )),
    }
}

pub(crate) fn word_pair<K>(fields: &[(K, Scalar)]) -> bool {
    matches!(
        fields,
        [
            (_, Scalar::U32 | Scalar::I32),
            (_, Scalar::U32 | Scalar::I32)
        ]
    )
}

impl BoundCExport<'_> {
    /// Emit LLVM IR for the x86-64 System V C ABI.
    pub fn llvm_ir(&self, unit: &Checked) -> Result<String> {
        self.llvm_ir_for(unit, Target::X86_64)
    }

    /// Emit LLVM IR for the selected target's C ABI.
    pub fn llvm_ir_for(&self, unit: &Checked, target: Target) -> Result<String> {
        emit::c_abi_ir(unit, self, target)
    }

    /// Emit an x86-64 ELF relocatable object with that C signature.
    #[cfg(feature = "llvm-x86")]
    pub fn object(&self, unit: &Checked) -> Result<Vec<u8>> {
        self.object_for(unit, Target::X86_64)
    }

    /// Emit a relocatable object with the selected target's C signature.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn object_for(&self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.llvm_ir_for(unit, target)?, target).map_err(backend_error)
    }
}

/// An export and its checked operation bindings.
#[derive(Debug)]
pub struct BoundExport<'a> {
    export: Export<'a>,
    imports: BTreeMap<&'a str, Binding<'a>>,
    repeat: Option<&'a str>,
    pointers: usize,
    parameters: Vec<Scalar>,
    result: Scalar,
}

impl<'a> BoundExport<'a> {
    fn linked_calls(&self) -> impl Iterator<Item = (&'a str, &[Scalar], Scalar)> {
        let single = self
            .export
            .import_u32
            .map(|name| (name, &[][..], Scalar::U32));
        single.into_iter().chain(
            self.imports
                .iter()
                .filter_map(|(&name, binding)| match binding {
                    Binding::Call {
                        parameters,
                        result,
                        callback: None,
                    } => Some((name, parameters.as_slice(), *result)),
                    _ => None,
                }),
        )
    }

    fn has_callbacks(&self) -> bool {
        self.imports.values().any(|b| {
            matches!(
                b,
                Binding::Call {
                    callback: Some(_),
                    ..
                }
            )
        })
    }

    fn record_calls(
        &self,
    ) -> impl Iterator<Item = (&'a str, &[CAbiType<'a>], &[(String, Scalar)])> {
        self.imports
            .iter()
            .filter_map(|(&name, binding)| match binding {
                Binding::RecordCall { parameters, fields } => {
                    Some((name, parameters.as_slice(), fields.as_slice()))
                }
                _ => None,
            })
    }

    /// Add one operation field. With any fields present, the entry must
    /// take R, a continuation for the export result and the exact operation
    /// record before its ordinary scalar parameters.
    pub fn with_operation(mut self, name: &'a str, operation: Operation) -> Result<Self> {
        let first = self.pointers;
        let field = match operation {
            Operation::CallU32(n) | Operation::CallbackU32(n) => {
                let words = [Scalar::U32; 64];
                let parameters = words
                    .get(..n)
                    .ok_or_else(|| Diagnostic::unsupported("call arity exceeds 64"))?;
                return if matches!(operation, Operation::CallU32(_)) {
                    self.with_call(name, parameters, Scalar::U32)
                } else {
                    self.with_callback(name, parameters, Scalar::U32)
                };
            }
            Operation::LoadU8 => Binding::LoadU8(first),
            Operation::StoreU8 => Binding::StoreU8(first),
            Operation::ReadRegisterU32 => Binding::ReadRegisterU32(first),
            Operation::WriteRegisterU32 => Binding::WriteRegisterU32(first),
            Operation::FoldU8 => Binding::FoldU8(first),
            Operation::Repeat => {
                self.check_key(name)?;
                if self.repeat.replace(name).is_some() {
                    return Err(Diagnostic::unsupported("only one repeat field per export"));
                }
                return Ok(self);
            }
        };
        self.insert(name, field, 1)
    }

    /// Add a linked C function. Its field key is also the external name.
    pub fn with_call(self, name: &'a str, parameters: &[Scalar], result: Scalar) -> Result<Self> {
        validate_export(name, parameters.len())?;
        validate_parameters(parameters)?;
        if name == self.export.name {
            return Err(Diagnostic::unsupported(
                "import and export names must differ",
            ));
        }
        self.insert(
            name,
            Binding::Call {
                parameters: parameters.to_vec(),
                result,
                callback: None,
            },
            0,
        )
    }

    /// Bind a linked x86-64 System V or wasm32 C function returning a flat record.
    /// Parameters can be scalars or flat records. The checked operation
    /// receives a structural result record once through its continuation.
    /// Source code can wrap it with a nominal type's public `Wrap` constructor.
    pub fn with_record_call(
        self,
        name: &'a str,
        parameters: &[CAbiType<'a>],
        fields: &[(&str, Scalar)],
    ) -> Result<Self> {
        validate_export(name, parameters.len())?;
        for &ty in parameters {
            match ty {
                CAbiType::Scalar(Scalar::Unit) => {
                    return Err(Diagnostic::unsupported("Unit is only valid as a result"));
                }
                CAbiType::Scalar(_) => (),
                CAbiType::Record(_) => validate_c_abi_type(ty, false)?,
            }
        }
        if parameters.iter().map(CAbiType::flat_len).sum::<usize>() > 64 {
            return Err(Diagnostic::unsupported(
                "C record call exceeds 64 flattened scalar inputs",
            ));
        }
        validate_c_abi_type(CAbiType::Record(fields), true)?;
        if name == self.export.name {
            return Err(Diagnostic::unsupported(
                "import and export names must differ",
            ));
        }
        self.insert(
            name,
            Binding::RecordCall {
                parameters: parameters.to_vec(),
                fields: fields.iter().map(|&(key, ty)| (key.into(), ty)).collect(),
            },
            0,
        )
    }

    /// Add a function pointer and its state pointer to the exported ABI.
    /// The callback receives the state before the listed parameters.
    pub fn with_callback(
        self,
        name: &'a str,
        parameters: &[Scalar],
        result: Scalar,
    ) -> Result<Self> {
        if parameters.len() >= 64 {
            return Err(Diagnostic::unsupported(
                "callback arity including state exceeds 64",
            ));
        }
        validate_parameters(parameters)?;
        let first = self.pointers;
        self.insert(
            name,
            Binding::Call {
                parameters: parameters.to_vec(),
                result,
                callback: Some(first),
            },
            2,
        )
    }

    fn check_key(&self, name: &str) -> Result<()> {
        if self.export.import_u32.is_some() {
            return Err(Diagnostic::unsupported(
                "cannot mix operations and import_u32",
            ));
        }
        if self.repeat == Some(name) || self.imports.contains_key(name) {
            return Err(Diagnostic::unsupported("duplicate operation key"));
        }
        Ok(())
    }

    fn insert(mut self, name: &'a str, field: Binding<'a>, slots: usize) -> Result<Self> {
        self.check_key(name)?;
        self.pointers += slots;
        if self.pointers + self.export.arity > 64 {
            return Err(Diagnostic::unsupported(
                "export arity including pointers exceeds 64",
            ));
        }
        self.imports.insert(name, field);
        Ok(self)
    }

    /// Emit targetless IR using the x86-64 System V ABI for C record calls.
    /// Use [`Self::llvm_ir_for`] when compiling the IR for a target.
    pub fn llvm_ir(&self, unit: &Checked) -> Result<String> {
        emit::llvm_ir(unit, self)
    }

    /// Emit LLVM IR using the selected target's record-call ABI.
    pub fn llvm_ir_for(&self, unit: &Checked, target: Target) -> Result<String> {
        emit::llvm_ir_for(unit, self, Some(target))
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn object(&self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.llvm_ir_for(unit, target)?, target).map_err(backend_error)
    }

    /// Emit the entry object and link it before the given dependencies.
    ///
    /// # Safety
    /// As for [`link_objects`], all supplemental objects must come from trusted toolchains.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub unsafe fn link(
        &self,
        unit: &Checked,
        target: Target,
        dependencies: &[LinkInput<'_>],
    ) -> Result<Vec<u8>> {
        unsafe { self.link_artifact(unit, target, dependencies) }.map(Artifact::into_vec)
    }

    /// Link the entry and keep the buffer LLD wrote.
    ///
    /// # Safety
    /// As for [`link_objects`], all supplemental objects must come from trusted toolchains.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub unsafe fn link_artifact(
        &self,
        unit: &Checked,
        target: Target,
        dependencies: &[LinkInput<'_>],
    ) -> Result<Artifact> {
        unsafe { LinkOptions::default().link(self, unit, target, dependencies) }
    }
}

fn validate_exports<'a>(names: impl Iterator<Item = &'a str>) -> Result<BTreeSet<&'a str>> {
    let mut seen = BTreeSet::new();
    for name in names {
        validate_export(name, 0)?;
        if !seen.insert(name) {
            return Err(Diagnostic::unsupported("duplicate export name"));
        }
    }
    if seen.is_empty() {
        return Err(Diagnostic::unsupported("select at least one export"));
    }
    Ok(seen)
}

/// One selected record field with an explicit export signature.
#[derive(Debug)]
pub enum FieldExport<'a> {
    Scalar(BoundExport<'a>),
    ByteFold { name: &'a str, words: usize },
    Nat { name: &'a str, arity: usize },
}

impl<'a> FieldExport<'a> {
    fn name(&self) -> &'a str {
        match self {
            Self::Scalar(entry) => entry.export.name,
            Self::ByteFold { name, .. } | Self::Nat { name, .. } => name,
        }
    }
}

/// An ordered selection of functions from a single record.
/// Each export name is also its text field key. All signatures are explicit.
#[derive(Debug)]
pub struct RecordExports<'a> {
    entries: Vec<FieldExport<'a>>,
}

impl<'a> RecordExports<'a> {
    pub fn new(entries: Vec<BoundExport<'a>>) -> Result<Self> {
        Self::from_fields(entries.into_iter().map(FieldExport::Scalar).collect())
    }

    pub fn from_fields(entries: Vec<FieldExport<'a>>) -> Result<Self> {
        let names = validate_exports(entries.iter().map(FieldExport::name))?;
        let mut imports = BTreeMap::new();
        let mut record_imports = BTreeMap::new();
        for entry in &entries {
            match entry {
                FieldExport::Scalar(s) => {
                    if s.export.import_u32.is_some() {
                        return Err(Diagnostic::unsupported(
                            "use an operation binding for a record import",
                        ));
                    }
                    for (name, params, result) in s.linked_calls() {
                        if names.contains(name) {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "linked function {name} conflicts with an export"
                            )));
                        }
                        let signature = (params, result);
                        if record_imports.contains_key(name) {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "conflicting signatures for linked function {name}"
                            )));
                        }
                        if imports
                            .insert(name, signature)
                            .is_some_and(|old| old != signature)
                        {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "conflicting signatures for linked function {name}"
                            )));
                        }
                    }
                    for (name, params, fields) in s.record_calls() {
                        if names.contains(name) {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "linked function {name} conflicts with an export"
                            )));
                        }
                        if imports.contains_key(name) {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "conflicting signatures for linked function {name}"
                            )));
                        }
                        let signature = (params, fields);
                        if record_imports.insert(name, signature).is_some_and(
                            |(old_params, old_fields): (&[CAbiType<'_>], &[(String, Scalar)])| {
                                old_params.len() != params.len()
                                    || old_params.iter().zip(params).any(|(a, b)| match (a, b) {
                                        (CAbiType::Scalar(a), CAbiType::Scalar(b)) => a != b,
                                        (CAbiType::Record(a), CAbiType::Record(b)) => {
                                            a.len() != b.len()
                                                || a.iter().zip(*b).any(|(a, b)| a.1 != b.1)
                                        }
                                        _ => true,
                                    })
                                    || old_fields.len() != fields.len()
                                    || old_fields.iter().zip(fields).any(|(a, b)| a.1 != b.1)
                            },
                        ) {
                            return Err(Diagnostic::unsupported(alloc::format!(
                                "conflicting signatures for linked function {name}"
                            )));
                        }
                    }
                }
                FieldExport::ByteFold { name, words } => {
                    Export::new(name, *words).validate_byte_fold()?
                }
                FieldExport::Nat { name, arity } => Export::new(name, *arity).validate_nat()?,
            }
        }
        Ok(Self { entries })
    }

    pub fn has_byte_folds(&self) -> bool {
        self.entries
            .iter()
            .any(|f| matches!(f, FieldExport::ByteFold { .. }))
    }

    pub fn needs_target(&self) -> bool {
        self.entries
            .iter()
            .any(|f| matches!(f, FieldExport::ByteFold { .. } | FieldExport::Nat { .. }))
    }

    /// Lower every selected field in the same checked arena. An error in
    /// any field prevents publication of the whole module. Targetless C
    /// record calls use x86-64 System V; use [`Self::llvm_ir_for`] for Wasm.
    pub fn llvm_ir(&self, unit: &Checked) -> Result<String> {
        emit::record_ir(unit, &self.entries, None)
    }

    /// Use the target's pointer width for each borrowed slice length.
    pub fn llvm_ir_for(&self, unit: &Checked, target: Target) -> Result<String> {
        emit::record_ir(unit, &self.entries, Some(target))
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn object(&self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        target.require_backend()?;
        backend::object(&self.llvm_ir_for(unit, target)?, target).map_err(backend_error)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link(&self, unit: &Checked, target: Target) -> Result<Vec<u8>> {
        LinkOptions::default()
            .link_record(self, unit, target)
            .map(Artifact::into_vec)
    }
}

#[derive(Debug)]
pub struct Checked {
    kernel: Kernel,
    result: Item,
    limits: Limits,
    snapshot: [u8; 32],
    dependency_snapshot: [u8; 32],
    sites: BTreeMap<kernel::Id, (syntax::Origin, Vec<u8>)>,
    portable_digests: BTreeMap<Rc<str>, [u8; 32]>,
    direct_sites: BTreeSet<kernel::Id>,
    path_dependent_sites: BTreeSet<kernel::Id>,
    named_chains: BTreeMap<kernel::Id, usize>,
    owner_items: BTreeMap<kernel::Id, Vec<Item>>,
    root_id: Option<String>,
    has_contracts: bool,
    package_evidence: bool,
}

/// A checked pure session. A retained session keeps its state between calls;
/// a frame session receives its state in each input frame.
pub struct PureSession<'a> {
    checked: &'a Checked,
    retained: Option<RetainedSession>,
}

impl PureSession<'_> {
    pub fn is_retained(&self) -> bool {
        self.retained.is_some()
    }

    pub fn step(&mut self, input: &[u8]) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
        match &mut self.retained {
            Some(retained) => retained.step(input),
            None => self.checked.eval_program(input),
        }
    }
}

impl Checked {
    /// Export the checked result and its type as a closed proof. The writer
    /// uses version 1 unless it needs a standard family slot (experimental
    /// version 2), a profile function (version 3) or an inline nominal record
    /// (version 4), an inferred match level (version 5), or an inferred
    /// universe in the judgment (version 6), an open record key (version 7),
    /// its own local nominal sites (version 8), or verified foreign sites
    /// from registered portable producers (version 9).
    /// Versions 2 through 9 are experimental.
    /// Recheck the bytes with the remaining budget before returning them.
    /// A result that needs unavailable profile or site evidence is unsupported.
    pub fn into_proof_package(self) -> Result<Vec<u8>> {
        check::replay::produce(self, check::replay::Export::Proof)
    }

    /// Export the same judgment with the value available to importers
    /// as the last transparent definition. The root refers to that definition.
    pub fn into_proof_library(self) -> Result<Vec<u8>> {
        check::replay::produce(self, check::replay::Export::Library)
    }

    /// Save this judgment up to renaming of local sites, with a digest of the
    /// checked judgment, site owners or source tokens, and dependencies.
    /// Equal bytes can describe distinct root producers; verification binds
    /// the sites to each producer.
    /// [Compiler::add_interface] checks it against independently supplied source.
    /// A standalone proof cannot establish the meaning of a private site number.
    pub fn into_interface(self) -> Result<Vec<u8>> {
        check::replay::produce(self, check::replay::Export::Interface)
    }

    /// Treat this checked unit as the expected type. Return a proof that
    /// imports the exported definition of an [Self::into_proof_library] package.
    /// Replay the reference with the supplied bytes and the remaining budget.
    pub fn into_proof_reference(self, library: &[u8]) -> Result<Vec<u8>> {
        check::replay::reference(self, library)
    }

    fn word(&self, expected: kernel::Id) -> Option<u64> {
        match *self.kernel.get(self.result.value) {
            kernel::Node::Word(ty, bits) if ty == expected => Some(bits),
            _ => None,
        }
    }

    pub fn as_u8(&self) -> Option<u8> {
        Some(self.word(kernel::U8)? as u8)
    }

    pub fn as_u16(&self) -> Option<u16> {
        Some(self.word(kernel::U16)? as u16)
    }

    pub fn as_u32(&self) -> Option<u32> {
        Some(self.word(kernel::U32)? as u32)
    }

    pub fn as_u64(&self) -> Option<u64> {
        self.word(kernel::U64)
    }

    pub fn as_i8(&self) -> Option<i8> {
        Some(self.word(kernel::I8)? as i8)
    }

    pub fn as_i16(&self) -> Option<i16> {
        Some(self.word(kernel::I16)? as i16)
    }

    pub fn as_i32(&self) -> Option<i32> {
        Some(self.word(kernel::I32)? as i32)
    }

    pub fn as_i64(&self) -> Option<i64> {
        Some(self.word(kernel::I64)? as i64)
    }

    /// The IEEE binary32 bits of a closed Float32 value.
    pub fn as_f32_bits(&self) -> Option<u32> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Float32(bits) => Some(*bits),
            _ => None,
        }
    }

    /// The IEEE binary64 bits of a closed Float64 value.
    pub fn as_f64_bits(&self) -> Option<u64> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Float64(bits) => Some(*bits),
            _ => None,
        }
    }

    /// A closed natural that fits in u128. Use [Self::nat_le_bytes] for larger values.
    pub fn as_nat(&self) -> Option<u128> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Natural(n) => n.as_u128(),
            _ => None,
        }
    }

    /// The shortest unsigned little-endian encoding of a closed natural.
    /// Zero has an empty encoding. Other result types return None.
    pub fn nat_le_bytes(&self) -> Option<Vec<u8>> {
        match self.kernel.get(self.result.value) {
            kernel::Node::Natural(n) => Some(n.to_bytes()),
            _ => None,
        }
    }

    /// Lower a Bytes, List U8, or ByteString fold to a pointer and byte count.
    pub fn byte_fold_ir(&self, export: &str, target: Target) -> Result<String> {
        Export::new(export, 0).byte_fold_ir(self, target)
    }

    /// Lower a checked List U8 producer from List U8 or ByteString to a buffered C entry.
    pub fn list_ir(&self, export: &str, target: Target) -> Result<String> {
        Export::new(export, 0).list_ir(self, target)
    }

    /// Lower a checked List U8 function returning a list, Nat, or a supported Result.
    pub fn program_ir(&self, export: &str, target: Target) -> Result<String> {
        Export::new(export, 0).program_ir(self, target)
    }

    /// Evaluate a checked pure byte-list program without target code generation.
    /// The inner result distinguishes the standard Result's Ok and Err payloads;
    /// a bare List U8 or Nat result is Ok. Nat uses shortest unsigned little-endian
    /// bytes, including an empty byte string for zero. Evaluation uses the budget
    /// left by checking.
    pub fn eval_program(&self, input: &[u8]) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
        emit::eval_program_with_words(self, input, &[])
    }

    /// Evaluate a checked pure byte-list program with trailing U32 values.
    pub fn eval_program_with_words(
        &self,
        input: &[u8],
        words: &[u32],
    ) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
        emit::eval_program_with_words(self, input, words)
    }

    /// Require the byte-list function signature accepted by pure evaluation.
    pub fn validate_pure_program(&self) -> Result<()> {
        emit::validate_pure_program_with_words(self, 0)
    }

    /// Require the byte-list signature with the requested trailing U32 arguments.
    pub fn validate_pure_program_with_words(&self, count: usize) -> Result<()> {
        emit::validate_pure_program_with_words(self, count)
    }

    /// Require a frame function or retained record accepted by session adapters.
    pub fn validate_session_program(&self) -> Result<()> {
        emit::validate_session_program(self)
    }

    /// Start a pure session, retaining checked state when the source returns
    /// a `start` and `step` record. Each call uses the remaining check budget.
    pub fn session(&self) -> Result<PureSession<'_>> {
        let retained = match emit::session_kind(self)? {
            emit::SessionKind::Replay => None,
            emit::SessionKind::Retained => Some(RetainedSession::new(self)?),
        };
        Ok(PureSession {
            checked: self,
            retained,
        })
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn program_object(&self, export: &str, target: Target) -> Result<Vec<u8>> {
        Export::new(export, 0).program_object(self, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn list_object(&self, export: &str, target: Target) -> Result<Vec<u8>> {
        Export::new(export, 0).list_object(self, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn byte_fold_object(&self, export: &str, target: Target) -> Result<Vec<u8>> {
        Export::new(export, 0).byte_fold_object(self, target)
    }

    /// Link a self-contained fold. Wasm callers own bytes 32768 through 65535.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link_byte_fold(&self, export: &str, target: Target) -> Result<Vec<u8>> {
        Export::new(export, 0).link_byte_fold(self, target)
    }

    /// Request a C-compatible export taking exactly `arity` U32 arguments and returning U32.
    pub fn llvm_ir(&self, export: &str, arity: usize) -> Result<String> {
        Export::new(export, arity).llvm_ir(self)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn object(&self, export: &str, arity: usize, target: Target) -> Result<Vec<u8>> {
        Export::new(export, arity).object(self, target)
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link(&self, export: &str, arity: usize, target: Target) -> Result<Vec<u8>> {
        self.link_artifact(export, arity, target)
            .map(Artifact::into_vec)
    }

    /// Link a self-contained entry and keep the buffer LLD wrote.
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    pub fn link_artifact(&self, export: &str, arity: usize, target: Target) -> Result<Artifact> {
        let entry = Export::new(export, arity).with_calls(&[])?;
        // The only object is produced by our own backend.
        unsafe { entry.link_artifact(self, target, &[]) }
    }
}

#[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
fn backend_error(message: String) -> Diagnostic {
    Diagnostic {
        kind: ErrorKind::Backend,
        ..Diagnostic::new(0..0, message)
    }
}
