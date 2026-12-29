// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use crate::{ErrorKind, EvidenceKind, MAX_ID_BYTES};
use alloc::{collections::BTreeSet, rc::Rc, vec};

type Provider<'a> =
    dyn FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult + 'a;
pub(super) type PinnedRead<'a> = dyn FnMut(
        &str,
        u64,
        &mut [u8],
    ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>
    + 'a;

struct SelectedSource<'a, 'b> {
    id: &'a str,
    read: &'a mut PinnedRead<'b>,
}

impl PinnedSource for SelectedSource<'_, '_> {
    fn read_at(
        &mut self,
        offset: u64,
        output: &mut [u8],
    ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError> {
        (self.read)(self.id, offset, output)
    }
}

#[derive(Default)]
pub(super) struct Inputs<'a> {
    pub(super) provider: Option<&'a mut Provider<'a>>,
    pub(super) pinned_read: Option<&'a mut PinnedRead<'a>>,
    pub(super) imports: Option<&'a mut crate::PackageProvider<'a>>,
    pub(super) sites: BTreeMap<Id, (Origin, Vec<u8>)>,
    pub(super) portable_digests: BTreeMap<Rc<str>, [u8; 32]>,
    pub(super) direct_sites: BTreeSet<Id>,
    pub(super) path_dependent_sites: BTreeSet<Id>,
    pub(super) named_chains: BTreeMap<Id, usize>,
    // DECISION(2026-12-25): Keep each owner's key cell alive while matching sites to bindings. Why: text names and offsets can overlap in nested or profile checks. Rejected: matching by name (a later check could overwrite the owner).
    pub(super) candidate_owners: BTreeMap<usize, (Rc<core::cell::OnceCell<Symbol>>, Vec<Id>)>,
    pub(super) owner_items: BTreeMap<Id, Vec<Item>>,
    // Only caller-supplied units have logical IDs. Builtins live in the
    // separate root field map, even if the caller has a row named "std".
    path: Vec<Rc<str>>,
    named_entry: bool,
    selected: BTreeMap<Symbol, Rc<str>>,
    completed: BTreeMap<Rc<str>, (Item, [u8; 32], bool, bool)>,
    failed: BTreeMap<Rc<str>, Diagnostic>,
    snapshots: Vec<Snapshot>,
    pub(super) root_snapshot: Option<[u8; 32]>,
    pub(super) root_dependencies: Option<[u8; 32]>,
    pub(super) root_contracts: Option<bool>,
    pub(super) root_package_evidence: Option<bool>,
    pub(super) remaining: usize,
}

// DECISION(2026-12-26): Keep a token snapshot for the exact fallback. Why: some sites lack a named owner whose checked definition can be exported. Rejected: raw source bytes (formatting invalidated interfaces).
struct Snapshot {
    digest: [u8; 32],
    dependencies: [u8; 32],
    // DECISION(2026-12-25): Track contracts per checked unit graph. Why: a caller's registration cannot change a producer's interface class. Rejected: the checker's global contract map (caller order affected verification).
    contracts: bool,
    // DECISION(2026-12-27): Track package use outside interface digests. Why: a package can omit ownership contracts, so an ABI without grants cannot infer their absence. Rejected: treating package use as a contract (that changes interface classification).
    package_evidence: bool,
}

impl Snapshot {
    fn source(source: &[u8], lexed: &[crate::lexer::Token]) -> Self {
        let mut tokens = replay::Sha256::new();
        tokens.update(b"sigmal-interface-inputs-v3-tokens");
        for token in lexed {
            if !matches!(&token.kind, crate::lexer::Kind::Eof) {
                let spelling = &source[token.span.clone()];
                let length = (spelling.len() as u64).to_be_bytes();
                tokens.update(&length);
                tokens.update(spelling);
            }
        }
        Self {
            digest: source_digest(tokens.finish()),
            dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
            contracts: false,
            package_evidence: false,
        }
    }

    fn portable(package: &[u8]) -> [u8; 32] {
        let mut transcript = b"sigmal-interface-inputs-v3-portable".to_vec();
        transcript.extend_from_slice(&replay::digest(package));
        replay::digest(&transcript)
    }

    fn raw(bytes: &[u8]) -> Self {
        let mut hash = replay::Sha256::new();
        hash.update(b"sigmal-interface-inputs-v1-raw");
        hash.update(&(bytes.len() as u64).to_be_bytes());
        hash.update(bytes);
        Self {
            digest: hash.finish(),
            dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
            contracts: false,
            package_evidence: false,
        }
    }

    fn raw_store(
        id: Rc<str>,
        store: Shared<dyn crate::RawStore>,
        len: usize,
    ) -> Result<(Self, crate::raw::StoredBytes)> {
        let mut hash = replay::Sha256::new();
        hash.update(b"sigmal-interface-inputs-v1-raw");
        hash.update(&(len as u64).to_be_bytes());
        let mut chunks = Vec::new();
        chunks
            .try_reserve(len.div_ceil(crate::raw::CHUNK_BYTES))
            .map_err(|_| Diagnostic::limit("cannot allocate raw byte index"))?;
        for start in (0..len).step_by(crate::raw::CHUNK_BYTES) {
            let mut bytes = vec![0; crate::raw::CHUNK_BYTES.min(len - start)];
            crate::raw::read_exact(store.as_ref(), &id, start as u64, &mut bytes)?;
            hash.update(&bytes);
            chunks.push(replay::digest(&bytes));
        }
        if store.len() != len as u64
            || store
                .read_at(len as u64, &mut [0; 1])
                .map_err(|_| crate::raw::failed(&id))?
                .is_some()
        {
            return Err(crate::raw::failed(&id));
        }
        let snapshot = Self {
            digest: hash.finish(),
            dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
            contracts: false,
            package_evidence: false,
        };
        Ok((
            snapshot,
            crate::raw::StoredBytes::new(Shared::from(id.as_ref()), store, len, chunks),
        ))
    }

    fn dependency(&mut self, id: &str, digest: [u8; 32], contracts: bool, package_evidence: bool) {
        self.contracts |= contracts;
        self.package_evidence |= package_evidence;
        for snapshot in [&mut self.digest, &mut self.dependencies] {
            let mut event = snapshot.to_vec();
            event.push(b'D');
            event.extend_from_slice(&(id.len() as u64).to_be_bytes());
            event.extend_from_slice(id.as_bytes());
            event.extend_from_slice(&digest);
            *snapshot = replay::digest(&event);
        }
    }

    fn evidence(&mut self, bytes: &[u8]) {
        let evidence = replay::digest(bytes);
        for snapshot in [&mut self.digest, &mut self.dependencies] {
            let mut event = [0; 65];
            event[..32].copy_from_slice(snapshot);
            event[32] = b'E';
            event[33..].copy_from_slice(&evidence);
            *snapshot = replay::digest(&event);
        }
    }

    fn digest(&self) -> [u8; 32] {
        self.digest
    }
}

pub(super) fn source_digest(tokens: [u8; 32]) -> [u8; 32] {
    let mut transcript = b"sigmal-interface-inputs-v3-source".to_vec();
    transcript.extend_from_slice(&tokens);
    replay::digest(&transcript)
}

fn missing(key: &Symbol) -> Diagnostic {
    Diagnostic {
        kind: ErrorKind::InputMissing,
        ..Diagnostic::new(0..0, format!("missing compile unit {key}"))
    }
}

fn failed(message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        kind: ErrorKind::ProviderFailed,
        ..Diagnostic::new(0..0, message)
    }
}

impl Inputs<'_> {
    fn begin(&mut self) {
        // DECISION(2026-12-29): Start with the empty source transcript and replace it after successful lexing. Why: dependencies still extend the source digest, while oversized inputs avoid lexing. Rejected: lexing in begin (valid units were scanned twice).
        self.snapshots.push(Snapshot::source(&[], &[]));
    }

    pub(super) fn source_tokens(&mut self, source: &[u8], tokens: &[crate::lexer::Token]) {
        self.source_digest(Snapshot::source(source, tokens).digest);
    }

    pub(super) fn source_digest(&mut self, digest: [u8; 32]) {
        self.snapshots.last_mut().expect("checking a unit").digest = digest;
    }

    pub(super) fn current_snapshot(&self) -> [u8; 32] {
        self.snapshots.last().expect("checking a unit").digest()
    }

    pub(super) fn current_dependencies(&self) -> [u8; 32] {
        self.snapshots.last().expect("checking a unit").dependencies
    }

    pub(super) fn current_contracts(&self) -> bool {
        self.snapshots.last().expect("checking a unit").contracts
    }

    pub(super) fn mark_contract(&mut self) {
        self.snapshots
            .last_mut()
            .expect("checking a unit")
            .contracts = true;
    }

    fn finish(&mut self) -> Snapshot {
        self.snapshots.pop().expect("checking a unit")
    }

    fn record_dependency(
        &mut self,
        id: &str,
        digest: [u8; 32],
        contracts: bool,
        package_evidence: bool,
    ) {
        self.snapshots
            .last_mut()
            .expect("checking an importing unit")
            .dependency(id, digest, contracts, package_evidence);
    }

    fn select(&mut self, key: &Symbol) -> Result<Rc<str>> {
        if let Some(id) = self.selected.get(key) {
            return Ok(id.clone());
        }
        let lookup = match key {
            Symbol::Text(s) => Lookup::Text(s),
            Symbol::Bytes(b) => Lookup::Bytes(b),
            Symbol::Nat(Nat::Small(n)) => Lookup::Nat(*n),
            Symbol::Nat(Nat::Large(n)) => Lookup::WideNat(n.bytes()),
            Symbol::Open(_) => {
                return Err(Diagnostic::new(0..0, "unit key must be concrete"));
            }
            Symbol::Local(site) => {
                let Some((origin, path)) = self.sites.get(site).cloned() else {
                    return Err(Diagnostic::unsupported("local symbol has no source site"));
                };
                let producer = match &origin {
                    Origin::Profile => {
                        return Err(Diagnostic::unsupported(
                            "private profile symbol cannot select a unit",
                        ));
                    }
                    Origin::Entry => None,
                    Origin::Unit(id) => Some(id.as_ref()),
                };
                return self.select_id(
                    Lookup::Local {
                        producer,
                        site: &path,
                    },
                    key,
                );
            }
        };
        self.select_id(lookup, key)
    }

    fn select_id(&mut self, lookup: Lookup<'_>, key: &Symbol) -> Result<Rc<str>> {
        let bytes = self.fetch(lookup, MAX_ID_BYTES, key)?;
        let id = core::str::from_utf8(&bytes)
            .ok()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| failed(format!("invalid unit ID for {key}")))?;
        // A recursive lookup must see this choice while the unit is still
        // being checked, before there is a completed result to reuse.
        let id = Rc::<str>::from(id);
        self.selected.insert(key.clone(), id.clone());
        Ok(id)
    }

    fn fetch(&mut self, lookup: Lookup<'_>, limit: usize, key: &Symbol) -> Result<Vec<u8>> {
        let Some(provider) = &mut self.provider else {
            return Err(missing(key));
        };
        collect(
            &mut self.remaining,
            limit,
            !matches!(lookup, Lookup::Read(_)),
            |offer| provider(lookup, offer),
            |error| match (lookup, error) {
                (Lookup::Read(id), _) => failed(format!("cannot read selected unit {id:?}")),
                (_, ProviderError::Missing) => missing(key),
                _ => failed(format!("cannot resolve compile unit {key}")),
            },
        )
    }
}

// Source lookups and proof imports have the same chunk lifetime and refusal
// rules. Only the result of a source key lookup must fit in a unit ID.
pub(super) fn collect(
    remaining: &mut usize,
    limit: usize,
    unit_id: bool,
    send: impl FnOnce(&mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    failure: impl FnOnce(ProviderError) -> Diagnostic,
) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut refused = None;
    let mut offered = false;
    let status = send(&mut |chunk| {
        offered = true;
        if refused.is_some() {
            return Err(ProviderError::Failed);
        }
        // Report the first boundary the byte stream crosses, regardless
        // of how many bytes arrive in the final chunk.
        if unit_id && limit <= *remaining && chunk.len() > limit - bytes.len() {
            refused = Some(failed("resolver unit ID exceeds 4096 bytes"));
        } else if chunk.len() > limit.min(*remaining) - bytes.len() {
            refused = Some(Diagnostic::limit("resolver input byte limit exceeded"));
        } else if bytes.try_reserve(chunk.len()).is_err() {
            refused = Some(Diagnostic::limit("cannot allocate resolver input"));
        } else {
            bytes.extend_from_slice(chunk);
            return Ok(());
        }
        Err(ProviderError::Failed)
    });
    if let Some(error) = refused {
        return Err(error);
    }
    *remaining -= bytes.len();
    match status {
        Ok(()) => Ok(bytes),
        Err(ProviderError::Missing) if !offered => Err(failure(ProviderError::Missing)),
        Err(_) => Err(failure(ProviderError::Failed)),
    }
}

impl Checker<'_> {
    pub(super) fn portable_dependency(&mut self, id: &str) -> Result<()> {
        // DECISION(2026-12-27): Isolate an implicit package-site load from the caller's snapshot. Why: the forwarding package pins its producer and cache order must not change interfaces. Rejected: recording the load in the caller (a prior import changed its snapshot).
        self.inputs.begin();
        let result = self.dependency(&Symbol::Text(id.into()), 0).map(|_| ());
        self.inputs.finish();
        result
    }

    pub(super) fn entry(&mut self, source: Entry<'_>, entry_id: Option<&str>) -> Result<Item> {
        self.inputs.remaining = self.compiler.limits.resolver_bytes;
        self.inputs.named_entry = entry_id.is_some();
        match entry_id {
            None => {
                self.inputs.begin();
                let result = self.unit_entry(source, Origin::Entry, 0);
                let snapshot = self.inputs.finish();
                self.inputs.root_snapshot = Some(snapshot.digest());
                self.inputs.root_dependencies = Some(snapshot.dependencies);
                self.inputs.root_contracts = Some(snapshot.contracts);
                self.inputs.root_package_evidence = Some(snapshot.package_evidence);
                result
            }
            Some(id) if id.is_empty() || id.len() > MAX_ID_BYTES => {
                Err(Diagnostic::unsupported("invalid entry unit ID"))
            }
            Some(id) if self.compiler.evidence.contains_key(id) => Err(Diagnostic::unsupported(
                "the entry cannot supply unit evidence",
            )),
            Some(id) => {
                let (item, snapshot) = self.named_unit(id.into(), source, 0)?;
                self.inputs.root_snapshot = Some(snapshot.digest());
                self.inputs.root_dependencies = Some(snapshot.dependencies);
                self.inputs.root_contracts = Some(snapshot.contracts);
                self.inputs.root_package_evidence = Some(snapshot.package_evidence);
                Ok(item)
            }
        }
    }

    fn named_unit(
        &mut self,
        id: Rc<str>,
        source: Entry<'_>,
        depth: usize,
    ) -> Result<(Item, Snapshot)> {
        self.inputs.path.push(id.clone());
        let len = source.len();
        self.inputs.begin();
        let result = self
            .unit_entry(source, Origin::Unit(id.clone()), depth)
            .and_then(|item| match self.compiler.evidence.get(id.as_ref()) {
                None => Ok(item),
                Some(evidence) => {
                    if evidence.kind == EvidenceKind::Claim {
                        let snapshot = self.inputs.snapshots.last_mut().expect("checking a unit");
                        snapshot.package_evidence = true;
                        snapshot.evidence(&evidence.bytes);
                    }
                    let role = if evidence.kind == EvidenceKind::Interface {
                        replay::Role::Interface(&id)
                    } else {
                        replay::Role::Unit(&id)
                    };
                    self.verify_package(item, len, role, &evidence.bytes)
                }
            });
        self.inputs.path.pop();
        let snapshot = self.inputs.finish();
        let outcome = result.map(|item| (item, snapshot)).map_err(|mut e| {
            if e.unit.is_none() {
                e.unit = Some(id.as_ref().into());
            }
            e
        });
        if let Err(error) = &outcome
            && error.kind == ErrorKind::Invalid
        {
            self.inputs.failed.insert(id, error.clone());
        }
        outcome
    }

    pub(super) fn dependency(&mut self, key: &Symbol, depth: usize) -> Result<Item> {
        let table = match key {
            Symbol::Text(name) => self.compiler.units.get_key_value(name),
            _ => None,
        };
        let standalone = match key {
            Symbol::Text(name) if table.is_none() => {
                self.compiler.evidence.get(name).filter(|entry| {
                    matches!(entry.kind, EvidenceKind::Portable | EvidenceKind::Raw)
                })
            }
            _ => None,
        };
        let id = match table {
            Some((name, _)) => Rc::from(name.as_str()),
            None if standalone.is_some() => {
                let Symbol::Text(name) = key else {
                    unreachable!()
                };
                Rc::from(name.as_str())
            }
            None => self.inputs.select(key)?,
        };
        if let Some(&(item, snapshot, contracts, package_evidence)) = self.inputs.completed.get(&id)
        {
            self.inputs
                .record_dependency(&id, snapshot, contracts, package_evidence);
            return Ok(item);
        }
        // DECISION(2026-12-29): Reuse a failed unit judgment. Why: deferred record checking can revisit one ID, while a pinned source reader only supports one pass. Rejected: rereading it (a forward-only provider can no longer replay).
        if let Some(error) = self.inputs.failed.get(&id) {
            return Err(error.clone());
        }
        let path = &self.inputs.path;
        if let Some(start) = path.iter().position(|k| *k == id) {
            let chain = path[start..]
                .iter()
                .map(AsRef::as_ref)
                .collect::<Vec<&str>>();
            return Err(Diagnostic {
                kind: ErrorKind::DependencyCycle,
                ..Diagnostic::new(
                    0..0,
                    format!("dependency cycle: {} -> {id}", chain.join(" -> ")),
                )
            });
        }
        if path.len() >= 16 + usize::from(self.inputs.named_entry) {
            return Err(Diagnostic::limit("unit nesting limit exceeded"));
        }
        let (item, snapshot) = if let Some(raw) = self
            .compiler
            .evidence
            .get(id.as_ref())
            .filter(|entry| entry.kind == EvidenceKind::Raw)
        {
            let length = match &raw.raw_store {
                Some(store) => usize::try_from(store.len())
                    .map_err(|_| Diagnostic::limit("resolver input byte limit exceeded"))?,
                None => raw.bytes.len(),
            };
            if length > self.inputs.remaining {
                return Err(Diagnostic::limit("resolver input byte limit exceeded"));
            }
            self.inputs.remaining -= length;
            let ty = self.sequence_profile()?.byte_string;
            let (literal, snapshot) = if let Some(store) = &raw.raw_store {
                let (snapshot, bytes) = Snapshot::raw_store(id.clone(), store.clone(), length)?;
                (Literal::StoredBytes(bytes), snapshot)
            } else {
                (Literal::Bytes(raw.bytes.clone()), Snapshot::raw(&raw.bytes))
            };
            let value = self.kernel.put(Node::Literal(literal))?;
            (Item { value, ty }, snapshot)
        } else if let Some(package) = self
            .compiler
            .evidence
            .get(id.as_ref())
            .filter(|entry| entry.kind == EvidenceKind::Portable)
        {
            self.inputs.path.push(id.clone());
            let result = self.portable_package(&id, &package.bytes);
            self.inputs.path.pop();
            let result = result?;
            self.inputs
                .portable_digests
                .insert(id.clone(), replay::digest(&package.bytes));
            (
                result,
                Snapshot {
                    digest: Snapshot::portable(&package.bytes),
                    dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
                    contracts: false,
                    package_evidence: true,
                },
            )
        } else if table.is_none() && self.inputs.pinned_read.is_some() {
            let limit = self.compiler.limits.source_bytes.min(self.inputs.remaining);
            let source = {
                let read = self
                    .inputs
                    .pinned_read
                    .as_deref_mut()
                    .expect("pinned reader");
                scan_entry(&mut SelectedSource { id: &id, read }, limit)
            }
            .map_err(|mut error| {
                if error.kind == ErrorKind::ProviderFailed {
                    return failed(format!("cannot read selected unit {id:?}"));
                }
                if error.kind == ErrorKind::Limit && error.message == "source byte limit exceeded" {
                    return Diagnostic::limit("resolver input byte limit exceeded");
                }
                error.unit = Some(id.as_ref().into());
                error
            })
            .inspect_err(|error| {
                if error.kind == ErrorKind::Invalid {
                    self.inputs.failed.insert(id.clone(), error.clone());
                }
            })?;
            self.inputs.remaining -= source.len();
            self.named_unit(id.clone(), source, depth)?
        } else {
            let source = match table {
                Some((_, bytes)) => Cow::Borrowed(bytes.as_slice()),
                None => Cow::Owned(self.inputs.fetch(
                    Lookup::Read(&id),
                    self.compiler.limits.source_bytes,
                    key,
                )?),
            };
            self.named_unit(id.clone(), Entry::Bytes(source), depth)?
        };
        self.inputs.completed.insert(
            id.clone(),
            (
                item,
                snapshot.digest(),
                snapshot.contracts,
                snapshot.package_evidence,
            ),
        );
        self.inputs.record_dependency(
            &id,
            snapshot.digest(),
            snapshot.contracts,
            snapshot.package_evidence,
        );
        Ok(item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Shared;

    #[test]
    fn raw_unit_shares_its_buffer_with_checked_and_cloned_kernels() {
        #[cfg(target_has_atomic = "ptr")]
        fn assert_send_sync<T: Send + Sync>() {}
        #[cfg(target_has_atomic = "ptr")]
        assert_send_sync::<Compiler>();

        let mut compiler = Compiler::new();
        let bytes = alloc::vec![7; 8192];
        let original = bytes.as_ptr();
        compiler.add_raw_unit("asset", bytes).unwrap();
        let raw = &compiler.evidence["asset"].bytes;
        assert_eq!(raw.as_ref().as_ptr(), original);
        let checked = compiler.check(b".asset").unwrap();
        let Node::Literal(Literal::Bytes(value)) = checked.kernel.get(checked.result.value) else {
            panic!("raw unit should be a byte literal");
        };
        assert!(Shared::ptr_eq(raw, value));
        let cloned = checked.kernel.clone();
        let Node::Literal(Literal::Bytes(value)) = cloned.get(checked.result.value) else {
            panic!("cloned kernel should retain the byte literal");
        };
        assert!(Shared::ptr_eq(raw, value));
    }

    #[test]
    fn source_snapshot_matches_the_original_token_transcript() {
        struct Bytes<'a>(&'a [u8]);
        impl PinnedSource for Bytes<'_> {
            fn read_at(
                &mut self,
                offset: u64,
                output: &mut [u8],
            ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError> {
                let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
                let remaining = self.0.get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(core::num::NonZeroUsize::new(count))
            }
        }
        for source in [
            b"".as_slice(),
            b"s = @{}; s",
            b"&@{} {}",
            b":: documentation\nx = 1; x",
            b"name = `quoted`; name",
        ] {
            let lexed = crate::lexer::lex(core::str::from_utf8(source).unwrap()).unwrap();
            let mut tokens = b"sigmal-interface-inputs-v3-tokens".to_vec();
            for token in &lexed {
                if !matches!(token.kind, crate::lexer::Kind::Eof) {
                    let spelling = &source[token.span.clone()];
                    tokens.extend_from_slice(&(spelling.len() as u64).to_be_bytes());
                    tokens.extend_from_slice(spelling);
                }
            }
            let mut transcript = b"sigmal-interface-inputs-v3-source".to_vec();
            transcript.extend_from_slice(&replay::digest(&tokens));
            assert_eq!(
                Snapshot::source(source, &lexed).digest,
                replay::digest(&transcript)
            );
            let mut inputs = Inputs::default();
            inputs.begin();
            inputs.source_tokens(source, &lexed);
            assert_eq!(inputs.current_snapshot(), replay::digest(&transcript));
            let Entry::Scanned { digest, .. } =
                scan_entry(&mut Bytes(source), source.len()).unwrap()
            else {
                panic!("pinned source must be scanned");
            };
            assert_eq!(digest, Snapshot::source(source, &lexed).digest);
        }
    }

    #[test]
    fn source_limit_precedes_utf8_and_lexing() {
        let mut compiler = crate::Compiler::new();
        compiler.limits.source_bytes = 1;
        for source in [b"\xff\xff".as_slice(), b"\"unterminated"] {
            let error = compiler.check(source).unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            assert_eq!(error.message, "source byte limit exceeded");
        }
    }

    #[test]
    fn standard_profile_sources_do_not_replace_entry_snapshot() {
        for source in [b"1.5".as_slice(), b".std.core.Nat"] {
            let compiler = crate::Compiler::new();
            assert!(compiler.check(source).is_ok());
        }
    }

    #[test]
    fn raw_snapshots_include_the_kind_and_exact_bytes() {
        assert_ne!(
            Snapshot::raw(b"42").digest(),
            Snapshot::source(b"42", &crate::lexer::lex("42").unwrap()).digest()
        );
        assert_ne!(Snapshot::raw(b"42").digest(), Snapshot::raw(b"43").digest());
    }
}
