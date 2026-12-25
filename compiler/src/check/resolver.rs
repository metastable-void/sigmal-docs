// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use crate::{ErrorKind, EvidenceKind, MAX_ID_BYTES};
use alloc::{collections::BTreeSet, rc::Rc};

type Provider<'a> =
    dyn FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult + 'a;

#[derive(Default)]
pub(super) struct Inputs<'a> {
    pub(super) provider: Option<&'a mut Provider<'a>>,
    pub(super) imports: Option<&'a mut crate::PackageProvider<'a>>,
    pub(super) sites: BTreeMap<Id, (Origin, Vec<u8>)>,
    pub(super) direct_sites: BTreeSet<Id>,
    // DECISION(2026-12-25): Keep each owner's key cell alive while matching sites to bindings. Why: text names and offsets can overlap in nested or profile checks. Rejected: matching by name (a later check could overwrite the owner).
    pub(super) candidate_owners: BTreeMap<usize, (Rc<core::cell::OnceCell<Symbol>>, Vec<Id>)>,
    pub(super) owner_prefixes: BTreeMap<Id, [u8; 32]>,
    // Only caller-supplied units have logical IDs. Builtins live in the
    // separate root field map, even if the caller has a row named "std".
    path: Vec<Rc<str>>,
    named_entry: bool,
    selected: BTreeMap<Symbol, Rc<str>>,
    completed: BTreeMap<Rc<str>, (Item, [u8; 32], bool)>,
    snapshots: Vec<Snapshot>,
    pub(super) root_snapshot: Option<[u8; 32]>,
    pub(super) root_dependencies: Option<[u8; 32]>,
    pub(super) root_contracts: Option<bool>,
    pub(super) remaining: usize,
}

// DECISION(2026-12-25): Keep a token snapshot for v5's exact fallback. Why: some sites lack a named owner whose source prefix can be pinned. Rejected: raw source bytes (formatting invalidated interfaces).
// shortcut: edits before a named owner and sites without one still invalidate, add checked owner descriptors for broader reuse.
struct Snapshot {
    digest: [u8; 32],
    dependencies: [u8; 32],
    prefixes: Vec<(usize, [u8; 32])>,
    // DECISION(2026-12-25): Track contracts per checked unit graph. Why: a caller's registration cannot change a producer's interface class. Rejected: the checker's global contract map (caller order affected verification).
    contracts: bool,
}

impl Snapshot {
    fn source(source: &[u8]) -> Self {
        let mut tokens = replay::Sha256::new();
        tokens.update(b"sigmal-interface-inputs-v3-tokens");
        let mut prefixes = Vec::new();
        let mut prefix = replay::digest(b"sigmal-interface-v5-token-prefix");
        let mut braces = 0usize;
        let mut preceding = [None, None];
        let mut has_site = false;
        if let Ok(source_text) = core::str::from_utf8(source)
            && let Ok(lexed) = crate::lexer::lex(source_text)
        {
            let may_have_sites = lexed.windows(3).any(|window| {
                matches!(&source[window[0].span.clone()], b"@" | b"&@" | b"#@")
                    && &source[window[1].span.clone()] == b"{"
                    && &source[window[2].span.clone()] == b"}"
            });
            for token in lexed {
                if !matches!(&token.kind, crate::lexer::Kind::Eof) {
                    let spelling = &source[token.span.clone()];
                    let length = (spelling.len() as u64).to_be_bytes();
                    tokens.update(&length);
                    tokens.update(spelling);
                    if may_have_sites {
                        let mut event = replay::Sha256::new();
                        event.update(&prefix);
                        event.update(&length);
                        event.update(spelling);
                        prefix = event.finish();
                        if spelling == b"}"
                            && preceding[1] == Some(b"{".as_slice())
                            && matches!(preceding[0], Some(b"@" | b"&@" | b"#@"))
                        {
                            has_site = true;
                        }
                        if let crate::lexer::Kind::Punct(p) = &token.kind {
                            match p.as_str() {
                                "{" => braces += 1,
                                "}" => braces = braces.saturating_sub(1),
                                ";" if braces == 0 => {
                                    if has_site {
                                        prefixes.push((token.span.start, prefix));
                                    }
                                    has_site = false;
                                }
                                _ => (),
                            }
                        }
                        preceding = [preceding[1], Some(spelling)];
                    }
                }
            }
        } else {
            // An invalid source cannot produce an interface; still give it a snapshot.
            tokens = replay::Sha256::new();
            tokens.update(b"sigmal-interface-inputs-v3-invalid-source");
            tokens.update(source);
        }
        let mut transcript = b"sigmal-interface-inputs-v3-source".to_vec();
        transcript.extend_from_slice(&tokens.finish());
        Self {
            digest: replay::digest(&transcript),
            dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
            prefixes,
            contracts: false,
        }
    }

    fn portable(package: &[u8]) -> [u8; 32] {
        let mut transcript = b"sigmal-interface-inputs-v3-portable".to_vec();
        transcript.extend_from_slice(&replay::digest(package));
        replay::digest(&transcript)
    }

    fn dependency(&mut self, id: &str, digest: [u8; 32], contracts: bool) {
        self.contracts |= contracts;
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
    fn begin(&mut self, source: &[u8]) {
        self.snapshots.push(Snapshot::source(source));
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

    pub(super) fn current_owner_prefix(&self, after: usize) -> Option<[u8; 32]> {
        self.snapshots.last().and_then(|snapshot| {
            let index = snapshot
                .prefixes
                .partition_point(|(start, _)| *start < after);
            snapshot.prefixes.get(index).map(|(_, digest)| *digest)
        })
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

    fn record_dependency(&mut self, id: &str, digest: [u8; 32], contracts: bool) {
        self.snapshots
            .last_mut()
            .expect("checking an importing unit")
            .dependency(id, digest, contracts);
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
    pub(super) fn entry(&mut self, source: &[u8], entry_id: Option<&str>) -> Result<Item> {
        self.inputs.remaining = self.compiler.limits.resolver_bytes;
        self.inputs.named_entry = entry_id.is_some();
        match entry_id {
            None => {
                self.inputs.begin(source);
                let result = self.unit(source.into(), Origin::Entry, 0);
                let snapshot = self.inputs.finish();
                self.inputs.root_snapshot = Some(snapshot.digest());
                self.inputs.root_dependencies = Some(snapshot.dependencies);
                self.inputs.root_contracts = Some(snapshot.contracts);
                result
            }
            Some(id) if id.is_empty() || id.len() > MAX_ID_BYTES => {
                Err(Diagnostic::unsupported("invalid entry unit ID"))
            }
            Some(id) if self.compiler.evidence.contains_key(id) => Err(Diagnostic::unsupported(
                "the entry cannot supply unit evidence",
            )),
            Some(id) => {
                let (item, snapshot) = self.named_unit(id.into(), source.into(), 0)?;
                self.inputs.root_snapshot = Some(snapshot.digest());
                self.inputs.root_dependencies = Some(snapshot.dependencies);
                self.inputs.root_contracts = Some(snapshot.contracts);
                Ok(item)
            }
        }
    }

    fn named_unit(
        &mut self,
        id: Rc<str>,
        source: Cow<'_, [u8]>,
        depth: usize,
    ) -> Result<(Item, Snapshot)> {
        self.inputs.path.push(id.clone());
        let len = source.len();
        self.inputs.begin(&source);
        let result = self
            .unit(source, Origin::Unit(id.clone()), depth)
            .and_then(|item| match self.compiler.evidence.get(id.as_ref()) {
                None => Ok(item),
                Some(evidence) => {
                    if evidence.kind == EvidenceKind::Claim {
                        self.inputs
                            .snapshots
                            .last_mut()
                            .expect("checking a unit")
                            .evidence(&evidence.bytes);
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
        result.map(|item| (item, snapshot)).map_err(|mut e| {
            if e.unit.is_none() {
                e.unit = Some(id.as_ref().into());
            }
            e
        })
    }

    pub(super) fn dependency(&mut self, key: &Symbol, depth: usize) -> Result<Item> {
        let table = match key {
            Symbol::Text(name) => self.compiler.units.get_key_value(name),
            _ => None,
        };
        let portable = match key {
            Symbol::Text(name) if table.is_none() => self
                .compiler
                .evidence
                .get(name)
                .filter(|entry| entry.kind == EvidenceKind::Portable),
            _ => None,
        };
        let id = match table {
            Some((name, _)) => Rc::from(name.as_str()),
            None if portable.is_some() => {
                let Symbol::Text(name) = key else {
                    unreachable!()
                };
                Rc::from(name.as_str())
            }
            None => self.inputs.select(key)?,
        };
        if let Some(&(item, snapshot, contracts)) = self.inputs.completed.get(&id) {
            self.inputs.record_dependency(&id, snapshot, contracts);
            return Ok(item);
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
        let (item, snapshot) = if let Some(package) = self
            .compiler
            .evidence
            .get(id.as_ref())
            .filter(|entry| entry.kind == EvidenceKind::Portable)
        {
            self.inputs.path.push(id.clone());
            let result = self.portable_package(&id, &package.bytes);
            self.inputs.path.pop();
            (
                result?,
                Snapshot {
                    digest: Snapshot::portable(&package.bytes),
                    dependencies: replay::digest(b"sigmal-interface-v4-dependencies"),
                    prefixes: Vec::new(),
                    contracts: false,
                },
            )
        } else {
            let source = match table {
                Some((_, bytes)) => Cow::Borrowed(bytes.as_slice()),
                None => Cow::Owned(self.inputs.fetch(
                    Lookup::Read(&id),
                    self.compiler.limits.source_bytes,
                    key,
                )?),
            };
            self.named_unit(id.clone(), source, depth)?
        };
        self.inputs
            .completed
            .insert(id.clone(), (item, snapshot.digest(), snapshot.contracts));
        self.inputs
            .record_dependency(&id, snapshot.digest(), snapshot.contracts);
        Ok(item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn streamed_source_snapshot_matches_the_original_token_transcript() {
        for source in [b"".as_slice(), b"s = @{}; s", b"\xff", b"\"unterminated"] {
            let mut tokens = b"sigmal-interface-inputs-v3-tokens".to_vec();
            if let Ok(text) = core::str::from_utf8(source)
                && let Ok(lexed) = crate::lexer::lex(text)
            {
                for token in lexed {
                    if !matches!(token.kind, crate::lexer::Kind::Eof) {
                        let spelling = &source[token.span];
                        tokens.extend_from_slice(&(spelling.len() as u64).to_be_bytes());
                        tokens.extend_from_slice(spelling);
                    }
                }
            } else {
                tokens = b"sigmal-interface-inputs-v3-invalid-source".to_vec();
                tokens.extend_from_slice(source);
            }
            let mut transcript = b"sigmal-interface-inputs-v3-source".to_vec();
            transcript.extend_from_slice(&replay::digest(&tokens));
            assert_eq!(Snapshot::source(source).digest, replay::digest(&transcript));
        }

        let source = b"s = @{}; s";
        let mut prefix = replay::digest(b"sigmal-interface-v5-token-prefix");
        for token in crate::lexer::lex(core::str::from_utf8(source).unwrap()).unwrap() {
            if matches!(token.kind, crate::lexer::Kind::Eof) {
                break;
            }
            let spelling = &source[token.span.clone()];
            let mut event = prefix.to_vec();
            event.extend_from_slice(&(spelling.len() as u64).to_be_bytes());
            event.extend_from_slice(spelling);
            prefix = replay::digest(&event);
            if spelling == b";" {
                assert_eq!(
                    Snapshot::source(source).prefixes,
                    vec![(token.span.start, prefix)]
                );
                break;
            }
        }
    }
}
