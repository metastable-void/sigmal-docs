// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Export a checked judgment and replay it in the same arena. Only the reader can
//! establish that the bytes preserve the type and the value.
mod literals;
use super::*;
use alloc::{collections::BTreeSet, vec};

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Export {
    Proof,
    Library,
    Interface,
}

pub(super) struct InterfaceContext<'a> {
    pub snapshot: [u8; 32],
    pub dependencies: [u8; 32],
    pub sites: &'a BTreeMap<Id, (Origin, Vec<u8>)>,
    pub portable_digests: &'a BTreeMap<Rc<str>, [u8; 32]>,
    pub direct: &'a BTreeSet<Id>,
    pub path_dependent: &'a BTreeSet<Id>,
    pub named_chains: &'a BTreeMap<Id, usize>,
    pub owner_items: &'a BTreeMap<Id, Vec<Item>>,
    pub root: Option<&'a str>,
    pub has_contracts: bool,
}

pub(crate) fn produce(unit: Checked, format: Export) -> Result<Vec<u8>> {
    let Checked {
        mut kernel,
        result,
        limits,
        snapshot,
        dependency_snapshot,
        sites,
        portable_digests,
        direct_sites,
        path_dependent_sites,
        named_chains,
        owner_items,
        root_id,
        has_contracts,
        ..
    } = unit;
    encode(
        &mut kernel,
        result,
        limits,
        format,
        InterfaceContext {
            snapshot,
            dependencies: dependency_snapshot,
            sites: &sites,
            portable_digests: &portable_digests,
            direct: &direct_sites,
            path_dependent: &path_dependent_sites,
            named_chains: &named_chains,
            owner_items: &owner_items,
            root: root_id.as_deref(),
            has_contracts,
        },
        None,
    )
}

pub(super) fn encode(
    kernel: &mut Kernel,
    result: Item,
    limits: crate::Limits,
    format: Export,
    context: InterfaceContext<'_>,
    expected: Option<&[u8]>,
) -> Result<Vec<u8>> {
    let (bytes, sites) = verified_package(kernel, result, limits, format, Some(&context))?;
    if format == Export::Interface {
        let exact = || {
            let mut transcript = b"sigmal-interface-v6-exact-tokens".to_vec();
            transcript.extend_from_slice(&context.snapshot);
            transcript
        };
        let envelope = |mut transcript: Vec<u8>| {
            transcript.extend_from_slice(&digest(&bytes));
            let snapshot = digest(&transcript);
            let envelope = wire::serialize(&Array(vec![
                Text("sigmal-interface".into()),
                Uint(6),
                Bytes(snapshot.to_vec()),
                Uint(sites.len() as u64),
                Bytes(bytes.clone()),
            ]));
            if envelope.len() > limits.source_bytes {
                return Err(Diagnostic::limit("interface byte limit exceeded"));
            }
            Ok(envelope)
        };
        // Exact evidence can be checked without replaying optional owners.
        if let Some(expected) = expected {
            let exact = envelope(exact())?;
            if exact == expected {
                return Ok(exact);
            }
        }
        // DECISION(2026-12-26): Pin each named owner's replayed definition and site table. Why: unrelated earlier bindings need not invalidate its interface. Rejected: source prefixes (harmless edits invalidated it).
        let mut evidence = OwnerEvidence {
            kernel,
            limits,
            context: &context,
            owners: BTreeMap::new(),
            visiting: BTreeSet::new(),
        };
        let mut reusable = !context.has_contracts;
        let mut descriptors = Vec::new();
        for &id in &sites {
            if !reusable {
                break;
            }
            // DECISION(2026-12-29): Fall back on fixed optional-owner limits during export. Why: checked sources must remain exportable, while verifier work exhaustion must stay incomplete. Rejected: falling back on every limit (it could falsely accept a stale interface).
            reusable = match evidence.site(id, None, &mut descriptors, 0) {
                Ok(reusable) => reusable,
                Err(error)
                    if error.kind == crate::ErrorKind::Limit
                        && (matches!(
                            error.message.as_str(),
                            "normalization depth limit exceeded"
                                | "long byte list inside family exceeds writer depth"
                        ) || (expected.is_none()
                            && matches!(
                                error.message.as_str(),
                                "package byte limit exceeded"
                                    | "raw byte materialization limit exceeded"
                            ))) =>
                {
                    false
                }
                Err(error) => return Err(error),
            };
        }
        let transcript = if reusable {
            let mut transcript = b"sigmal-interface-v6-checked-owners".to_vec();
            transcript.extend_from_slice(&context.dependencies);
            transcript.extend_from_slice(&(sites.len() as u64).to_be_bytes());
            transcript.extend_from_slice(&descriptors);
            transcript
        } else {
            exact()
        };
        return envelope(transcript);
    }
    Ok(bytes)
}

type OwnerEvidenceEntry = ([u8; 32], Vec<Id>);

struct OwnerEvidence<'a, 'b> {
    kernel: &'a mut Kernel,
    limits: crate::Limits,
    context: &'a InterfaceContext<'b>,
    owners: BTreeMap<(Id, Id), Option<OwnerEvidenceEntry>>,
    visiting: BTreeSet<(Id, Id)>,
}

impl OwnerEvidence<'_, '_> {
    fn site(
        &mut self,
        site: Id,
        within: Option<Item>,
        transcript: &mut Vec<u8>,
        depth: usize,
    ) -> Result<bool> {
        let Some((origin, path)) = self.context.sites.get(&site) else {
            return Ok(false);
        };
        if matches!(origin, Origin::Profile) {
            return Ok(false);
        }
        // DECISION(2026-12-27): Classify imported sites before local owner paths. Why: the dependency transcript pins the producer's token snapshot or portable package bytes. Rejected: local fallback first (harmless client edits invalidated imported sites).
        if matches!(origin, Origin::Unit(id) if self.context.root != Some(id.as_ref())) {
            append_site(transcript, origin, path, self.context.root);
            transcript.push(2);
            return Ok(true);
        }
        // DECISION(2026-12-26): Replay each nested named owner before reusing a site. Why: an outer projection can erase a changed captured value.
        if let Some(&count) = self.context.named_chains.get(&site) {
            let Some(owners) = self.context.owner_items.get(&site) else {
                return Ok(false);
            };
            if within.is_some() || owners.len() != count {
                return Ok(false);
            }
            append_site(transcript, origin, path, self.context.root);
            transcript.push(4);
            transcript.extend_from_slice(&(count as u64).to_be_bytes());
            for &owner in owners {
                let (bytes, sites) = match verified_package(
                    self.kernel,
                    owner,
                    self.limits,
                    Export::Interface,
                    None,
                ) {
                    Ok(package) => package,
                    Err(e) if e.kind == crate::ErrorKind::Unsupported => {
                        return Ok(false);
                    }
                    Err(e) => return Err(e),
                };
                if sites.as_slice() != [site] {
                    return Ok(false);
                }
                transcript.extend_from_slice(&digest(&bytes));
            }
            return Ok(true);
        }
        if self.context.path_dependent.contains(&site) {
            return Ok(false);
        }
        append_site(transcript, origin, path, self.context.root);
        if self.context.direct.contains(&site) {
            transcript.push(0);
        } else if within.is_none() && path.starts_with(b"sigmal-local-site-v10\0R\0f") {
            // DECISION(2026-12-26): The exported judgment already pins a final record field's checked value. Why: replaying that field as a second owner adds no evidence. Rejected: exact tokens (unrelated siblings invalidated the interface).
            transcript.push(3);
        } else if let Some(&owner) = self
            .context
            .owner_items
            .get(&site)
            .and_then(|items| items.last())
        {
            if within.is_some_and(|current| current.value == owner.value && current.ty == owner.ty)
            {
                transcript.push(3);
            } else {
                let Some((evidence, sites)) = self.owner(owner, depth + 1)? else {
                    return Ok(false);
                };
                if !sites.contains(&site) {
                    return Ok(false);
                }
                transcript.push(1);
                transcript.extend_from_slice(&evidence);
            }
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    fn owner(&mut self, owner: Item, depth: usize) -> Result<Option<OwnerEvidenceEntry>> {
        // DECISION(2026-12-27): Fall back to exact tokens before owner evidence reaches the kernel depth limit. Why: replaying evidence must not reject a source that already checked. Rejected: propagating this derived depth limit (a long nominal owner chain could no longer export).
        if depth > crate::kernel::NORMALIZATION_DEPTH_LIMIT {
            return Ok(None);
        }
        self.kernel.step(depth)?;
        let key = (owner.ty, owner.value);
        if let Some(cached) = self.owners.get(&key) {
            return Ok(cached.clone());
        }
        if !self.visiting.insert(key) {
            return Ok(None);
        }
        let evidence = (|| {
            let (owner_bytes, owner_sites) =
                match verified_package(self.kernel, owner, self.limits, Export::Interface, None) {
                    Ok(package) => package,
                    Err(e) if e.kind == crate::ErrorKind::Unsupported => return Ok(None),
                    Err(e) => return Err(e),
                };
            let mut transcript = b"sigmal-interface-v6-checked-owner".to_vec();
            transcript.extend_from_slice(&digest(&owner_bytes));
            transcript.extend_from_slice(&(owner_sites.len() as u64).to_be_bytes());
            for &site in &owner_sites {
                if !self.site(site, Some(owner), &mut transcript, depth)? {
                    return Ok(None);
                }
            }
            Ok(Some((digest(&transcript), owner_sites)))
        })();
        self.visiting.remove(&key);
        let evidence = evidence?;
        self.owners.insert(key, evidence.clone());
        Ok(evidence)
    }
}

fn append_site(transcript: &mut Vec<u8>, origin: &Origin, path: &[u8], root: Option<&str>) {
    match origin {
        Origin::Entry => transcript.push(0),
        Origin::Unit(id) if root == Some(id.as_ref()) => transcript.push(0),
        Origin::Unit(id) => {
            transcript.push(1);
            transcript.extend_from_slice(&(id.len() as u64).to_be_bytes());
            transcript.extend_from_slice(id.as_bytes());
        }
        Origin::Profile => transcript.push(2),
    }
    transcript.extend_from_slice(&(path.len() as u64).to_be_bytes());
    transcript.extend_from_slice(path);
}

fn verified_package(
    kernel: &mut Kernel,
    result: Item,
    limits: crate::Limits,
    format: Export,
    context: Option<&InterfaceContext<'_>>,
) -> Result<(Vec<u8>, Vec<Id>)> {
    let mut sites = Vec::new();
    let bytes = Writer {
        k: kernel,
        sites: (format != Export::Library).then_some(&mut sites),
        site_slots: BTreeMap::new(),
        locals: Vec::new(),
        families: Vec::new(),
        definitions: Vec::new(),
        list_slots: BTreeMap::new(),
        version: 1,
        slots: BTreeMap::new(),
        self_var: None,
    }
    .package(
        result,
        format == Export::Library,
        (format == Export::Proof).then_some(context).flatten(),
    )?;
    if bytes.len() > limits.source_bytes {
        return Err(Diagnostic::limit("package byte limit exceeded"));
    }
    let compiler = Compiler {
        limits,
        ..Compiler::new()
    };
    let mut checker = Checker::new(&compiler, kernel);
    let mut reader = Replay::new(&mut checker);
    reader.sites = sites.clone();
    let proof = reader.package(&bytes, Some(result.ty), None).map_err(|e| {
        if e.kind == crate::ErrorKind::Invalid {
            Diagnostic::unsupported(format!("cannot replay the exported proof: {}", e.message))
        } else {
            e
        }
    })?;
    if !kernel.equal(proof.value, result.value, 0)? {
        return Err(Diagnostic::unsupported(
            "the exported proof changed the checked value",
        ));
    }
    Ok((bytes, sites))
}

struct Writer<'a> {
    k: &'a mut Kernel,
    sites: Option<&'a mut Vec<Id>>,
    site_slots: BTreeMap<Id, u64>,
    locals: Vec<Item>,
    families: Vec<Term>,
    definitions: Vec<Term>,
    list_slots: BTreeMap<Vec<u8>, u64>,
    version: u64,
    slots: BTreeMap<Id, u64>,
    self_var: Option<Id>,
}

fn unavailable() -> Diagnostic {
    Diagnostic::unsupported("cannot recover an annotation for proof export")
}

fn magnitude(k: &mut Kernel, n: Nat) -> Result<Term> {
    if let Some(n) = n.as_u128().and_then(|n| u64::try_from(n).ok()) {
        return Ok(Uint(n));
    }
    if let Nat::Large(w) = &n {
        k.spend(w.bytes().len())?;
    }
    let mut bytes = n.to_bytes();
    bytes.reverse();
    Ok(Bytes(bytes))
}

fn float(width: u64, bits: &[u8]) -> Term {
    Array(vec![
        Uint(19),
        Array(vec![Uint(7), Uint(width)]),
        Bytes(bits.to_vec()),
    ])
}

impl Writer<'_> {
    fn ordered_row(&mut self, fields: Vec<Field>) -> Result<Vec<Field>> {
        // shortcut: local-key rows keep their order, sort them after sites have verified cross-revision identities.
        if fields.iter().any(|f| matches!(f.name, Symbol::Local(_))) {
            return Ok(fields);
        }
        let vars: BTreeMap<_, _> = fields.iter().enumerate().map(|(i, f)| (f.var, i)).collect();
        let mut indegree = vec![0; fields.len()];
        let mut dependents = vec![Vec::new(); fields.len()];
        for (i, field) in fields.iter().enumerate() {
            for &var in self.k.free_variables(field.ty)? {
                if let Some(&before) = vars.get(&var) {
                    indegree[i] += 1;
                    dependents[before].push(i);
                }
            }
        }
        let mut entries: Vec<_> = fields.into_iter().map(Some).collect();
        let mut ready = BTreeSet::new();
        for (i, field) in entries.iter().enumerate() {
            if indegree[i] == 0 {
                ready.insert((field.as_ref().unwrap().name.clone(), i));
            }
        }
        let mut ordered = Vec::with_capacity(entries.len());
        while let Some((_, i)) = ready.pop_first() {
            ordered.push(entries[i].take().unwrap());
            for &after in &dependents[i] {
                indegree[after] -= 1;
                if indegree[after] == 0 {
                    ready.insert((entries[after].as_ref().unwrap().name.clone(), after));
                }
            }
        }
        if ordered.len() != entries.len() {
            return Err(Diagnostic::unsupported("cyclic record field dependencies"));
        }
        Ok(ordered)
    }

    fn site(&mut self, id: Id) -> Result<Term> {
        let sites = self
            .sites
            .as_mut()
            .ok_or_else(|| Diagnostic::unsupported("local symbols need a verified site table"))?;
        let slot = self.site_slots.entry(id).or_insert_with(|| {
            let next = sites.len() as u64;
            sites.push(id);
            next
        });
        Ok(Uint(*slot))
    }

    fn key(&mut self, name: Symbol) -> Result<Term> {
        let k = &mut *self.k;
        Ok(match name {
            Symbol::Text(s) => {
                k.spend(s.len())?;
                Array(vec![Uint(0), Text(s)])
            }
            Symbol::Nat(n) => Array(vec![Uint(1), magnitude(k, n)?]),
            Symbol::Bytes(b) => {
                k.spend(b.len())?;
                Array(vec![Uint(2), Bytes(b)])
            }
            Symbol::Local(id) => Array(vec![Uint(3), self.site(id)?]),
            Symbol::Open(id) => {
                self.version = self.version.max(7);
                let index = self
                    .locals
                    .iter()
                    .position(|item| item.value == id)
                    .ok_or_else(unavailable)?;
                Array(vec![Uint(4), Uint(index as u64)])
            }
        })
    }

    fn package(
        mut self,
        result: Item,
        library: bool,
        context: Option<&InterfaceContext<'_>>,
    ) -> Result<Vec<u8>> {
        let claim = self.term(result.ty, None, 0)?;
        let mut proof = self.term(result.value, Some(result.ty), 0)?;
        let mut definitions = self.definitions;
        if library {
            let slot = definitions.len() as u64;
            definitions.push(Array(vec![claim.clone(), proof]));
            proof = Array(vec![Uint(1), Uint(slot)]);
        }
        let mut site_paths = Vec::new();
        if let Some(context) = context.filter(|_| !library)
            && let Some(sites) = self.sites.as_deref()
            && !sites.is_empty()
        {
            let mut unique = BTreeSet::new();
            for &site in sites {
                let (origin, path) = context.sites.get(&site).ok_or_else(|| {
                    Diagnostic::unsupported("local site is absent from the checked source")
                })?;
                let owner = match (origin, context.root) {
                    (Origin::Entry, None) => None,
                    (Origin::Unit(unit), Some(root)) if unit.as_ref() == root => None,
                    (Origin::Unit(unit), _) => Some(unit.clone()),
                    _ => {
                        return Err(Diagnostic::unsupported(
                            "portable package cannot claim this local site",
                        ));
                    }
                };
                if !unique.insert((owner.clone(), path.clone())) {
                    return Err(Diagnostic::unsupported("duplicate local site path"));
                }
                site_paths.push(if let Some(unit) = owner {
                    let digest = context.portable_digests.get(&unit).ok_or_else(|| {
                        Diagnostic::unsupported("foreign local site needs a portable producer")
                    })?;
                    self.version = self.version.max(9);
                    Array(vec![
                        Text(String::from(unit.as_ref())),
                        Bytes(digest.to_vec()),
                        Bytes(path.clone()),
                    ])
                } else {
                    Bytes(path.clone())
                });
            }
            self.version = self.version.max(8);
        }
        let mut fields = vec![
            Text("sigmal-proof".into()),
            Uint(self.version),
            Text("first".into()),
            Array(vec![]),
            Array(self.families),
            Array(definitions),
            claim,
            proof,
        ];
        if self.version >= 8 {
            fields.insert(4, Array(site_paths));
        }
        Ok(wire::serialize(&Array(fields)))
    }

    fn profile_function(&mut self, name: impl Into<String>) -> Term {
        self.version = self.version.max(3);
        Array(vec![Uint(21), Text(name.into())])
    }

    fn operation(&mut self, op: WordOp) -> Term {
        let (prefix, suffix) = op.kind.spelling(op.operands().name);
        self.profile_function(format!("{prefix}{suffix}"))
    }

    fn level(&mut self, id: Id, depth: usize) -> Result<Term> {
        self.k.step(depth)?;
        let d = depth + 1;
        let (base, count) = self.k.open_successors(id);
        if count != 0 {
            return Ok(Array(vec![
                Uint(27),
                Uint(u64::try_from(count).map_err(|_| Diagnostic::limit("level successor limit"))?),
                self.level(base, d)?,
            ]));
        }
        Ok(match self.k.get(id).clone() {
            Node::Bound {
                var,
                domain,
                result,
            } => {
                let domain_term = self.term(domain, None, d)?;
                self.locals.push(Item {
                    value: var,
                    ty: domain,
                });
                let body = self.level(result, d);
                self.locals.pop();
                Array(vec![Uint(29), domain_term, body?])
            }
            Node::Max(a, b) => Array(vec![Uint(28), self.level(a, d)?, self.level(b, d)?]),
            _ => Array(vec![Uint(26), self.term(id, Some(NAT), d)?]),
        })
    }

    fn term(&mut self, id: Id, expected: Option<Id>, depth: usize) -> Result<Term> {
        self.k.step(depth)?;
        let d = depth + 1;
        let mut id = self.k.expand_position(id)?;
        // A suspended call takes work to unfold, but adds no node to the proof.
        while matches!(self.k.get(id), Node::App(..)) {
            // Beyond two positions the ordinary application is smaller
            // than the function obtained by expanding every predecessor.
            if let Some(p) = self.k.indices
                && let Some((bound, request)) = p.arguments(self.k, id)
                && matches!(self.k.get(bound), Node::Natural(n) if n > &Nat::Small(2))
            {
                let mut t = self.term(p.check.value, Some(p.check.ty), d)?;
                for arg in [Some(bound), request].into_iter().flatten() {
                    t = Array(vec![Uint(5), t, self.term(arg, Some(NAT), d)?]);
                }
                return Ok(t);
            }
            let expanded = self.k.unfold_profile(id, d)?;
            if expanded == id {
                break;
            }
            self.k.step(depth)?;
            id = self.k.expand_position(expanded)?;
        }
        if matches!(self.k.get(id), Node::Family(_))
            || word_type(id).is_some()
            || matches!(id, FLOAT32 | FLOAT64)
        {
            return Ok(Array(vec![Uint(10), Uint(self.family(id, d)?)]));
        }
        // Keep recursive forms off the larger value-writing frame.
        match self.k.get(id).clone() {
            Node::Pi {
                var,
                domain,
                result,
            } => {
                let annotation = self.term(domain, None, d)?;
                self.locals.push(Item {
                    value: var,
                    ty: domain,
                });
                let body = self.term(result, None, d)?;
                self.locals.pop();
                Ok(Array(vec![Uint(3), annotation, body]))
            }
            Node::Lam { var: value, body } => {
                if let Some(p) = self.k.symbols.as_ref().and_then(|p| p.adapters)
                    && let Some((name, _)) = p.functions().into_iter().find(|(_, f)| f.value == id)
                {
                    return Ok(self.profile_function(name));
                }
                let Node::Pi {
                    var,
                    domain,
                    result,
                } = *self.k.get(expected.ok_or_else(unavailable)?)
                else {
                    return Err(unavailable());
                };
                let annotation = self.term(domain, None, d)?;
                let ty = self.k.replace(result, var, value, d)?;
                self.locals.push(Item { value, ty: domain });
                let body = self.term(body, Some(ty), d)?;
                self.locals.pop();
                Ok(Array(vec![Uint(4), annotation, body]))
            }
            Node::Cases { subject, elim } => self.elimination(subject, *elim, d),
            Node::Row(fields) => self.row(fields, d),
            Node::Record(fields) => self.record(fields, expected, d),
            Node::App(f, arg) => self.application(id, f, arg, d),
            node => self.value(id, node, d),
        }
    }

    fn value(&mut self, id: Id, node: Node, d: usize) -> Result<Term> {
        match node {
            Node::Literal(literal) => self.string(literal),
            Node::Cast(from, to) => {
                let (name, _, _) = casts(self.k)
                    .into_iter()
                    .find(|&(_, a, b)| (a, b) == (from, to))
                    .ok_or_else(unavailable)?;
                Ok(self.profile_function(name))
            }
            Node::Builtin(op) => Ok(self.operation(op)),
            Node::Binary(op, a, b) => {
                self.k.step(d)?;
                self.k.step(d + 1)?;
                let f = self.operation(op);
                let left = self.term(a, Some(op.input), d + 1)?;
                let right = self.term(b, Some(op.input), d)?;
                Ok(Array(vec![Uint(5), Array(vec![Uint(5), f, left]), right]))
            }
            Node::Word(ty, bits) => {
                let w = word_type(ty).ok_or_else(unavailable)?;
                let payload = if !w.signed {
                    Uint(bits)
                } else if bits <= w.literal_max() {
                    Array(vec![Uint(0), Uint(bits)])
                } else {
                    Array(vec![Uint(1), Uint(w.mask() ^ bits)])
                };
                let carrier = Array(vec![Uint(3), Uint(w.bits.into()), Uint(w.signed.into())]);
                Ok(Array(vec![Uint(19), carrier, payload]))
            }
            Node::Float32(n) => Ok(float(32, &n.to_be_bytes())),
            Node::Float64(n) => Ok(float(64, &n.to_be_bytes())),
            Node::Var if self.self_var == Some(id) => Ok(Array(vec![Uint(10), Uint(SELF)])),
            Node::Var => {
                let i = self
                    .locals
                    .iter()
                    .rev()
                    .position(|x| x.value == id)
                    .ok_or_else(unavailable)?;
                self.k.spend(i)?;
                Ok(Array(vec![Uint(0), Uint(i as u64)]))
            }
            Node::Natural(n) => Ok(Array(vec![
                Uint(19),
                Array(vec![Uint(0)]),
                magnitude(self.k, n)?,
            ])),
            Node::Next { base, len, .. } if len >= 8 => self.offset(base, len, d),
            Node::Next { prev, .. } => {
                let successor = self.constructor(NAT, "S".into(), d)?;
                Ok(Array(vec![
                    Uint(5),
                    successor,
                    self.term(prev, Some(NAT), d)?,
                ]))
            }
            Node::Sort(n) => match self.k.get(n) {
                Node::Natural(n) => match magnitude(self.k, n.clone())? {
                    Uint(i) => Ok(Array(vec![Uint(2), Uint(i)])),
                    payload => {
                        // Form 20 needs an expression. Its immediate operand
                        // cannot be a literal, even for levels above u64::MAX.
                        let literal = Array(vec![Uint(19), Array(vec![Uint(0)]), payload]);
                        let binding = Array(vec![
                            Uint(6),
                            Array(vec![Uint(2), Uint(1)]),
                            Array(vec![Uint(2), Uint(0)]),
                            literal,
                        ]);
                        Ok(Array(vec![Uint(20), binding]))
                    }
                },
                _ => {
                    if matches!(
                        self.k.get(self.k.open_successors(n).0),
                        Node::Bound { .. } | Node::Max(..)
                    ) {
                        self.version = self.version.max(6);
                        return Ok(Array(vec![Uint(25), self.level(n, d)?]));
                    }
                    Ok(Array(vec![Uint(20), self.term(n, Some(NAT), d)?]))
                }
            },
            Node::Projection(obj, name) => Ok(Array(vec![
                Uint(9),
                self.term(obj, None, d)?,
                self.key(name)?,
            ])),
            Node::Constructor(head, i) => {
                let name = self.k.family(head)?.constructors[i].0.clone();
                self.constructor(head, name, d)
            }
            _ => Err(Diagnostic::unsupported(
                "proof export needs a checked profile expansion",
            )),
        }
    }

    fn row(&mut self, fields: Vec<Field>, d: usize) -> Result<Term> {
        let start = self.locals.len();
        let mut entries = Vec::new();
        for f in self.ordered_row(fields)? {
            entries.push(Array(vec![self.key(f.name)?, self.term(f.ty, None, d)?]));
            self.locals.push(Item {
                value: f.var,
                ty: f.ty,
            });
        }
        self.locals.truncate(start);
        Ok(Array(vec![Uint(7), Array(entries)]))
    }

    fn record(
        &mut self,
        fields: Vec<(Symbol, Id)>,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Term> {
        let ty = expected.ok_or_else(unavailable)?;
        let Node::Row(row) = self.k.get(ty).clone() else {
            return Err(unavailable());
        };
        let annotation = self.term(ty, None, d)?;
        let mut entries = Vec::new();
        let mut known = BTreeMap::new();
        let mut values: BTreeMap<_, _> = fields.into_iter().collect();
        for f in self.ordered_row(row)? {
            let value = values.remove(&f.name).ok_or_else(unavailable)?;
            let field_ty = self.k.rewrite(f.ty, &known, d)?;
            entries.push(Array(vec![
                self.key(f.name)?,
                self.term(value, Some(field_ty), d)?,
            ]));
            known.insert(f.var, value);
        }
        Ok(Array(vec![Uint(8), annotation, Array(entries)]))
    }

    fn application(&mut self, id: Id, f: Id, arg: Id, d: usize) -> Result<Term> {
        if let Node::Constructor(owner, _) = *self.k.get(f)
            && self.k.is_symbol_type(owner)
        {
            return self.symbol(id, f, arg, d);
        }
        if let Some(numeral) = self.numeral(f, arg, d)? {
            return Ok(numeral);
        }
        let (head, args) = self.k.spine(id)?;
        let (mut t, hidden) = if let Some(t) = self.wrapper_reference(head, &args, d)? {
            (t, 2)
        } else if matches!(self.k.get(head), Node::Family(_)) {
            let (ty, hidden) = self.public_family(head, &args)?;
            (Array(vec![Uint(10), Uint(self.family(ty, d)?)]), hidden)
        } else if let Node::Constructor(owner, index) = *self.k.get(head) {
            let (ty, hidden) = self.public_family(owner, &args)?;
            let name = self.k.family(owner)?.constructors[index].0.clone();
            if hidden > 0
                && let Some(t) = self.compact(id, ty, &name, &args[hidden..], d)?
            {
                return Ok(t);
            }
            (self.constructor(ty, name, d)?, hidden)
        } else {
            (self.term(head, None, d)?, 0)
        };
        for arg in self.arguments(head, &args, hidden, d)? {
            t = Array(vec![Uint(5), t, arg]);
        }
        Ok(t)
    }

    // A family slot cannot refer to enclosing variables or name an inferred bound.
    fn inline_level(&mut self, level: Id) -> Result<bool> {
        let base = self.k.open_successors(level).0;
        Ok(
            matches!(self.k.get(base), Node::Bound { .. } | Node::Max(..))
                || !self.k.free_variables(level)?.is_empty(),
        )
    }

    fn wrapper_reference(&mut self, head: Id, args: &[Id], d: usize) -> Result<Option<Term>> {
        let (family, tag) = match *self.k.get(head) {
            Node::Family(_) => (head, 22),
            Node::Constructor(family, 0) => (family, 23),
            _ => return Ok(None),
        };
        let [_, row, ..] = args else { return Ok(None) };
        let Some(level) = nominal::wrapper_level(self.k, family, *row)? else {
            return Ok(None);
        };
        if !self.inline_level(level)? {
            return Ok(None);
        }
        self.version = self.version.max(4);
        let brand = self.term(args[0], None, d)?;
        let row = self.term(args[1], None, d)?;
        Ok(Some(Array(vec![Uint(tag), brand, row])))
    }

    fn profile(&self, id: Id) -> Option<wire::ProfileFamily> {
        wire::ProfileFamily::ALL
            .into_iter()
            .find(|role| role.loaded(self.k).is_some_and(|item| item.value == id))
    }

    // Substituting into a constructor result can rebuild the application.
    // Match its declaration and every hidden argument, then reuse one slot.
    fn profile_instance(&self, head: Id, args: &[Id]) -> Option<Id> {
        wire::ProfileFamily::ALL
            .into_iter()
            .filter_map(|role| Some(role.loaded(self.k)?.value))
            .find(|&ty| {
                let mut f = ty;
                for &arg in args.iter().rev() {
                    let Node::App(g, x) = *self.k.get(f) else {
                        return false;
                    };
                    if x != arg {
                        return false;
                    }
                    f = g;
                }
                f == head
            })
    }

    fn public_family(&self, head: Id, args: &[Id]) -> Result<(Id, usize)> {
        // Only the prefix bound in the standard declaration is implicit.
        // List A still takes its element type as a public parameter.
        let n = self.k.family(head)?.parameters.min(args.len());
        for hidden in (1..=n).rev() {
            if let Some(ty) = self.profile_instance(head, &args[..hidden]) {
                return Ok((ty, hidden));
            }
        }
        Ok((head, 0))
    }

    // Form 18 names two constructors. Compare family slots and keys in
    // the kernel, since each occurrence can have its own term number.
    fn numeral(&mut self, f: Id, mut arg: Id, d: usize) -> Result<Option<Term>> {
        let Node::Constructor(head, index) = *self.k.get(f) else {
            return Ok(None);
        };
        let mut count = 1;
        while let Node::App(g, x) = *self.k.get(arg)
            && matches!(*self.k.get(g), Node::Constructor(h, i) if (h, i) == (head, index))
        {
            self.k.step(d)?;
            count += 1;
            arg = x;
        }
        if count < 2 || !matches!(*self.k.get(arg), Node::Constructor(h, _) if h == head) {
            return Ok(None);
        }
        let zero = self.term(arg, None, d)?;
        let step = self.term(f, None, d)?;
        Ok(Some(Array(vec![Uint(18), zero, step, Uint(count)])))
    }

    // A variable or projection cannot serve as the zero in form 18.
    // Fold the count with the original base in the Zero arm and
    // (\ (_ : Nat) (answer : Nat) -> Nat = Nat.S answer) in the S arm.
    fn offset(&mut self, base: Id, len: usize, d: usize) -> Result<Term> {
        let slot = self.family(NAT, d)?;
        let nat = || Array(vec![Uint(10), Uint(slot)]);
        let motive = Array(vec![Uint(4), nat(), nat()]);
        let successor = self.constructor(NAT, "S".into(), d)?;
        let next = Array(vec![Uint(5), successor, Array(vec![Uint(0), Uint(0)])]);
        let step = Array(vec![Uint(4), nat(), Array(vec![Uint(4), nat(), next])]);
        let base = self.term(base, Some(NAT), d)?;
        let arms = Array(vec![
            Array(vec![self.key("S".into())?, step]),
            Array(vec![self.key("Zero".into())?, base]),
        ]);
        let count = Array(vec![Uint(19), Array(vec![Uint(0)]), Uint(len as u64)]);
        Ok(Array(vec![
            Uint(12),
            Uint(slot),
            Uint(0),
            Array(vec![]),
            motive,
            arms,
            Array(vec![]),
            count,
        ]))
    }

    fn constructor(&mut self, head: Id, name: Symbol, d: usize) -> Result<Term> {
        let slot = self.family(head, d)?;
        Ok(Array(vec![Uint(11), Uint(slot), self.key(name)?]))
    }

    fn inferred(&mut self, id: Id, d: usize) -> Result<Id> {
        inference::type_for_export(self.k, id, &mut self.locals, d)?.ok_or_else(unavailable)
    }

    fn arguments(&mut self, head: Id, args: &[Id], hidden: usize, d: usize) -> Result<Vec<Term>> {
        if args.len() == hidden {
            return Ok(Vec::new());
        }
        let mut ty = self.inferred(head, d)?;
        let mut out = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.k.get(ty)
            else {
                return Err(unavailable());
            };
            if i >= hidden {
                out.push(self.term(arg, Some(domain), d)?);
            }
            ty = self.k.replace(result, var, arg, d)?;
        }
        Ok(out)
    }

    // A family can depend on families first seen in a constructor field.
    // Emit those declarations first, then fill in this family's own slot.
    fn family(&mut self, id: Id, d: usize) -> Result<u64> {
        if let Some(&slot) = self.slots.get(&id) {
            return Ok(slot);
        }
        self.k.step(d)?;
        if !self.k.free_variables(id)?.is_empty() {
            return Err(Diagnostic::unsupported(
                "proof export needs a closed family declaration",
            ));
        }
        if let Some(role) = self.profile(id) {
            self.version = self.version.max(2);
            let slot = self.families.len() as u64;
            self.families.push(Array(vec![
                Text("profile".into()),
                Text(role.name().into()),
            ]));
            self.slots.insert(id, slot);
            return Ok(slot);
        }
        let def = self.k.family(id)?.clone();
        let outer = core::mem::take(&mut self.locals);
        let parent = self.self_var.replace(def.self_var);
        self.locals.push(Item {
            value: def.self_var,
            ty: def.head_type,
        });
        let (header, sort) = self.telescope(def.head_type, d)?;
        let size = self.locals.len();
        let mut constructors = Vec::new();
        for position in 0..def.constructors.len() {
            let (name, mut sig) = def.constructors[def.export_index(position)].clone();
            // Signature binders may have been freshened by substitution.
            // Index slots still count toward every field's de Bruijn depth.
            for local in &mut self.locals[1..=def.parameters] {
                self.k.step(d)?;
                let Node::Pi {
                    var,
                    domain,
                    result,
                } = *self.k.get(sig)
                else {
                    return Err(unavailable());
                };
                *local = Item {
                    value: var,
                    ty: domain,
                };
                sig = result;
            }
            let (fields, result) = self.telescope(sig, d)?;
            constructors.push(Array(vec![self.key(name)?, fields, result]));
            self.locals.truncate(size);
        }
        self.locals = outer;
        self.self_var = parent;
        let slot = self.families.len() as u64;
        let mut pending = constructors.iter_mut().collect::<Vec<_>>();
        while let Some(t) = pending.pop() {
            if let Array(xs) = t {
                if matches!(xs.as_slice(), [Uint(10), Uint(SELF)]) {
                    xs[1] = Uint(slot);
                } else {
                    pending.extend(xs);
                }
            }
        }
        self.families
            .push(Array(vec![header, sort, Array(constructors)]));
        self.slots.insert(id, slot);
        Ok(slot)
    }

    fn telescope(&mut self, mut ty: Id, d: usize) -> Result<(Term, Term)> {
        let mut fields = Vec::new();
        while let Node::Pi {
            var,
            domain,
            result,
        } = *self.k.get(ty)
        {
            fields.push(self.term(domain, None, d)?);
            self.locals.push(Item {
                value: var,
                ty: domain,
            });
            ty = result;
        }
        Ok((Array(fields), self.term(ty, None, d)?))
    }

    fn elimination(&mut self, subject: Id, elim: Eliminator, d: usize) -> Result<Term> {
        let (head, args) = self.k.spine(elim.family)?;
        let parameters = self.k.family(head)?.parameters;
        let fixed = &args[..parameters];
        let (motive_ty, n) = self.motive_type(head, fixed, elim.motive, d)?;
        let level = match self.k.get(n) {
            Node::Natural(n) => n.as_u128().and_then(|n| u64::try_from(n).ok()),
            _ => None,
        };
        if let [_, row] = args.as_slice()
            && let Some(l) = nominal::wrapper_level(self.k, head, *row)?
            && (level.is_none() || self.inline_level(l)?)
        {
            self.version = self.version.max(4);
            let input = self.term(subject, Some(elim.family), d)?;
            let motive = self.term(elim.motive, Some(motive_ty), d)?;
            let ctor = self.k.constructor(head, 0, fixed)?;
            let (ty, _) = elimination::branch_type(self.k, ctor, 0, elim.motive)?;
            let [arm] = elim.arms.as_slice() else {
                return Err(unavailable());
            };
            let arm = self.k.force_arm(*arm, d)?;
            return Ok(Array(vec![
                Uint(24),
                input,
                motive,
                self.term(arm, Some(ty), d)?,
            ]));
        }
        // DECISION(2026-12-24): Version 5 omits a non-u64 motive level. Why: replay infers it from the checked motive. Rejected: a Nat term (inferred bounds have no such term).
        if level.is_none() {
            self.version = self.version.max(5);
        }
        let (ty, hidden) = self.public_family(head, &args)?;
        let slot = self.family(ty, d)?;
        let mut params = self.arguments(head, &args, hidden, d)?;
        let indices = params.split_off(parameters - hidden);
        let motive = self.term(elim.motive, Some(motive_ty), d)?;
        let mut branches = Vec::new();
        for position in 0..elim.arms.len() {
            let i = self.k.family(head)?.export_index(position);
            let arm = self.k.force_arm(elim.arms[i], d)?;
            let name = self.k.family(head)?.constructors[i].0.clone();
            let ctor = self.k.constructor(head, i, fixed)?;
            let (ty, uses_children) = elimination::branch_type(self.k, ctor, i, elim.motive)?;
            let arm = if uses_children && !elim.recursive {
                self.k.explicit_arm(head, i, arm)?
            } else {
                arm
            };
            branches.push(Array(vec![self.key(name)?, self.term(arm, Some(ty), d)?]));
        }
        let mut form = vec![Uint(12), Uint(slot)];
        form.extend(level.map(Uint));
        form.extend([
            Array(params),
            motive,
            Array(branches),
            Array(indices),
            self.term(subject, Some(elim.family), d)?,
        ]);
        Ok(Array(form))
    }

    // Recover the motive's erased domains by applying it at fresh indices,
    // then at a fresh member of that family instance.
    fn motive_type(&mut self, head: Id, params: &[Id], motive: Id, d: usize) -> Result<(Id, Id)> {
        let start = self.locals.len();
        let mut ty = self.k.family(head)?.head_type;
        let mut instance = head;
        let mut remaining = params.iter();
        let mut body = motive;
        while let Node::Pi {
            var,
            domain,
            result,
        } = *self.k.get(ty)
        {
            let arg = if let Some(&arg) = remaining.next() {
                arg
            } else {
                let value = self.k.put(Node::Var)?;
                self.locals.push(Item { value, ty: domain });
                body = self.k.apply(body, value, d)?;
                value
            };
            ty = self.k.replace(result, var, arg, d)?;
            instance = self.k.apply(instance, arg, d)?;
        }
        let value = self.k.put(Node::Var)?;
        self.locals.push(Item {
            value,
            ty: instance,
        });
        body = self.k.apply(body, value, d)?;
        let mut ty = self.inferred(body, d)?;
        let Node::Sort(n) = *self.k.get(ty) else {
            return Err(unavailable());
        };
        for Item {
            value: var,
            ty: domain,
        } in self.locals.drain(start..).rev()
        {
            ty = self.k.put(Node::Pi {
                var,
                domain,
                result: ty,
            })?;
        }
        Ok((ty, n))
    }
}

// The slot of a family still being written. No Vec can have this many entries.
const SELF: u64 = u64::MAX;
