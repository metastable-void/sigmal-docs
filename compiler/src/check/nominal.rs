// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

impl Checker<'_> {
    pub(super) fn local_symbol(&mut self, site: &Site) -> Result<Id> {
        if let Some(id) = site.slot.get() {
            return Ok(*id);
        }
        let keys = self.kernel.key_profile()?;
        let (site_type, local) = (keys.site, keys.local);
        let id = self.kernel.put(Node::Parameter(site_type))?;
        let path = self.site_path(site)?;
        self.kernel.spend(path.len())?;
        self.inputs.sites.insert(id, (site.origin.clone(), path));
        // DECISION(2026-12-26): Use exact tokens when a site's key owner or eliminated container is absent from its exported judgment. Why: a projection can erase a changed owner. Rejected: trusting the structural path alone (it falsely accepted a stale interface).
        if site.path.get().is_some_and(|parts| {
            let local_key = parts.iter().any(|part| match part {
                SitePart::Key(key) | SitePart::ComputedKey(key, _) | SitePart::BindingKey(key, _) => {
                    matches!(key.get(), Some(Symbol::Local(_)))
                }
                _ => false,
            });
            let root_field = matches!(parts.as_slice(), [SitePart::Role(b'R'), SitePart::Role(b'f'), ..]);
            let simple_root_field = matches!(parts.get(2), Some(SitePart::Key(key)) if matches!(key.get(), Some(Symbol::Text(_))))
                && parts.iter().all(|part| {
                    !matches!(part, SitePart::Role(role) if !matches!(role, b'R' | b'f' | b'd' | b'v' | b'W' | b'E' | b'i'))
                });
            // DECISION(2026-12-27): Let a terminal nominal identity use its named outer owner. Why: replaying that owner pins its checked value and surviving sites. Rejected: a two-owner chain (it excludes owners with several sites).
            let erased_owner = parts.iter().enumerate().any(|(i, part)| match part {
                SitePart::Role(b'd') => {
                    i != 0
                        && !matches!(
                            parts.get(i..),
                            Some(
                                [SitePart::Role(b'd'), SitePart::BindingKey(..), SitePart::Role(b'v')]
                                    | [
                                        SitePart::Role(b'd'),
                                        SitePart::BindingKey(..),
                                        SitePart::Role(b'v'),
                                        SitePart::Role(b'W' | b'E'),
                                        SitePart::Role(b'i'),
                                    ]
                            )
                        )
                }
                // DECISION(2026-12-29): Pin a named annotation and its text-keyed record fields through the owner's checked type and value. Why: that replay sees every field and surviving site. Rejected: admitting projected annotations (a projection can discard changed dependencies).
                SitePart::Role(b't') => {
                    let owned = matches!(
                        parts.as_slice(),
                        [
                            SitePart::Role(b'd'),
                            SitePart::BindingKey(..),
                            SitePart::Role(b't'),
                            fields @ ..,
                            SitePart::Role(b'W'),
                            SitePart::Role(b'i'),
                        ] if {
                            let (fields, remainder) = fields.as_chunks::<3>();
                            remainder.is_empty() && fields.iter().all(|field| matches!(
                                field,
                                [SitePart::Role(b'W'), SitePart::Role(b'f'), SitePart::Key(key)]
                                    if matches!(key.get(), Some(Symbol::Text(_)))
                            ))
                        }
                    );
                    !owned
                }
                SitePart::Role(b'R' | b'f' | b'v' | b'W' | b'E' | b'i' | b'L' | b'b' | b'r' | b'p' | b'I' | b's') => false,
                SitePart::Role(_) => true,
                _ => false,
            });
            local_key || erased_owner || (root_field && !simple_root_field)
        }) {
            self.inputs.path_dependent_sites.insert(id);
        }
        let named_chain = site.path.get().and_then(|parts| {
            (parts.len() >= 9 && parts.len() % 3 == 0)
                .then_some(parts)?
                .as_chunks::<3>()
                .0
                .iter()
                .enumerate()
                .map(|(i, chunk)| match chunk {
                    [
                        SitePart::Role(b'd'),
                        SitePart::BindingKey(key, _),
                        SitePart::Role(b'v'),
                    ] if matches!(key.get(), Some(Symbol::Text(_))) => Some(Some(key.clone())),
                    // DECISION(2026-12-28): Let a nested named owner pin one text-keyed record field. Why: replaying that owner checks its full record value. Rejected: trusting the field path alone (it can erase a changed owner).
                    [
                        SitePart::Role(b'R'),
                        SitePart::Role(b'f'),
                        SitePart::Key(key) | SitePart::ComputedKey(key, _),
                    ] if i > 1 && matches!(key.get(), Some(Symbol::Text(_))) => Some(None),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                .map(|chain| chain.into_iter().flatten().collect::<Vec<_>>())
        });
        if let Some(chain) = named_chain {
            self.inputs.named_chains.insert(id, chain.len());
            for key in chain {
                let owner = Rc::as_ptr(&key) as usize;
                self.inputs
                    .candidate_owners
                    .entry(owner)
                    .or_insert_with(|| (key.clone(), Vec::new()))
                    .1
                    .push(id);
            }
        } else if !matches!(site.origin, Origin::Profile)
            && let Some(
                [
                    SitePart::Role(b'd'),
                    SitePart::BindingKey(key, _),
                    SitePart::Role(b'v' | b't'),
                    ..,
                ],
            ) = site.path.get().map(Vec::as_slice)
            && matches!(key.get(), Some(Symbol::Text(_)))
        {
            let owner = Rc::as_ptr(key) as usize;
            self.inputs
                .candidate_owners
                .entry(owner)
                .or_insert_with(|| (key.clone(), Vec::new()))
                .1
                .push(id);
        }
        let value = self.kernel.apply(local, id, 0)?;
        Ok(*site.slot.get_or_init(|| value))
    }

    pub(super) fn identity(&mut self, key: &Identity, env: &mut Env, depth: usize) -> Result<Id> {
        let sym = self.kernel.key_profile()?.sym;
        match key {
            Identity::Local(site) => self.local_symbol(site),
            Identity::Text(name) => self.kernel.text_key(name),
            Identity::Computed(expr) => Ok(self.term(expr, env, Some(sym), depth)?.value),
        }
    }

    pub(super) fn key(&mut self, key: &Key, env: &mut Env, depth: usize) -> Result<Symbol> {
        self.key_with_open(key, env, depth, false)
    }

    pub(super) fn key_with_open(
        &mut self,
        key: &Key,
        env: &mut Env,
        depth: usize,
        open: bool,
    ) -> Result<Symbol> {
        let symbol = if let Identity::Text(name) = &key.name {
            Symbol::Text(name.clone())
        } else {
            let value = self.identity(&key.name, env, depth)?;
            match self.resolved_symbol(env, value)? {
                Some(symbol) => symbol,
                // shortcut: one rigid symbol binder can name an open field; add computed open keys with conversion evidence.
                None if open
                    && matches!(&key.name, Identity::Computed(expr) if matches!(expr.kind, Form::Var(_)))
                    && matches!(self.kernel.get(value), Node::Var)
                    && env.known_binders().any(|item| item.value == value) =>
                {
                    Symbol::Open(value)
                }
                None => {
                    return Err(Diagnostic::new(
                        key.span.clone(),
                        "key must reduce to a concrete symbol",
                    ));
                }
            }
        };
        if key.resolved.get().is_none() {
            let _ = key.resolved.set(symbol.clone());
        }
        Ok(symbol)
    }

    pub(super) fn lexical(&mut self, key: &Key, env: &mut Env, depth: usize) -> Result<Item> {
        let name = self.key(key, env, depth)?;
        let item = env
            .names
            .get(&name)
            .copied()
            .ok_or_else(|| Diagnostic::new(key.span.clone(), format!("unbound name {name}")))?;
        if let Some(trace) = &env.usage {
            trace.reference(key, &name, item);
        }
        Ok(item)
    }

    pub(super) fn binder(
        &mut self,
        name: &Option<Key>,
        env: &mut Env,
        depth: usize,
    ) -> Result<Option<Symbol>> {
        name.as_ref()
            .map(|key| self.key(key, env, depth))
            .transpose()
    }

    pub(super) fn pattern_names(
        &mut self,
        names: &[PatternBinder],
        env: &mut Env,
        depth: usize,
    ) -> Result<Vec<Option<Symbol>>> {
        names
            .iter()
            .map(|name| self.binder(&name.name, env, depth))
            .collect()
    }

    pub(super) fn resolved_symbol(&mut self, env: &Env, value: Id) -> Result<Option<Symbol>> {
        Ok(self
            .kernel
            .symbol(value)?
            .or_else(|| env.key_refinements.get(&value).cloned()))
    }

    pub(super) fn wrapper(&mut self, ty: Id) -> Result<Option<(Id, [Id; 2])>> {
        let (head, args) = self.kernel.spine(ty)?;
        let [key, payload] = args.as_slice() else {
            return Ok(None);
        };
        Ok(wrapper_level(self.kernel, head, *payload)?.map(|_| (head, [*key, *payload])))
    }

    pub(super) fn payload(&mut self, value: Item) -> Result<Item> {
        let Some((_, [_, row])) = self.wrapper(value.ty)? else {
            return Ok(value);
        };
        let family = self.instance(value)?;
        let var = self.kernel.put(Node::Var)?;
        let branch = self.kernel.put(Node::Lam { var, body: var })?;
        self.finish_match(&family, None, row, alloc::vec![branch], false)
    }
}

// Compare the unapplied declaration. A different family may happen to
// take the same field at one particular payload type.
pub(super) fn wrapper_level(k: &mut Kernel, head: Id, payload: Id) -> Result<Option<Id>> {
    if !matches!(k.get(payload), Node::Row(_)) {
        return Ok(None);
    }
    let Node::Family(family) = k.get(head) else {
        return Ok(None);
    };
    let Node::Pi { domain, result, .. } = *k.get(family.head_type) else {
        return Ok(None);
    };
    if !k.is_symbol_type(domain) {
        return Ok(None);
    }
    let Node::Pi { domain: sort, .. } = *k.get(result) else {
        return Ok(None);
    };
    let Node::Sort(level) = *k.get(sort) else {
        return Ok(None);
    };
    let expected = k.record_wrapper(sort)?;
    Ok(k.equal(head, expected, 0)?.then_some(level))
}
