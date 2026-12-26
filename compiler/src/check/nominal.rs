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
        if !matches!(site.origin, Origin::Profile)
            && let Some(
                [
                    SitePart::Role(b'd'),
                    SitePart::BindingKey(key, _),
                    SitePart::Role(b'v'),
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
