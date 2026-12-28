// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::{boxed::Box, collections::BTreeSet};

pub(super) struct Header {
    pub(super) binders: Vec<(Id, Id)>,
    pub(super) self_var: Id,
    pub(super) level: Id,
}

impl Header {
    pub(super) fn finish(
        &self,
        k: &mut Kernel,
        head_type: Id,
        prefix: usize,
        mut constructors: Vec<(Symbol, Id)>,
    ) -> Result<Id> {
        let mut locals = Vec::new();
        for (key, signature) in &mut constructors {
            *signature = k.products(&self.binders[..prefix], *signature)?;
            if let Symbol::Local(id) = key {
                locals.push(*id);
            }
        }
        constructors.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let mut family = FamilyDef {
            expansion: None,
            head_type,
            self_var: self.self_var,
            parameters: prefix,
            constructors,
            local_order: Box::default(),
        };
        let start = family.constructors.len() - locals.len();
        debug_assert!(
            family.constructors[start..]
                .iter()
                .all(|(key, _)| matches!(key, Symbol::Local(_)))
        );
        family.local_order = locals
            .into_iter()
            .map(|id| family.index(&Symbol::Local(id)))
            .collect::<Result<_>>()?;
        let value = k.put(Node::Family(Box::new(family)))?;
        // DECISION(2026-12-29): Admit the exact record wrapper at inferred levels. Why: hand-written copies must match the &@ expansion. Rejected: extending this to all nonrecursive families (outside this profile).
        if !k.finite_level(self.level)? {
            let wrapper = if let Node::Pi { domain, result, .. } = *k.get(head_type)
                && k.is_symbol_type(domain)
                && let Node::Pi { domain: sort, .. } = *k.get(result)
                && matches!(k.get(sort), Node::Sort(_))
            {
                let expected = k.record_wrapper(sort)?;
                k.equal(value, expected, 0)?
            } else {
                false
            };
            if !wrapper {
                return Err(Diagnostic::unsupported(
                    "a declared family result level cannot retain an inferred bound",
                ));
            }
        }
        Ok(value)
    }

    // All constructor results and all recursive occurrences take part in
    // computing the same longest prefix of unchanged arguments.
    fn occurrence(&self, k: &mut Kernel, ty: Id, prefix: &mut usize) -> Result<()> {
        let (head, args) = k.spine(ty)?;
        if head != self.self_var || args.len() != self.binders.len() {
            return Err(Diagnostic::new(0..0, "expected the fully applied family"));
        }
        for (i, &arg) in args.iter().enumerate() {
            if k.mentions(arg, self.self_var)? {
                return Err(Diagnostic::new(
                    0..0,
                    "family appears inside its own arguments",
                ));
            }
            if i < *prefix && !k.equal(arg, self.binders[i].0, 0)? {
                *prefix = i;
            }
        }
        Ok(())
    }

    fn positive(&self, k: &mut Kernel, ty: Id, prefix: &mut usize, depth: usize) -> Result<()> {
        k.step(depth)?;
        if !k.mentions(ty, self.self_var)? {
            return Ok(());
        }
        match k.get(ty).clone() {
            Node::Pi { domain, result, .. } => {
                if k.mentions(domain, self.self_var)? {
                    return Err(Diagnostic::new(
                        0..0,
                        "recursive occurrence in a function domain",
                    ));
                }
                self.positive(k, result, prefix, depth + 1)
            }
            Node::Row(row) => {
                for field in row {
                    self.positive(k, field.ty, prefix, depth + 1)?;
                }
                Ok(())
            }
            _ => self.occurrence(k, ty, prefix),
        }
    }

    pub(super) fn inspect(&self, k: &mut Kernel, mut sig: Id, prefix: &mut usize) -> Result<()> {
        while let Node::Pi { domain, result, .. } = *k.get(sig) {
            self.positive(k, domain, prefix, 0)?;
            sig = result;
        }
        self.occurrence(k, sig, prefix)
    }
}

// Close the checked declaration before any caller can specialize it. The
// extra parameters precede the existing telescope, including a brand if
// present. The caller sees the original kind after supplying that prefix.
fn close_family(k: &mut Kernel, head: Id, env: &Env) -> Result<Id> {
    let mut needed: BTreeSet<_> = k.free_variables(head)?.iter().copied().collect();
    if needed.is_empty() {
        return Ok(head);
    }

    // A binder's type can only mention earlier binders. Walking backwards
    // finds its dependencies even when their names have since been shadowed.
    let mut captures = Vec::new();
    for &item in env.known_binders().rev() {
        k.step(0)?;
        if needed.remove(&item.value) {
            needed.extend(k.free_variables(item.ty)?);
            captures.push(item);
            if needed.is_empty() {
                break;
            }
        }
    }
    if !needed.is_empty() {
        return Err(Diagnostic::new(
            0..0,
            "a local family refers to an unfinished definition",
        ));
    }

    let mut map = BTreeMap::new();
    let mut binders = Vec::new();
    let mut arguments = Vec::new();
    let mut def = k.family(head)?.clone();
    let fresh = k.put(Node::Var)?;
    let mut instance = fresh;
    for Item { value, ty } in captures.into_iter().rev() {
        let domain = k.rewrite(ty, &map, 0)?;
        let var = k.put(Node::Var)?;
        binders.push((var, domain));
        arguments.push(value);
        map.insert(value, var);
        instance = k.apply(instance, var, 0)?;
    }
    let ty = k.rewrite(def.head_type, &map, 0)?;
    def.head_type = k.products(&binders, ty)?;
    def.parameters += binders.len();
    // Replace self at both the result and every positive child, including
    // children reached through a function or a record.
    map.insert(def.self_var, instance);
    def.self_var = fresh;
    for (_, sig) in &mut def.constructors {
        let body = k.rewrite(*sig, &map, 0)?;
        *sig = k.products(&binders, body)?;
    }
    let closed = k.put(Node::Family(Box::new(def)))?;
    k.specialize(closed, &arguments, 0)
}

impl Checker<'_> {
    pub(super) fn inductive(
        &mut self,
        name: Option<&Symbol>,
        mut e: &Expr,
        env: &Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        let mut scope = env.clone();
        let mut binders = Vec::new();
        let mut names = Vec::new();
        let mut annotations = Vec::new();
        let mut sort = expected.unwrap_or(TYPE);
        let mut current_depth = depth;
        // DECISION(2026-12-28): Join directly nested family binders before checking constructors. Why: grouped and curried headers must introduce one self-reference.
        loop {
            match &e.kind {
                Form::Lambda(parameters, result, body) => {
                    for (param, domain) in parameters {
                        let (ty, level) = self.type_of(domain, &mut scope, current_depth)?;
                        let var = scope.fresh_binder(self.kernel, ty, Some(level))?;
                        let name = self.binder(param, &mut scope, current_depth)?;
                        if let Some(key) = &name {
                            scope.names.insert(key.clone(), Item { value: var, ty });
                        }
                        names.push(name);
                        binders.push((var, ty));
                    }
                    sort = self.type_of(result, &mut scope, current_depth)?.0;
                    if !matches!(body.kind, Form::Enum(..)) {
                        annotations.push((sort, binders.len(), result.span.clone()));
                        self.source_step(current_depth)?;
                        current_depth += 1;
                    }
                    e = body;
                }
                Form::Ascribe(inner, annotation) => {
                    let written = self.type_of(annotation, &mut scope, current_depth)?.0;
                    annotations.push((written, binders.len(), annotation.span.clone()));
                    if !matches!(inner.kind, Form::Enum(..)) {
                        self.source_step(current_depth)?;
                        current_depth += 1;
                    }
                    e = inner;
                }
                Form::Enum(..) => break,
                _ => unreachable!(),
            }
        }
        for (written, after, span) in annotations {
            let expanded = self.kernel.products(&binders[after..], sort)?;
            if !self.kernel.equal(written, expanded, 0)? {
                return Err(Diagnostic::new(
                    span,
                    "family type does not match its annotation",
                ));
            }
        }
        let Form::Enum(identity, signatures) = &e.kind else {
            unreachable!()
        };
        let Node::Sort(level) = *self.kernel.get(sort) else {
            return Err(Diagnostic::new(
                e.span.clone(),
                "family result must be a universe",
            ));
        };
        let public_type = self.kernel.products(&binders, sort)?;
        let self_var = self.kernel.put(Node::Var)?;
        // A nominal declaration is a structural family partially applied to
        // its key. Inside each signature self takes the bound key instead.
        let (brand, head_type, public_self) = if let Some(identity) = identity {
            let key = self.identity(identity, &mut scope, current_depth)?;
            // Bind through the last parameter needed to compute the key.
            // A fixed key leaves the ordinary partial application intact.
            let mut needed = 0;
            for (i, &(var, _)) in binders.iter().enumerate() {
                if self.kernel.mentions(key, var)? {
                    needed = i + 1;
                }
            }
            let sym = self.kernel.key_profile()?.sym;
            let var = scope.fresh_binder(self.kernel, sym, Some(ZERO))?;
            binders.insert(0, (var, sym));
            names.insert(0, None);
            let ty = self.kernel.put(Node::Pi {
                var,
                domain: sym,
                result: public_type,
            })?;
            (
                Some((key, needed)),
                ty,
                self.kernel.apply(self_var, var, 0)?,
            )
        } else {
            (None, public_type, self_var)
        };
        let header = Header {
            binders,
            self_var,
            level,
        };
        let mut keys = BTreeSet::new();
        let mut labels = Vec::with_capacity(signatures.len());
        for (key, _) in signatures {
            let label = self.key(key, &mut scope, current_depth)?;
            if !keys.insert(label.clone()) {
                return Err(Diagnostic::new(
                    key.span.clone(),
                    "duplicate constructor key",
                ));
            }
            labels.push(label);
        }
        // The self binder is outside the header parameters. A parameter
        // with the same name shadows it throughout the signatures.
        if let Some(key) = name
            && !names.iter().flatten().any(|param| param == key)
        {
            scope.binders.push(Binder::Checked(
                Item {
                    value: self_var,
                    ty: head_type,
                },
                None,
            ));
            scope.names.insert(
                key.clone(),
                Item {
                    value: public_self,
                    ty: public_type,
                },
            );
        }

        let mut prefix = header.binders.len();
        let mut constructors = Vec::with_capacity(signatures.len());
        for (key, (_, source)) in labels.into_iter().zip(signatures) {
            let sig = self.signature(source, &scope, &header, true, current_depth)?;
            header
                .inspect(self.kernel, sig, &mut prefix)
                .map_err(|e| Diagnostic {
                    span: source.span.clone(),
                    ..e
                })?;
            constructors.push((key, sig));
        }

        // The first uniform slot is the brand itself. A changing index
        // cannot supply a single brand for the whole recursive family.
        if let Some((_, needed)) = brand
            && needed >= prefix
        {
            return Err(Diagnostic::unsupported(
                "a nominal family key depends on an index",
            ));
        }

        // Re-read the original signatures with the index names unavailable.
        // Removing a binding here must never reveal a same-named outer value.
        if prefix < header.binders.len() {
            for (i, &(var, _)) in header.binders.iter().enumerate().skip(prefix) {
                if self.kernel.mentions(level, var)? {
                    return Err(Diagnostic::new(
                        e.span.clone(),
                        "family level depends on an index",
                    ));
                }
                if let Some(key) = &names[i]
                    && scope.names.get(key).is_some_and(|entry| entry.value == var)
                {
                    scope.names.remove(key);
                }
            }
            for ((_, signature), (_, source)) in constructors.iter_mut().zip(signatures) {
                let sig = self.signature(source, &scope, &header, false, current_depth)?;
                let mut checked = prefix;
                header
                    .inspect(self.kernel, sig, &mut checked)
                    .map_err(|e| Diagnostic {
                        span: source.span.clone(),
                        ..e
                    })?;
                if checked != prefix || !self.kernel.equal(*signature, sig, 0)? {
                    return Err(Diagnostic::new(
                        source.span.clone(),
                        "constructor changes after removing indices",
                    ));
                }
                *signature = sig;
            }
        }
        let value = header
            .finish(self.kernel, head_type, prefix, constructors)
            .map_err(|error| error.at(&e.span))?;
        let value = close_family(self.kernel, value, env)?;
        let value = match brand {
            Some((key, needed)) => {
                let params = &header.binders[1..1 + needed];
                let mut body = self.kernel.apply(value, key, 0)?;
                for &(var, _) in params {
                    body = self.kernel.apply(body, var, 0)?;
                }
                self.kernel.lambdas(params, body)?
            }
            None => value,
        };
        Ok(Item {
            value,
            ty: public_type,
        })
    }

    // A parameterized brand expands to a lambda whose body forwards
    // its parameters to the family after the brand. Qualify the same
    // application under the binders, retaining their public order.
    pub(super) fn qualified_constructor(
        &mut self,
        mut obj: Item,
        key: &Symbol,
    ) -> Result<Option<Item>> {
        let k = &mut *self.kernel;
        let mut params = Vec::new();
        while let Node::Lam { var, body } = *k.get(obj.value) {
            k.step(0)?;
            let Node::Pi {
                var: formal,
                domain,
                result,
            } = *k.get(obj.ty)
            else {
                return Ok(None);
            };
            params.push((var, domain));
            obj.value = body;
            obj.ty = if formal == var {
                result
            } else {
                k.replace(result, formal, var, 0)?
            };
        }
        let (head, args) = k.spine(obj.value)?;
        let Node::Family(def) = k.get(head) else {
            return Ok(None);
        };
        if k.is_symbol_type(head) {
            return Err(Diagnostic::new(0..0, "symbol constructors are private"));
        }
        if params.len() > args.len()
            || params
                .iter()
                .rev()
                .zip(args.iter().rev())
                .any(|((var, _), arg)| var != arg)
        {
            return Ok(None);
        }
        let index = def.index(key)?;
        let ctor = k.constructor(head, index, &args)?;
        Ok(Some(Item {
            value: k.lambdas(&params, ctor.value)?,
            ty: k.products(&params, ctor.ty)?,
        }))
    }

    fn signature(
        &mut self,
        mut expr: &Expr,
        env: &Env,
        header: &Header,
        implicit: bool,
        depth: usize,
    ) -> Result<Id> {
        let mut scope = env.clone();
        let mut fields = Vec::new();
        while let Form::Pi(name, domain, result) = &expr.kind {
            let (ty, level) = self.type_of(domain, &mut scope, depth)?;
            if !self.kernel.fits(level, header.level, 0)? {
                return Err(Diagnostic::new(
                    domain.span.clone(),
                    "stored field exceeds the family universe",
                ));
            }
            let var = scope.fresh_binder(self.kernel, ty, Some(level))?;
            if let Some(key) = self.binder(name, &mut scope, depth)? {
                scope.names.insert(key, Item { value: var, ty });
            }
            fields.push((var, ty));
            expr = result;
        }
        let result = if matches!(expr.kind, Form::ImplicitResult) {
            if !implicit {
                return Err(Diagnostic::new(
                    expr.span.clone(),
                    "an indexed constructor needs an explicit result",
                ));
            }
            let mut instance = header.self_var;
            for &(var, _) in &header.binders {
                instance = self.kernel.apply(instance, var, 0)?;
            }
            instance
        } else {
            let (result, level) = self.type_of(expr, &mut scope, depth)?;
            if !self.kernel.fits(level, header.level, 0)? {
                return Err(Diagnostic::new(
                    expr.span.clone(),
                    "constructor exceeds the family universe",
                ));
            }
            result
        };
        self.kernel.products(&fields, result)
    }
}
