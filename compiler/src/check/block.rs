// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

pub(super) type Eliminations = Vec<(cases::Instance, cases::Coverage, cases::Pattern)>;

impl Checker<'_> {
    pub(super) fn block(
        &mut self,
        e: &Expr,
        env: &Env,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Item> {
        let Form::Block(bindings, result) = &e.kind else {
            unreachable!()
        };
        let mut scope = env.clone();
        let pending = self.block_bindings(bindings, &mut scope, d, None)?;
        let tail = match result {
            Some(last) => self.term(last, &mut scope, expected, d),
            None => Ok(Item {
                value: UNIT,
                ty: UNIT_TYPE,
            }),
        }?;
        self.close_block(e, tail, &pending)
    }

    pub(super) fn close_block(
        &mut self,
        e: &Expr,
        mut tail: Item,
        pending: &Eliminations,
    ) -> Result<Item> {
        for (family, coverage, pattern) in pending.iter().rev() {
            self.closed_result(tail.ty, pattern, e)?;
            tail = self.covered_result(
                family,
                coverage,
                tail.ty,
                None,
                false,
                alloc::vec![(pattern.clone(), tail.value)],
            )?;
        }
        Ok(tail)
    }

    pub(super) fn block_bindings<'a>(
        &mut self,
        bindings: &'a [Binding],
        scope: &mut Env,
        d: usize,
        mut call: Option<&mut inference::Call<'a>>,
    ) -> Result<Eliminations> {
        let mut defined = alloc::collections::BTreeSet::new();
        let mut pending = Vec::new();
        let base = scope.defaults.len();
        let registering = bindings.iter().any(|b| matches!(b, Binding::Register(..)));
        let mut bodies = BTreeMap::new();
        let mut initializer =
            |c: &mut Self, scope: &mut Env, expr: &'a Expr, ty, name: Option<&Symbol>| {
                if let (Some(call), Some(ty), Form::Var(_)) = (call.as_deref_mut(), ty, &expr.kind)
                {
                    call.checked_name(c, expr, scope, ty, d)
                } else {
                    c.named_term(expr, scope, ty, d, name)
                }
            };
        for binding in bindings {
            match binding {
                Binding::Register(span, ty, expr) => {
                    let ty = self.type_of(ty, scope, d)?.0;
                    let item = initializer(self, scope, expr, Some(ty), None)?;
                    self.register(scope, base, item, span)?;
                    self.publish(scope, &bodies, item)
                        .map_err(|err| err.at(span))?;
                }
                Binding::Define(name, ann, expr) => {
                    let symbol = self.binder(name, scope, d)?;
                    let ty = ann
                        .as_ref()
                        .map(|a| self.type_of(a, scope, d).map(|(t, _)| t))
                        .transpose()?;
                    let item = if registering
                        && scope.usage.is_none()
                        && name.is_some()
                        // DECISION(2026-12-28): Publish through outer type ascriptions. Why: they preserve the function value and its ownership trace.
                        && {
                            let mut value = expr;
                            while let Form::Ascribe(inner, _) = &value.kind {
                                value = inner;
                            }
                            matches!(value.kind, Form::Lambda(..))
                        } {
                        let candidate = ownership::Body::record(scope, expr);
                        let item = initializer(self, scope, expr, ty, symbol.as_ref());
                        scope.usage = None;
                        let item = item?;
                        bodies.insert(item.value, candidate);
                        item
                    } else {
                        initializer(self, scope, expr, ty, symbol.as_ref())?
                    };
                    if name.is_some()
                        && let Form::Local(site) = &expr.kind
                        && site.path.get().is_some_and(|parts| {
                            matches!(parts.as_slice(),
                                [SitePart::Role(b'd'), SitePart::BindingKey(key, _), SitePart::Role(b'v')]
                                if matches!(key.get(), Some(Symbol::Text(_))))
                        })
                        && let Some(Symbol::Local(id)) = self.kernel.symbol(item.value)?
                    {
                        self.inputs.direct_sites.insert(id);
                    }
                    if let Some(name) = name.as_ref()
                        && let Some((_, sites)) = self
                            .inputs
                            .candidate_owners
                            .get(&(Rc::as_ptr(&name.resolved) as usize))
                    {
                        for &id in sites {
                            self.inputs.owner_items.entry(id).or_default().push(item);
                        }
                    }
                    if let (Some(key), Some(name)) = (symbol, name) {
                        define(scope, &mut defined, &key, item, &name.span)?;
                        if let Some(trace) = &mut scope.usage {
                            trace.bind(&key, name);
                        }
                    }
                }
                Binding::Destructure(key, binders, expr) => {
                    let input = self.term(expr, scope, None, d)?;
                    let family = self.instance(input).map_err(|err| err.at(&expr.span))?;
                    let name = self.key(key, scope, d)?;
                    let def = self.kernel.family(family.head)?;
                    let index = def.index(&name).map_err(|err| err.at(&key.span))?;
                    if let Some(trace) = &scope.usage {
                        trace.label(key, &name);
                    }
                    let coverage = self.coverage(&family, expr, cases::Patterns::Binding(index))?;
                    let names = self.pattern_names(binders, scope, d)?;
                    let pattern = coverage.bind(
                        self,
                        index,
                        binders,
                        &names,
                        scope,
                        &mut defined,
                        expr,
                        d,
                    )?;
                    scope.trace_pattern(binders, names);
                    self.refine_arm(&family, &pattern, scope, &mut [])?;
                    pending.push((family, coverage, pattern));
                }
                Binding::Open(keys, expr) => {
                    let obj = self.term(expr, scope, None, d)?;
                    let obj = self.payload(obj).map_err(|err| err.at(&expr.span))?;
                    let mut selections = Vec::new();
                    if let Some(keys) = keys {
                        for (key, target, annotation) in keys {
                            let name = self.key(key, scope, d)?;
                            let local = match target {
                                Target::Discard => None,
                                Target::Named(key) => Some((self.key(key, scope, d)?, &key.span)),
                                Target::Same => Some((text_binding(&name, &key.span)?, &key.span)),
                            };
                            selections.push((name, &key.span, local, annotation.as_ref()));
                        }
                    }
                    let Node::Row(row) = self.kernel.get(obj.ty) else {
                        return Err(Diagnostic::new(
                            expr.span.clone(),
                            "expected a record to open",
                        ));
                    };
                    if keys.is_none() {
                        for field in row {
                            let name = text_binding(&field.name, &expr.span)?;
                            selections.push((
                                field.name.clone(),
                                &expr.span,
                                Some((name, &expr.span)),
                                None,
                            ));
                        }
                    }
                    // Resolve every selector before introducing the first name.
                    // A discard checks membership without projecting a value.
                    for (key, span, _, _) in &selections {
                        if !scope_contains(row, key) {
                            return Err(Diagnostic::new(
                                (*span).clone(),
                                format!("unknown field {key}"),
                            ));
                        }
                    }
                    let mut opened = Vec::new();
                    for (key, span, target, annotation) in selections {
                        if target.is_none() && annotation.is_none() {
                            continue;
                        }
                        let field = self.field(obj, &key).map_err(|err| err.at(span))?;
                        if let Some(annotation) = annotation {
                            let ty = self.type_of(annotation, scope, d)?.0;
                            if !self.kernel.equal(ty, field.ty, 0)? {
                                return Err(Diagnostic::new(
                                    annotation.span.clone(),
                                    "field binder annotation does not match record field",
                                ));
                            }
                        }
                        let Some((name, at)) = target else { continue };
                        define(scope, &mut defined, &name, field, at)?;
                        if scope.usage.is_some() {
                            opened.push((key, name, field.ty));
                        }
                    }
                    if let Some(trace) = &mut scope.usage {
                        trace.open(expr, opened);
                    }
                }
            }
        }
        Ok(pending)
    }
}

fn text_binding(key: &Symbol, span: &core::ops::Range<usize>) -> Result<Symbol> {
    match key {
        Symbol::Text(_) => Ok(key.clone()),
        _ => Err(Diagnostic::new(
            span.clone(),
            "nontext field needs an explicit local name",
        )),
    }
}
