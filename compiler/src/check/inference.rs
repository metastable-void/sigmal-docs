// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod arms;

use super::*;
use alloc::collections::BTreeSet;
pub(super) use arms::{ArmResults, Outcome};

// Each temporary stands for one argument. Even an erased argument must
// check before a call can leave the elaborator.
#[derive(Clone, Copy)]
struct Pending<'a> {
    var: Id,
    domain: Id,
    source: &'a Expr,
    supplied: Option<Item>,
    scope: usize,
    depth: usize,
    outcome: Outcome,
}

#[derive(Default)]
pub(super) struct Call<'a> {
    pending: Vec<Pending<'a>>,
    // The carrier of a delayed field is inferred, never defaulted on its own.
    carriers: BTreeMap<Id, Id>,
    // A later field may occur in a known family before its value is available.
    slots: BTreeMap<Id, Id>,
    declared: BTreeSet<Id>,
    solved: BTreeMap<Id, Id>,
    comparing: Vec<Id>,
    scopes: Vec<Env>,
    // Pattern binders visible to only some of the pending arguments.
    private: BTreeSet<Id>,
    matches: BTreeMap<Id, cases::DeferredMatch>,
    blocks: BTreeMap<Id, (block::Eliminations, Option<Id>)>,
}

pub(super) fn has_hole(mut e: &Expr) -> bool {
    while let Form::Apply(f, x) = &e.kind {
        if matches!(x.kind, Form::Hole) {
            return true;
        }
        e = f;
    }
    false
}

fn block_tail(mut expr: &Expr) -> &Form {
    while let Form::Block(_, Some(tail)) = &expr.kind {
        expr = tail;
    }
    &expr.kind
}

pub(super) fn field_call(expr: &Expr) -> bool {
    matches!(block_tail(expr), Form::Apply(..))
}

// A numeral can be read directly once its type is known. These forms can
// also use the values and types of earlier fields in their saved scope.
fn needs_scope(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        Form::Record(_) | Form::Block(..) | Form::Match(..) | Form::Project(..) | Form::Apply(..)
    )
}

impl Checker<'_> {
    // Labels and independent initializers have already checked. Keep the
    // source scope distinct from the substitution for the expected row.
    pub(super) fn finish_fields(
        &mut self,
        ordered: &[(&Field, &Expr)],
        unavailable: &BTreeMap<Id, Id>,
        checked: &mut BTreeMap<Id, Item>,
        mut values: BTreeMap<Id, Id>,
        env: &Env,
        d: usize,
    ) -> Result<()> {
        let mut call = Call::default();
        let mut scope = env.clone();
        let mut carriers = BTreeMap::new();
        let mut deferred = Vec::new();
        let mut row = ordered
            .iter()
            .map(|(f, _)| Item {
                value: f.var,
                ty: f.ty,
            })
            .collect();
        for &(field, expr) in ordered {
            if let Some(&item) = checked.get(&field.var) {
                bind_initializer(&mut scope, &field.name, item, expr);
                // A symbol used in a computed label still owes a type check.
                if values.insert(field.var, item.value).is_none() {
                    deferred.push((field, expr));
                }
                continue;
            }
            let mut local = scope.clone();
            let mut tail = expr;
            let mut depth = d;
            let start = call.pending.len();
            let mut blocks = Vec::new();
            while let Form::Block(bindings, Some(result)) = &tail.kind {
                self.source_step(depth)?;
                depth += 1;
                blocks.extend(self.block_bindings(bindings, &mut local, depth, Some(&mut call))?);
                tail = result;
            }
            let mut item = if matches!(tail.kind, Form::Apply(..)) {
                call.collect(self, tail, &mut local, depth + 1, None, None)?
                    .finish(self.kernel)?
            } else {
                let want = self.kernel.rewrite(field.ty, &values, 0)?;
                let mut ready = !call.open(self.kernel, want)?;
                for (later, _) in ordered {
                    if !values.contains_key(&later.var) && self.kernel.mentions(want, later.var)? {
                        ready = false;
                        break;
                    }
                }
                if ready && matches!(tail.kind, Form::Var(_)) {
                    let item = self.term(tail, &mut local, None, depth)?;
                    self.local_at(&local, item, Some(want))?
                } else if ready && !call.pending.is_empty() && needs_scope(tail) {
                    let value = call.delay(self.kernel, tail, want, None, depth)?;
                    Item { value, ty: want }
                } else if ready {
                    self.term(tail, &mut local, Some(want), depth)?
                } else if matches!(tail.kind, Form::Number(_)) || needs_scope(tail) {
                    // A later use can determine the expected type before
                    // the expression supplying that type can reduce.
                    let ty = if let Some(&ty) = carriers.get(&field.ty) {
                        ty
                    } else {
                        let kind = candidate_type(self.kernel, env, field.ty, &mut row, 0)?
                            .ok_or_else(|| {
                                Diagnostic::unsupported(
                                    "cannot determine the universe of a delayed field",
                                )
                            })?;
                        let ty = self.kernel.put(Node::Var)?;
                        call.carriers.insert(ty, kind);
                        carriers.insert(field.ty, ty);
                        ty
                    };
                    let value = call.delay(self.kernel, tail, ty, None, depth)?;
                    Item { value, ty }
                } else {
                    let item = self.term(tail, &mut local, None, depth)?;
                    if matches!(tail.kind, Form::Var(_))
                        && self.carried_path(&local, item.value)?.is_some()
                    {
                        // A later initializer determines whether this name
                        // needs its original value or the arm's binder.
                        let ty = call.field_domain(self.kernel, want, unavailable)?;
                        let value = call.delay(self.kernel, tail, ty, Some(item), depth)?;
                        Item { value, ty }
                    } else {
                        item
                    }
                }
            };
            if local.binders.len() > scope.binders.len() && call.pending.len() > start {
                // A default can still insert a pattern variable into the tail.
                // Keep the value private until we can close the whole match.
                let exposed = if call.hole(item.value).is_some()
                    && self.close_block(expr, item, &blocks)?.value == item.value
                {
                    Some(item.value)
                } else {
                    None
                };
                let value = call.delay(self.kernel, expr, item.ty, Some(item), d)?;
                call.blocks.insert(value, (blocks, exposed));
                item.value = value;
            } else {
                item = self.close_block(expr, item, &blocks)?;
            }
            if call.hole(item.ty).is_some() {
                // Use the declared family for coverage, but keep the subject
                // neutral until its actual type agrees with the declaration.
                let want = self.kernel.rewrite(field.ty, &values, 0)?;
                let (head, _) = self.kernel.spine(want)?;
                if matches!(self.kernel.get(head), Node::Family(_) | Node::Row(_)) {
                    let ty = call.field_domain(self.kernel, want, unavailable)?;
                    call.declared.insert(item.ty);
                    let value = call.delay(self.kernel, expr, ty, Some(item), d)?;
                    item = Item { value, ty };
                }
            }
            if call.pending.len() > start {
                // Keep names only for expressions we still have to check.
                if !call.pending[start..]
                    .iter()
                    .any(|p| p.supplied.is_none() && needs_scope(p.source))
                {
                    local.names.clear();
                }
                call.scopes.push(local);
            }
            bind_initializer(&mut scope, &field.name, item, expr);
            values.insert(field.var, item.value);
            checked.insert(field.var, item);
            deferred.push((field, expr));
        }
        // Connect each temporary to the actual initializer. Compound terms
        // can still contain argument holes, so wait for their substitution.
        for &(field, expr) in &deferred {
            if let Some(&slot) = call.slots.get(&field.var) {
                let item = checked[&field.var];
                let value =
                    if call.hole(item.value).is_some() || !call.open(self.kernel, item.value)? {
                        item.value
                    } else {
                        call.delay(self.kernel, expr, item.ty, Some(item), d)?
                    };
                call.bind(slot, value);
            }
        }
        call.slots.clear();
        for kind in call.carriers.values_mut() {
            *kind = self.kernel.rewrite(*kind, &values, 0)?;
        }
        let mut equations = Vec::new();
        for &(field, _) in &deferred {
            let want = self.kernel.rewrite(field.ty, &values, 0)?;
            equations.push((checked[&field.var].ty, want));
        }
        call.solve(self, &mut scope, &equations)?;
        for &(field, _) in &deferred {
            let item = checked.get_mut(&field.var).unwrap();
            item.value = self.kernel.rewrite(item.value, &call.solved, 0)?;
            item.ty = self.kernel.rewrite(item.ty, &call.solved, 0)?;
            values.insert(field.var, item.value);
        }
        for (field, expr) in deferred {
            let want = self.kernel.rewrite(field.ty, &values, 0)?;
            self.expect_type(expr, checked[&field.var], want)?;
        }
        Ok(())
    }

    pub(super) fn inferred_call(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        d: usize,
        recursive_head: Option<Item>,
    ) -> Result<Item> {
        let mut call = Call::default();
        let mut item = call.collect(self, expr, env, d, expected, recursive_head)?;
        let equation = expected.map(|want| (item.ty, want));
        call.solve(self, env, equation.as_slice())?;
        if !call.solved.is_empty() {
            // A byte adapter may already have consumed part of the call.
            // Its head can still mention one of the solved arguments.
            for id in [&mut item.head, &mut item.ty]
                .into_iter()
                .chain(&mut item.args)
            {
                *id = self.kernel.rewrite(*id, &call.solved, 0)?;
            }
        }
        item.finish(self.kernel)
    }
}

impl<'a> Call<'a> {
    fn field_domain(
        &mut self,
        k: &mut Kernel,
        want: Id,
        unavailable: &BTreeMap<Id, Id>,
    ) -> Result<Id> {
        for &var in k.free_variables(want)? {
            if let Some(&slot) = unavailable.get(&var) {
                self.slots.insert(var, slot);
            }
        }
        k.rewrite(want, &self.slots, 0)
    }

    fn delay(
        &mut self,
        k: &mut Kernel,
        source: &'a Expr,
        domain: Id,
        supplied: Option<Item>,
        depth: usize,
    ) -> Result<Id> {
        let var = k.put(Node::Var)?;
        self.pending.push(Pending {
            var,
            domain,
            source,
            supplied,
            scope: self.scopes.len(),
            depth,
            outcome: Outcome::of(source),
        });
        Ok(var)
    }

    pub(super) fn checked_name(
        &mut self,
        c: &mut Checker<'_>,
        expr: &'a Expr,
        env: &mut Env,
        ty: Id,
        d: usize,
    ) -> Result<Item> {
        let item = c.term(expr, env, None, d)?;
        if self.open(c.kernel, item.ty)? || self.open(c.kernel, ty)? {
            let value = self.delay(c.kernel, expr, ty, Some(item), d)?;
            Ok(Item { value, ty })
        } else {
            let item = c.local_at(env, item, Some(ty))?;
            c.expect_type(expr, item, ty)
        }
    }

    fn collect(
        &mut self,
        c: &mut Checker<'_>,
        expr: &'a Expr,
        env: &mut Env,
        d: usize,
        expected: Option<Id>,
        recursive_head: Option<Item>,
    ) -> Result<Application> {
        let (head, args) = functions::split_call(expr);
        c.kernel.spend(args.len() - 1)?;
        // Resolve an injected call head once. Only a reference to the actual
        // recursive binding can stand for the answer on a smaller argument.
        let f = if let Some(marker) = recursive_head {
            marker
        } else if !c.recursion.is_empty()
            && let Form::Var(key) = &head.kind
        {
            c.source_step(d)?;
            let item = c.lexical(key, env, d + 1)?;
            if let Some(index) = c.recursive_marker(item) {
                return c
                    .recursive_call(index, expr, env, expected, d)
                    .map(Application::new);
            }
            item
        } else {
            c.term(head, env, None, d)?
        };
        let mut f = Application::new(f);
        for (_, x) in args {
            let Node::Pi {
                var,
                domain,
                result,
            } = *c.kernel.get(f.ty)
            else {
                return Err(Diagnostic::new(x.span.clone(), "expected a function"));
            };
            let supplied = match &x.kind {
                Form::Hole => None,
                Form::Var(_) if !self.scopes.is_empty() => Some(c.term(x, env, None, d)?),
                Form::Apply(..) if !self.scopes.is_empty() => Some(
                    self.collect(c, x, env, d + 1, None, None)?
                        .finish(c.kernel)?,
                ),
                _ if !self.scopes.is_empty() && needs_scope(x) => None,
                _ if !self.open(c.kernel, domain)? => Some(c.term(x, env, Some(domain), d)?),
                _ if matches!(
                    block_tail(x),
                    Form::Number(_) | Form::Record(_) | Form::Match(_, None, _)
                ) =>
                {
                    None
                }
                Form::Block(..) if Outcome::of(x) == Outcome::Call => None,
                Form::Apply(..) if has_hole(x) => Some(
                    self.collect(c, x, env, d + 1, None, None)?
                        .finish(c.kernel)?,
                ),
                _ => Some(c.term(x, env, None, d)?),
            };
            let value = if let Some(item) = supplied
                && c.kernel.equal(item.ty, domain, 0)?
            {
                item.value
            } else {
                self.delay(c.kernel, x, domain, supplied, d)?
            };
            f.push(c, var, result, value)?;
        }
        Ok(f)
    }

    fn open(&self, k: &mut Kernel, term: Id) -> Result<bool> {
        for var in self
            .pending
            .iter()
            .map(|p| p.var)
            .chain(self.carriers.keys().copied())
            .chain(self.slots.values().copied())
        {
            k.step(0)?;
            if k.mentions(term, var)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // All solutions are closed over the call's temporaries except aliases
    // between equal holes. Keep aliases pointing at their first occurrence.
    fn bind(&mut self, var: Id, value: Id) {
        for v in self.solved.values_mut() {
            if *v == var {
                *v = value;
            }
        }
        if self.declared.remove(&var) && self.hole(value).is_some() {
            self.declared.insert(value);
        }
        self.carriers.remove(&var);
        self.solved.insert(var, value);
        self.pending.retain(|p| p.var != var);
    }

    fn argument_scope<'e>(
        &self,
        c: &mut Checker<'_>,
        env: &'e mut Env,
        scopes: &'e mut [Env],
        i: usize,
    ) -> Result<&'e mut Env> {
        let p = self.pending[i];
        if let Some(scope) = scopes.get_mut(p.scope) {
            // Substitution can reveal the type of an earlier field. Keep
            // names that entered scope after this literal out of its lookup.
            for item in scope.names.values_mut() {
                for id in [&mut item.ty, &mut item.value] {
                    if c.kernel
                        .free_variables(*id)?
                        .iter()
                        .any(|v| self.solved.contains_key(v))
                    {
                        *id = c.kernel.rewrite(*id, &self.solved, 0)?;
                    }
                }
            }
            Ok(scope)
        } else {
            Ok(env)
        }
    }

    fn solve(&mut self, c: &mut Checker<'_>, env: &mut Env, equations: &[(Id, Id)]) -> Result<()> {
        let mut scopes = core::mem::take(&mut self.scopes);
        // A later expansion can append scopes. Keep the enclosing scope
        // distinct from all of them, including the first one appended.
        for p in &mut self.pending {
            if p.scope == scopes.len() {
                p.scope = usize::MAX;
            }
        }
        // Equal holes share a solution, but each occurrence can still
        // supply a default from its own scope.
        let mut requests: Vec<_> = self
            .pending
            .iter()
            .copied()
            .filter(|p| matches!(p.source.kind, Form::Hole))
            .collect();
        requests.sort_by_key(|p| p.source.span.start);
        'again: while !self.pending.is_empty() {
            let k = &mut *c.kernel;
            for &(got, want) in equations {
                let got = k.rewrite(got, &self.solved, 0)?;
                let want = k.rewrite(want, &self.solved, 0)?;
                if self.constrain(k, env, got, want, 0)? {
                    continue 'again;
                }
            }
            let mut delayed = None;
            for i in 0..self.pending.len() {
                let p = self.pending[i];
                let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                if let Some(m) = self.matches.get(&p.var) {
                    c.kernel.spend(m.arms.len())?;
                    if !m
                        .arms
                        .iter()
                        .all(|(_, slot)| self.solved.contains_key(slot))
                    {
                        continue;
                    }
                    let mut m = self.matches.remove(&p.var).unwrap();
                    for (pattern, slot) in &mut m.arms {
                        c.closed_result(domain, pattern, p.source)?;
                        *slot = self.solved[slot];
                    }
                    let item =
                        c.covered_result(&m.family, &m.coverage, domain, None, false, m.arms)?;
                    self.pending[i].supplied = Some(item);
                    continue 'again;
                }
                if let Some(item) = p.supplied {
                    // A result constraint may just have fixed the index
                    // required of a previously synthesized name.
                    // An open domain can still take its index from the
                    // original local, without specializing the arm binder.
                    let scope = scopes.get(p.scope).unwrap_or(env);
                    let item = if matches!(p.source.kind, Form::Var(_) | Form::Project(..))
                        && !scope.transported.is_empty()
                        && !self.open(c.kernel, domain)?
                    {
                        c.local_at(scope, item, Some(domain))?
                    } else {
                        item
                    };
                    let k = &mut *c.kernel;
                    let got = k.rewrite(item.ty, &self.solved, 0)?;
                    if !k.equal(got, domain, 0)? {
                        if self.constrain(k, scope, got, domain, 0)? {
                            continue 'again;
                        }
                        if !self.open(k, got)? && !self.open(k, domain)? {
                            return Err(Diagnostic::new(
                                p.source.span.clone(),
                                "argument does not have the expected type",
                            ));
                        }
                        continue;
                    }
                    let value = k.rewrite(item.value, &self.solved, 0)?;
                    if !self.open(k, value)? && !self.open(k, domain)? {
                        if let Some((blocks, _)) = self.blocks.remove(&p.var) {
                            // The subject can itself refer to an earlier deferred
                            // field. Retry substitution on the completed match.
                            let tail = Item { value, ty: domain };
                            self.pending[i].supplied =
                                Some(c.close_block(p.source, tail, &blocks)?);
                        } else {
                            self.bind(p.var, value);
                        }
                        continue 'again;
                    }
                } else if !matches!(p.source.kind, Form::Hole) && !self.open(c.kernel, domain)? {
                    if needs_scope(p.source) && !scopes.is_empty() {
                        // Propagate constraints from all supplied arguments
                        // before checking a literal that can refer to them.
                        delayed.get_or_insert((i, domain));
                        continue;
                    }
                    let item = c.term(p.source, env, Some(domain), p.depth)?;
                    self.bind(p.var, item.value);
                    continue 'again;
                }
            }

            // Only synthesize a structural type if neither an argument
            // nor an expected result supplied a nominal one.
            if let Some((i, expected)) = delayed.map(|(i, ty)| (i, Some(ty))).or_else(|| {
                self.pending
                    .iter()
                    .position(|p| {
                        let domain = self.solved.get(&p.domain).unwrap_or(&p.domain);
                        p.supplied.is_none()
                            && !self.matches.contains_key(&p.var)
                            && needs_scope(p.source)
                            && match p.outcome {
                                Outcome::Whole | Outcome::Decimal | Outcome::Empty => false,
                                Outcome::Record => !self.declared.contains(domain),
                                _ => true,
                            }
                    })
                    .map(|i| (i, None))
            }) {
                let p = self.pending[i];
                let scope = self.argument_scope(c, env, &mut scopes, i)?;
                if expected.is_none() && p.outcome == Outcome::Call {
                    let local = scope.clone();
                    let start = self.pending.len();
                    self.expand(c, p.source, local, p.depth, &mut scopes, Some(i))?;
                    requests.extend(
                        self.pending[start..]
                            .iter()
                            .copied()
                            .filter(|q| matches!(q.source.kind, Form::Hole)),
                    );
                    requests.sort_by_key(|q| q.source.span.start);
                } else {
                    self.pending[i].supplied = Some(c.term(p.source, scope, expected, p.depth)?);
                }
                continue;
            }
            for p in &requests {
                c.kernel.step(0)?;
                let var = self.solved.get(&p.var).copied().unwrap_or(p.var);
                // A declared family already determines the type constructor,
                // even if a parameter still needs its own default.
                if self.hole(var).is_none() || self.declared.contains(&var) {
                    continue;
                }
                let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                if self.open(c.kernel, domain)? {
                    continue;
                }
                let scope = scopes.get(p.scope).unwrap_or(env);
                if let Some(item) = c.lookup_default(scope, domain, &p.source.span)? {
                    if scopes.is_empty() {
                        self.bind(var, item.value);
                    } else {
                        // A local registration can name an earlier field whose
                        // value still depends on a hole. Keep this choice fixed.
                        let target = self.pending.iter_mut().find(|q| q.var == var).unwrap();
                        target.supplied = Some(item);
                    }
                    continue 'again;
                }
            }
            let mut numbers = BTreeMap::<Id, bool>::new();
            for p in &self.pending {
                if let Some(decimal) = p.outcome.numeric() {
                    let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                    *numbers.entry(domain).or_default() |= decimal;
                }
            }
            for (carrier, decimal) in numbers {
                let value = if decimal { c.ensure_numbers()?.1 } else { NAT };
                if self.constrain(c.kernel, env, carrier, value, 0)? {
                    continue 'again;
                }
            }
            let p = self
                .pending
                .iter()
                .find(|p| matches!(p.source.kind, Form::Hole))
                .unwrap_or(&self.pending[0]);
            let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
            if self.open(c.kernel, domain)? {
                return Err(Diagnostic::new(
                    p.source.span.clone(),
                    "cannot determine argument type",
                ));
            }
            return Err(c.missing_argument(env, domain, &p.source.span));
        }
        // A shared solution must be in scope at every hole, including
        // erased arguments. Descendant arms can use their outer binders.
        for p in requests {
            let scope = scopes.get(p.scope).unwrap_or(env);
            let value = self.solved[&p.var];
            if let Some(trace) = &scope.usage {
                trace.value(&p.source.span, value);
            }
            if !self.private.is_empty() {
                for var in c.kernel.free_variables(value)? {
                    if self.private.contains(var) && !scope.known_binders().any(|x| x.value == *var)
                    {
                        return Err(Diagnostic::new(
                            p.source.span.clone(),
                            "inferred argument needs a field from another match arm",
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn hole(&self, id: Id) -> Option<Id> {
        self.pending
            .iter()
            .find(|p| p.var == id && p.supplied.is_none() && matches!(p.source.kind, Form::Hole))
            .map(|p| p.domain)
            .or_else(|| self.carriers.get(&id).copied())
    }

    // A successful step removes one unknown. The caller then retries every
    // original equation. Stuck reductions never justify inverting a function.
    fn constrain(&mut self, k: &mut Kernel, env: &Env, a: Id, b: Id, d: usize) -> Result<bool> {
        k.step(d)?;
        if k.equal(a, b, 0)? {
            return Ok(false);
        }
        let d = d + 1;
        for (var, value) in [(a, b), (b, a)] {
            // If the match reduced to a hole, a known outer constraint can
            // solve it. Aliasing the two scopes could export a local default.
            if let Some((_, Some(inner))) = self.blocks.get(&var)
                && !self.open(k, value)?
            {
                let inner = k.rewrite(*inner, &self.solved, 0)?;
                if self.hole(inner).is_some() {
                    return self.constrain(k, env, inner, value, d);
                }
            }
            let Some(domain) = self.hole(var) else {
                continue;
            };
            let want = k.rewrite(domain, &self.solved, 0)?;
            if let Some(other) = self.hole(value) {
                let got = k.rewrite(other, &self.solved, 0)?;
                if k.equal(want, got, 0)? {
                    // An explicit hole must remain available for default lookup.
                    let (first, last) = (var.min(value), var.max(value));
                    if self.carriers.contains_key(&first) {
                        self.bind(first, last);
                    } else {
                        self.bind(last, first);
                    }
                    return Ok(true);
                }
                return self.constrain(k, env, want, got, d);
            }
            if self.open(k, value)? {
                return Ok(false);
            }
            for &binder in &self.comparing {
                if k.mentions(value, binder)? {
                    return Ok(false);
                }
            }
            let Some(got) = candidate_type(k, env, value, &mut Vec::new(), d)? else {
                return Ok(false);
            };
            if !k.equal(want, got, 0)? {
                return self.constrain(k, env, want, got, d);
            }
            self.bind(var, value);
            return Ok(true);
        }
        use Node::*;
        let (a, b) = k.constructor_forms(a, b)?;
        match (k.get(a).clone(), k.get(b).clone()) {
            (Sort(x), Sort(y)) => self.constrain(k, env, x, y, d),
            (Next { .. }, Next { .. }) => {
                let (mut x, mut y) = (a, b);
                while let (Next { prev: u, .. }, Next { prev: v, .. }) = (k.get(x), k.get(y)) {
                    (x, y) = (*u, *v);
                    k.step(d)?;
                }
                self.constrain(k, env, x, y, d)
            }
            (Next { base, len, .. }, Natural(n)) | (Natural(n), Next { base, len, .. }) => {
                if n < Nat::Small(len as u128) {
                    return Ok(false);
                }
                let rest = n.remove(k, len)?;
                let y = k.natural(rest)?;
                self.constrain(k, env, base, y, d)
            }
            (
                Pi {
                    var: u,
                    domain: x,
                    result: s,
                },
                Pi {
                    var: v,
                    domain: y,
                    result: t,
                },
            ) => {
                if self.constrain(k, env, x, y, d)? {
                    return Ok(true);
                }
                let fresh = k.put(Var)?;
                let s = k.replace(s, u, fresh, 0)?;
                let t = k.replace(t, v, fresh, 0)?;
                self.comparing.push(fresh);
                let outcome = self.constrain(k, env, s, t, d);
                self.comparing.pop();
                outcome
            }
            (App(..), App(..)) => {
                let (f, xs) = k.spine(a)?;
                let (g, ys) = k.spine(b)?;
                if matches!(k.get(f), Family(_) | Constructor(..))
                    && xs.len() == ys.len()
                    && k.equal(f, g, 0)?
                {
                    for (x, y) in xs.into_iter().zip(ys) {
                        if self.constrain(k, env, x, y, d)? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }
}

// Recover the type of a proposed solution in the caller's scope. In
// particular a fresh binder introduced by product comparison has no entry
// here. A candidate's own binders are available only inside that candidate.
fn candidate_type(
    k: &mut Kernel,
    env: &Env,
    term: Id,
    local: &mut Vec<Item>,
    d: usize,
) -> Result<Option<Id>> {
    recover_type(k, env, term, local, d, false)
}

// DECISION(2026-12-21): Recover domains only for export of checked terms. Why: erased record and lambda annotations come from the function signature, and replay checks each argument again.
pub(super) fn type_for_export(
    k: &mut Kernel,
    term: Id,
    local: &mut Vec<Item>,
    d: usize,
) -> Result<Option<Id>> {
    recover_type(k, &Env::default(), term, local, d, true)
}

fn recover_type(
    k: &mut Kernel,
    env: &Env,
    term: Id,
    local: &mut Vec<Item>,
    d: usize,
    checked: bool,
) -> Result<Option<Id>> {
    k.step(d)?;
    if let Some(item) = local
        .iter()
        .rev()
        .chain(env.names.values())
        .chain(env.known_binders())
        .find(|x| x.value == term)
    {
        return Ok(Some(item.ty));
    }
    let d = d + 1;
    let ty = match *k.get(term) {
        Node::Natural(_) => NAT,
        Node::Position { bound, .. } => k.position_type(bound)?,
        Node::Next { base, .. } => {
            if recover_type(k, env, base, local, d, checked)? != Some(NAT) {
                return Ok(None);
            }
            NAT
        }
        Node::Word(ty, _) => ty,
        Node::Cast(source, dest) => k.arrows(&[source], dest)?,
        Node::Float32(_) => FLOAT32,
        Node::Float64(_) => FLOAT64,
        Node::Atom => k.primitive_type(term)?,
        Node::Builtin(op) => k.arrows(&[op.input, op.input], op.result())?,
        Node::Binary(op, left, right) => {
            if recover_type(k, env, left, local, d, checked)? != Some(op.input)
                || (right != left
                    && recover_type(k, env, right, local, d, checked)? != Some(op.input))
            {
                return Ok(None);
            }
            op.result()
        }
        // A checked match can supply an index before its subject reduces.
        // Apply its motive to the original indices and subject. No arm
        // needs to be selected to determine the result type.
        Node::Cases { subject, ref elim } => {
            let (family, motive) = (elim.family, elim.motive);
            let Some(ty) = recover_type(k, env, subject, local, d, checked)? else {
                return Ok(None);
            };
            if !k.equal(ty, family, 0)? {
                return Ok(None);
            }
            k.apply_motive(motive, Item { value: subject, ty }, d)?
        }
        Node::Lam { .. } => {
            // Suspended calls still have their checked profile signatures.
            for op in [
                k.indices.map(|p| p.check),
                k.indices.map(|p| p.lookup),
                k.gcd,
            ]
            .into_iter()
            .flatten()
            {
                if op.value == term {
                    return Ok(Some(op.ty));
                }
            }
            let Some(ops) = k.symbols.as_ref().and_then(|p| p.adapters) else {
                return Ok(None);
            };
            return Ok([ops.text, ops.number, ops.bytes]
                .into_iter()
                .find(|op| op.value == term)
                .map(|op| op.ty));
        }
        Node::Parameter(ty) => ty,
        Node::Count(_) => k.key_profile()?.count,
        Node::Literal(ref l) => k.sequence_profile()?.literal_type(l),
        Node::Sort(n) => {
            // DECISION(2026-12-28): Recover checked sort levels directly. Why: inferred Bound/Max levels are validated by the checker but are not Nat terms.
            if !checked && recover_type(k, env, n, local, d, checked)? != Some(NAT) {
                return Ok(None);
            }
            let next = k.next(n)?;
            k.put(Node::Sort(next))?
        }
        Node::Row(ref row) => {
            let row = row.clone();
            let mut levels = Vec::new();
            let base = local.len();
            for field in &row {
                let Some(sort) = recover_type(k, env, field.ty, local, d, checked)? else {
                    return Ok(None);
                };
                let Node::Sort(level) = *k.get(sort) else {
                    return Ok(None);
                };
                local.push(Item {
                    value: field.var,
                    ty: field.ty,
                });
                levels.push(level);
            }
            local.truncate(base);
            let level = k.record_level(&row, &levels)?;
            k.put(Node::Sort(level))?
        }
        Node::Projection(obj, ref key) => {
            let key = key.clone();
            let Some(ty) = recover_type(k, env, obj, local, d, checked)? else {
                return Ok(None);
            };
            let Node::Row(row) = k.get(ty).clone() else {
                return Ok(None);
            };
            k.field_type(&row, obj, &key, d)?
        }
        Node::Family(ref def) => def.head_type,
        Node::Constructor(f, i) => k.constructor(f, i, &[])?.ty,
        Node::App(..) => {
            let (head, args) = k.spine(term)?;
            // The proof writer sees checked applications. During inference only
            // constructor payloads have that guarantee. Their records and lambdas
            // need the declared domains, but every free variable must be in scope.
            let known = checked || matches!(k.get(head), Node::Constructor(..));
            if known {
                for &var in k.free_variables(term)? {
                    if !local
                        .iter()
                        .chain(env.known_binders())
                        .chain(env.names.values())
                        .any(|item| item.value == var)
                    {
                        return Ok(None);
                    }
                }
            }
            let Some(mut ty) = recover_type(k, env, head, local, d, checked)? else {
                return Ok(None);
            };
            for arg in args {
                let Node::Pi {
                    var,
                    domain,
                    result,
                } = *k.get(ty)
                else {
                    return Ok(None);
                };
                if !known {
                    let Some(got) = recover_type(k, env, arg, local, d, checked)? else {
                        return Ok(None);
                    };
                    if !k.equal(got, domain, 0)? {
                        return Ok(None);
                    }
                }
                ty = k.replace(result, var, arg, 0)?;
            }
            ty
        }
        Node::Pi {
            var,
            domain,
            result,
        } => {
            let Some(a) = recover_type(k, env, domain, local, d, checked)? else {
                return Ok(None);
            };
            local.push(Item {
                value: var,
                ty: domain,
            });
            let b = recover_type(k, env, result, local, d, checked)?;
            local.pop();
            let Some(b) = b else { return Ok(None) };
            let (Node::Sort(a), Node::Sort(b)) = (k.get(a), k.get(b)) else {
                return Ok(None);
            };
            let (a, b) = (*a, *b);
            let bound = k.bound(var, domain, b)?;
            let level = k.max(a, bound)?;
            k.put(Node::Sort(level))?
        }
        _ => return Ok(None),
    };
    Ok(Some(ty))
}
