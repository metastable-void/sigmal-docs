// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// Each temporary stands for one argument. Even an erased argument must
// check before a call can leave the elaborator.
#[derive(Clone, Copy)]
struct Pending<'a> {
    var: Id,
    domain: Id,
    source: &'a Expr,
    supplied: Option<Item>,
    scope: usize,
}

#[derive(Default)]
struct Call<'a> {
    pending: Vec<Pending<'a>>,
    solved: BTreeMap<Id, Id>,
    comparing: Vec<Id>,
    scopes: Vec<Env>,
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

pub(super) fn field_call(expr: &Expr) -> Option<(&[Binding], &Expr)> {
    match &expr.kind {
        Form::Block(bindings, Some(tail))
            if has_hole(tail) && bindings.iter().all(|b| matches!(b, Binding::Register(..))) =>
        {
            Some((bindings, tail))
        }
        _ if has_hole(expr) => Some((&[], expr)),
        _ => None,
    }
}

impl Checker<'_> {
    // The first record pass already resolved all labels and checked any
    // independent initializers. Collect the remaining calls in source order.
    pub(super) fn shared_calls(
        &mut self,
        ordered: &[&Field],
        fields: &[(Key, Expr)],
        checked: &BTreeMap<Id, Item>,
        known: &BTreeMap<Id, Id>,
        env: &Env,
        d: usize,
    ) -> Result<BTreeMap<Id, Item>> {
        let mut call = Call::default();
        let mut scope = env.clone();
        let mut values = known.clone();
        let mut group = BTreeMap::new();
        for (&field, (_, expr)) in ordered.iter().zip(fields) {
            if let Some(&item) = checked.get(&field.var) {
                bind_field(&mut scope, &field.name, item);
                continue;
            }
            if let Some((bindings, tail)) = field_call(expr) {
                let mut local = scope.clone();
                let base = local.defaults.len();
                for binding in bindings {
                    let Binding::Register(span, ty, init) = binding else {
                        unreachable!()
                    };
                    let ty = self.type_of(ty, &mut local, d + 1)?.0;
                    let item = self.term(init, &mut local, Some(ty), d + 1)?;
                    self.register(&mut local, base, item, span)?;
                }
                let start = call.pending.len();
                let item = call.collect(self, tail, &mut local, d + 1, None, None)?;
                // Only deferred record expressions need the named bindings.
                if !call.pending[start..]
                    .iter()
                    .any(|p| matches!(p.source.kind, Form::Record(_)))
                {
                    local.names.clear();
                }
                call.scopes.push(local);
                values.insert(field.var, item.value);
                group.insert(field.var, item);
            }
            // Until a deferred value checks, it shadows the outer binding.
            scope.names.remove(&field.name);
        }
        let mut equations = Vec::new();
        for field in ordered {
            if let Some(item) = group.get(&field.var) {
                let want = self.kernel.rewrite(field.ty, &values, 0)?;
                for prior in ordered {
                    if !values.contains_key(&prior.var) && self.kernel.mentions(want, prior.var)? {
                        return Err(Diagnostic::unsupported(
                            "cannot determine shared initializer type",
                        ));
                    }
                }
                equations.push((item.ty, want));
            }
        }
        call.solve(self, &mut scope, &equations, d)?;
        for (&field, (_, expr)) in ordered.iter().zip(fields) {
            if let Some(item) = group.get_mut(&field.var) {
                item.value = self.kernel.rewrite(item.value, &call.solved, 0)?;
                item.ty = self.kernel.rewrite(item.ty, &call.solved, 0)?;
                values.insert(field.var, item.value);
            }
            if let Some(&guess) = known.get(&field.var)
                && !self.kernel.equal(values[&field.var], guess, 0)?
            {
                return Err(Diagnostic::new(
                    expr.span.clone(),
                    "inconsistent record initializer",
                ));
            }
        }
        for (&field, (_, expr)) in ordered.iter().zip(fields) {
            if let Some(item) = group.get(&field.var) {
                let want = self.kernel.rewrite(field.ty, &values, 0)?;
                if !self.kernel.equal(item.ty, want, 0)? {
                    return Err(Diagnostic::new(
                        expr.span.clone(),
                        "initializer does not have the expected type",
                    ));
                }
            }
        }
        Ok(group)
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
        let item = call.collect(self, expr, env, d, expected, recursive_head)?;
        let equation = expected.map(|want| (item.ty, want));
        call.solve(self, env, equation.as_slice(), d)?;
        Ok(Item {
            value: self.kernel.rewrite(item.value, &call.solved, 0)?,
            ty: self.kernel.rewrite(item.ty, &call.solved, 0)?,
        })
    }
}

impl<'a> Call<'a> {
    fn collect(
        &mut self,
        c: &mut Checker<'_>,
        expr: &'a Expr,
        env: &mut Env,
        d: usize,
        expected: Option<Id>,
        recursive_head: Option<Item>,
    ) -> Result<Item> {
        let (head, args) = functions::split_call(expr);
        c.kernel.spend(args.len() - 1)?;
        // Resolve an injected call head once. Only a reference to the actual
        // recursive binding can stand for the answer on a smaller argument.
        let mut f = if let Some(marker) = recursive_head {
            marker
        } else if !c.recursion.is_empty()
            && let Form::Var(key) = &head.kind
        {
            c.source_step(d)?;
            let item = c.lexical(key, env, d + 1)?;
            if let Some(index) = c.recursive_marker(item) {
                return c.recursive_call(index, expr, env, expected, d);
            }
            item
        } else {
            c.term(head, env, None, d)?
        };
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
                _ if !self.open(c.kernel, domain)? => Some(c.term(x, env, Some(domain), d)?),
                Form::Number(_) | Form::Record(_) => None,
                Form::Apply(..) if has_hole(x) => {
                    Some(self.collect(c, x, env, d + 1, None, None)?)
                }
                _ => Some(c.term(x, env, None, d)?),
            };
            let value = if let Some(item) = supplied
                && c.kernel.equal(item.ty, domain, 0)?
            {
                item.value
            } else {
                let var = c.kernel.put(Node::Var)?;
                self.pending.push(Pending {
                    var,
                    domain,
                    source: x,
                    supplied,
                    scope: self.scopes.len(),
                });
                var
            };
            f = c.apply_argument(f.value, var, result, value)?;
        }
        Ok(f)
    }

    fn open(&self, k: &mut Kernel, term: Id) -> Result<bool> {
        for arg in &self.pending {
            k.step(0)?;
            if k.mentions(term, arg.var)? {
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
        self.solved.insert(var, value);
        self.pending.retain(|p| p.var != var);
    }

    fn solve(
        &mut self,
        c: &mut Checker<'_>,
        env: &mut Env,
        equations: &[(Id, Id)],
        d: usize,
    ) -> Result<()> {
        // Equal holes share a solution, but each occurrence can still
        // supply a default from its own scope.
        let requests: Vec<_> = self
            .pending
            .iter()
            .copied()
            .filter(|p| matches!(p.source.kind, Form::Hole))
            .collect();
        'again: while !self.pending.is_empty() {
            let k = &mut *c.kernel;
            for &(got, want) in equations {
                let got = k.rewrite(got, &self.solved, 0)?;
                let want = k.rewrite(want, &self.solved, 0)?;
                if self.constrain(k, env, got, want, 0)? {
                    continue 'again;
                }
            }
            for i in 0..self.pending.len() {
                let p = self.pending[i];
                let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                if let Some(item) = p.supplied {
                    // A result constraint may just have fixed the index
                    // required of a previously synthesized name.
                    let item = if matches!(p.source.kind, Form::Var(_)) {
                        let scope = self.scopes.get(p.scope).unwrap_or(env);
                        c.local_at(scope, item, Some(domain))?
                    } else {
                        item
                    };
                    let k = &mut *c.kernel;
                    let got = k.rewrite(item.ty, &self.solved, 0)?;
                    if !k.equal(got, domain, 0)? {
                        if self.constrain(k, env, got, domain, 0)? {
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
                        self.bind(p.var, value);
                        continue 'again;
                    }
                } else if !matches!(p.source.kind, Form::Hole) && !self.open(c.kernel, domain)? {
                    let scope = self.scopes.get_mut(p.scope).unwrap_or(env);
                    let item = c.term(p.source, scope, Some(domain), d)?;
                    self.bind(p.var, item.value);
                    continue 'again;
                }
            }

            // A later argument or an expected result may supply a nominal
            // record type. Only synthesize a structural type if neither did.
            if let Some(p) = self
                .pending
                .iter_mut()
                .find(|p| p.supplied.is_none() && matches!(p.source.kind, Form::Record(_)))
            {
                let scope = self.scopes.get_mut(p.scope).unwrap_or(env);
                p.supplied = Some(c.term(p.source, scope, None, d)?);
                continue;
            }
            for p in &requests {
                c.kernel.step(0)?;
                let var = self.solved.get(&p.var).copied().unwrap_or(p.var);
                if self.hole(var).is_none() {
                    continue;
                }
                let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                if self.open(c.kernel, domain)? {
                    continue;
                }
                let scope = self.scopes.get(p.scope).unwrap_or(env);
                if let Some(item) = c.lookup_default(scope, domain, &p.source.span)? {
                    self.bind(var, item.value);
                    continue 'again;
                }
            }
            let mut numbers = BTreeMap::<Id, bool>::new();
            for p in &self.pending {
                if let Form::Number(text) = &p.source.kind {
                    let domain = c.kernel.rewrite(p.domain, &self.solved, 0)?;
                    *numbers.entry(domain).or_default() |= numeral::decimal(text);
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
        Ok(())
    }

    fn hole(&self, id: Id) -> Option<Id> {
        self.pending
            .iter()
            .find(|p| p.var == id && matches!(p.source.kind, Form::Hole))
            .map(|p| p.domain)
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
            let Some(domain) = self.hole(var) else {
                continue;
            };
            let want = k.rewrite(domain, &self.solved, 0)?;
            if let Some(other) = self.hole(value) {
                let got = k.rewrite(other, &self.solved, 0)?;
                if k.equal(want, got, 0)? {
                    self.bind(var.max(value), var.min(value));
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
pub(super) fn candidate_type(
    k: &mut Kernel,
    env: &Env,
    term: Id,
    local: &mut Vec<Item>,
    d: usize,
) -> Result<Option<Id>> {
    k.step(d)?;
    if let Some(item) = local
        .iter()
        .rev()
        .chain(env.names.values())
        .chain(&env.binders)
        .find(|x| x.value == term)
    {
        return Ok(Some(item.ty));
    }
    let d = d + 1;
    let ty = match *k.get(term) {
        Node::Natural(_) => NAT,
        Node::Position { bound, .. } => k.position_type(bound)?,
        Node::Next { base, .. } => {
            if candidate_type(k, env, base, local, d)? != Some(NAT) {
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
            if candidate_type(k, env, left, local, d)? != Some(op.input)
                || (right != left && candidate_type(k, env, right, local, d)? != Some(op.input))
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
            let Some(ty) = candidate_type(k, env, subject, local, d)? else {
                return Ok(None);
            };
            if !k.equal(ty, family, 0)? {
                return Ok(None);
            }
            k.apply_motive(motive, Item { value: subject, ty }, d)?
        }
        Node::Lam { .. } => {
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
            if candidate_type(k, env, n, local, d)? != Some(NAT) {
                return Ok(None);
            }
            let next = k.next(n)?;
            k.put(Node::Sort(next))?
        }
        Node::Row(ref row) => {
            let row = row.clone();
            let mut levels = Vec::new();
            let base = local.len();
            for field in row {
                let Some(sort) = candidate_type(k, env, field.ty, local, d)? else {
                    return Ok(None);
                };
                let Node::Sort(level) = *k.get(sort) else {
                    return Ok(None);
                };
                local.push(Item {
                    value: field.var,
                    ty: field.ty,
                });
                levels.push((field.var, level));
            }
            local.truncate(base);
            let mut level = ZERO;
            for (var, field) in levels.into_iter().rev() {
                let bound = k.bound(var, level)?;
                level = k.max(field, bound)?;
            }
            k.put(Node::Sort(level))?
        }
        Node::Projection(obj, ref key) => {
            let key = key.clone();
            let Some(ty) = candidate_type(k, env, obj, local, d)? else {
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
            let constructor = matches!(k.get(head), Node::Constructor(..));
            // A constructor payload was checked against its declared domain.
            // Records and lambdas need not have independent inferred types.
            // Check scope over the whole payload before using that domain.
            if constructor {
                for &var in k.free_variables(term)? {
                    if !local
                        .iter()
                        .chain(&env.binders)
                        .chain(env.names.values())
                        .any(|item| item.value == var)
                    {
                        return Ok(None);
                    }
                }
            }
            let Some(mut ty) = candidate_type(k, env, head, local, d)? else {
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
                if !constructor {
                    let Some(got) = candidate_type(k, env, arg, local, d)? else {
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
            let Some(a) = candidate_type(k, env, domain, local, d)? else {
                return Ok(None);
            };
            local.push(Item {
                value: var,
                ty: domain,
            });
            let b = candidate_type(k, env, result, local, d)?;
            local.pop();
            let Some(b) = b else { return Ok(None) };
            let (Node::Sort(a), Node::Sort(b)) = (k.get(a), k.get(b)) else {
                return Ok(None);
            };
            let (a, b) = (*a, *b);
            let bound = k.bound(var, b)?;
            let level = k.max(a, bound)?;
            k.put(Node::Sort(level))?
        }
        _ => return Ok(None),
    };
    Ok(Some(ty))
}
