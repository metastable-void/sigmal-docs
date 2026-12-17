// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// For a local xs : Vec A (f m), infer the motive \ j q -> Vec A (f j) -> R.
// Each arm receives a fresh xs at its own index. The match is then applied
// to the original xs.
pub(in crate::check) struct Argument {
    original: Item,
    level: Option<Id>,
    earlier: Vec<usize>,
    slots: Vec<Id>,
}

// Only copy the substitutions used by this domain, even when many other
// locals from the context are eligible for the same match.
pub(in crate::check) fn specialize_type(
    kernel: &mut Kernel,
    ty: Id,
    substitution: &BTreeMap<Id, Id>,
) -> Result<Id> {
    let used: BTreeMap<_, _> = kernel
        .free_variables(ty)?
        .iter()
        .filter_map(|v| substitution.get(v).map(|&value| (*v, value)))
        .collect();
    if used.is_empty() {
        return Ok(ty);
    }
    kernel.rewrite(ty, &used, 0)
}

impl ArmSlot {
    // An unused local can have an arbitrarily expensive index. Specialize
    // it only when the arm asks for a different type. Cloned scopes share
    // the checked binder in its original position in the telescope.
    fn resolve(&self, kernel: &mut Kernel, env: &Env) -> Result<Item> {
        let mut work = alloc::vec![self];
        while let Some(slot) = work.pop() {
            if slot.checked.get().is_some() {
                continue;
            }
            let ty = specialize_type(kernel, slot.original_ty, &slot.indices)?;
            slot.checked.get_or_init(|| Item {
                value: slot.value,
                ty,
            });
            // A later local family can capture this binder through the
            // type of another. Expose its dependencies in the same scope.
            kernel.spend(slot.earlier.len())?;
            for &i in &slot.earlier {
                let Binder::Carried(previous) = &env.binders[i] else {
                    unreachable!()
                };
                work.push(previous);
            }
        }
        Ok(*self.checked.get().unwrap())
    }
}

impl Checker<'_> {
    // Follow a neutral field selection back to its binder. A nominal
    // projection inserts the one-arm Wrap elimination from payload().
    // An arbitrary match could return a completely different record.
    pub(in crate::check) fn carried_path<'e>(
        &mut self,
        env: &'e Env,
        mut value: Id,
    ) -> Result<Option<(&'e ArmSlot, Vec<Symbol>)>> {
        if env.transported.is_empty() {
            return Ok(None);
        }
        let mut keys = Vec::new();
        while let Node::Projection(parent, key) = self.kernel.get(value) {
            keys.push(key.clone());
            value = *parent;
            self.kernel.step(0)?;
            if let Node::Cases { subject, ref elim } = *self.kernel.get(value) {
                let [arm] = elim.arms.as_slice() else {
                    return Ok(None);
                };
                if elim.recursive
                    || !matches!(self.kernel.get(*arm), Node::Lam { var, body } if var == body)
                    || self.wrapper(elim.family)?.is_none()
                {
                    return Ok(None);
                }
                value = subject;
            }
        }
        Ok(env
            .transported
            .get(&value)
            .map(|slot| (slot.as_ref(), keys)))
    }

    fn carried_value(&mut self, env: &Env, slot: &ArmSlot, keys: &[Symbol]) -> Result<Item> {
        let mut bound = slot.resolve(self.kernel, env)?;
        for key in keys.iter().rev() {
            bound = self.field(bound, key)?;
        }
        Ok(bound)
    }

    pub(in crate::check) fn local_at(
        &mut self,
        env: &Env,
        item: Item,
        expected: Option<Id>,
    ) -> Result<Item> {
        if let Some(ty) = expected
            && !env.transported.is_empty()
            && !self.kernel.equal(ty, item.ty, 0)?
            && let Some((slot, keys)) = self.carried_path(env, item.value)?
        {
            let bound = self.carried_value(env, slot, &keys)?;
            if self.kernel.equal(ty, bound.ty, 0)? {
                return Ok(bound);
            }
        }
        Ok(item)
    }

    // A header can have the same type at both indices while a payload
    // depends on the header's value. Try selecting both from one arm
    // binder. Only recheck plain field paths, never calls or key lookups.
    pub(in crate::check) fn projected_scope(
        &mut self,
        fields: &[(Key, Expr)],
        env: &Env,
    ) -> Result<Option<Env>> {
        let mut paths = BTreeMap::new();
        let mut root = None;
        for (label, expr) in fields {
            if !matches!(label.name, Identity::Text(_)) {
                return Ok(None);
            }
            let mut e = expr;
            while let Form::Project(base, key) = &e.kind {
                self.kernel.step(0)?;
                if !matches!(key.name, Identity::Text(_)) {
                    return Ok(None);
                }
                e = base;
            }
            let Form::Var(Key {
                name: Identity::Text(name),
                ..
            }) = &e.kind
            else {
                return Ok(None);
            };
            let key = Symbol::Text(name.clone());
            let Some(item) = env.names.get(&key) else {
                return Ok(None);
            };
            let Some((slot, keys)) = self.carried_path(env, item.value)? else {
                return Ok(None);
            };
            if root
                .replace(slot.value)
                .is_some_and(|old| old != slot.value)
            {
                return Ok(None);
            }
            paths.insert(key, (slot, keys));
        }
        let mut scope = env.clone();
        for (name, (slot, keys)) in paths {
            scope
                .names
                .insert(name, self.carried_value(env, slot, &keys)?);
        }
        Ok(Some(scope))
    }

    pub(super) fn transport_arguments(
        &mut self,
        family: &Instance,
        env: &Env,
        result: Id,
    ) -> Result<Vec<Argument>> {
        let mut args = Vec::new();
        let indices = &family.args[family.parameters..];
        if indices.is_empty() {
            return Ok(args);
        }
        let mut changing = BTreeSet::new();
        for &index in indices {
            self.kernel.step(0)?;
            if !matches!(self.kernel.get(index), Node::Var) || !changing.insert(index) {
                return Ok(args);
            }
        }
        let varies = |id: &Id| changing.contains(id);
        for &term in [family.head, result]
            .iter()
            .chain(&family.args[..family.parameters])
        {
            if self.kernel.free_variables(term)?.iter().any(varies) {
                return Ok(args);
            }
        }
        // Follow the context in binding order. A later vector can depend
        // on an earlier one even when its original name has been shadowed.
        let mut stable = BTreeSet::new();
        let mut carried = BTreeMap::new();
        'locals: for (&item, level) in env.known_domains() {
            self.kernel.step(0)?;
            if varies(&item.value) {
                continue;
            }
            let mut earlier = Vec::new();
            let mut dependent = false;
            for var in self.kernel.free_variables(item.ty)? {
                if varies(var) {
                    dependent = true;
                } else if let Some(&i) = carried.get(var) {
                    earlier.push(i);
                } else if !stable.contains(var) {
                    continue 'locals;
                }
            }
            if !dependent && earlier.is_empty() {
                stable.insert(item.value);
                continue;
            }
            if item.value == family.input.value || self.kernel.mentions(result, item.value)? {
                continue;
            }
            // A motive must live in one universe at every index. Reuse
            // the universe checked at the binder, even for an abstract
            // type such as F n or a record with dependent fields.
            if let Some(level) = level {
                if !self
                    .kernel
                    .free_variables(level)?
                    .iter()
                    .all(|v| stable.contains(v))
                {
                    continue;
                }
            } else {
                // For a pattern variable we can still establish this
                // from a family head and its uniform parameters.
                let (head, args_ty) = self.kernel.spine(item.ty)?;
                let Node::Family(def) = self.kernel.get(head) else {
                    continue;
                };
                for &fixed in core::iter::once(&head).chain(&args_ty[..def.parameters]) {
                    if !self
                        .kernel
                        .free_variables(fixed)?
                        .iter()
                        .all(|v| stable.contains(v))
                    {
                        continue 'locals;
                    }
                }
            }
            carried.insert(item.value, args.len());
            args.push(Argument {
                original: item,
                level,
                earlier,
                slots: Vec::new(),
            });
        }
        Ok(args)
    }

    pub(super) fn transport_arm(
        &mut self,
        args: &mut [Argument],
        scope: &mut Env,
        mut substitution: BTreeMap<Id, Id>,
    ) -> Result<()> {
        if substitution.is_empty() {
            return Ok(());
        }
        for arg in args.iter_mut() {
            let value = self.kernel.put(Node::Var)?;
            substitution.insert(arg.original.value, value);
            arg.slots.push(value);
        }
        // Compare defaults in the same context used to check each
        // carried argument, including references to previous arguments.
        let indices = Rc::new(substitution);
        scope.lookup_indices.push(Rc::clone(&indices));
        let base = scope.binders.len();
        for arg in args {
            self.kernel.spend(arg.earlier.len())?;
            let slot = Rc::new(ArmSlot {
                value: indices[&arg.original.value],
                original_ty: arg.original.ty,
                level: arg.level,
                indices: Rc::clone(&indices),
                earlier: arg.earlier.iter().map(|&i| base + i).collect(),
                checked: OnceCell::new(),
            });
            scope.binders.push(Binder::Carried(Rc::clone(&slot)));
            scope.transported.insert(arg.original.value, slot);
        }
        Ok(())
    }

    pub(super) fn transport_result(
        &mut self,
        family: &Instance,
        result: Id,
        arms: Vec<(Pattern, Id)>,
        motive: Option<Id>,
        recursive: bool,
        args: Vec<Argument>,
    ) -> Result<Item> {
        // Do not change the normal form of a match that never uses an
        // argument at its refined type.
        // A constructor can make a dependency disappear by reduction.
        // The motive still needs it at an arbitrary index.
        let mut required = BTreeSet::new();
        let mut used = Vec::new();
        for (i, arg) in args.into_iter().enumerate().rev() {
            let mut keep = required.remove(&i);
            if !keep {
                for ((_, arm), &slot) in arms.iter().zip(&arg.slots) {
                    if self.kernel.mentions(*arm, slot)? {
                        keep = true;
                        break;
                    }
                }
            }
            if keep {
                self.kernel.spend(arg.earlier.len())?;
                required.extend(arg.earlier.iter().copied());
                used.push(arg);
            }
        }
        used.reverse();
        let mut values = Vec::with_capacity(arms.len());
        for (i, (mut pattern, body)) in arms.into_iter().enumerate() {
            // Constructor fields precede the additional arguments.
            pattern.vars.extend(used.iter().map(|arg| arg.slots[i]));
            values.push(self.abstract_fields(pattern, body)?);
        }
        if used.is_empty() {
            return self.finish_match(family, motive, result, values, recursive);
        }
        let indices = family.args[family.parameters..]
            .iter()
            .map(|_| self.kernel.put(Node::Var))
            .collect::<Result<Vec<_>>>()?;
        let mut substitution: BTreeMap<_, _> = family.args[family.parameters..]
            .iter()
            .copied()
            .zip(indices.iter().copied())
            .collect();
        let mut binders = Vec::new();
        for arg in &used {
            let ty = specialize_type(self.kernel, arg.original.ty, &substitution)?;
            let var = self.kernel.put(Node::Var)?;
            binders.push((var, ty));
            substitution.insert(arg.original.value, var);
        }
        let body = self.kernel.products(&binders, result)?;
        let subject = self.kernel.put(Node::Var)?;
        let mut motive = self.kernel.put(Node::Lam { var: subject, body })?;
        for var in indices.into_iter().rev() {
            motive = self.kernel.put(Node::Lam { var, body: motive })?;
        }
        let ty = self.kernel.apply_motive(motive, family.input, 0)?;
        let mut f = self.finish_match(family, Some(motive), ty, values, false)?;
        for arg in used {
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.kernel.get(f.ty)
            else {
                unreachable!()
            };
            if !self.kernel.equal(domain, arg.original.ty, 0)? {
                return Err(Diagnostic::new(0..0, "mismatched index in match argument"));
            }
            f.ty = self.kernel.replace(result, var, arg.original.value, 0)?;
            f.value = self.kernel.apply(f.value, arg.original.value, 0)?;
        }
        Ok(f)
    }
}
