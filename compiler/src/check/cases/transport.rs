// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// For a local xs : Vec A (f m), infer the motive \ j q -> Vec A (f j) -> R.
// Each arm receives a fresh xs at its own index. The match is then applied
// to the original xs.
pub(super) struct Argument {
    original: Item,
    slots: Vec<Id>,
}

impl ArmSlot {
    // An unused local can have an arbitrarily expensive index. Specialize
    // it only when the arm asks for a different type. Cloned scopes share
    // the checked binder in its original position in the telescope.
    fn resolve(&self, kernel: &mut Kernel) -> Result<Item> {
        if let Some(&item) = self.checked.get() {
            return Ok(item);
        }
        let ty = kernel.rewrite(self.original_ty, &self.indices, 0)?;
        Ok(*self.checked.get_or_init(|| Item {
            value: self.value,
            ty,
        }))
    }
}

impl Checker<'_> {
    pub(in crate::check) fn local_at(
        &mut self,
        env: &Env,
        item: Item,
        expected: Option<Id>,
    ) -> Result<Item> {
        if let Some(ty) = expected
            && let Some(slot) = env.transported.get(&item.value)
            && !self.kernel.equal(ty, item.ty, 0)?
        {
            let bound = slot.resolve(self.kernel)?;
            if self.kernel.equal(ty, bound.ty, 0)? {
                return Ok(bound);
            }
        }
        Ok(item)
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
        // An index can call f m for f : Nat -> Nat. In g m xs, a captured
        // xs : Vec A m would still have its old length after replacing m.
        // Follow binder types in order to catch indirect dependencies too.
        let mut stable = BTreeSet::new();
        for binder in env.known_binders() {
            self.kernel.step(0)?;
            if !varies(&binder.value)
                && self
                    .kernel
                    .free_variables(binder.ty)?
                    .iter()
                    .all(|v| stable.contains(v))
            {
                stable.insert(binder.value);
            }
        }
        let mut seen = BTreeSet::new();
        'locals: for &item in env
            .names
            .values()
            .chain(env.defaults.iter().map(|d| &d.item))
        {
            self.kernel.step(0)?;
            if !matches!(self.kernel.get(item.ty), Node::App(..))
                || item.value == family.input.value
                || varies(&item.value)
                || !matches!(self.kernel.get(item.value), Node::Var)
                || !seen.insert(item.value)
                || self.kernel.mentions(result, item.value)?
            {
                continue;
            }
            if !self.kernel.free_variables(item.ty)?.iter().any(varies) {
                continue;
            }
            let (head, args_ty) = self.kernel.spine(item.ty)?;
            let Node::Family(def) = self.kernel.get(head) else {
                continue;
            };
            // A family's universe can depend on its uniform parameters.
            // Only the indices may change inside the motive.
            let (params, terms) = args_ty.split_at(def.parameters);
            for &fixed in core::iter::once(&head).chain(params) {
                if self.kernel.free_variables(fixed)?.iter().any(varies) {
                    continue 'locals;
                }
            }
            for &term in terms {
                for var in self.kernel.free_variables(term)? {
                    if !varies(var) && !stable.contains(var) {
                        continue 'locals;
                    }
                }
            }
            args.push(Argument {
                original: item,
                slots: Vec::new(),
            });
        }
        args.sort_by_key(|a| a.original.value);
        Ok(args)
    }

    pub(super) fn transport_arm(
        &mut self,
        family: &Instance,
        args: &mut [Argument],
        scope: &mut Env,
        pattern: &Pattern,
    ) -> Result<()> {
        if args.is_empty() {
            return Ok(());
        }
        let (_, args_ty) = self.kernel.spine(pattern.constructor.ty)?;
        let indices = Rc::new(
            family.args[family.parameters..]
                .iter()
                .copied()
                .zip(args_ty.into_iter().skip(family.parameters))
                .collect(),
        );
        for arg in args {
            let value = self.kernel.put(Node::Var)?;
            let slot = Rc::new(ArmSlot {
                value,
                original_ty: arg.original.ty,
                indices: Rc::clone(&indices),
                checked: OnceCell::new(),
            });
            scope.binders.push(Binder::Carried(Rc::clone(&slot)));
            scope.transported.insert(arg.original.value, slot);
            arg.slots.push(value);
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
        let mut used = Vec::new();
        for arg in args {
            for ((_, arm), &slot) in arms.iter().zip(&arg.slots) {
                if self.kernel.mentions(*arm, slot)? {
                    used.push(arg);
                    break;
                }
            }
        }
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
        let substitution = family.args[family.parameters..]
            .iter()
            .copied()
            .zip(indices.iter().copied())
            .collect();
        let mut body = result;
        for arg in used.iter().rev() {
            let domain = self.kernel.rewrite(arg.original.ty, &substitution, 0)?;
            let var = self.kernel.put(Node::Var)?;
            body = self.kernel.put(Node::Pi {
                var,
                domain,
                result: body,
            })?;
        }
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
