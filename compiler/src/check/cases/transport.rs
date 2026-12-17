// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// Given a subject at index m and a local ys : F m, a branch at index
// i can receive a fresh y : F i. The motive becomes \ j q -> F j -> R.
// Applying the eliminator to ys discharges the extra argument.
pub(super) struct Argument {
    original: Item,
    family: Id,
    positions: Vec<usize>,
    slots: Vec<Id>,
}

impl Argument {
    // The local can use the subject's indices in a different order, or
    // use only some of them. Keep the same positions in every arm.
    fn domain(&self, kernel: &mut Kernel, indices: &[Id]) -> Result<Id> {
        let mut ty = self.family;
        for &i in &self.positions {
            ty = kernel.apply(ty, indices[i], 0)?;
        }
        Ok(ty)
    }
}

impl Checker<'_> {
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
        let mut positions = BTreeMap::new();
        for (i, &index) in indices.iter().enumerate() {
            self.kernel.step(0)?;
            if !matches!(self.kernel.get(index), Node::Var) || positions.insert(index, i).is_some()
            {
                return Ok(args);
            }
        }
        let varies = |id: &Id| positions.contains_key(id);
        for &term in [family.head, result]
            .iter()
            .chain(&family.args[..family.parameters])
        {
            if self.kernel.free_variables(term)?.iter().any(varies) {
                return Ok(args);
            }
        }
        let mut seen = BTreeSet::new();
        for &item in env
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
            // Peel only direct index variables. Every remaining argument
            // must be a fixed parameter, so the universe stays constant.
            let mut base = item.ty;
            let mut order = Vec::new();
            while let Node::App(f, x) = *self.kernel.get(base)
                && let Some(&i) = positions.get(&x)
            {
                self.kernel.step(0)?;
                order.push(i);
                base = f;
            }
            if order.is_empty() || self.kernel.free_variables(base)?.iter().any(varies) {
                continue;
            }
            let (head, params) = self.kernel.spine(base)?;
            if matches!(self.kernel.get(head), Node::Family(f) if f.parameters == params.len()) {
                order.reverse();
                args.push(Argument {
                    original: item,
                    family: base,
                    positions: order,
                    slots: Vec::new(),
                });
            }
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
        for arg in args {
            let ty = arg.domain(self.kernel, &args_ty[family.parameters..])?;
            let value = scope.fresh_binder(self.kernel, ty)?;
            scope
                .transported
                .insert(arg.original.value, Item { ty, value });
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
        let mut body = result;
        for arg in used.iter().rev() {
            let domain = arg.domain(self.kernel, &indices)?;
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
