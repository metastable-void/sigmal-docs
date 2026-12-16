// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// Given a subject at index m and a local ys : F m, a branch at index
// i can receive a fresh y : F i. The motive becomes \ j q -> F j -> R.
// Applying the eliminator to ys discharges the extra argument.
pub(super) struct Argument {
    original: Item,
    family: Id,
    slots: Vec<Id>,
}

impl Checker<'_> {
    pub(super) fn transport_arguments(
        &mut self,
        family: &Instance,
        env: &Env,
        result: Id,
    ) -> Result<Vec<Argument>> {
        let mut args = Vec::new();
        let [index] = family.args[family.parameters..] else {
            return Ok(args);
        };
        let Node::App(subject, _) = *self.kernel.get(family.input.ty) else {
            return Ok(args);
        };
        if !matches!(self.kernel.get(index), Node::Var)
            || self.kernel.mentions(subject, index)?
            || self.kernel.mentions(result, index)?
        {
            return Ok(args);
        }
        let mut seen = BTreeSet::new();
        for &item in env
            .names
            .values()
            .chain(env.defaults.iter().map(|d| &d.item))
        {
            self.kernel.step(0)?;
            let Node::App(base, last) = *self.kernel.get(item.ty) else {
                continue;
            };
            if last != index
                || item.value == family.input.value
                || !matches!(self.kernel.get(item.value), Node::Var)
                || !seen.insert(item.value)
                || self.kernel.mentions(base, index)?
                || self.kernel.mentions(result, item.value)?
            {
                continue;
            }
            // With all parameters fixed, varying a family index preserves
            // the result universe. An arbitrary function need not do so.
            let (head, params) = self.kernel.spine(base)?;
            if matches!(self.kernel.get(head), Node::Family(f) if f.parameters == params.len()) {
                args.push(Argument {
                    original: item,
                    family: base,
                    slots: Vec::new(),
                });
            }
        }
        args.sort_by_key(|a| a.original.value);
        Ok(args)
    }

    pub(super) fn transport_arm(
        &mut self,
        args: &mut [Argument],
        scope: &mut Env,
        pattern: &Pattern,
    ) -> Result<()> {
        if args.is_empty() {
            return Ok(());
        }
        let Node::App(_, index) = *self.kernel.get(pattern.constructor.ty) else {
            unreachable!()
        };
        for arg in args {
            let ty = self.kernel.apply(arg.family, index, 0)?;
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
        let index = self.kernel.put(Node::Var)?;
        let mut body = result;
        for arg in used.iter().rev() {
            let domain = self.kernel.apply(arg.family, index, 0)?;
            let var = self.kernel.put(Node::Var)?;
            body = self.kernel.put(Node::Pi {
                var,
                domain,
                result: body,
            })?;
        }
        let subject = self.kernel.put(Node::Var)?;
        let body = self.kernel.put(Node::Lam { var: subject, body })?;
        let motive = self.kernel.put(Node::Lam { var: index, body })?;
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
