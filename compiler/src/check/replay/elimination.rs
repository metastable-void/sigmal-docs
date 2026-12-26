// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

impl Replay<'_, '_> {
    pub(super) fn unwrap_record(
        &mut self,
        subject: &Term,
        motive: &Term,
        arm: &Term,
        d: usize,
    ) -> Result<Item> {
        let input = self.term(subject, d)?;
        let Some((head, args)) = self.checker.wrapper(input.ty)? else {
            return Err(Diagnostic::new(0..0, "expected a nominal record"));
        };
        let family = self.checker.instance(input)?;
        let motive = self.term(motive, d)?;
        self.checker.motive_level(&family, motive)?;
        let k = &mut *self.checker.kernel;
        let ctor = k.constructor(head, 0, &args)?;
        let (ty, _) = branch_type(k, ctor, 0, motive.value)?;
        let arm = self.at(arm, ty, d)?;
        let result = self.checker.kernel.apply_motive(motive.value, input, 0)?;
        self.checker.finish_match(
            &family,
            Some(motive.value),
            result,
            alloc::vec![arm.value],
            false,
        )
    }

    pub(super) fn eliminate(&mut self, args: &[Term], d: usize) -> Result<Item> {
        let (n, level, params, motive, branches, indices, subject) = match args {
            [
                Uint(n),
                Uint(level),
                params,
                motive,
                branches,
                indices,
                subject,
            ] => (*n, Some(*level), params, motive, branches, indices, subject),
            [Uint(n), params, motive, branches, indices, subject] => {
                (*n, None, params, motive, branches, indices, subject)
            }
            _ => return Err(invalid()),
        };
        let mut instance = *self.families.get(n as usize).ok_or_else(invalid)?;
        // A profile slot can already supply a brand and record payload.
        // The package supplies only the remaining public parameters.
        let (head, mut values) = self.checker.kernel.spine(instance.value)?;
        let fixed = self.checker.kernel.family(head)?.parameters;
        let parameters = list(params)?;
        if values.len() + parameters.len() != fixed {
            return Err(Diagnostic::new(0..0, "wrong number of family parameters"));
        }
        for t in parameters.iter().chain(list(indices)?) {
            let arg = self.term(t, d)?;
            instance = self.checker.apply_checked(instance, arg)?;
            values.push(arg.value);
        }
        if !matches!(self.checker.kernel.get(instance.ty), Node::Sort(_)) {
            return Err(Diagnostic::new(0..0, "missing family indices"));
        }
        let input = self.at(subject, instance.value, d)?;
        let family = self.checker.instance(input)?;
        let motive = self.term(motive, d)?;
        let inferred = self.checker.motive_level(&family, motive)?;
        if let Some(level) = level {
            let expected = self.checker.kernel.natural(Nat::Small(level.into()))?;
            if !self.checker.kernel.equal(inferred, expected, 0)? {
                return Err(Diagnostic::new(0..0, "wrong motive universe"));
            }
        }

        // A known scrutinee may select one arm only after every arm checks.
        let branches = list(branches)?;
        let mut arms = alloc::vec![None;branches.len()];
        let mut recursive = false;
        for branch in branches {
            let [name, body] = list(branch)? else {
                return Err(invalid());
            };
            let k = &mut *self.checker.kernel;
            let name = key(name, &self.sites, &self.locals, k)?;
            let index = k.family(head)?.index(&name)?;
            let ctor = k.constructor(head, index, &values[..fixed])?;
            let (ty, uses_children) = branch_type(k, ctor, index, motive.value)?;
            recursive |= uses_children;
            let slot = arms.get_mut(index).ok_or_else(invalid)?;
            *slot = Some(self.at(body, ty, d)?.value);
        }
        let arms = arms
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(invalid)?;
        let ty = self.checker.kernel.apply_motive(motive.value, input, 0)?;
        self.checker
            .finish_match(&family, Some(motive.value), ty, arms, recursive)
    }
}

pub(super) fn branch_type(
    k: &mut Kernel,
    mut ctor: Item,
    index: usize,
    motive: Id,
) -> Result<(Id, bool)> {
    let mut fields = Vec::new();
    let mut binders = Vec::new();
    while let Node::Pi {
        var,
        domain,
        result,
    } = *k.get(ctor.ty)
    {
        let value = k.put(Node::Var)?;
        ctor.value = k.apply(ctor.value, value, 0)?;
        ctor.ty = k.replace(result, var, value, 0)?;
        fields.push(value);
        binders.push((value, domain));
    }
    let result = k.apply_motive(motive, ctor, 0)?;
    let children = k.children(ctor.ty, index, &fields, 0)?;
    let recursive = !children.is_empty();
    for (_, tree) in children {
        binders.push((
            k.put(Node::Var)?,
            tree.hypothesis(k, &|k, child, d| k.apply_motive(motive, child, d), 0)?,
        ));
    }
    Ok((k.products(&binders, result)?, recursive))
}
