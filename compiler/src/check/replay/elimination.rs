// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

impl Replay<'_, '_> {
    pub(super) fn eliminate(&mut self, args: &[Term], d: usize) -> Result<Item> {
        let [
            Uint(n),
            Uint(level),
            params,
            motive,
            branches,
            indices,
            subject,
        ] = args
        else {
            return Err(invalid());
        };
        let mut instance = *self.families.get(*n as usize).ok_or_else(invalid)?;
        let head = instance.value;
        let parameters = list(params)?;
        if parameters.len() != self.checker.kernel.family(head)?.parameters {
            return Err(Diagnostic::new(0..0, "wrong number of family parameters"));
        }
        let mut values = Vec::new();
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
        let expected = self.checker.kernel.natural(Nat::Small((*level).into()))?;
        if !self.checker.kernel.equal(inferred, expected, 0)? {
            return Err(Diagnostic::new(0..0, "wrong motive universe"));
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
            let index = k.family(head)?.index(&key(name)?)?;
            let ctor = k.constructor(head, index, &values[..parameters.len()])?;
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
        binders.push((k.put(Node::Var)?, hypothesis(k, motive, tree, 0)?));
    }
    Ok((k.products(&binders, result)?, recursive))
}

// Follow exactly the child paths that reduction will use. If a record
// supplies only one recursive answer the arm receives that answer directly.
fn hypothesis(k: &mut Kernel, motive: Id, tree: Children, d: usize) -> Result<Id> {
    k.step(d)?;
    match tree {
        Children::Leaf(child) => k.apply_motive(motive, child, d),
        Children::Function(var, domain, body) => {
            let result = hypothesis(k, motive, *body, d + 1)?;
            k.put(Node::Pi {
                var,
                domain,
                result,
            })
        }
        Children::Record(fields) => {
            let mut row = Vec::new();
            for (name, tree) in fields {
                let ty = hypothesis(k, motive, tree, d + 1)?;
                row.push(Field {
                    name,
                    var: k.put(Node::Var)?,
                    ty,
                });
            }
            if let [only] = row.as_slice() {
                Ok(only.ty)
            } else {
                k.put(Node::Row(row))
            }
        }
    }
}
