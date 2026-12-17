// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

impl Checker<'_> {
    // The profile expresses the sort of Acc using the kernel's existing
    // maximum of two levels. Joined is private to this checked declaration.
    pub(super) fn accessibility(&mut self) -> Result<(Item, Item)> {
        let k = &mut self.kernel;
        let a = k.put(Node::Var)?;
        let r = k.put(Node::Var)?;
        let binders = [(a, NAT), (r, NAT)];
        let level = k.max(a, r)?;
        let sort = k.put(Node::Sort(level))?;
        let higher = k.next(level)?;
        let ty = k.put(Node::Sort(higher))?;
        let joined = Item {
            value: k.lambdas(&binders, sort)?,
            ty: k.products(&binders, ty)?,
        };
        let mut env = Env::default();
        env.names.insert(
            "Nat".into(),
            Item {
                value: NAT,
                ty: TYPE,
            },
        );
        env.names.insert("Joined".into(), joined);
        let src = parser::parse(include_str!("accessibility.sigmal"))?;
        let lib = self.term(&src, &mut env, None, 0)?;
        Ok((
            self.field(lib, &"Acc".into())?,
            self.field(lib, &"wfRec".into())?,
        ))
    }

    // Expand the clause with the same two checked values available at
    // .std.core. Neither local bindings nor defaults choose this recursor.
    pub(super) fn decrease(
        &mut self,
        clause: &Expr,
        env: &mut Env,
        (x, domain): (Id, Id),
        result: Id,
        level: Id,
        depth: usize,
    ) -> Result<Item> {
        let Form::Decrease(name, source, body) = &clause.kind else {
            unreachable!()
        };
        let name = self.key(name, env, depth)?;
        let proof = self.term(source, env, None, depth)?;
        let std = self.root("std".into(), depth)?;
        let core = self.field(std, &"core".into())?;
        let acc = self.field(core, &"Acc".into())?;
        let rec = self.field(core, &"wfRec".into())?;
        let k = &mut self.kernel;
        let (_, args) = k.spine(proof.ty)?;
        let invalid = || {
            Diagnostic::new(
                source.span.clone(),
                "expected a standard Acc witness for the final parameter",
            )
        };
        let [_, a, r, _, relation, _] = args[..] else {
            return Err(invalid());
        };
        let expected = k.specialize(acc.value, &[a, r, domain, relation, x], 0)?;
        if !k.equal(proof.ty, expected, 0)? {
            return Err(invalid());
        }
        for value in [a, r, relation, level] {
            if k.mentions(value, x)? {
                return Err(Diagnostic::new(
                    clause.span.clone(),
                    "the relation and universe levels must be fixed before the final parameter",
                ));
            }
        }
        if !finite(k, level, 0)? {
            return Err(Diagnostic::new(
                clause.span.clone(),
                "the result of wfRec requires a finite universe level",
            ));
        }

        // At current x, the callback takes y and evidence of R y x.
        let y = k.put(Node::Var)?;
        let edge = k.put(Node::Var)?;
        let evidence = k.specialize(relation, &[y, x], 0)?;
        let smaller = k.replace(result, x, y, 0)?;
        let callback = k.products(&[(y, domain), (edge, evidence)], smaller)?;
        let down = env.fresh_binder(k, callback, None)?;
        env.names.insert(
            name,
            Item {
                value: down,
                ty: callback,
            },
        );
        let checked = self.term(body, env, Some(result), depth)?;

        let k = &mut self.kernel;
        let motive = k.put(Node::Lam {
            var: x,
            body: result,
        })?;
        let step = k.lambdas(&[(x, domain), (down, callback)], checked.value)?;
        let value = k.specialize(
            rec.value,
            &[a, r, level, domain, relation, motive, step, x, proof.value],
            0,
        )?;
        Ok(Item { value, ty: result })
    }
}

// A bound over a variable can exceed every finite level. A maximum or
// successor of finite levels is still a valid level argument to wfRec.
fn finite(k: &mut Kernel, level: Id, depth: usize) -> Result<bool> {
    k.step(depth)?;
    Ok(match *k.get(level) {
        Node::Bound(..) => false,
        Node::Next { base, .. } => finite(k, base, depth + 1)?,
        Node::Max(a, b) => finite(k, a, depth + 1)? && finite(k, b, depth + 1)?,
        _ => true,
    })
}
