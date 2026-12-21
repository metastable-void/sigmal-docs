// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Constructor {
    key: Rc<Symbol>,
    types: usize,
    fields: usize,
}

// Every alternative owns the same grants. Only the constructor tells the
// consumer which payload position holds each one.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Variants {
    arms: BTreeMap<Rc<Symbol>, Vec<Grant>>,
    pub(super) owners: Origins,
    pub(super) depth: usize,
    pub(super) cost: usize,
}

impl Usage<'_> {
    pub(super) fn constructor(&mut self, mut value: Id) -> Result<Option<Grant>> {
        // Qualification of a generic nominal family forwards the public
        // parameters after the hidden brand. No stored field may be prefilled.
        let k = &mut self.kernel;
        let mut params = Vec::new();
        while let Node::Lam { var, body } = *k.get(value) {
            k.step(0)?;
            params.push(var);
            value = body;
        }
        let (head, args) = k.spine(value)?;
        let Node::Constructor(family, index) = *k.get(head) else {
            return Ok(None);
        };
        let def = k.family(family)?;
        if args.len() > def.parameters || !args.ends_with(&params) {
            return Ok(None);
        }
        let supplied = args.len() - params.len();
        let uniform = def.parameters;
        let (name, signature) = &def.constructors[index];
        let mut ty = *signature;
        let key = Rc::new(name.clone());
        if let [_, row] = args.as_slice()
            && params.is_empty()
            && index == 0
            && nominal::wrapper_level(k, family, *row)?.is_some()
        {
            return Ok(Some(Wrapper));
        }
        let mut arity = 0;
        while let Node::Pi { domain, result, .. } = *k.get(ty) {
            k.step(0)?;
            if (supplied..uniform).contains(&arity) && !matches!(k.get(domain), Node::Sort(_)) {
                return Ok(None);
            }
            arity += 1;
            ty = result;
        }
        let ctor = Constructor {
            key,
            types: uniform - supplied,
            fields: arity - uniform,
        };
        Ok(Some(self.construct(ctor, &[], 0)?))
    }

    pub(super) fn construct(
        &mut self,
        mut ctor: Constructor,
        args: &[(&Expr, &Expr)],
        d: usize,
    ) -> Result<Grant> {
        if args.len() <= ctor.types && args.len() < ctor.types + ctor.fields {
            ctor.types -= args.len();
            return Ok(Builder(ctor));
        }
        if args.len() != ctor.types + ctor.fields {
            return Err(Diagnostic::unsupported(
                "supply all stored constructor fields together",
            ));
        }
        let mut owners = Origins::new();
        let mut fields = Vec::with_capacity(ctor.fields);
        let mut depth = 0;
        let mut cost = 1 + ctor.fields;
        for (_, arg) in &args[ctor.types..] {
            let value = self.eval(arg, Demand::Value, d)?;
            match &value {
                Never => return Ok(Never),
                Scalar | Owner(_) | Sum(_) => {}
                Parts(row) if row.loans.is_empty() && row.exclusive.is_empty() => {}
                _ => {
                    return Err(Diagnostic::unsupported(
                        "expected an owned or copied constructor field",
                    )
                    .at(&arg.span));
                }
            }
            for owner in value.owners() {
                self.kernel.spend(1)?;
                if !owners.insert(owner) {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "duplicate owner in a constructor",
                    ));
                }
            }
            depth = depth.max(value.depth());
            cost += value.copy_cost();
            fields.push(value);
        }
        self.kernel.step(depth + 1)?;
        Ok(Sum(Box::new(Variants {
            arms: BTreeMap::from([(ctor.key, fields)]),
            cost: cost + owners.len(),
            depth: depth + 1,
            owners,
        })))
    }

    pub(super) fn join_variants(
        &mut self,
        a: &mut Variants,
        b: Variants,
        span: &Range<usize>,
    ) -> Result<()> {
        self.kernel.spend(a.cost + b.cost)?;
        if a.owners != b.owners {
            return Err(Diagnostic::new(
                span.clone(),
                "match arms return incompatible owners",
            ));
        }
        a.depth = a.depth.max(b.depth);
        for (key, fields) in b.arms {
            if let Some(prior) = a.arms.get_mut(&key) {
                if fields.len() != prior.len() {
                    return Err(Diagnostic::new(
                        span.clone(),
                        "constructor payload size mismatch",
                    ));
                }
                for (old, new) in prior.iter_mut().zip(fields) {
                    self.join_result(old, new, span)?;
                }
            } else {
                a.arms.insert(key, fields);
            }
        }
        a.cost = a.owners.len() + a.arms.len();
        for field in a.arms.values().flatten() {
            a.cost += 1 + field.copy_cost();
        }
        Ok(())
    }

    pub(super) fn unpack(
        &mut self,
        key: &Key,
        binders: &[Option<Key>],
        sum: &Variants,
    ) -> Result<()> {
        let tag = self.facts.label(key)?;
        let Some(fields) = sum.arms.get(&tag) else {
            if sum.owners.is_empty() && binders.iter().all(Option::is_none) {
                return Ok(());
            }
            return Err(
                Diagnostic::unsupported("no tracked payload for this constructor").at(&key.span),
            );
        };
        if fields.len() != binders.len() {
            return Err(Diagnostic::new(
                key.span.clone(),
                "constructor payload size mismatch",
            ));
        }
        self.kernel.spend(fields.len())?;
        for (binder, grant) in binders.iter().zip(fields) {
            if let Some(name) = binder {
                self.kernel.spend(grant.copy_cost())?;
                self.bind(Slot::Local(name.span.start), grant.clone())?;
            } else if grant.owns() {
                return Err(
                    Diagnostic::unsupported("discarding an owner requires cleanup").at(&key.span),
                );
            }
        }
        Ok(())
    }
}
