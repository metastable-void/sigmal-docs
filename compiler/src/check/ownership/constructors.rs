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
    pub(super) loans: Origins,
    pub(super) depth: usize,
    pub(super) cost: usize,
}

// Publish lists success before failure, regardless of constructor sort order.
const OUTCOMES: [&str; 2] = ["Ok", "Err"];

impl Variants {
    pub(super) fn contract(
        k: &mut Kernel,
        ty: Id,
        [success, failure]: [&[Id]; 2],
        inputs: &[Input],
        domains: &[Id],
    ) -> Result<Option<Grant>> {
        let (Some(profile), Some((_, types))) = (k.indices, k.split_args::<2>(ty)) else {
            return Ok(None);
        };
        let expected = k.specialize(profile.result.value, &types, 0)?;
        if !k.equal(ty, expected, 0)? {
            return Ok(None);
        }
        // A whole Result can itself be the handle in a plain share contract.
        if failure.is_empty()
            && let Some(&loan) = success.first()
            && let Some(&domain) = domains.get(origin(k, loan)?.0)
            && k.equal(domain, ty, 0)?
        {
            return Ok(None);
        }
        let ok = outcome(k, success, types[0], inputs, domains)?;
        let err = outcome(k, failure, types[1], inputs, domains)?;
        if matches!(ok, Unique(_)) || matches!(err, Unique(_)) {
            return Err(Diagnostic::unsupported("exclusive Result payload"));
        }
        Ok(Some(Self::result([ok, err])))
    }

    fn result(payloads: [Grant; 2]) -> Grant {
        let mut loans = Origins::new();
        let mut arms = BTreeMap::new();
        let mut cost = 2 * OUTCOMES.len();
        for (key, payload) in OUTCOMES.into_iter().zip(payloads) {
            if let View(sources) = &payload {
                loans.extend(sources);
                cost += sources.len();
            }
            arms.insert(Rc::new(key.into()), alloc::vec![payload]);
        }
        Sum(Box::new(Self {
            cost: cost + loans.len(),
            arms,
            owners: Origins::new(),
            loans,
            depth: 1,
        }))
    }

    pub(super) fn empty_result(&self) -> Grant {
        Self::result(
            OUTCOMES.map(|key| match self.arms[&Symbol::from(key)].as_slice() {
                [Scalar] => Scalar,
                _ => View(Origins::new()),
            }),
        )
    }

    pub(super) fn covers(&self, actual: &Self) -> bool {
        actual.arms.iter().all(|(key, fields)| {
            match (self.arms.get(key).map(Vec::as_slice), fields.as_slice()) {
                (Some([Scalar]), [Scalar]) => true,
                (Some([View(allowed)]), [View(sources)]) => {
                    !sources.is_empty() && sources.is_subset(allowed)
                }
                _ => false,
            }
        })
    }

    pub(super) fn retains(&self, i: usize) -> [bool; 2] {
        OUTCOMES.map(|tag| {
            matches!(self.arms.get(&Symbol::from(tag)).map(Vec::as_slice),
                     Some([View(sources)]) if sources.contains(&i))
        })
    }

    pub(super) fn retain(&mut self, outcomes: [bool; 2], origins: &Origins) -> Result<()> {
        for (tag, held) in OUTCOMES.into_iter().zip(outcomes) {
            if !held {
                continue;
            }
            let Some([View(set)]) = self.arms.get_mut(&Symbol::from(tag)).map(Vec::as_mut_slice)
            else {
                return Err(Diagnostic::unsupported("missing Result loan payload"));
            };
            self.cost -= set.len();
            set.extend(origins);
            self.cost += set.len();
        }
        self.cost -= self.loans.len();
        self.loans.extend(origins);
        self.cost += self.loans.len();
        Ok(())
    }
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
        self.kernel.spend(self.borrowed.len())?;
        let before = self.borrowed.clone();
        let mut loans = Origins::new();
        let mut owners = Origins::new();
        let mut fields = Vec::with_capacity(ctor.fields);
        let mut depth = 0;
        let mut cost = 1 + ctor.fields;
        for (_, arg) in &args[ctor.types..] {
            let value = self.eval(arg, Demand::Value, d)?;
            match &value {
                Never => {
                    self.borrowed = before;
                    return Ok(Never);
                }
                Scalar | Owner(_) | Sum(_) | View(_) => {}
                Parts(row) if row.exclusive.is_empty() => {}
                _ => {
                    return Err(Diagnostic::unsupported(
                        "expected an owner, a shared view or a copyable constructor field",
                    )
                    .at(&arg.span));
                }
            }
            if let Some(sources) = value.shared() {
                self.borrowed.reserve(&value, None, self.kernel)?;
                loans.extend(sources);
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
        self.borrowed = before;
        self.kernel.step(depth + 1)?;
        Ok(Sum(Box::new(Variants {
            arms: BTreeMap::from([(ctor.key, fields)]),
            cost: cost + owners.len() + loans.len(),
            loans,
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
        a.loans.extend(b.loans);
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
        a.cost = a.owners.len() + a.loans.len() + a.arms.len();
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
