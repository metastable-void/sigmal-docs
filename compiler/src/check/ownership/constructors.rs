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
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Variants {
    arms: BTreeMap<Rc<Symbol>, Vec<Grant>>,
    pub(super) owners: Origins,
    pub(super) loans: Origins,
    pub(super) exclusive: Origins,
    pub(super) depth: usize,
    pub(super) cost: usize,
}

impl Variants {
    pub(super) fn contract(
        k: &mut Kernel,
        ty: Id,
        [success, failure]: [&[Id]; 2],
        inputs: &[Input],
        domains: &[Id],
    ) -> Result<Option<Grant>> {
        let Some(profile) = k.indices else {
            return Ok(None);
        };
        // The first argument is the hidden brand. Conversion checks it too.
        let (_, args) = k.spine(ty)?;
        let (family, keys) = match args.as_slice() {
            [_, _] => (profile.option, ["Some", "None"]),
            [_, _, _] => (profile.result, ["Ok", "Err"]),
            _ => return Ok(None),
        };
        let types = &args[1..];
        let expected = k.specialize(family.value, types, 0)?;
        if !k.equal(ty, expected, 0)? {
            return Ok(None);
        }
        // A plain share contract can lend the entire container as one handle.
        if failure.is_empty()
            && let Some(&loan) = success.first()
            && let Some(&domain) = domains.get(origin(k, loan)?.0)
            && k.equal(domain, ty, 0)?
        {
            return Ok(None);
        }
        let second = match types.get(1) {
            Some(&error) => alloc::vec![outcome(k, failure, error, inputs, domains)?],
            None if failure.is_empty() => Vec::new(),
            None => return Err(Diagnostic::unsupported("Option.None cannot retain a loan")),
        };
        let first = outcome(k, success, types[0], inputs, domains)?;
        let mut sum = Self::default();
        for (key, fields) in keys.into_iter().zip([alloc::vec![first], second]) {
            sum.arms.insert(Rc::new(key.into()), fields);
        }
        sum.summarize();
        Ok(Some(Sum(Box::new(sum))))
    }

    // Before a match each source needs the strongest access of any arm.
    // Keep the individual fields intact for the consuming pattern.
    fn summarize(&mut self) {
        self.loans.clear();
        self.exclusive.clear();
        self.depth = 1;
        self.cost = self.owners.len() + self.arms.len();
        for field in self.arms.values().flatten() {
            self.depth = self.depth.max(1 + field.depth());
            self.cost += 1 + field.copy_cost();
            if let Some(sources) = field.shared() {
                self.loans.extend(sources);
            }
            if let Some(sources) = field.exclusive() {
                self.exclusive.extend(sources);
            }
        }
        self.loans.retain(|i| !self.exclusive.contains(i));
        self.cost += self.loans.len() + self.exclusive.len();
    }

    pub(super) fn empty_result(&self) -> Grant {
        let mut sum = Self::default();
        for (key, fields) in &self.arms {
            let payload = fields
                .iter()
                .map(|field| match field {
                    View(_) => View(Origins::new()),
                    Unique(_) => Unique(Origins::new()),
                    _ => Scalar,
                })
                .collect();
            sum.arms.insert(key.clone(), payload);
        }
        sum.summarize();
        Sum(Box::new(sum))
    }

    pub(super) fn covers(&self, actual: &Self) -> bool {
        actual.arms.iter().all(|(key, fields)| {
            match (self.arms.get(key).map(Vec::as_slice), fields.as_slice()) {
                (Some([]), []) | (Some([Scalar]), [Scalar]) => true,
                (Some([View(allowed)]), [View(sources)])
                | (Some([Unique(allowed)]), [Unique(sources)]) => {
                    !sources.is_empty() && sources.is_subset(allowed)
                }
                _ => false,
            }
        })
    }

    // The checked contract and its call template have the same two keys,
    // including the empty arm. Keep these flags in map order in both.
    pub(super) fn retains(&self, i: usize) -> [bool; 2] {
        let mut flags = [false; 2];
        for (held, fields) in flags.iter_mut().zip(self.arms.values()) {
            *held = matches!(fields.as_slice(),
                [View(sources) | Unique(sources)] if sources.contains(&i));
        }
        flags
    }

    pub(super) fn retain(&mut self, outcomes: [bool; 2], origins: &Origins) -> Result<()> {
        if self.arms.len() != outcomes.len() {
            return Err(Diagnostic::unsupported("missing loan outcome"));
        }
        for (fields, held) in self.arms.values_mut().zip(outcomes) {
            if !held {
                continue;
            }
            let [View(set) | Unique(set)] = fields.as_mut_slice() else {
                return Err(Diagnostic::unsupported("missing loan payload"));
            };
            set.extend(origins);
        }
        self.summarize();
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
        let mut owners = Origins::new();
        let mut fields = Vec::with_capacity(ctor.fields);
        for (_, arg) in &args[ctor.types..] {
            let value = self.eval(arg, Demand::Value, d)?;
            match &value {
                Never => {
                    self.borrowed = before;
                    return Ok(Never);
                }
                Scalar | Owner(_) | Sum(_) | View(_) | Unique(_) | Parts(_) => {}
                _ => {
                    return Err(Diagnostic::unsupported(
                        "expected an owner, a view or a copyable constructor field",
                    )
                    .at(&arg.span));
                }
            }
            self.borrowed.reserve(&value, None, self.kernel)?;
            for owner in value.owners() {
                self.kernel.spend(1)?;
                if !owners.insert(owner) {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "duplicate owner in a constructor",
                    ));
                }
            }
            fields.push(value);
        }
        self.borrowed = before;
        let mut sum = Variants {
            arms: BTreeMap::from([(ctor.key, fields)]),
            owners,
            ..Variants::default()
        };
        sum.summarize();
        self.kernel.step(sum.depth)?;
        Ok(Sum(Box::new(sum)))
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
        for (key, fields) in b.arms {
            if let Some(prior) = a.arms.get_mut(&key) {
                if fields.len() != prior.len() {
                    return Err(Diagnostic::new(
                        span.clone(),
                        "constructor payload size mismatch",
                    ));
                }
                let mut exclusive = Origins::new();
                let mut shared = Origins::new();
                for (old, new) in prior.iter_mut().zip(fields) {
                    self.join_result(old, new, span)?;
                    if let Some(sources) = old.exclusive() {
                        add_exclusive_fields(&mut exclusive, sources, self.kernel, span)?;
                    }
                    if let Some(sources) = old.shared() {
                        shared.extend(sources);
                    }
                }
                if !exclusive.is_disjoint(&shared) {
                    return Err(
                        Diagnostic::unsupported("overlapping shared and exclusive fields").at(span),
                    );
                }
            } else {
                a.arms.insert(key, fields);
            }
        }
        a.summarize();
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
