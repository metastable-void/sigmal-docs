// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Constructor {
    key: Rc<Symbol>,
    types: usize,
    fields: usize,
}

// Every alternative accounts for the same owners. A kept owner returns
// to its original binding instead of occupying a payload field.
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Variants {
    pub(super) arms: BTreeMap<Rc<Symbol>, Vec<Grant>>,
    kept: Option<Rc<Symbol>>,
    pub(super) home: Option<Home>,
    pub(super) owners: Origins,
    pub(super) loans: Origins,
    pub(super) exclusive: Origins,
    pub(super) depth: usize,
    pub(super) cost: usize,
}

impl Variants {
    // DECISION(2026-12-25): A nested standard Result may carry a moved owner in both payloads. Why: the outer outcomes then account for every path. Rejected: a copyable inner error (it could leave the owner unaccounted for).
    // shortcut: an inner outcome cannot keep the original owner; add path-specific contracts when that is needed.
    fn nested_owner_result(
        k: &mut Kernel,
        ty: Id,
        domain: Id,
        owner: usize,
    ) -> Result<Option<Grant>> {
        let Some(profile) = k.indices else {
            return Ok(None);
        };
        let (_, args) = k.spine(ty)?;
        let [_, ok, err] = args.as_slice() else {
            return Ok(None);
        };
        let expected = k.specialize(profile.result.value, &args[1..], 0)?;
        if !k.equal(ty, expected, 0)? || !k.equal(*ok, domain, 0)? || !k.equal(*err, domain, 0)? {
            return Ok(None);
        }
        let mut sum = Self::default();
        sum.owners.insert(owner);
        sum.arms
            .insert(Rc::new(Symbol::from("Ok")), alloc::vec![Owner(owner)]);
        sum.arms
            .insert(Rc::new(Symbol::from("Err")), alloc::vec![Owner(owner)]);
        sum.summarize();
        Ok(Some(Sum(Box::new(sum))))
    }

    pub(super) fn contract(
        k: &mut Kernel,
        ty: Id,
        [success, failure]: [&[Retained]; 2],
        inputs: &[Input],
        domains: &[Id],
        moved: Option<(usize, [bool; 2])>,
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
        if let Some((i, keeps)) = moved {
            let mut sum = Self::default();
            sum.owners.insert(i);
            for (index, key) in keys.into_iter().enumerate() {
                let key = Rc::new(Symbol::from(key));
                let fields = if keeps[index] {
                    if sum.kept.replace(key.clone()).is_some() {
                        return Err(Diagnostic::unsupported("both outcomes keep the owner"));
                    }
                    match types.get(index) {
                        Some(&ty) if copyable(k, ty) => alloc::vec![Scalar],
                        None => Vec::new(),
                        _ => {
                            return Err(Diagnostic::unsupported(
                                "expected a copyable error or result",
                            ));
                        }
                    }
                } else {
                    let Some(&payload) = types.get(index) else {
                        return Err(Diagnostic::new(0..0, "Option.None must keep the owner"));
                    };
                    if k.equal(domains[i], payload, 0)? {
                        alloc::vec![Owner(i)]
                    } else if let Some(nested) =
                        Self::nested_owner_result(k, payload, domains[i], i)?
                    {
                        alloc::vec![nested]
                    } else {
                        return Err(Diagnostic::new(
                            0..0,
                            "outcome must return the owner or keep it",
                        ));
                    }
                };
                sum.arms.insert(key, fields);
            }
            sum.summarize();
            return Ok(Some(Sum(Box::new(sum))));
        }
        // A plain share contract can lend the entire container as one handle.
        if failure.is_empty()
            && let Some(loan) = success.first()
            && let Some(&domain) = domains.get(loan.from)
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
        if let Some(home) = &self.home {
            self.cost += home.path.len();
        }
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

    // Only flat alternatives can be tracked independently. Aggregates and
    // captures use the conservative whole-source summary above.
    // shortcut: a sealed choice uses whole-source loans, track members to allow disjoint writes.
    pub(super) fn byte_fields(&self) -> Option<impl Iterator<Item = &Grant>> {
        if self.arms.len() > 2 || !self.owners.is_empty() {
            return None;
        }
        let mut ranged = false;
        for fields in self.arms.values() {
            match fields.as_slice() {
                [Ranged(_)] => ranged = true,
                [] | [Scalar | View(_) | Unique(_)] => {}
                _ => return None,
            }
        }
        ranged.then(|| self.arms.values().flatten())
    }

    pub(super) fn empty_result(&self) -> Grant {
        let mut sum = Self::default();
        for (key, fields) in &self.arms {
            let payload = fields
                .iter()
                .map(|field| match field {
                    View(_) => View(Origins::new()),
                    Unique(_) => Unique(Origins::new()),
                    Ranged(loan) => Ranged(loan.clone()),
                    _ => Scalar,
                })
                .collect();
            sum.arms.insert(key.clone(), payload);
        }
        sum.summarize();
        Sum(Box::new(sum))
    }

    // A single known alternative can leave an owner in its original
    // binding. Carry that fact with the value across joins and local moves.
    pub(super) fn keep(
        &mut self,
        k: &mut Kernel,
        owner: usize,
        slots: &mut BTreeMap<Slot, Grant>,
    ) -> Result<()> {
        if self.owners.is_empty()
            && self.arms.len() == 1
            && let Some((key, fields)) = self.arms.first_key_value()
            && matches!(fields.as_slice(), [] | [Scalar])
        {
            k.spend(slots.len())?;
            for (&slot, grant) in slots {
                if let Some(path) = grant.take_owner(k, owner)? {
                    self.kept = Some(key.clone());
                    self.home = Some(Home { slot, path });
                    self.owners.insert(owner);
                    self.summarize();
                    break;
                }
            }
        }
        Ok(())
    }

    pub(super) fn only_owner(&self) -> Option<usize> {
        if self.owners.len() == 1 {
            return self.owners.first().copied();
        }
        None
    }

    pub(super) fn kept_owner(&self) -> Option<usize> {
        self.kept.as_ref()?;
        self.only_owner()
    }

    pub(super) fn covers(&self, actual: &Self) -> bool {
        if self.owners != actual.owners {
            return false;
        }
        actual.arms.iter().all(|(key, fields)| {
            if (self.kept.as_ref() == Some(key)) != (actual.kept.as_ref() == Some(key)) {
                return false;
            }
            match (self.arms.get(key).map(Vec::as_slice), fields.as_slice()) {
                (Some([]), []) | (Some([Scalar]), [Scalar]) => true,
                (Some([Owner(i)]), [Owner(j)]) => i == j,
                (Some([Sum(expected)]), [Sum(actual)]) => expected.covers(actual),
                (Some([Ranged(expected)]), [Ranged(found)]) => expected == found,
                (Some([View(allowed)]), [View(sources)])
                | (Some([Unique(allowed)]), [Unique(sources)]) => {
                    !sources.is_empty() && sources.is_subset(allowed)
                }
                _ => false,
            }
        })
    }

    // Standard contracts list success before failure, regardless of key order.
    fn outcome_index(key: &Symbol) -> usize {
        usize::from(matches!(key, Symbol::Text(s) if s == "Err" || s == "None"))
    }

    pub(super) fn narrow(
        &mut self,
        usage: &mut Usage<'_>,
        narrowed: [Option<&Extent>; 2],
        args: &[(&Expr, &Expr)],
    ) -> Result<()> {
        if narrowed == [None; 2] {
            return Ok(());
        }
        usage.kernel.spend(self.cost)?;
        for (key, fields) in &mut self.arms {
            if let Some(extent) = narrowed[Self::outcome_index(key)] {
                let [field] = fields.as_mut_slice() else {
                    return Err(Diagnostic::unsupported("missing byte view payload"));
                };
                *field = usage.narrow_result(extent, core::mem::replace(field, Moved), args)?;
            }
        }
        self.summarize();
        Ok(())
    }

    pub(super) fn retains(&self, i: usize) -> [bool; 2] {
        let mut flags = [false; 2];
        for (key, fields) in &self.arms {
            flags[Self::outcome_index(key)] = match fields.as_slice() {
                [Ranged(loan)] => loan.sources.contains(&i),
                [View(sources) | Unique(sources)] => sources.contains(&i),
                [Owner(owner)] => i == *owner,
                [Sum(inner)] => inner.owners.contains(&i),
                _ => false,
            };
        }
        flags
    }

    fn retarget_owner(&mut self, from: usize, to: usize) {
        if self.owners.remove(&from) {
            self.owners.insert(to);
        }
        for field in self.arms.values_mut().flatten() {
            match field {
                Owner(i) if *i == from => *i = to,
                Sum(inner) => inner.retarget_owner(from, to),
                _ => {}
            }
        }
        self.summarize();
    }

    pub(super) fn retain(&mut self, outcomes: [bool; 2], actual: &Grant) -> Result<()> {
        if self.arms.len() != outcomes.len() {
            return Err(Diagnostic::unsupported("missing loan outcome"));
        }
        for (key, fields) in &mut self.arms {
            if !outcomes[Self::outcome_index(key)] {
                continue;
            }
            let [field] = fields.as_mut_slice() else {
                return Err(Diagnostic::unsupported("missing loan payload"));
            };
            field.retain_loan(actual)?;
        }
        self.summarize();
        Ok(())
    }
}

impl Grant {
    // At a join only an owner held directly or in independent fields can
    // stay with the caller. An alias or a pending result supplies no owner.
    fn take_owner(&mut self, k: &mut Kernel, owner: usize) -> Result<Option<Vec<Rc<Symbol>>>> {
        match self {
            Owner(i) if *i == owner => {
                *self = Moved;
                return Ok(Some(Vec::new()));
            }
            Parts(row) if row.owners.contains(&owner) => {
                k.spend(row.fields.len())?;
                for (key, grant) in &mut row.fields {
                    if let Some(mut path) = grant.take_owner(k, owner)? {
                        row.owners.remove(&owner);
                        row.incomplete = true;
                        path.push(key.clone());
                        return Ok(Some(path));
                    }
                }
            }
            _ => {}
        }
        Ok(None)
    }

    fn restore(&mut self, k: &mut Kernel, path: &[Rc<Symbol>], owner: usize) -> Result<()> {
        let missing = || Diagnostic::unsupported("original owner binding is unavailable");
        match (self, path.split_last()) {
            (slot @ Moved, None) => *slot = Owner(owner),
            (Parts(row), Some((key, rest))) if row.incomplete => {
                k.spend(row.fields.len())?;
                row.fields
                    .get_mut(key)
                    .ok_or_else(missing)?
                    .restore(k, rest, owner)?;
                if !row.owners.insert(owner) {
                    return Err(missing());
                }
                row.incomplete = row.fields.values().any(Grant::incomplete);
                row.check_loans()?;
            }
            _ => return Err(missing()),
        }
        Ok(())
    }
}

impl Usage<'_> {
    // The declaration fixes each outcome before specialization. Substitute
    // the caller's owner even when both payload types now happen to agree.
    pub(super) fn transfer(
        &mut self,
        declared: &Variants,
        owner: usize,
        arg: &Expr,
    ) -> Result<Grant> {
        let mut sum = declared.clone();
        if sum.kept.is_some() {
            let (_, slot, path) = self.place(arg)?;
            let slot = slot.ok_or_else(|| {
                Diagnostic::unsupported(
                    "conditional moves need a named binding or one of its fields",
                )
            })?;
            self.kernel.spend(path.len())?;
            sum.home = Some(Home {
                slot,
                path: path.into_iter().map(|(key, _)| key).collect(),
            });
        }
        let original = sum
            .only_owner()
            .ok_or_else(|| Diagnostic::unsupported("missing moved owner in result contract"))?;
        sum.retarget_owner(original, owner);
        Ok(Sum(Box::new(sum)))
    }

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
                Scalar | Owner(_) | Sum(_) | View(_) | Unique(_) | Ranged(_) | Choice(_)
                | Parts(_) => {}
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
        if a.kept != b.kept || a.home != b.home {
            match (&a.kept, &b.kept) {
                (None, Some(k)) if !a.arms.contains_key(k) => {
                    a.kept = b.kept;
                    a.home = b.home;
                }
                (Some(k), None) if !b.arms.contains_key(k) => {}
                _ => {
                    return Err(Diagnostic::new(
                        span.clone(),
                        "incompatible owner destinations",
                    ));
                }
            }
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
        binders: &[PatternBinder],
        sum: &Variants,
    ) -> Result<()> {
        let tag = self.facts.label(key)?;
        let Some(fields) = sum.arms.get(&tag) else {
            if sum.owners.is_empty() && binders.iter().all(|b| b.name.is_none()) {
                return Ok(());
            }
            return Err(
                Diagnostic::unsupported("no tracked payload for this constructor").at(&key.span),
            );
        };
        // DECISION(2026-12-21): Restore a moved binding only on a consuming match. Why: the result holds its sole grant until the constructor is known.
        if sum.kept.as_ref() == Some(&tag) {
            let missing =
                || Diagnostic::new(key.span.clone(), "original owner binding is unavailable");
            let home = sum.home.as_ref().ok_or_else(missing)?;
            let owner = sum.kept_owner().ok_or_else(missing)?;
            let slot = self.slots.get_mut(&home.slot).ok_or_else(missing)?;
            slot.restore(self.kernel, &home.path, owner)
                .map_err(|e| e.at(&key.span))?;
        }
        if fields.len() != binders.len() {
            return Err(Diagnostic::new(
                key.span.clone(),
                "constructor payload size mismatch",
            ));
        }
        self.kernel.spend(fields.len())?;
        for (binder, grant) in binders.iter().zip(fields) {
            if let Some(name) = &binder.name {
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
