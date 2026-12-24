// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// The two numbers in Extent.Bytes select parameters, not offsets.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Extent {
    start: usize,
    length: usize,
    capacity: Nat,
    exclusive: bool,
}

impl Extent {
    pub(super) fn input(k: &mut Kernel, mode: Id, extent: Id, domain: Id) -> Result<Input> {
        let mode = access(k, mode)?;
        let (tag, args) = fields(k, extent)?;
        if tag == "Whole" && args.is_empty() {
            return Ok(mode);
        }
        let ("Bytes", [start, length]) = (tag, args.as_slice()) else {
            return Err(Diagnostic::unsupported("expected a byte range or Whole"));
        };
        let invalid = || Diagnostic::new(0..0, "invalid byte range parameter");
        let start = position(k, *start).ok_or_else(invalid)?;
        let length = position(k, *length).ok_or_else(invalid)?;
        let packet =
            || Diagnostic::unsupported("byte loans need a standard Vec U8 with a known length");
        let profile = k.indices.ok_or_else(packet)?;
        let (_, [_, capacity]) = k.split_args(domain).ok_or_else(packet)?;
        if !matches!(k.get(capacity), Node::Natural(_)) {
            return Err(packet());
        }
        let expected = k.specialize(profile.vector.value, &[U8, capacity], 0)?;
        if !k.equal(domain, expected, 0)? {
            return Err(packet());
        }
        Ok(Input::Bytes(Rc::new(Self {
            start,
            length,
            capacity: natural(k, capacity)?,
            exclusive: mode == Input::Exclusive,
        })))
    }

    pub(super) fn narrowing(
        k: &mut Kernel,
        retained: &[Retained],
        inputs: &[Input],
        domains: &[Id],
    ) -> Result<Option<Rc<Self>>> {
        for loan in retained {
            let Some(id) = loan.narrowed else { continue };
            let source = &inputs[loan.from];
            let Input::Bytes(inner) = Self::input(k, loan.access, id, domains[loan.from])? else {
                if matches!(source, Input::Bytes(_)) {
                    return Err(Diagnostic::new(
                        0..0,
                        "a byte loan cannot retain the whole vector",
                    ));
                }
                continue;
            };
            inner.validate(inputs, domains)?;
            if retained.len() != 1 {
                return Err(Diagnostic::unsupported(
                    "a byte view needs one source per outcome",
                ));
            }
            if let Input::Bytes(outer) = source
                && outer.start == inner.start
                && outer.length == inner.length
            {
                return Ok(None);
            }
            return Ok(Some(inner));
        }
        Ok(None)
    }

    pub(super) fn parameters(&self, params: &[Option<&Key>]) -> Option<(Slot, Slot)> {
        Some((
            Slot::Local(params[self.start]?.span.start),
            Slot::Local(params[self.length]?.span.start),
        ))
    }

    pub(super) fn validate(&self, inputs: &[Input], domains: &[Id]) -> Result<()> {
        for i in [self.start, self.length] {
            if inputs.get(i) != Some(&Input::Copy) || domains[i] != NAT {
                return Err(Diagnostic::new(
                    0..0,
                    "a byte range needs copied Nat parameters",
                ));
            }
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Window {
    start: Nat,
    len: Nat,
}

// Only this exact holder can authorize an overlapping access. A weak
// reference lets a child identify the grant without keeping it alive.
#[derive(Clone)]
pub(super) struct Parent {
    pub(super) slot: Slot,
    pub(super) path: Rc<[Selector]>,
    loan: alloc::rc::Weak<Loan>,
}

impl Parent {
    pub(super) fn new(slot: Slot, path: &[Selector], loan: &Rc<Loan>) -> Self {
        Self {
            slot,
            path: path.into(),
            loan: Rc::downgrade(loan),
        }
    }

    fn names(&self, slot: Slot, loan: &Rc<Loan>) -> bool {
        self.slot == slot && self.loan.as_ptr() == Rc::as_ptr(loan)
    }

    pub(super) fn below(&self, (slot, path): Place<'_>) -> bool {
        // Selectors run from the leaf back to the binding.
        self.slot == slot
            && self.path.len() >= path.len()
            && self
                .path
                .iter()
                .rev()
                .zip(path.iter().rev())
                .all(|(a, b)| a.0 == b.0)
    }
}

impl PartialEq for Parent {
    fn eq(&self, other: &Self) -> bool {
        self.slot == other.slot && self.path == other.path && self.loan.ptr_eq(&other.loan)
    }
}
impl Eq for Parent {}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Loan {
    pub(super) sources: Origins,
    pub(super) exclusive: bool,
    pub(super) parents: Rc<[Parent]>,
    pub(super) window: Option<Window>,
}

impl Extent {
    pub(super) fn formal(&self, i: usize) -> Grant {
        Ranged(Rc::new(Loan {
            sources: Origins::from([i]),
            exclusive: self.exclusive,
            parents: Rc::default(),
            window: None,
        }))
    }

    pub(super) fn retained(&self, i: usize, mode: Input) -> Result<Grant> {
        if mode == Input::Exclusive && !self.exclusive {
            return Err(Diagnostic::new(
                0..0,
                "retained access exceeds the parameter's borrow",
            ));
        }
        Ok(Ranged(Rc::new(Loan {
            sources: Origins::from([i]),
            exclusive: mode == Input::Exclusive,
            parents: Rc::default(),
            window: None,
        })))
    }
}

impl Loan {
    fn concrete(
        sources: Origins,
        exclusive: bool,
        window: Window,
        parents: Rc<[Parent]>,
    ) -> Result<Rc<Self>> {
        if sources.len() != 1 {
            return Err(Diagnostic::unsupported(
                "a byte range needs a single source",
            ));
        }
        Ok(Rc::new(Self {
            sources,
            exclusive,
            parents,
            window: Some(window),
        }))
    }

    pub(super) fn concrete_window(&self) -> Result<&Window> {
        self.window
            .as_ref()
            .ok_or_else(|| Diagnostic::unsupported("expected a concrete byte view"))
    }

    pub(super) fn access(self: &Rc<Self>, exclusive: bool) -> Grant {
        if self.exclusive && !exclusive {
            Ranged(Rc::new(Self {
                exclusive: false,
                ..(**self).clone()
            }))
        } else {
            Ranged(self.clone())
        }
    }
}

fn natural(k: &Kernel, id: Id) -> Result<Nat> {
    match k.get(id) {
        Node::Natural(n) => Ok(n.clone()),
        _ => Err(Diagnostic::unsupported(
            "expected a known natural number for a byte range",
        )),
    }
}

impl Window {
    fn fits(&self, k: &mut Kernel, size: &Nat) -> Result<bool> {
        Ok(&self.start <= size && self.len <= size.distance(k, &self.start)?)
    }

    fn within(&self, k: &mut Kernel, parent: &Self) -> Result<bool> {
        Ok(self.start >= parent.start
            && self.len <= parent.len
            && self.start.distance(k, &parent.start)? <= parent.len.distance(k, &self.len)?)
    }

    fn contains(&self, k: &mut Kernel, index: &Nat) -> Result<bool> {
        Ok(index >= &self.start && index.distance(k, &self.start)? < self.len)
    }

    pub(super) fn overlaps(&self, k: &mut Kernel, other: &Self) -> Result<bool> {
        let first = (&self.start).max(&other.start);
        Ok(self.contains(k, first)? && other.contains(k, first)?)
    }
}

impl Facts {
    fn value(&self, e: &Expr) -> Result<Id> {
        self.values
            .get(&(e.span.start, e.span.end))
            .copied()
            .flatten()
            .ok_or_else(|| {
                Diagnostic::unsupported(
                    "expected a known element type, byte offset, count or index",
                )
                .at(&e.span)
            })
    }
}

impl Grant {
    // A container may cross a scope boundary without exposing its payload.
    pub(super) fn visit_parents(
        &self,
        k: &mut Kernel,
        mut visit: impl FnMut(&Parent) -> Result<()>,
    ) -> Result<()> {
        k.spend(self.copy_cost())?;
        let mut pending = alloc::vec![self];
        while let Some(grant) = pending.pop() {
            match grant {
                Ranged(loan) => {
                    for parent in loan.parents.iter() {
                        k.spend(parent.path.len())?;
                        visit(parent)?;
                    }
                }
                Choice(choice) => {
                    for loan in &choice.loans {
                        for parent in loan.parents.iter() {
                            k.spend(parent.path.len())?;
                            visit(parent)?;
                        }
                    }
                }
                Parts(row) => pending.extend(row.fields.values()),
                Sum(sum) => pending.extend(sum.arms.values().flatten()),
                Callable(call) => {
                    for parent in &call.parents {
                        k.spend(parent.path.len())?;
                        visit(parent)?;
                    }
                    pending.push(&call.result);
                }
                _ => {}
            }
        }
        Ok(())
    }
}

impl Usage<'_> {
    pub(super) fn check_parents(&mut self, value: &Grant, span: &Range<usize>) -> Result<()> {
        value.visit_parents(self.kernel, |parent| {
            let live = match self
                .slots
                .get(&parent.slot)
                .and_then(|g| g.at(&parent.path))
            {
                Some(Ranged(loan)) => parent.names(parent.slot, loan),
                Some(Choice(choice)) => choice
                    .loans
                    .iter()
                    .any(|loan| parent.names(parent.slot, loan)),
                _ => false,
            };
            if live {
                Ok(())
            } else {
                Err(Diagnostic::new(
                    span.clone(),
                    "byte reborrow outlives its parent",
                ))
            }
        })
    }

    // Even an empty child needs its parent. Consult each current holder,
    // since a field may have moved since the scope snapshot was taken.
    pub(super) fn check_move(&mut self, place: Place<'_>, span: &Range<usize>) -> Result<()> {
        let check = |p: &Parent| {
            if p.below(place) {
                Err(Diagnostic::new(
                    span.clone(),
                    "releasing the parent conflicts with a live byte borrow",
                ))
            } else {
                Ok(())
            }
        };
        self.kernel.spend(self.borrowed.parent_holders.len())?;
        for slot in &self.borrowed.parent_holders {
            if let Some(value) = self.slots.get(slot) {
                value.visit_parents(self.kernel, check)?;
            }
        }
        for p in &self.borrowed.temporary_parents {
            self.kernel.spend(1 + p.path.len())?;
            check(p)?;
        }
        Ok(())
    }

    pub(super) fn check_bytes(
        &mut self,
        source: usize,
        demand: Demand,
        shared: bool,
        parents: &[Parent],
    ) -> Result<()> {
        self.kernel
            .spend(self.borrowed.bytes.len() + self.borrowed.byte_rows.len())?;
        // Consult the current fields so a scope snapshot cannot revive a moved loan.
        let packed = self.borrowed.byte_rows.iter().flat_map(|&slot| {
            let loans = match self.slots.get(&slot) {
                Some(Parts(row)) => row.bytes.get(&source),
                _ => None,
            };
            loans
                .into_iter()
                .flatten()
                .map(move |loan| (Some(slot), loan))
        });
        for (slot, loan) in self
            .borrowed
            .bytes
            .iter()
            .map(|(s, l)| (*s, l))
            .chain(packed)
        {
            self.kernel.spend(1)?;
            if shared && !loan.exclusive || !loan.sources.contains(&source) {
                continue;
            }
            if slot.is_some_and(|s| {
                !matches!(
                    self.slots.get(&s),
                    Some(Ranged(_) | Choice(_) | Sum(_) | Parts(_))
                )
            }) {
                continue;
            }
            if let Some(s) = slot {
                self.kernel.spend(parents.len())?;
                if parents.iter().any(|p| p.names(s, loan)) {
                    continue;
                }
            }
            if let (Demand::Bytes(wanted, _), Some(held)) = (demand, &loan.window)
                && !wanted.overlaps(self.kernel, held)?
            {
                continue;
            }
            return Err(Diagnostic::new(
                0..0,
                "access conflicts with a live byte borrow",
            ));
        }
        Ok(())
    }

    fn window(&mut self, extent: &Extent, args: &[(&Expr, &Expr)]) -> Result<Window> {
        let window = Window {
            start: natural(self.kernel, self.facts.value(args[extent.start].1)?)?,
            len: natural(self.kernel, self.facts.value(args[extent.length].1)?)?,
        };
        if !window.fits(self.kernel, &extent.capacity)? {
            return Err(Diagnostic::new(
                0..0,
                "byte range exceeds the vector length",
            ));
        }
        Ok(window)
    }

    pub(super) fn narrow_result(
        &mut self,
        extent: &Extent,
        result: Grant,
        args: &[(&Expr, &Expr)],
    ) -> Result<Grant> {
        let window = self.window(extent, args)?;
        let (sources, exclusive, parents) = match result {
            View(sources) => (sources, false, Rc::default()),
            Unique(sources) => (sources, true, Rc::default()),
            Ranged(loan) => {
                let parent = loan.window.as_ref().ok_or_else(|| {
                    Diagnostic::unsupported("cannot narrow a symbolic byte range")
                })?;
                if !window.within(self.kernel, parent)? {
                    return Err(Diagnostic::new(
                        0..0,
                        "result retains bytes the call did not borrow",
                    ));
                }
                (loan.sources.clone(), loan.exclusive, loan.parents.clone())
            }
            Choice(choice) => {
                if choice.loans.is_empty() {
                    return Err(Diagnostic::unsupported("empty byte view choice"));
                }
                let mut narrowed = LoanChoice::default();
                for loan in &choice.loans {
                    if loan.exclusive || !window.within(self.kernel, loan.concrete_window()?)? {
                        return Err(Diagnostic::new(
                            0..0,
                            "result retains bytes the call did not borrow",
                        ));
                    }
                    let child = Loan::concrete(
                        loan.sources.clone(),
                        false,
                        window.clone(),
                        loan.parents.clone(),
                    )?;
                    if !narrowed.push(&child, self.kernel)? {
                        return Err(Diagnostic::unsupported(
                            "cannot retain a nonconcrete shared byte choice",
                        ));
                    }
                }
                return Ok(Choice(Box::new(narrowed)));
            }
            _ => return Err(Diagnostic::unsupported("expected a borrowed vector result")),
        };
        Ok(Ranged(Loan::concrete(sources, exclusive, window, parents)?))
    }

    fn concrete_view(&mut self, expr: &Expr) -> Result<Option<(Parent, Rc<Loan>)>> {
        let (_, slot, path) = self.place(expr)?;
        let Some(slot) = slot else { return Ok(None) };
        self.kernel.spend(path.len())?;
        let Some(Ranged(loan)) = self.slots.get(&slot).and_then(|g| g.at(&path)) else {
            return Ok(None);
        };
        Ok(loan
            .window
            .as_ref()
            .map(|_| (Parent::new(slot, &path, loan), loan.clone())))
    }

    fn reborrow(
        &mut self,
        (place, parent): (Parent, Rc<Loan>),
        window: Window,
        exclusive: bool,
        span: &Range<usize>,
        outside: &'static str,
    ) -> Result<Rc<Loan>> {
        let outer = parent.concrete_window()?;
        if !window.within(self.kernel, outer)? {
            return Err(Diagnostic::new(span.clone(), outside));
        }
        if exclusive && !parent.exclusive {
            return Err(Diagnostic::new(
                span.clone(),
                "a shared byte view cannot lend exclusively",
            ));
        }
        self.kernel.spend(parent.parents.len() + 1)?;
        let mut parents = parent.parents.to_vec();
        parents.push(place.clone());
        let mut child = Ranged(Loan::concrete(
            parent.sources.clone(),
            exclusive,
            window,
            parents.into(),
        )?);
        let demand = if exclusive {
            Demand::Exclusive
        } else {
            Demand::Shared
        };
        let Ranged(loan) = self.read(
            &mut child,
            &[],
            Some((place.slot, &place.path)),
            demand,
            span,
        )?
        else {
            return Err(Diagnostic::unsupported("expected a byte view"));
        };
        Ok(loan)
    }

    pub(super) fn borrow_bytes(
        &mut self,
        extent: &Extent,
        arg: &Expr,
        args: &[(&Expr, &Expr)],
        d: usize,
    ) -> Result<Grant> {
        let (_, slot, path) = self.place(arg)?;
        if let Some(slot) = slot
            && let Some(Choice(choice)) = self.slots.get(&slot).and_then(|g| g.at(&path))
        {
            let loans = choice.loans.clone();
            if loans.is_empty() {
                return Err(Diagnostic::unsupported("empty byte view choice"));
            }
            let window = self.window(extent, args)?;
            let mut children = LoanChoice::default();
            for loan in loans {
                let parent = Parent::new(slot, &path, &loan);
                let child = self.reborrow(
                    (parent, loan),
                    window.clone(),
                    extent.exclusive,
                    &arg.span,
                    "reborrow must fit within its parent byte range",
                )?;
                if !children.push(&child, self.kernel)? {
                    return Err(Diagnostic::unsupported(
                        "cannot reborrow a nonconcrete shared byte choice",
                    ));
                }
            }
            return Ok(Choice(Box::new(children)));
        }
        if let Some(slot) = slot
            && let Some(Ranged(loan)) = self.slots.get(&slot).and_then(|g| g.at(&path))
            && loan.window.is_some()
        {
            let parent = (Parent::new(slot, &path, loan), loan.clone());
            let window = self.window(extent, args)?;
            return self
                .reborrow(
                    parent,
                    window,
                    extent.exclusive,
                    &arg.span,
                    "reborrow must fit within its parent byte range",
                )
                .map(Ranged);
        }
        let receiver = self.receiver(
            arg,
            if extent.exclusive {
                // Take a named view used through an inline block or match.
                Demand::Value
            } else {
                Demand::Shared
            },
            d,
        )?;
        let receiver = if receiver.slot.is_none() && !receiver.path.is_empty() {
            Receiver {
                slot: None,
                grant: self.project(
                    receiver,
                    if extent.exclusive {
                        Demand::Value
                    } else {
                        Demand::Shared
                    },
                    &arg.span,
                )?,
                path: Vec::new(),
            }
        } else {
            receiver
        };
        if let Ranged(parent) = &receiver.grant
            && parent.window.is_none()
        {
            // DECISION(2026-12-25): A temporary may transfer one unchanged formal range. Why: its source and copied selector bindings stay stable without a holder.
            if extent.exclusive && !parent.exclusive {
                return Err(Diagnostic::new(
                    arg.span.clone(),
                    "a shared byte view cannot lend exclusively",
                ));
            }
            let slots = self
                .holder(args[extent.start].1)
                .zip(self.holder(args[extent.length].1));
            let declared = parent.sources.first().and_then(|i| self.ranges.get(i));
            if parent.sources.len() != 1
                || !parent.parents.is_empty()
                || declared.is_none()
                || slots.as_ref() != declared
            {
                return Err(Diagnostic::unsupported(
                    "forward the same byte range without increasing access",
                ));
            }
            let demand = if extent.exclusive {
                Demand::Exclusive
            } else {
                Demand::Shared
            };
            let Ranged(child) = self.project(receiver, demand, &arg.span)? else {
                return Err(Diagnostic::unsupported("expected a byte range"));
            };
            return Ok(Ranged(child));
        }
        if receiver.slot.is_none() {
            // DECISION(2026-12-25): An inline child inherits its source and existing parents. Why: the temporary has no holder, and exclusive transfer has one definite loan. Rejected: inventing a parent slot (none can keep it live).
            let loans = match receiver.grant {
                Ranged(loan) => alloc::vec![loan],
                Choice(choice) => choice.loans,
                _ => {
                    return Err(Diagnostic::unsupported(
                        "a byte borrow needs a named vector or shared byte view",
                    ));
                }
            };
            if loans.is_empty() {
                return Err(Diagnostic::unsupported("empty byte view choice"));
            }
            if extent.exclusive {
                let [loan] = loans.as_slice() else {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "a byte view choice cannot lend exclusively",
                    ));
                };
                if !loan.exclusive {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "a shared byte view cannot lend exclusively",
                    ));
                }
                let window = self.window(extent, args)?;
                if !window.within(self.kernel, loan.concrete_window()?)? {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "reborrow must fit within its parent byte range",
                    ));
                }
                return Loan::concrete(loan.sources.clone(), true, window, loan.parents.clone())
                    .map(Ranged);
            }
            let window = self.window(extent, args)?;
            let mut children = LoanChoice::default();
            for loan in loans {
                if loan.exclusive || !window.within(self.kernel, loan.concrete_window()?)? {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        "reborrow must fit within its parent byte range",
                    ));
                }
                let child = Loan::concrete(
                    loan.sources.clone(),
                    false,
                    window.clone(),
                    loan.parents.clone(),
                )?;
                if !children.push(&child, self.kernel)? {
                    return Err(Diagnostic::unsupported(
                        "cannot reborrow a nonconcrete shared byte choice",
                    ));
                }
            }
            return if children.loans.len() == 1 {
                Ok(Ranged(children.loans.pop().expect("one byte loan")))
            } else {
                Ok(Choice(Box::new(children)))
            };
        }
        let window = self.window(extent, args)?;
        let demand = Demand::Bytes(&window, extent.exclusive);
        let grant = self.project(receiver, demand, &arg.span)?;
        let sources = match grant {
            Unique(sources) if extent.exclusive => sources,
            View(sources) if !extent.exclusive => sources,
            _ => {
                return Err(Diagnostic::new(
                    0..0,
                    "insufficient access for a byte borrow",
                ));
            }
        };
        Loan::concrete(sources, extent.exclusive, window, Rc::default()).map(Ranged)
    }

    pub(super) fn lookup(&mut self, args: &[(&Expr, &Expr)], d: usize) -> Result<Grant> {
        let [(_, element), _, (_, vector), (_, index)] = args else {
            return Err(Diagnostic::unsupported(
                "supply all four arguments to lookup",
            ));
        };
        // The checked Fin value identifies the byte before we check the
        // index expression's uses. Hold that byte while checking them.
        let outside = "index outside the borrowed byte range";
        let grant = if let Some(parent) = self.concrete_view(vector)? {
            let byte = Window {
                start: fin_index(self.kernel, self.facts.value(index)?)?,
                len: Nat::Small(1),
            };
            Ranged(self.reborrow(parent, byte, false, &index.span, outside)?)
        } else {
            let value = self.eval(vector, Demand::Shared, d)?;
            match &value {
                View(_) if scalar(self.facts.value(element)?) => {}
                Ranged(loan) => {
                    let window = loan.window.as_ref().ok_or_else(|| {
                        Diagnostic::unsupported(
                            "cannot establish a byte index within a symbolic range",
                        )
                    })?;
                    let i = fin_index(self.kernel, self.facts.value(index)?)?;
                    if !window.contains(self.kernel, &i)? {
                        return Err(Diagnostic::new(index.span.clone(), outside));
                    }
                }
                Choice(choice) => {
                    let i = fin_index(self.kernel, self.facts.value(index)?)?;
                    for loan in &choice.loans {
                        if !loan.concrete_window()?.contains(self.kernel, &i)? {
                            return Err(Diagnostic::new(index.span.clone(), outside));
                        }
                    }
                }
                _ => {
                    return Err(
                        Diagnostic::unsupported("expected a borrowed vector of scalars")
                            .at(&vector.span),
                    );
                }
            }
            value
        };
        self.kernel.spend(self.borrowed.len())?;
        let before = self.borrowed.clone();
        self.borrowed.reserve(&grant, None, self.kernel)?;
        let position = self.eval(index, Demand::Value, d)?;
        self.borrowed = before;
        if !matches!(position, Sum(ref sum) if sum.owners.is_empty() && sum.exclusive.is_empty() && sum.loans.is_empty())
        {
            return Err(Diagnostic::unsupported("expected a copyable Fin position").at(&index.span));
        }
        Ok(Scalar)
    }
}

// The ordinary type checker has already required the standard Fin family.
fn fin_index(k: &mut Kernel, mut id: Id) -> Result<Nat> {
    let mut index = Nat::Small(0);
    loop {
        k.step(0)?;
        let (tag, args) = fields(k, id)?;
        match (tag, args.as_slice()) {
            ("First", [_]) => return Ok(index),
            ("Next", [_, tail]) => {
                index = index.successor(k)?;
                id = *tail;
            }
            _ => return Err(Diagnostic::unsupported("expected a known Fin position")),
        }
    }
}
