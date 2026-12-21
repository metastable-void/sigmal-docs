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
        success: &[Retained],
        failure: &[Retained],
        inputs: &[Input],
        domains: &[Id],
        result: &Grant,
    ) -> Result<Option<Rc<Self>>> {
        for loan in success.iter().chain(failure) {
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
            if !failure.is_empty()
                || success.len() != 1
                || !matches!(result, View(_) | Unique(_) | Ranged(_))
            {
                return Err(Diagnostic::unsupported("return one byte view directly"));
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

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Loan {
    pub(super) sources: Origins,
    pub(super) exclusive: bool,
    // Only the caller can instantiate a parameter's extent.
    pub(super) window: Option<Window>,
}

impl Extent {
    pub(super) fn formal(&self, i: usize) -> Grant {
        Ranged(Rc::new(Loan {
            sources: Origins::from([i]),
            exclusive: self.exclusive,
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
            window: None,
        })))
    }
}

impl Loan {
    fn concrete(sources: Origins, exclusive: bool, window: Window) -> Result<Rc<Self>> {
        if sources.len() != 1 {
            return Err(Diagnostic::unsupported(
                "a byte range needs a single source",
            ));
        }
        Ok(Rc::new(Self {
            sources,
            exclusive,
            window: Some(window),
        }))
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

    fn overlaps(&self, k: &mut Kernel, other: &Self) -> Result<bool> {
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

impl Usage<'_> {
    pub(super) fn check_bytes(
        &mut self,
        source: usize,
        demand: Demand,
        shared: bool,
    ) -> Result<()> {
        self.kernel.spend(self.borrowed.bytes.len())?;
        for (slot, loan) in &self.borrowed.bytes {
            if shared && !loan.exclusive || !loan.sources.contains(&source) {
                continue;
            }
            if slot.is_some_and(|s| !matches!(self.slots.get(&s), Some(Ranged(_)))) {
                continue;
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
        let (sources, exclusive) = match result {
            View(sources) => (sources, false),
            Unique(sources) => (sources, true),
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
                (loan.sources.clone(), loan.exclusive)
            }
            _ => return Err(Diagnostic::unsupported("expected a borrowed vector result")),
        };
        Ok(Ranged(Loan::concrete(sources, exclusive, window)?))
    }

    pub(super) fn borrow_bytes(
        &mut self,
        extent: &Extent,
        arg: &Expr,
        args: &[(&Expr, &Expr)],
        d: usize,
    ) -> Result<Rc<Loan>> {
        let receiver = self.receiver(arg, d)?;
        if receiver.slot.is_none() {
            return Err(Diagnostic::unsupported(
                "a byte borrow needs a named vector",
            ));
        }
        if let Ranged(parent) = &receiver.grant
            && parent.window.is_none()
        {
            let slots = self
                .holder(args[extent.start].1)
                .zip(self.holder(args[extent.length].1));
            let declared = parent.sources.first().and_then(|i| self.ranges.get(i));
            if declared.is_none()
                || slots.as_ref() != declared
                || extent.exclusive && !parent.exclusive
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
            return Ok(child);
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
        Loan::concrete(sources, extent.exclusive, window)
    }

    pub(super) fn lookup(&mut self, args: &[(&Expr, &Expr)], d: usize) -> Result<Grant> {
        let [(_, element), _, (_, vector), (_, index)] = args else {
            return Err(Diagnostic::unsupported(
                "supply all four arguments to lookup",
            ));
        };
        let grant = self.eval(vector, Demand::Shared, d)?;
        let window = match &grant {
            View(_) if scalar(self.facts.value(element)?) => None,
            Ranged(loan) => Some(loan.window.as_ref().ok_or_else(|| {
                Diagnostic::unsupported("cannot establish a byte index within a symbolic range")
            })?),
            _ => {
                return Err(
                    Diagnostic::unsupported("expected a borrowed vector of scalars")
                        .at(&vector.span),
                );
            }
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
        if let Some(window) = window {
            let i = fin_index(self.kernel, self.facts.value(index)?)?;
            if !window.contains(self.kernel, &i)? {
                return Err(Diagnostic::new(
                    index.span.clone(),
                    "index outside the borrowed byte range",
                ));
            }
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
