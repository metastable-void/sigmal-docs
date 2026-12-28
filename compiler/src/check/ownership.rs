// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod bytes;
mod constructors;
use super::*;
use alloc::boxed::Box;
use bytes::{Extent, Loan, Window};
use constructors::{Constructor, Variants};
use core::{cell::RefCell, ops::Range};

type Origins = alloc::collections::BTreeSet<usize>;

#[derive(Clone, PartialEq, Eq)]
enum Input {
    Static,
    Move,
    Into(Rc<Symbol>),
    Bytes(Rc<Extent>),
    Shared,
    Exclusive,
    Copy,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Demand<'w> {
    Value,
    Discard,
    Shared,
    Exclusive,
    Invoke,
    Bytes(&'w Window, bool),
}

// A child reborrow suspends its parent. A call holds its arguments
// anonymously until it has finished checking the remaining arguments.
#[derive(Clone, Default)]
struct Live {
    shared: Origins,
    // A consuming match replaces one result's loans with its payload's loans.
    // Consult its slot so restoring an outer scope cannot revive a moved result.
    variants: Vec<Slot>,
    bytes: Vec<(Option<Slot>, Rc<Loan>)>,
    byte_rows: Vec<Slot>,
    parent_holders: Vec<Slot>,
    temporary_parents: Vec<bytes::Parent>,
    // Each validated reborrow suspends the preceding holder of that source.
    exclusive: BTreeMap<usize, Vec<Option<Slot>>>,
}

impl Live {
    fn len(&self) -> usize {
        self.shared.len()
            + self.variants.len()
            + self.bytes.len()
            + self.byte_rows.len()
            + self.parent_holders.len()
            + self.temporary_parents.len()
            + self.exclusive.values().map(Vec::len).sum::<usize>()
    }

    fn suspend(&mut self, sources: &Origins, holder: Option<Slot>) {
        for &i in sources {
            self.exclusive.entry(i).or_default().push(holder);
        }
    }

    fn reserve(&mut self, grant: &Grant, holder: Option<Slot>, k: &mut Kernel) -> Result<()> {
        if matches!(
            grant,
            Ranged(_) | Choice(_) | Parts(_) | Sum(_) | Callable(_)
        ) {
            let mut named = false;
            grant.visit_parents(k, |parent| {
                if holder.is_some() {
                    named = true;
                } else {
                    self.temporary_parents.push(parent.clone());
                }
                Ok(())
            })?;
            if named && let Some(slot) = holder {
                self.parent_holders.push(slot);
            }
        }
        if let Ranged(loan) = grant {
            self.bytes.push((holder, loan.clone()));
            return Ok(());
        }
        if let Choice(choice) = grant {
            k.spend(choice.loans.len())?;
            self.bytes
                .extend(choice.loans.iter().map(|loan| (holder, loan.clone())));
            return Ok(());
        }
        if let Sum(sum) = grant
            && let Some(fields) = sum.byte_fields()
        {
            k.spend(sum.cost)?;
            for field in fields {
                let loan = match field {
                    Ranged(loan) => loan.clone(),
                    View(sources) | Unique(sources) => Rc::new(Loan {
                        sources: sources.clone(),
                        exclusive: matches!(field, Unique(_)),
                        parents: Rc::default(),
                        window: None,
                    }),
                    _ => continue,
                };
                self.bytes.push((holder, loan));
            }
            return Ok(());
        }
        if let Parts(row) = grant
            && !row.bytes.is_empty()
        {
            if let Some(slot) = holder {
                self.byte_rows.push(slot);
            } else {
                k.spend(row.cost)?;
                self.bytes
                    .extend(row.bytes.values().flatten().map(|l| (None, l.clone())));
            }
        }
        if let Some(sources) = grant.shared() {
            k.spend(sources.len())?;
            if let (Sum(_), Some(slot)) = (grant, holder) {
                if !sources.is_empty() {
                    self.variants.push(slot);
                }
            } else {
                self.shared
                    .extend(sources.iter().filter(|i| !grant.byte_source(**i)));
            }
        }
        if let Some(sources) = grant.exclusive() {
            k.spend(sources.len())?;
            for &i in sources {
                if !grant.byte_source(i) {
                    self.exclusive.entry(i).or_default().push(holder);
                }
            }
        }
        Ok(())
    }
}

pub(super) struct Contract {
    value: Id,
    inputs: Vec<Input>,
    result: Grant,
    distinct_record_result: bool,
    // Check the producer against the original grant. Restrict it at each call.
    narrowed: [Option<Rc<Extent>>; 2],
}

// DECISION(2026-12-21): Track holders by binder and calls by declaration. Why: reduction can erase a move or equate functions with different contracts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Holder(Slot),
    External(Id),
    Definition(Id),
    Lambda(Id),
    Field(Id),
    Ambiguous,
}

// Wildcard targets share a source span. The ordinal identifies the local
// binding, while the resolved key identifies the selected field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Local(usize),
    Selected(usize, usize),
}

type Selector = (Rc<Symbol>, Id);
type Place<'a> = (Slot, &'a [Selector]);

#[derive(Clone, PartialEq, Eq)]
struct Home {
    slot: Slot,
    // Innermost key first, as in the receiver used to read the field.
    path: Vec<Rc<Symbol>>,
}

#[derive(Default)]
struct Facts {
    opens: BTreeMap<usize, Option<Vec<Selector>>>,
    uses: BTreeMap<usize, Fact>,
    labels: BTreeMap<usize, Option<Rc<Symbol>>>,
    values: BTreeMap<(usize, usize), Option<Id>>,
}

impl Facts {
    fn get(&self, at: &usize) -> Option<&Fact> {
        self.uses.get(at)
    }

    fn label(&self, key: &Key) -> Result<Rc<Symbol>> {
        self.labels
            .get(&key.span.start)
            .cloned()
            .flatten()
            .ok_or_else(|| Diagnostic::unsupported("missing or ambiguous field key").at(&key.span))
    }
}

#[derive(Clone, Default)]
pub(super) struct Trace {
    holders: BTreeMap<Symbol, Slot>,
    facts: Rc<RefCell<Facts>>,
}

// A deferred expression can be checked more than once. Only reuse a
// selection if every pass resolved the same fields.
fn remember<K: Ord, T: PartialEq>(map: &mut BTreeMap<K, Option<T>>, at: K, value: T) {
    map.entry(at)
        .and_modify(|old| {
            if old.as_ref() != Some(&value) {
                *old = None;
            }
        })
        .or_insert(Some(value));
}

impl Trace {
    pub(super) fn bind(&mut self, symbol: &Symbol, key: &Key) {
        self.holders
            .insert(symbol.clone(), Slot::Local(key.span.start));
    }

    pub(super) fn shadow(&mut self, symbol: &Symbol) {
        self.holders.remove(symbol);
    }

    pub(super) fn initializer(&mut self, name: &Symbol, expr: &Expr) {
        self.holders
            .insert(name.clone(), Slot::Local(expr.span.start));
    }

    pub(super) fn open(&mut self, expr: &Expr, fields: Vec<(Symbol, Symbol, Id)>) {
        let at = expr.span.start;
        let mut selectors = Vec::with_capacity(fields.len());
        for (i, (key, name, ty)) in fields.into_iter().enumerate() {
            self.holders.insert(name, Slot::Selected(at, i));
            selectors.push((Rc::new(key), ty));
        }
        remember(&mut self.facts.borrow_mut().opens, at, selectors);
    }

    pub(super) fn label(&self, key: &Key, name: &Symbol) {
        remember(
            &mut self.facts.borrow_mut().labels,
            key.span.start,
            Rc::new(name.clone()),
        );
    }

    pub(super) fn definition(&self, body: &Expr, marker: Id) {
        self.note(body.span.start, Fact::Definition(marker));
    }

    pub(super) fn lambda(&self, expr: &Expr, ty: Id) {
        self.note(expr.span.start, Fact::Lambda(ty));
    }

    pub(super) fn selected(&self, hole: &Range<usize>, registration: &Range<usize>) {
        self.note(hole.start, Fact::Holder(Slot::Local(registration.start)));
    }

    pub(super) fn value(&self, span: &Range<usize>, value: Id) {
        remember(
            &mut self.facts.borrow_mut().values,
            (span.start, span.end),
            value,
        );
    }

    fn note(&self, at: usize, fact: Fact) {
        let mut facts = self.facts.borrow_mut();
        let old = facts.uses.entry(at).or_insert(fact);
        if *old != fact {
            *old = Fact::Ambiguous;
        }
    }

    pub(super) fn reference(&self, key: &Key, name: &Symbol, item: Item) {
        let fact = match self.holders.get(name) {
            Some(&slot) => Fact::Holder(slot),
            None => Fact::External(item.value),
        };
        self.note(key.span.start, fact);
    }

    pub(super) fn checked(&self, e: &Expr, item: Item, k: &Kernel) {
        if item.ty == NAT || scalar(item.value) || matches!(k.get(item.ty), Node::App(_, _)) {
            self.value(&e.span, item.value);
        }
        match &e.kind {
            Form::Root(key) => self.note(key.span.start, Fact::External(item.value)),
            Form::Lambda(..) => self.note(e.span.start, Fact::Lambda(item.ty)),
            Form::Project(base, key) => {
                // A projection can name a callee only along a chain of external names.
                // A block or call in the receiver can itself move a grant.
                // A built-in path can resolve without visiting intermediate keys.
                let mut root = base.as_ref();
                while let Form::Project(inner, _) = &root.kind {
                    root = inner;
                }
                let external = match &root.kind {
                    Form::Root(_) => true,
                    Form::Var(k) => matches!(
                        self.facts.borrow().get(&k.span.start),
                        Some(Fact::External(_))
                    ),
                    _ => false,
                };
                self.note(
                    key.span.start,
                    if external {
                        Fact::External(item.value)
                    } else {
                        Fact::Field(item.ty)
                    },
                );
            }
            _ => {}
        }
    }
}

impl Env {
    pub(super) fn trace_pattern(&mut self, binders: &[PatternBinder], names: Vec<Option<Symbol>>) {
        if let Some(trace) = &mut self.usage {
            for (key, name) in binders.iter().zip(names) {
                if let (Some(key), Some(name)) = (&key.name, name) {
                    trace.bind(&name, key);
                    trace.note(key.span.start, Fact::Field(self.names[&name].ty));
                }
            }
        }
    }
}

pub(super) struct Body<'a> {
    lambda: &'a Expr,
    facts: Rc<RefCell<Facts>>,
}

impl<'a> Body<'a> {
    pub(super) fn record(env: &mut Env, lambda: &'a Expr) -> Self {
        let trace = Trace::default();
        let facts = trace.facts.clone();
        env.usage = Some(Box::new(trace));
        Self { lambda, facts }
    }
}

fn scalar(ty: Id) -> bool {
    matches!(ty, NAT | BOOL | FLOAT32 | FLOAT64 | UNIT_TYPE) || word_type(ty).is_some()
}

// DECISION(2026-12-24): Copy a symbol without granting ownership. Why: symbols are pure keys. Rejected: copying every inductive value (a nominal wrapper may carry an owner).
fn copyable(k: &Kernel, ty: Id) -> bool {
    scalar(ty) || k.is_symbol_type(ty)
}

impl Checker<'_> {
    pub(super) fn standard_ownership(&mut self) -> Result<Item> {
        if let Some(lib) = self.ownership {
            return Ok(lib);
        }
        let lib = parser::parse(include_str!(
            "../../../book/src/examples/usage-contracts.sigmal"
        ))
        .and_then(|source| self.term(&source, &mut Env::default(), None, 0))
        .map_err(numeral::profile_error)?;
        self.ownership = Some(lib);
        Ok(lib)
    }

    pub(super) fn publish(
        &mut self,
        env: &Env,
        bodies: &BTreeMap<Id, Body<'_>>,
        item: Item,
    ) -> Result<()> {
        let Some(lib) = self.ownership else {
            return Ok(());
        };
        let Some((family, [_, ty, subject])) = self.kernel.split_args(item.ty) else {
            return Ok(());
        };
        let contract = self.field(lib, &"Contract".into())?;
        if !self.kernel.equal(family, contract.value, 0)? {
            return Ok(());
        }
        if !env.binders.is_empty() {
            return Err(Diagnostic::unsupported("ownership needs a closed contract"));
        }
        let contract = Contract::read(self.kernel, ty, subject, item.value)?;
        if let Some(prior) = self.contracts.get(&subject) {
            if !self.kernel.equal(prior.value, contract.value, 0)? {
                return Err(Diagnostic::new(
                    0..0,
                    "contract conflicts with the published contract",
                ));
            }
            self.inputs.mark_contract();
            return Ok(());
        }
        let body = bodies.get(&subject).ok_or_else(|| {
            Diagnostic::unsupported("publish a named function in its defining block")
        })?;
        // Adjacent lambdas and checked ascriptions share one binder group.
        // A computation between binders would need its own capture contract.
        let mut expr = body.lambda;
        let mut params = Vec::with_capacity(contract.inputs.len());
        loop {
            match &expr.kind {
                Form::Ascribe(inner, _) => expr = inner,
                Form::Lambda(group, _, tail) => {
                    params.extend(group.iter().map(|(name, _)| name.as_ref()));
                    expr = tail;
                }
                _ => break,
            }
        }
        if params.len() != contract.inputs.len() {
            return Err(Diagnostic::new(
                0..0,
                "expected one use per function parameter",
            ));
        }
        let facts = body.facts.borrow();
        let mut ranges = BTreeMap::new();
        for (i, input) in contract.inputs.iter().enumerate() {
            if let Input::Bytes(extent) = input
                && let Some(pair) = extent.parameters(&params)
            {
                ranges.insert(i, pair);
            }
        }
        let mut usage = Usage {
            ranges: &ranges,
            contracts: &self.contracts,
            recursive: match facts.get(&expr.span.start) {
                Some(Fact::Definition(id)) => Some((*id, &contract)),
                _ => None,
            },
            facts: &facts,
            slots: BTreeMap::new(),
            borrowed: Live::default(),
            captures: None,
            kernel: self.kernel,
        };
        // Shared inputs can alias. Each index names a possible source at a call.
        for (i, (name, input)) in params.iter().zip(&contract.inputs).enumerate() {
            if let Some(name) = name {
                let grant = match input {
                    Input::Static => Static,
                    Input::Move | Input::Into(_) => Owner(i),
                    Input::Shared => View(Origins::from([i])),
                    Input::Exclusive => Unique(Origins::from([i])),
                    Input::Bytes(extent) => extent.formal(i),
                    Input::Copy => Scalar,
                };
                usage.slots.insert(Slot::Local(name.span.start), grant);
            }
        }
        let demand = match &contract.result {
            View(_) => Demand::Shared,
            Unique(_) => Demand::Exclusive,
            Ranged(loan) if !loan.exclusive => Demand::Shared,
            _ => Demand::Value,
        };
        let mut result = usage.eval(expr, demand, 0)?;
        let valid = match (&mut result, &contract.result) {
            (Never, _) => true,
            (View(actual), View(allowed)) | (Unique(actual), Unique(allowed)) => {
                actual.is_subset(allowed)
            }
            (Parts(actual), expected @ (View(_) | Unique(_)))
                if contract.distinct_record_result =>
            {
                actual.retains(expected)
            }
            (Parts(actual), Parts(allowed)) => actual.fields == allowed.fields,
            (Sum(actual), Sum(allowed)) => {
                if let Some(i) = allowed.kept_owner() {
                    let name = params[i].ok_or_else(|| {
                        Diagnostic::new(0..0, "the kept owner needs a parameter binding")
                    })?;
                    actual.keep(usage.kernel, i, &mut usage.slots)?;
                    if actual.home.as_ref().is_some_and(|home| {
                        home.slot != Slot::Local(name.span.start) || !home.path.is_empty()
                    }) {
                        return Err(Diagnostic::new(
                            expr.span.clone(),
                            "kept owner changed binding",
                        ));
                    }
                }
                allowed.covers(actual)
            }
            _ => result == contract.result,
        };
        if !valid {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "result does not provide the promised ownership",
            ));
        }
        self.contracts.insert(subject, contract);
        self.inputs.mark_contract();
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Grant {
    Static,
    Owner(usize),
    Ranged(Rc<Loan>),
    Choice(Box<LoanChoice>),
    Lookup,
    View(Origins),
    Unique(Origins),
    Scalar,
    SymbolAdapter(Id),
    Callable(Box<Applied>),
    Parts(Box<RecordGrants>),
    Alias(Slot, Vec<Selector>),
    Wrapper,
    Builder(Constructor),
    Sum(Box<Variants>),
    Successor,
    Moved,
    Never,
}
use Grant::*;

#[derive(Clone, PartialEq, Eq, Default)]
struct LoanChoice {
    // shortcut: children use one concrete window across all alternatives, add per-source bounds when contracts can express them.
    loans: Vec<Rc<Loan>>,
    sources: Origins,
}

impl LoanChoice {
    fn push(&mut self, loan: &Rc<Loan>, k: &mut Kernel) -> Result<bool> {
        if loan.exclusive || loan.window.is_none() || loan.sources.len() != 1 {
            return Ok(false);
        }
        k.spend(self.loans.len() + 1)?;
        if !self.loans.iter().any(|old| Rc::ptr_eq(old, loan)) {
            self.sources.extend(&loan.sources);
            self.loans.push(loan.clone());
        }
        Ok(true)
    }
}

// A matching record type alone never splits an opaque owner.
#[derive(Clone, Default, PartialEq, Eq)]
struct RecordGrants {
    fields: BTreeMap<Rc<Symbol>, Grant>,
    owners: Origins,
    loans: Origins,
    exclusive: Origins,
    bytes: BTreeMap<usize, Vec<Rc<Loan>>>,
    has_opaque_fields: bool,
    incomplete: bool,
    depth: usize,
    cost: usize,
}

fn add_exclusive_fields(
    out: &mut Origins,
    sources: &Origins,
    k: &mut Kernel,
    span: &Range<usize>,
) -> Result<()> {
    k.spend(sources.len())?;
    for &i in sources {
        if !out.insert(i) {
            return Err(Diagnostic::new(
                span.clone(),
                "overlapping exclusive fields",
            ));
        }
    }
    Ok(())
}

fn add_byte_field(
    bytes: &mut BTreeMap<usize, Vec<Rc<Loan>>>,
    loan: &Rc<Loan>,
    k: &mut Kernel,
    span: &Range<usize>,
) -> Result<()> {
    let source = *loan
        .sources
        .first()
        .ok_or_else(|| Diagnostic::unsupported("missing byte source"))?;
    let siblings = bytes.entry(source).or_default();
    k.spend(siblings.len())?;
    let window = loan.concrete_window()?;
    for other in siblings.iter() {
        if (loan.exclusive || other.exclusive) && window.overlaps(k, other.concrete_window()?)? {
            return Err(Diagnostic::new(span.clone(), "overlapping byte fields"));
        }
    }
    siblings.push(loan.clone());
    Ok(())
}

impl RecordGrants {
    // DECISION(2026-12-28): Check each field before publishing one loan grant for the record. Why: an untracked field could fabricate authority.
    fn retains(&self, expected: &Grant) -> bool {
        if !self.owners.is_empty() || self.incomplete {
            return false;
        }
        let mut held = false;
        for field in self.fields.values() {
            match (field, expected) {
                (Scalar, _) => {}
                (View(actual), View(allowed)) | (Unique(actual), Unique(allowed))
                    if !actual.is_empty() && actual.is_subset(allowed) =>
                {
                    held = true;
                }
                _ => return false,
            }
        }
        held
    }

    fn loan_cost(&self) -> usize {
        self.loans.len()
            + self.exclusive.len()
            + self.bytes.len()
            + self.bytes.values().map(Vec::len).sum::<usize>()
    }

    fn held(&self) -> bool {
        !self.owners.is_empty() || !self.exclusive.is_empty()
    }

    fn refresh_loans(&mut self, k: &mut Kernel, span: &Range<usize>) -> Result<()> {
        self.loans.clear();
        self.exclusive.clear();
        self.bytes.clear();
        self.has_opaque_fields = false;
        k.spend(self.fields.len())?;
        let mut pending: Vec<_> = self.fields.values().collect();
        while let Some(field) = pending.pop() {
            match field {
                Parts(row) => {
                    k.spend(row.fields.len())?;
                    pending.extend(row.fields.values());
                }
                Ranged(loan) if loan.window.is_some() && loan.sources.len() == 1 => {
                    add_byte_field(&mut self.bytes, loan, k, span)?;
                }
                Choice(choice) => {
                    for loan in &choice.loans {
                        add_byte_field(&mut self.bytes, loan, k, span)?;
                    }
                }
                Scalar | SymbolAdapter(_) | Moved => {}
                // A failed transfer can restore an owner without changing any loan.
                Owner(i) if self.owners.contains(i) => {}
                _ => {
                    self.has_opaque_fields = true;
                    if let Some(loans) = field.shared() {
                        k.spend(loans.len())?;
                        self.loans.extend(loans);
                    }
                    if let Some(origins) = field.exclusive() {
                        add_exclusive_fields(&mut self.exclusive, origins, k, span)?;
                    }
                }
            }
        }
        // A whole shared loan subsumes shared fields of the same source.
        for (&i, loans) in &self.bytes {
            let exclusive = loans.iter().any(|l| l.exclusive);
            if self.exclusive.contains(&i) || exclusive && self.loans.contains(&i) {
                return Err(Diagnostic::new(
                    span.clone(),
                    "byte field conflicts with a whole borrow",
                ));
            }
            if exclusive {
                self.exclusive.insert(i);
            }
        }
        self.bytes.retain(|i, _| !self.loans.contains(i));
        self.loans
            .extend(self.bytes.keys().filter(|i| !self.exclusive.contains(i)));
        self.check_loans().map_err(|e| e.at(span))
    }

    fn check_loans(&self) -> Result<()> {
        if !self.owners.is_disjoint(&self.loans) || !self.owners.is_disjoint(&self.exclusive) {
            return Err(Diagnostic::unsupported(
                "a record cannot retain a loan of its own owner",
            ));
        }
        if !self.exclusive.is_disjoint(&self.loans) {
            return Err(Diagnostic::unsupported(
                "overlapping shared and exclusive fields",
            ));
        }
        Ok(())
    }

    fn insert_owner(&mut self, key: Rc<Symbol>, i: usize) -> Result<()> {
        if self.fields.insert(key, Owner(i)).is_some() || !self.owners.insert(i) {
            return Err(Diagnostic::new(
                0..0,
                "each owner needs a distinct result field",
            ));
        }
        self.depth = 1;
        self.cost += 2; // One field and one entry in the owner set.
        Ok(())
    }

    fn check_result(&self, k: &mut Kernel, ty: Id, domains: &[Id]) -> Result<()> {
        let (head, args) = k.spine(ty)?;
        let ty = match args.as_slice() {
            [_, row] if nominal::wrapper_level(k, head, *row)?.is_some() => *row,
            _ => ty,
        };
        let bad = || {
            Diagnostic::new(
                0..0,
                "expected one result field of the right type per moved argument",
            )
        };
        let Node::Row(row) = k.get(ty) else {
            return Err(bad());
        };
        if row.len() != self.fields.len() {
            return Err(bad());
        }
        let row = row.clone();
        k.spend(row.len())?;
        for field in row {
            let Some(Owner(i)) = self.fields.get(&field.name) else {
                return Err(bad());
            };
            if !k.equal(field.ty, domains[*i], 0)? {
                return Err(bad());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Callee {
    Named(Id),
    Local(usize),
}

// A local lambda starts with its captures. Each application adds the
// arguments supplied so far to the same set of grants.
#[derive(Clone, PartialEq, Eq)]
struct Applied {
    callee: Callee,
    supplied: usize,
    result: Grant,
    parents: Vec<bytes::Parent>,
    loans: Origins,
    exclusive: Origins,
}

// Each arm starts with the same places. One can move a containing
// record where another arm moves just the owner inside it.
fn join_places<K: Ord>(
    left: &mut BTreeMap<K, Grant>,
    right: &BTreeMap<K, Grant>,
    kernel: &mut Kernel,
    span: &Range<usize>,
) -> Result<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for ((k, a), (l, b)) in left.iter_mut().zip(right) {
        if k != l {
            return Ok(false);
        }
        match (&mut *a, b) {
            // A release-only view has no cleanup obligation. If either
            // arm moved it, the continuation must use the new holder.
            (Moved, other) if other.can_release() => {}
            (other, Moved) if other.can_release() => *a = Moved,
            (Parts(x), Parts(y)) if (x.incomplete || y.incomplete) && x.owners == y.owners => {
                if !join_places(&mut x.fields, &y.fields, kernel, span)? {
                    return Ok(false);
                }
                x.incomplete = true;
                x.refresh_loans(kernel, span)?;
            }
            (x, y) if x == y => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

impl Grant {
    fn at(&self, path: &[Selector]) -> Option<&Grant> {
        path.iter().rev().try_fold(self, |g, (key, _)| {
            let Parts(p) = g else { return None };
            p.fields.get(key)
        })
    }

    fn byte_source(&self, source: usize) -> bool {
        matches!(self, Parts(row) if row.bytes.contains_key(&source))
    }

    fn owners(&self) -> impl Iterator<Item = usize> + '_ {
        let held = match self {
            Callable(call) => &call.result,
            other => other,
        };
        let (one, many) = match held {
            Owner(i) => (Some(*i), None),
            Parts(row) => (None, Some(&row.owners)),
            Sum(sum) => (None, Some(&sum.owners)),
            _ => (None, None),
        };
        one.into_iter().chain(many.into_iter().flatten().copied())
    }

    fn can_release(&self) -> bool {
        match self {
            Unique(_) | Ranged(_) | Choice(_) => true,
            Parts(row) => {
                row.incomplete && !row.held()
                    || !row.has_opaque_fields && !row.bytes.is_empty() && row.owners.is_empty()
            }
            Sum(sum) => sum
                .byte_fields()
                .is_some_and(|mut fields| fields.all(|g| g.shared().is_none())),
            _ => false,
        }
    }

    fn incomplete(&self) -> bool {
        matches!(self, Moved) || matches!(self, Parts(row) if row.incomplete)
    }

    fn owns(&self) -> bool {
        self.owners().next().is_some()
    }

    fn exclusive(&self) -> Option<&Origins> {
        match self {
            Unique(origins) => Some(origins),
            Ranged(loan) if loan.exclusive => Some(&loan.sources),
            Callable(call) => Some(&call.exclusive),
            Parts(row) => Some(&row.exclusive),
            Sum(sum) => Some(&sum.exclusive),
            _ => None,
        }
    }

    fn transfers(&self, demand: Demand) -> bool {
        self.owns()
            || match self {
                Unique(_) => demand == Demand::Value,
                Ranged(loan) => loan.exclusive && demand == Demand::Value,
                Callable(call) => demand != Demand::Invoke && !call.exclusive.is_empty(),
                Parts(row) => !row.exclusive.is_empty(),
                Sum(sum) => !sum.loans.is_empty() || !sum.exclusive.is_empty(),
                _ => false,
            }
    }

    fn retain_loan(&mut self, actual: &Grant) -> Result<()> {
        match (&mut *self, actual) {
            (Ranged(expected), Ranged(loan)) => *self = loan.access(expected.exclusive),
            (Ranged(expected), Choice(choice)) if !expected.exclusive => {
                *self = Choice(choice.clone())
            }
            (Ranged(_), Choice(_)) => {
                return Err(Diagnostic::unsupported(
                    "a shared byte choice cannot provide exclusive result access",
                ));
            }
            (View(set) | Unique(set), View(origins) | Unique(origins)) => set.extend(origins),
            _ => return Err(Diagnostic::unsupported("missing loan payload")),
        }
        Ok(())
    }

    fn shared(&self) -> Option<&Origins> {
        match self {
            View(origins) => Some(origins),
            Ranged(loan) if !loan.exclusive => Some(&loan.sources),
            Choice(choice) => Some(&choice.sources),
            Callable(call) => Some(&call.loans),
            Parts(row) => Some(&row.loans),
            Sum(sum) => Some(&sum.loans),
            _ => None,
        }
    }

    fn depth(&self) -> usize {
        match self {
            Parts(row) => row.depth,
            Sum(sum) => sum.depth,
            Callable(call) => 1 + call.result.depth(),
            _ => 0,
        }
    }

    fn copy_cost(&self) -> usize {
        match self {
            View(origins) | Unique(origins) => origins.len(),
            Ranged(loan) => loan.parents.len(),
            Choice(choice) => {
                choice.loans.len()
                    + choice
                        .loans
                        .iter()
                        .map(|loan| loan.parents.len())
                        .sum::<usize>()
            }
            Callable(call) => {
                call.parents.len()
                    + call.loans.len()
                    + call.exclusive.len()
                    + call.result.copy_cost()
            }
            Parts(row) => row.cost,
            Sum(sum) => sum.cost,
            Alias(_, path) => path.len(),
            _ => 0,
        }
    }

    fn discarded(self, span: &Range<usize>) -> Result<Self> {
        if matches!(self, Never) {
            Ok(Never)
        } else if self.owns() {
            Err(Diagnostic::unsupported("discarding an owner requires cleanup").at(span))
        } else {
            Ok(Scalar)
        }
    }
}

// The ordinary checker has already established the nominal Contract type.
// Read only constructor fields, after all uniform parameters (including brands).
fn fields(k: &mut Kernel, value: Id) -> Result<(&str, Vec<Id>)> {
    let (head, mut args) = k.spine(value)?;
    if let Node::Constructor(family, index) = *k.get(head) {
        let def = k.family(family)?;
        if let Some((Symbol::Text(key), _)) = def.constructors.get(index)
            && args.len() >= def.parameters
        {
            args.drain(..def.parameters);
            return Ok((key, args));
        }
    }
    Err(Diagnostic::unsupported(
        "expected a concrete ownership contract",
    ))
}

fn expect_tag(k: &mut Kernel, value: Id, expected: &str) -> Result<()> {
    let (tag, args) = fields(k, value)?;
    if tag == expected && args.is_empty() {
        Ok(())
    } else {
        Err(Diagnostic::unsupported(format!(
            "ownership needs {expected} here"
        )))
    }
}

fn list(k: &mut Kernel, mut xs: Id) -> Result<Vec<Id>> {
    let mut values = Vec::new();
    loop {
        let (tag, args) = fields(k, xs)?;
        match (tag, args.as_slice()) {
            ("Nil", []) => return Ok(values),
            ("Cons", [value, tail]) => {
                values.push(*value);
                xs = *tail;
            }
            _ => return Err(Diagnostic::unsupported("expected a concrete contract list")),
        }
    }
}

fn payload(k: &mut Kernel, value: Id) -> Result<Id> {
    let (tag, args) = fields(k, value)?;
    if let ("Wrap", [row]) = (tag, args.as_slice()) {
        return Ok(*row);
    }
    Err(Diagnostic::unsupported(
        "expected a concrete contract record",
    ))
}

fn position(k: &Kernel, index: Id) -> Option<usize> {
    let Node::Natural(Nat::Small(i)) = k.get(index) else {
        return None;
    };
    usize::try_from(*i).ok()
}

struct Retained {
    from: usize,
    access: Id,
    narrowed: Option<Id>,
}

fn outcome_fields(
    k: &mut Kernel,
    value: Id,
    moved: Option<usize>,
) -> Result<(Vec<Retained>, bool)> {
    let row = payload(k, value)?;
    let keeps = k.project(row, &"keeps".into())?;
    let kept = match list(k, keeps)?.as_slice() {
        [] => false,
        [i] if moved.is_some() && position(k, *i) == moved => true,
        _ => {
            return Err(Diagnostic::new(
                0..0,
                "keeps must name the moved parameter once",
            ));
        }
    };
    let loans = k.project(row, &"retains".into())?;
    let retained = list(k, loans)?
        .into_iter()
        .map(|loan| origin(k, loan))
        .collect::<Result<_>>()?;
    Ok((retained, kept))
}

fn access(k: &mut Kernel, value: Id) -> Result<Input> {
    match fields(k, value)? {
        ("Shared", args) if args.is_empty() => Ok(Input::Shared),
        ("Exclusive", args) if args.is_empty() => Ok(Input::Exclusive),
        _ => Err(Diagnostic::unsupported("expected a concrete access mode")),
    }
}

fn origin(k: &mut Kernel, loan: Id) -> Result<Retained> {
    let row = payload(k, loan)?;
    let until = k.project(row, &"until".into())?;
    expect_tag(k, until, "Release")?;
    let opt = k.project(row, &"narrowed".into())?;
    let (tag, args) = fields(k, opt)?;
    let narrowed = match (tag, args.as_slice()) {
        ("None", []) => None,
        ("Some", [extent]) => Some(*extent),
        _ => {
            return Err(Diagnostic::unsupported(
                "expected an optional retained extent",
            ));
        }
    };
    let access = k.project(row, &"access".into())?;
    let index = k.project(row, &"from".into())?;
    let from = position(k, index).ok_or_else(|| Diagnostic::new(0..0, "invalid loan source"))?;
    Ok(Retained {
        from,
        access,
        narrowed,
    })
}

fn outcome(
    k: &mut Kernel,
    retained: &[Retained],
    ty: Id,
    inputs: &[Input],
    domains: &[Id],
) -> Result<Grant> {
    let mut sources = Origins::new();
    let mut retained_access = None;
    for loan in retained {
        let i = loan.from;
        let mode = access(k, loan.access)?;
        if let Some(Input::Bytes(extent)) = inputs.get(i) {
            if retained.len() != 1 || !k.equal(domains[i], ty, 0)? {
                return Err(Diagnostic::unsupported(
                    "expected one retained byte range on the original vector",
                ));
            }
            return extent.retained(i, mode);
        }
        if !matches!(inputs.get(i), Some(Input::Exclusive))
            && !matches!((inputs.get(i), &mode), (Some(Input::Shared), Input::Shared))
        {
            return Err(Diagnostic::new(
                0..0,
                "retained access exceeds the parameter's borrow",
            ));
        }
        if !sources.insert(i) || retained_access.as_ref().is_some_and(|prior| *prior != mode) {
            return Err(Diagnostic::new(
                0..0,
                "expected distinct sources with the same retained access",
            ));
        }
        retained_access = Some(mode);
        if !k.equal(domains[i], ty, 0)? {
            let (head, args) = k.spine(ty)?;
            let row = match args.as_slice() {
                [_, row] if nominal::wrapper_level(k, head, *row)?.is_some() => *row,
                _ => ty,
            };
            if !matches!(k.get(row), Node::Row(_)) {
                return Err(Diagnostic::unsupported(
                    "expected a view of the whole argument or a record holding it",
                ));
            }
            if loan.narrowed.is_some() {
                return Err(Diagnostic::unsupported(
                    "record result cannot narrow its retained loan",
                ));
            }
        }
    }
    match retained_access {
        Some(Input::Exclusive) => Ok(Unique(sources)),
        Some(_) => Ok(View(sources)),
        None if copyable(k, ty) => Ok(Scalar),
        None => Err(Diagnostic::unsupported(
            "expected a copyable scalar result (Sym also qualifies)",
        )),
    }
}

impl Contract {
    fn read(k: &mut Kernel, mut ty: Id, subject: Id, value: Id) -> Result<Self> {
        let (head, args) = k.spine(value)?;
        let [.., f, uses, success, failure, callbacks] = args.as_slice() else {
            return Err(Diagnostic::unsupported(
                "ownership needs a concrete Publish value",
            ));
        };
        if !matches!(k.get(head), Node::Constructor(..)) {
            return Err(Diagnostic::unsupported(
                "ownership needs a concrete Publish value",
            ));
        }
        if *f != subject {
            return Err(Diagnostic::new(
                0..0,
                "contract names a different function declaration",
            ));
        }
        expect_tag(k, *callbacks, "NoCallbacks")?;
        let mut inputs = Vec::new();
        let mut moved = None;
        let mut packed = RecordGrants::default();
        let mut domains = Vec::new();
        for mode in list(k, *uses)? {
            let Node::Pi {
                var,
                domain,
                result,
            } = *k.get(ty)
            else {
                return Err(Diagnostic::new(
                    0..0,
                    "contract has more uses than parameters",
                ));
            };
            let mut tail = domain;
            while let Node::Pi { result, .. } = *k.get(tail) {
                k.step(0)?;
                tail = result;
            }
            let type_parameter = matches!(k.get(tail), Node::Sort(_));
            let copyable_domain = copyable(k, domain);
            let (tag, args) = fields(k, mode)?;
            let input = match (tag, args.as_slice()) {
                ("Static", []) => Input::Static,
                _ if type_parameter => {
                    return Err(Diagnostic::unsupported("a type parameter must use Static"));
                }
                ("Into", [key]) if moved.is_none() => {
                    let key = k.symbol(*key)?.ok_or_else(|| {
                        Diagnostic::unsupported("expected a concrete result field")
                    })?;
                    let key = Rc::new(key);
                    packed.insert_owner(key.clone(), inputs.len())?;
                    Input::Into(key)
                }
                ("Move", []) if moved.is_none() && packed.fields.is_empty() => {
                    moved = Some(inputs.len());
                    Input::Move
                }
                ("Copy", []) if copyable_domain => Input::Copy,
                ("Borrow", [access, extent]) => Extent::input(k, *access, *extent, domain)?,
                _ => return Err(Diagnostic::unsupported("unsupported parameter use")),
            };
            if input != Input::Static && k.mentions(result, var)? {
                return Err(Diagnostic::unsupported(
                    "ownership types can depend only on static parameters",
                ));
            }
            inputs.push(input);
            domains.push(domain);
            ty = result;
        }
        for input in &inputs {
            if let Input::Bytes(extent) = input {
                extent.validate(&inputs, &domains)?;
            }
        }
        let (retained, keep_ok) = outcome_fields(k, *success, moved)?;
        let (failed, keep_err) = outcome_fields(k, *failure, moved)?;
        if (moved.is_some() || !packed.fields.is_empty())
            && !(retained.is_empty() && failed.is_empty())
        {
            return Err(Diagnostic::unsupported(
                "returning owners with borrowed fields",
            ));
        }
        let result = if !packed.fields.is_empty() {
            packed.check_result(k, ty, &domains)?;
            Parts(Box::new(packed))
        } else if let Some(i) = moved
            && !keep_ok
            && !keep_err
            && k.equal(domains[i], ty, 0)?
        {
            Owner(i)
        } else if let Some(result) = Variants::contract(
            k,
            ty,
            [&retained, &failed],
            &inputs,
            &domains,
            moved.map(|i| (i, [keep_ok, keep_err])),
        )? {
            result
        } else if moved.is_some() {
            return Err(Diagnostic::unsupported(
                "a move must return the owner directly or through Result or Option",
            ));
        } else if failed.is_empty() {
            outcome(k, &retained, ty, &inputs, &domains)?
        } else {
            return Err(Diagnostic::unsupported(
                "failure loans require the standard Result type",
            ));
        };
        let narrowed = [
            Extent::narrowing(k, &retained, &inputs, &domains)?,
            Extent::narrowing(k, &failed, &inputs, &domains)?,
        ];
        // DECISION(2026-12-28): Extend record loans only across a result type boundary. Why: preserve the existing same-type view rule until record field provenance is specified.
        let mut distinct_record_result =
            !retained.is_empty() && matches!(&result, View(_) | Unique(_));
        if distinct_record_result {
            for loan in &retained {
                if k.equal(domains[loan.from], ty, 0)? {
                    distinct_record_result = false;
                    break;
                }
            }
        }
        Ok(Self {
            value,
            inputs,
            result,
            distinct_record_result,
            narrowed,
        })
    }
}

#[derive(Default)]
struct Captures {
    parents: Vec<bytes::Parent>,
    moved: Origins,
    loans: Origins,
    exclusive: Origins,
}

struct Usage<'a> {
    ranges: &'a BTreeMap<usize, (Slot, Slot)>,
    contracts: &'a BTreeMap<Id, Contract>,
    recursive: Option<(Id, &'a Contract)>,
    facts: &'a Facts,
    slots: BTreeMap<Slot, Grant>,
    borrowed: Live,
    captures: Option<Captures>,
    kernel: &'a mut Kernel,
}

struct Receiver {
    slot: Option<Slot>,
    grant: Grant,
    path: Vec<Selector>,
}

impl<'a> Usage<'a> {
    fn contract(&self, id: Id) -> &'a Contract {
        match self.recursive {
            Some((marker, current)) if marker == id => current,
            _ => &self.contracts[&id],
        }
    }

    fn named(&self, id: Id) -> Box<Applied> {
        // A partial call can return a view even before its first source arrives.
        let result = match &self.contract(id).result {
            View(_) => View(Origins::new()),
            Unique(_) => Unique(Origins::new()),
            Ranged(loan) => Ranged(loan.clone()),
            Parts(_) => Parts(Box::default()),
            Sum(sum) if sum.owners.is_empty() => sum.empty_result(),
            _ => Scalar,
        };
        Box::new(Applied {
            callee: Callee::Named(id),
            supplied: 0,
            result,
            parents: Default::default(),
            loans: Origins::new(),
            exclusive: Origins::new(),
        })
    }

    fn arity(&self, callee: Callee) -> usize {
        match callee {
            Callee::Named(id) => self.contract(id).inputs.len(),
            Callee::Local(n) => n,
        }
    }

    fn narrowing(&self, callee: Callee) -> [Option<&'a Extent>; 2] {
        match callee {
            Callee::Named(id) => self.contract(id).narrowed.each_ref().map(Option::as_deref),
            Callee::Local(_) => [None; 2],
        }
    }

    fn parameter(&self, callee: Callee, i: usize) -> (Input, [bool; 2]) {
        let Callee::Named(id) = callee else {
            return (Input::Copy, [false; 2]);
        };
        let c = self.contract(id);
        (
            c.inputs[i].clone(),
            match &c.result {
                View(formals) | Unique(formals) => [formals.contains(&i), false],
                Ranged(loan) => [loan.sources.contains(&i), false],
                Sum(sum) => sum.retains(i),
                _ => [false; 2],
            },
        )
    }

    // Earlier arguments have already transferred their grants. Compare
    // each remaining use and whether the result keeps that argument lent.
    fn same_usage(&mut self, a: &Applied, b: &Applied) -> Result<bool> {
        let n = self.arity(a.callee) - a.supplied;
        if n != self.arity(b.callee) - b.supplied
            || self.narrowing(a.callee) != self.narrowing(b.callee)
        {
            return Ok(false);
        }
        self.kernel.spend(n)?;
        Ok((0..n).all(|i| {
            self.parameter(a.callee, a.supplied + i) == self.parameter(b.callee, b.supplied + i)
        }))
    }

    fn capture(&mut self, grant: Grant) -> Result<Grant> {
        if let Some(captures) = &mut self.captures {
            grant.visit_parents(self.kernel, |parent| {
                captures.parents.push(parent.clone());
                Ok(())
            })?;
            for owner in grant.owners() {
                self.kernel.spend(1)?;
                captures.moved.insert(owner);
            }
            if let Some(loans) = grant.shared() {
                self.kernel.spend(loans.len())?;
                captures.loans.extend(loans);
            }
            if let Some(origins) = grant.exclusive() {
                self.kernel.spend(origins.len())?;
                captures.exclusive.extend(origins);
            }
        }
        Ok(grant)
    }

    fn closure(&mut self, lambda: &Expr, d: usize) -> Result<Grant> {
        let mut body = lambda;
        let mut params = Vec::new();
        loop {
            let Form::Lambda(group, _, tail) = &body.kind else {
                if let Form::Ascribe(inner, _) = &body.kind {
                    body = inner;
                    continue;
                }
                break;
            };
            let Some(&Fact::Lambda(mut ty)) = self.facts.get(&body.span.start) else {
                return Err(Diagnostic::unsupported("missing lambda type").at(&body.span));
            };
            self.kernel.spend(group.len())?;
            for (name, domain) in group {
                let Node::Pi {
                    domain: input,
                    result,
                    ..
                } = *self.kernel.get(ty)
                else {
                    return Err(Diagnostic::unsupported("expected a function").at(&body.span));
                };
                if !copyable(self.kernel, input) {
                    return Err(Diagnostic::unsupported(
                        "a local lambda needs copyable scalar parameters (Sym also qualifies)",
                    )
                    .at(&domain.span));
                }
                params.push(name.as_ref().map(|key| Slot::Local(key.span.start)));
                ty = result;
            }
            body = tail;
        }
        for slot in params.iter().flatten() {
            self.slots.insert(*slot, Scalar);
        }
        // DECISION(2026-12-21): Check local captures at formation. Why: a closure must hold the access each call can require.
        let outer = self.captures.replace(Captures::default());
        let result = self.eval(body, Demand::Value, d)?;
        let Captures {
            mut parents,
            moved,
            mut loans,
            mut exclusive,
        } = core::mem::replace(&mut self.captures, outer).unwrap();
        let arity = params.len();
        for slot in params.into_iter().flatten() {
            self.slots.remove(&slot);
        }
        match &result {
            Owner(_) | Scalar | View(_) | Unique(_) | Choice(_) | Sum(_) => {}
            Parts(row) if row.fields.values().all(|g| matches!(g, Owner(_))) => {}
            _ => {
                return Err(
                    Diagnostic::unsupported("unsupported local lambda result").at(&body.span)
                );
            }
        }
        for (shared, sources) in [(true, result.shared()), (false, result.exclusive())] {
            let Some(sources) = sources else {
                continue;
            };
            self.kernel.spend(sources.len())?;
            if !sources
                .iter()
                .all(|i| exclusive.contains(i) || shared && loans.contains(i))
            {
                return Err(
                    Diagnostic::unsupported("missing capture for a returned loan").at(&body.span),
                );
            }
        }
        // A nonreturning arm can still require a capture at formation.
        if !moved.iter().copied().eq(result.owners()) {
            return Err(
                Diagnostic::unsupported("a local lambda must return its captured owners")
                    .at(&body.span),
            );
        }
        for owner in moved {
            loans.remove(&owner);
            exclusive.remove(&owner);
        }
        loans.retain(|i| !exclusive.contains(i));
        // FAILED(2026-12-25): Filtering closure parents to single loans and records -> a child of a Choice escaped its parent. Now: retain live Choice holders too.
        parents.retain(|p| {
            matches!(
                self.slots.get(&p.slot),
                Some(Ranged(_) | Choice(_) | Parts(_))
            )
        });
        self.capture(Callable(Box::new(Applied {
            callee: Callee::Local(arity),
            parents,
            supplied: 0,
            result,
            loans,
            exclusive,
        })))
    }

    fn call(&mut self, e: &Expr, d: usize) -> Result<Grant> {
        let (head, args) = functions::split_call(e);
        self.kernel.spend(args.len())?;
        // Only a checked child can start an application of the current definition.
        let mut call = if let (Some((marker, _)), Form::Var(key)) = (self.recursive, &head.kind)
            && self.facts.get(&key.span.start) == Some(&Fact::External(marker))
        {
            self.named(marker)
        } else {
            match self.eval(head, Demand::Invoke, d)? {
                Never => return Ok(Never),
                Callable(prefix) => prefix,
                Lookup => return self.lookup(&args, d).map_err(|err| err.at(&e.span)),
                Builder(ctor) => {
                    return self
                        .construct(ctor, &args, d)
                        .map_err(|err| err.at(&e.span));
                }
                Wrapper => {
                    let [(_, row)] = args.as_slice() else {
                        return Err(Diagnostic::new(
                            e.span.clone(),
                            "expected one record payload",
                        ));
                    };
                    return match self.eval(row, Demand::Value, d)? {
                        value @ (Parts(_) | Never) => Ok(value),
                        _ => Err(Diagnostic::unsupported(
                            "wrapping needs a record with checked fields",
                        )
                        .at(&row.span)),
                    };
                }
                Successor => {
                    let [(_, n)] = args.as_slice() else {
                        return Err(Diagnostic::new(e.span.clone(), "expected one predecessor"));
                    };
                    return match self.eval(n, Demand::Value, d)? {
                        value @ (Scalar | Never) => Ok(value),
                        _ => Err(Diagnostic::new(
                            n.span.clone(),
                            "expected a copyable scalar",
                        )),
                    };
                }
                SymbolAdapter(id) => {
                    let [(_, arg)] = args.as_slice() else {
                        return Err(Diagnostic::new(
                            e.span.clone(),
                            "expected one symbol payload",
                        ));
                    };
                    // DECISION(2026-12-24): Check computed symbol payloads through ordinary usage evaluation. Why: their expressions may move or borrow an owner. Rejected: treating any well-typed payload as inert (it could hide a move).
                    return match if self.symbol_literal(id, arg) {
                        Scalar
                    } else {
                        self.eval(arg, Demand::Value, d)?
                    } {
                        Scalar => Ok(Scalar),
                        Never => Ok(Never),
                        _ => Err(Diagnostic::unsupported(
                            "symbol adapter needs a copyable argument in a checked body",
                        )
                        .at(&arg.span)),
                    };
                }
                _ => {
                    return Err(
                        Diagnostic::unsupported("expected a checked function").at(&head.span)
                    );
                }
            }
        };
        let arity = self.arity(call.callee);
        let end = call.supplied + args.len();
        if end > arity {
            return Err(Diagnostic::unsupported(
                "calling a returned value needs an invocation contract",
            )
            .at(&e.span));
        }
        // Protect all captures while evaluating the remaining arguments. Only
        // the sources promised by the result contract survive a completed call.
        let partial = end < arity;
        let narrowed = self.narrowing(call.callee);
        if (partial || call.supplied != 0)
            && let Callee::Named(id) = call.callee
            && (narrowed.iter().any(Option::is_some)
                || self
                    .contract(id)
                    .inputs
                    .iter()
                    .any(|input| matches!(input, Input::Bytes(_))))
        {
            return Err(
                Diagnostic::unsupported("supply all arguments for a byte borrow").at(&e.span),
            );
        }
        self.kernel.spend(
            self.borrowed.len() + call.loans.len() + call.exclusive.len() + call.parents.len(),
        )?;
        let before = self.borrowed.clone();
        self.borrowed
            .temporary_parents
            .extend_from_slice(&call.parents);
        self.borrowed.shared.extend(&call.loans);
        self.borrowed.suspend(&call.exclusive, None);
        for &(_, arg) in &args {
            let (input, retained) = self.parameter(call.callee, call.supplied);
            call.supplied += 1;
            // A byte borrow needs both selectors, even when they follow the vector.
            let (actual, expected) = match &input {
                Input::Static => continue,
                Input::Bytes(extent) => (
                    self.borrow_bytes(extent, arg, &args, d)
                        .map_err(|err| err.at(&arg.span))?,
                    "expected a byte borrow",
                ),
                Input::Shared => (
                    self.eval(arg, Demand::Shared, d)?,
                    "expected a live shared borrow",
                ),
                Input::Exclusive => (
                    self.eval(arg, Demand::Exclusive, d)?,
                    "expected a live exclusive borrow",
                ),
                Input::Copy => (
                    self.eval(arg, Demand::Value, d)?,
                    "expected a copyable scalar",
                ),
                Input::Move | Input::Into(_) => (
                    self.eval(arg, Demand::Value, d)?,
                    "expected ownership of the argument",
                ),
            };
            self.borrowed.reserve(&actual, None, self.kernel)?;
            match (input, &actual) {
                (_, Never) => {
                    self.borrowed = before;
                    return Ok(Never);
                }
                (Input::Move, Owner(i)) => {
                    call.result = if let Callee::Named(id) = call.callee
                        && let Sum(sum) = &self.contract(id).result
                    {
                        self.transfer(sum, *i, arg)
                            .map_err(|err| err.at(&arg.span))?
                    } else {
                        Owner(*i)
                    };
                }
                (Input::Into(key), Owner(i)) => {
                    let Parts(row) = &mut call.result else {
                        return Err(Diagnostic::unsupported("missing result record").at(&arg.span));
                    };
                    row.insert_owner(key, *i).map_err(|err| err.at(&arg.span))?;
                }
                (Input::Shared, View(_))
                | (Input::Exclusive, Unique(_))
                | (Input::Bytes(_), Ranged(_) | Choice(_)) => {
                    if partial && let View(origins) | Unique(origins) = &actual {
                        if matches!(actual, Unique(_)) {
                            call.exclusive.extend(origins);
                        } else {
                            call.loans.extend(origins);
                        }
                    }
                    if retained != [false; 2] {
                        match &mut call.result {
                            Sum(sum) => {
                                self.kernel.spend(sum.cost)?;
                                sum.retain(retained, &actual)
                            }
                            direct => direct.retain_loan(&actual),
                        }
                        .map_err(|e| e.at(&arg.span))?;
                    }
                }
                (Input::Copy, Scalar) => {}
                _ => return Err(Diagnostic::new(arg.span.clone(), expected)),
            }
        }
        self.borrowed = before;
        if partial {
            Ok(Callable(call))
        } else if let Sum(sum) = &mut call.result {
            sum.narrow(self, narrowed, &args)
                .map_err(|err| err.at(&e.span))?;
            Ok(call.result)
        } else if let Some(extent) = narrowed[0] {
            self.narrow_result(extent, call.result, &args)
                .map_err(|err| err.at(&e.span))
        } else {
            Ok(call.result)
        }
    }

    fn join_result(&mut self, result: &mut Grant, value: Grant, span: &Range<usize>) -> Result<()> {
        let incompatible =
            || Diagnostic::new(span.clone(), "match arms return incompatible grants");
        if matches!(&*result, Ranged(_) | Choice(_)) && matches!(&value, Ranged(_) | Choice(_)) {
            if *result == value {
                return Ok(());
            }
            let mut choices = LoanChoice::default();
            for grant in [&*result, &value] {
                match grant {
                    Ranged(loan) => {
                        if !choices.push(loan, self.kernel)? {
                            return Err(incompatible());
                        }
                    }
                    Choice(group) => {
                        for loan in &group.loans {
                            if !choices.push(loan, self.kernel)? {
                                return Err(incompatible());
                            }
                        }
                    }
                    _ => return Err(incompatible()),
                }
            }
            *result = if choices.loans.len() == 1 {
                Ranged(choices.loans.pop().expect("one loan"))
            } else {
                Choice(Box::new(choices))
            };
            return Ok(());
        }
        match (result, value) {
            (View(all), View(next)) | (Unique(all), Unique(next)) => {
                self.kernel.spend(next.len())?;
                all.extend(next);
            }
            (Callable(a), Callable(b)) if self.same_usage(a, &b)? => {
                self.kernel
                    .spend(b.loans.len() + b.exclusive.len() + a.loans.len())?;
                self.kernel.spend(b.parents.len())?;
                a.parents.extend(b.parents);
                a.loans.extend(b.loans);
                a.exclusive.extend(b.exclusive);
                a.loans.retain(|i| !a.exclusive.contains(i));
                self.join_result(&mut a.result, b.result, span)?;
            }
            (Sum(a), Sum(b)) => self.join_variants(a, *b, span)?,
            (Parts(a), Parts(b)) if a.owners == b.owners && a.fields.len() == b.fields.len() => {
                a.depth = a.depth.max(b.depth);
                self.kernel.spend(a.cost + b.cost)?;
                a.cost = a.owners.len();
                for ((key, grant), (other, next)) in a.fields.iter_mut().zip(b.fields) {
                    if *key != other {
                        return Err(incompatible());
                    }
                    self.join_result(grant, next, span)?;
                    a.cost += 1 + grant.copy_cost();
                }
                a.refresh_loans(self.kernel, span)?;
                a.cost += a.loan_cost();
            }
            (a, b) if *a == b => {}
            _ => return Err(incompatible()),
        }
        Ok(())
    }

    // Wrap exposes a row at its original place. Copying its grants here
    // would let the caller move the same field through two different names.
    fn scrutinee(&mut self, e: &Expr, d: usize) -> Result<Grant> {
        let value = self.receiver(e, Demand::Shared, d)?;
        let input = if let Some(slot) = value.slot
            && let Some(Parts(_)) = value.grant.at(&value.path)
        {
            self.slots.insert(slot, value.grant);
            Alias(slot, value.path)
        } else if value.slot.is_none() && value.path.is_empty() {
            value.grant
        } else {
            self.project(value, Demand::Shared, &e.span)?
        };
        match input {
            Never | Scalar | View(_) | Parts(_) | Alias(..) | Sum(_) => Ok(input),
            _ => Err(Diagnostic::unsupported(
                "matching an owned temporary requires a split or cleanup",
            )
            .at(&e.span)),
        }
    }

    fn bind_pattern(&mut self, binders: &[PatternBinder], input: &Grant, key: &Key) -> Result<()> {
        if let Sum(sum) = input {
            return self.unpack(key, binders, sum);
        }
        let span = &key.span;
        if matches!(input, Parts(_) | Alias(..)) {
            let [payload] = binders else {
                return Err(Diagnostic::unsupported("expected one record payload").at(span));
            };
            if payload.name.is_none() && input.owns() {
                return Err(
                    Diagnostic::unsupported("discarding an owner requires cleanup").at(span),
                );
            }
        }
        for key in binders.iter().filter_map(|b| b.name.as_ref()) {
            let grant = match (self.facts.get(&key.span.start), input) {
                (Some(Fact::Field(ty)), _) if copyable(self.kernel, *ty) => Scalar,
                (Some(Fact::Field(_)), View(_) | Parts(_) | Alias(..)) => {
                    self.kernel.spend(input.copy_cost())?;
                    input.clone()
                }
                _ => {
                    return Err(
                        Diagnostic::unsupported("unknown pattern field usage").at(&key.span)
                    );
                }
            };
            self.bind(Slot::Local(key.span.start), grant)?;
        }
        Ok(())
    }

    fn branches(
        &mut self,
        subject: &Expr,
        arms: &[Arm],
        demand: Demand,
        d: usize,
    ) -> Result<Grant> {
        let input = self.scrutinee(subject, d)?;
        if input == Never {
            return Ok(Never);
        }

        // Coverage has already proved every omitted constructor impossible.
        let mut joined = None;
        for arm in arms {
            self.kernel.spend(self.slots.len() + self.borrowed.len())?;
            for grant in self.slots.values() {
                self.kernel.spend(grant.copy_cost())?;
            }
            let mut path = Usage {
                ranges: self.ranges,
                contracts: self.contracts,
                recursive: self.recursive,
                facts: self.facts,
                slots: self.slots.clone(),
                borrowed: self.borrowed.clone(),
                captures: self.captures.take(),
                kernel: self.kernel,
            };
            path.bind_pattern(&arm.binders, &input, &arm.key)?;
            let mut value = path.eval(&arm.body, demand, d)?;
            self.captures = path.captures.take();
            if value == Never {
                continue;
            }
            for key in arm.binders.iter().filter_map(|b| b.name.as_ref()) {
                path.end_local(
                    Slot::Local(key.span.start),
                    &key.span,
                    &value,
                    &arm.body.span,
                )?;
            }
            // DECISION(2026-12-23): Release a discarded result after scope checks. Why: local owner escapes still need diagnosis before the branch join.
            if demand == Demand::Discard {
                value = value.discarded(&arm.body.span)?;
            }
            let Some((slots, result)) = &mut joined else {
                joined = Some((path.slots, value));
                continue;
            };
            if let (Sum(a), Sum(b)) = (&mut *result, &mut value) {
                if let Some(i) = a.only_owner() {
                    b.keep(path.kernel, i, &mut path.slots)?;
                }
                if let Some(i) = b.only_owner() {
                    a.keep(path.kernel, i, slots)?;
                }
            }
            if !join_places(slots, &path.slots, path.kernel, &arm.body.span)? {
                return Err(Diagnostic::new(
                    arm.body.span.clone(),
                    "match arms leave different owners",
                ));
            }
            path.join_result(result, value, &arm.body.span)?;
        }
        if let Some((slots, value)) = joined {
            self.slots = slots;
            self.check_parents(&value, &subject.span)?;
            Ok(value)
        } else {
            Ok(Never)
        }
    }

    fn record(&mut self, fields: &[(Key, Expr)], d: usize, span: &Range<usize>) -> Result<Grant> {
        self.kernel.spend(self.borrowed.len() + fields.len())?;
        let before = self.borrowed.clone();
        for (_, expr) in fields {
            let grant = self.eval(expr, Demand::Value, d)?;
            if grant == Never {
                return Ok(Never);
            }
            self.bind(Slot::Local(expr.span.start), grant)?;
        }
        // The final record needs every field, including earlier fields
        // referenced by later initializers.
        let mut row = RecordGrants::default();
        for (key, expr) in fields {
            let grant = self
                .slots
                .remove(&Slot::Local(expr.span.start))
                .ok_or_else(|| Diagnostic::unsupported("missing field grant").at(&key.span))?;
            if grant.incomplete() {
                return Err(Diagnostic::new(
                    key.span.clone(),
                    "record contains a moved field",
                ));
            }
            row.depth = row.depth.max(grant.depth());
            for owner in grant.owners() {
                self.kernel.spend(1)?;
                if !row.owners.insert(owner) {
                    return Err(Diagnostic::new(
                        key.span.clone(),
                        "duplicate owner in a record",
                    ));
                }
            }
            row.cost += 1 + grant.copy_cost();
            row.fields.insert(self.facts.label(key)?, grant);
        }
        self.borrowed = before;
        row.refresh_loans(self.kernel, span)?;
        // A long chain of local aliases can build a deeper row than the syntax.
        row.depth += 1;
        self.kernel.step(row.depth)?;
        row.cost += row.owners.len() + row.loan_cost();
        Ok(Parts(Box::new(row)))
    }

    // A scope snapshot can contain a consumed result or a projected-out
    // field. The receiver currently being read is temporarily outside slots.
    fn active_exclusive(
        &mut self,
        i: usize,
        place: Option<Place<'_>>,
        concrete_view: bool,
    ) -> Result<Option<Option<Slot>>> {
        let receiver = place.map(|p| p.0);
        if let Some(chain) = self.borrowed.exclusive.get(&i) {
            for &entry in chain.iter().rev() {
                self.kernel.spend(1)?;
                let Some(slot) = entry else {
                    return Ok(Some(None));
                };
                if entry == receiver {
                    return Ok(Some(entry));
                }
                let Some(value) = self.slots.get(&slot) else {
                    continue;
                };
                if !value.exclusive().is_some_and(|roots| roots.contains(&i)) {
                    continue;
                }
                if concrete_view {
                    // Packing a child suspends its parents. Previously checked
                    // disjoint siblings still have their own byte grants.
                    let mut parent = false;
                    value.visit_parents(self.kernel, |p| {
                        parent |= place.is_some_and(|place| p.below(place));
                        Ok(())
                    })?;
                    if !parent {
                        continue;
                    }
                }
                return Ok(Some(entry));
            }
        }
        Ok(None)
    }

    fn shared_loan(&mut self, i: usize) -> Result<bool> {
        self.kernel.spend(self.borrowed.variants.len())?;
        Ok(self.borrowed.shared.contains(&i)
            || self.borrowed.variants.iter().any(
                |slot| matches!(self.slots.get(slot), Some(Sum(sum)) if sum.loans.contains(&i)),
            ))
    }

    fn read(
        &mut self,
        grant: &mut Grant,
        path: &[Selector],
        place: Option<Place<'_>>,
        demand: Demand,
        span: &Range<usize>,
    ) -> Result<Grant> {
        if let Some(((key, _), rest)) = path.split_last()
            && let Parts(row) = grant
        {
            self.kernel.spend(1)?;
            let field = row
                .fields
                .get_mut(key)
                .ok_or_else(|| Diagnostic::unsupported("missing field grant").at(span))?;
            let value = self.read(field, rest, place, demand, span)?;
            if value.transfers(demand) {
                row.incomplete = true;
                for owner in value.owners() {
                    self.kernel.spend(1)?;
                    row.owners.remove(&owner);
                }
                row.refresh_loans(self.kernel, span)?;
            }
            return Ok(value);
        }
        let holder = place.map(|p| p.0);
        let error = |message| Diagnostic::new(span.clone(), message);
        if !path.is_empty() && matches!(demand, Demand::Bytes(..)) {
            return Err(error("a byte borrow needs an independently held vector"));
        }
        // Moving a sealed result transfers its alternatives without accessing
        // the vector. Only the consuming pattern can expose a payload.
        if path.is_empty()
            && let Sum(sum) = grant
            && sum.byte_fields().is_some()
        {
            return self.capture(core::mem::replace(grant, Moved));
        }
        if let Ranged(loan) = grant {
            if !path.is_empty()
                || !matches!(demand, Demand::Value | Demand::Shared | Demand::Exclusive)
            {
                return Err(error("expected access within the borrowed byte range"));
            }
            let shared = demand == Demand::Shared || !loan.exclusive;
            for i in &loan.sources {
                if !shared && self.shared_loan(*i)? {
                    return Err(error("exclusive access conflicts with a live shared view"));
                }
                if let Some(active) =
                    self.active_exclusive(*i, place, holder.is_some() && loan.window.is_some())?
                    && (active.is_none() || active != holder)
                {
                    return Err(error("exclusive byte borrow is suspended"));
                }
                let mode = loan
                    .window
                    .as_ref()
                    .map_or(demand, |w| Demand::Bytes(w, !shared));
                if demand == Demand::Value
                    && loan.exclusive
                    && let Some(place) = place
                {
                    self.check_move(place, span)?;
                }
                self.check_bytes(*i, mode, shared, &loan.parents)
                    .map_err(|e| e.at(span))?;
            }
            let value = if demand != Demand::Value {
                loan.access(!shared)
            } else if loan.exclusive {
                core::mem::replace(grant, Moved)
            } else {
                grant.clone()
            };
            return self.capture(value);
        }
        if let Choice(choice) = grant {
            if !path.is_empty() || !matches!(demand, Demand::Value | Demand::Shared) {
                return Err(error(
                    "expected shared access within the borrowed byte ranges",
                ));
            }
            self.kernel.spend(choice.loans.len())?;
            for loan in &choice.loans {
                let window = loan.concrete_window()?;
                for i in &loan.sources {
                    if let Some(active) = self.active_exclusive(*i, place, holder.is_some())?
                        && (active.is_none() || active != holder)
                    {
                        return Err(error("exclusive byte borrow is suspended"));
                    }
                    self.check_bytes(*i, Demand::Bytes(window, false), true, &loan.parents)
                        .map_err(|e| e.at(span))?;
                }
            }
            return self.capture(grant.clone());
        }
        let shared = matches!(demand, Demand::Shared | Demand::Bytes(_, false)) || !path.is_empty();
        if let Some(place) = place
            && matches!(grant, Parts(_))
            && grant.transfers(demand)
        {
            self.check_move(place, span)?;
        }
        for i in grant.owners() {
            self.kernel.spend(1)?;
            self.check_bytes(i, demand, shared && matches!(grant, Owner(_)), &[])
                .map_err(|e| e.at(span))?;
            if self.active_exclusive(i, place, false)?.is_some() {
                return Err(error("handle has a live exclusive borrow"));
            }
            if !(shared && matches!(grant, Owner(_))) && self.shared_loan(i)? {
                return Err(error("cannot move a handle with a live shared view"));
            }
        }
        if let Some(origins) = grant.exclusive() {
            self.kernel.spend(origins.len())?;
            let mut parents = Vec::new();
            if !origins.is_empty()
                && (!self.borrowed.bytes.is_empty() || !self.borrowed.byte_rows.is_empty())
            {
                grant.visit_parents(self.kernel, |parent| {
                    parents.push(parent.clone());
                    Ok(())
                })?;
            }
            for i in origins {
                if let Parts(row) = &*grant
                    && let Some(fields) = row.bytes.get(i)
                {
                    self.kernel.spend(fields.len())?;
                    for loan in fields {
                        let window = loan.concrete_window()?;
                        self.check_bytes(
                            *i,
                            Demand::Bytes(window, loan.exclusive),
                            !loan.exclusive,
                            &loan.parents,
                        )
                        .map_err(|e| e.at(span))?;
                    }
                } else {
                    self.check_bytes(*i, demand, shared && matches!(grant, Unique(_)), &parents)
                        .map_err(|e| e.at(span))?;
                }
                if let Some(active) = self.active_exclusive(*i, place, grant.byte_source(*i))?
                    && (active.is_none() || holder.is_some() && holder != active)
                {
                    return Err(error("exclusive borrow is suspended"));
                }
                if !(shared && matches!(grant, Unique(_))) && self.shared_loan(*i)? {
                    return Err(error("exclusive access conflicts with a live shared view"));
                }
            }
        }
        let actual = match grant {
            Static => return Err(error("a static parameter cannot supply a runtime value")),
            Moved => return Err(error("use of a moved handle")),
            Parts(p) if p.incomplete => return Err(error("use of a record with a moved field")),
            Owner(i) if shared => View(Origins::from([*i])),
            Owner(i) if matches!(demand, Demand::Exclusive | Demand::Bytes(_, true)) => {
                Unique(Origins::from([*i]))
            }
            Unique(sources) if shared => View(sources.clone()),
            value if value.transfers(demand) => core::mem::replace(value, Moved),
            other => {
                self.kernel.spend(other.copy_cost())?;
                other.clone()
            }
        };
        let actual = self.capture(actual)?;
        // A projection inside an opaque handle can only read through a loan.
        match (actual, path.first()) {
            (value, None) => Ok(value),
            (View(_), Some((_, ty))) if copyable(self.kernel, *ty) => Ok(Scalar),
            (value @ (View(_) | Never), _) => Ok(value),
            _ => Err(Diagnostic::unsupported("expected a borrowed record").at(span)),
        }
    }

    fn holder(&self, e: &Expr) -> Option<Slot> {
        let at = match &e.kind {
            Form::Var(key) => key.span.start,
            Form::Hole => e.span.start,
            _ => return None,
        };
        match self.facts.get(&at)? {
            Fact::Holder(slot) => Some(*slot),
            _ => None,
        }
    }

    fn place<'e>(&mut self, mut expr: &'e Expr) -> Result<(&'e Expr, Option<Slot>, Vec<Selector>)> {
        let mut path = Vec::new();
        while let Form::Project(base, key) = &expr.kind
            && let Some(Fact::Field(ty)) = self.facts.get(&key.span.start)
        {
            path.push((self.facts.label(key)?, *ty));
            expr = base;
        }
        let mut slot = self.holder(expr);
        if let Some(Alias(root, prefix)) = slot.and_then(|s| self.slots.get(&s)) {
            self.kernel.spend(prefix.len())?;
            path.extend_from_slice(prefix);
            self.kernel.step(path.len())?;
            slot = Some(*root);
        }
        Ok((expr, slot, path))
    }

    fn receiver(&mut self, expr: &Expr, demand: Demand, d: usize) -> Result<Receiver> {
        let (expr, slot, path) = self.place(expr)?;
        let grant = if let Some(slot) = slot {
            self.slots
                .remove(&slot)
                .ok_or_else(|| Diagnostic::unsupported("missing local grant").at(&expr.span))?
        } else {
            self.eval(expr, demand, d)?
        };
        Ok(Receiver { slot, grant, path })
    }

    fn finish_receiver(&mut self, value: Receiver, span: &Range<usize>) -> Result<()> {
        if let Some(slot) = value.slot {
            self.slots.insert(slot, value.grant);
        } else if value.grant.owns() {
            return Err(Diagnostic::unsupported(
                "leaving a temporary owner behind requires cleanup",
            )
            .at(span));
        }
        Ok(())
    }

    fn project(
        &mut self,
        mut value: Receiver,
        demand: Demand,
        span: &Range<usize>,
    ) -> Result<Grant> {
        // A block or match can borrow a named view on the way to lookup.
        if matches!(demand, Demand::Shared | Demand::Exclusive)
            && let Some(captures) = &mut self.captures
            && let Some(slot) = value.slot
            && let Some(Ranged(loan)) = value.grant.at(&value.path)
            && loan.window.is_some()
        {
            captures
                .parents
                .push(bytes::Parent::new(slot, &value.path, loan));
        }
        let result = self.read(
            &mut value.grant,
            &value.path,
            value.slot.map(|s| (s, value.path.as_slice())),
            demand,
            span,
        )?;
        self.finish_receiver(value, span)?;
        Ok(result)
    }

    fn projection(&mut self, e: &Expr, demand: Demand, d: usize) -> Result<Grant> {
        let value = self.receiver(e, Demand::Shared, d)?;
        self.project(value, demand, &e.span)
    }

    fn bind(&mut self, slot: Slot, grant: Grant) -> Result<()> {
        self.borrowed.reserve(&grant, Some(slot), self.kernel)?;
        self.slots.insert(slot, grant);
        Ok(())
    }

    fn end_local(
        &mut self,
        slot: Slot,
        span: &Range<usize>,
        result: &Grant,
        at: &Range<usize>,
    ) -> Result<()> {
        if let Some(grant) = self.slots.remove(&slot)
            && grant.owns()
        {
            if grant.owners().any(|i| {
                result.shared().is_some_and(|s| s.contains(&i))
                    || result.exclusive().is_some_and(|s| s.contains(&i))
            }) {
                return Err(Diagnostic::new(
                    at.clone(),
                    "borrow escapes its local owner",
                ));
            }
            return Err(
                Diagnostic::unsupported("leaving an owner behind requires cleanup").at(span),
            );
        }
        Ok(())
    }

    fn block(
        &mut self,
        bindings: &[Binding],
        tail: Option<&Expr>,
        demand: Demand,
        d: usize,
    ) -> Result<Grant> {
        self.kernel.spend(self.borrowed.len())?;
        let before = self.borrowed.clone();
        let mut locals = Vec::new();
        for binding in bindings {
            let (name, expr) = match binding {
                Binding::Define(name, _, expr) => (name.as_ref().map(|k| &k.span), expr),
                // A default takes its grant even if no hole ever selects it.
                Binding::Register(span, _, expr) => (Some(span), expr),
                Binding::Open(_, expr) => {
                    let at = expr.span.start;
                    let selectors = self
                        .facts
                        .opens
                        .get(&at)
                        .and_then(Option::as_ref)
                        .ok_or_else(|| {
                            Diagnostic::unsupported("missing or ambiguous field selection")
                                .at(&expr.span)
                        })?;
                    let mut value = self.receiver(expr, Demand::Shared, d)?;
                    if value.grant == Never {
                        return Ok(Never);
                    }
                    self.kernel
                        .spend(selectors.len().saturating_mul(value.path.len() + 1))?;
                    for (i, field) in selectors.iter().enumerate() {
                        value.path.insert(0, field.clone());
                        let grant = self.read(
                            &mut value.grant,
                            &value.path,
                            value.slot.map(|s| (s, value.path.as_slice())),
                            Demand::Value,
                            &expr.span,
                        )?;
                        value.path.remove(0);
                        let slot = Slot::Selected(at, i);
                        self.bind(slot, grant)?;
                        locals.push((slot, &expr.span));
                    }
                    self.finish_receiver(value, &expr.span)?;
                    continue;
                }
                Binding::Destructure(key, binders, expr) => {
                    let input = self.scrutinee(expr, d)?;
                    if input == Never {
                        return Ok(Never);
                    }
                    self.bind_pattern(binders, &input, key)?;
                    for k in binders.iter().filter_map(|b| b.name.as_ref()) {
                        locals.push((Slot::Local(k.span.start), &k.span));
                    }
                    continue;
                }
            };
            let grant = self.eval(
                expr,
                if name.is_some() {
                    Demand::Value
                } else {
                    Demand::Discard
                },
                d,
            )?;
            if grant == Never {
                return Ok(Never);
            }
            if let Some(span) = name {
                let slot = Slot::Local(span.start);
                self.bind(slot, grant)?;
                locals.push((slot, span));
            } else if grant.owns() {
                return Err(
                    Diagnostic::unsupported("discarding an owner requires cleanup").at(&expr.span),
                );
            }
        }
        let result = match tail {
            Some(last) => self.eval(last, demand, d)?,
            None => Scalar,
        };
        if result == Never {
            return Ok(Never);
        }
        for (slot, span) in locals {
            self.end_local(slot, span, &result, tail.map_or(span, |expr| &expr.span))?;
        }
        let result = if demand == Demand::Discard {
            if let Some(last) = tail {
                result.discarded(&last.span)?
            } else {
                result
            }
        } else {
            result
        };
        self.borrowed = before;
        if let Some(last) = tail {
            self.check_parents(&result, &last.span)?;
        }
        Ok(result)
    }

    fn symbol_adapter(&self, id: Id) -> bool {
        let Some(adapters) = self.kernel.symbols.as_ref().and_then(|p| p.adapters) else {
            return false;
        };
        [
            adapters.text.value,
            adapters.number.value,
            adapters.bytes.value,
        ]
        .contains(&id)
    }

    fn symbol_literal(&self, id: Id, argument: &Expr) -> bool {
        let Some(adapters) = self.kernel.symbols.as_ref().and_then(|p| p.adapters) else {
            return false;
        };
        let mut argument = argument;
        while let Form::Ascribe(inner, _) = &argument.kind {
            argument = inner;
        }
        match &argument.kind {
            Form::Literal(Literal::Text(_)) => id == adapters.text.value,
            Form::Number(_) => id == adapters.number.value,
            Form::Literal(Literal::Bytes(_)) => id == adapters.bytes.value,
            _ => false,
        }
    }

    fn eval(&mut self, e: &Expr, demand: Demand, depth: usize) -> Result<Grant> {
        self.kernel.step(depth)?;
        let d = depth + 1;
        let demand =
            if demand == Demand::Discard && !matches!(&e.kind, Form::Match(..) | Form::Block(..)) {
                Demand::Value
            } else {
                demand
            };
        let error = |msg| Diagnostic::new(e.span.clone(), msg);
        let unsupported = || {
            Diagnostic::unsupported("unsupported operation in a checked ownership body").at(&e.span)
        };
        match &e.kind {
            Form::Var(_) | Form::Root(_) | Form::Project(..) | Form::Hole => {
                let at = match &e.kind {
                    Form::Var(key) | Form::Root(key) | Form::Project(_, key) => key.span.start,
                    _ => e.span.start,
                };
                match self.facts.get(&at) {
                    Some(Fact::Holder(_)) if matches!(e.kind, Form::Var(_) | Form::Hole) => {
                        self.projection(e, demand, d)
                    }
                    // DECISION(2026-12-24): Keep the standard symbol adapters as pure callable grants. Why: a local alias must preserve the adapter without erasing a move in its initializer. Rejected: trusting every Sym-producing call (it could use an owner).
                    Some(Fact::External(id)) if self.symbol_adapter(*id) => Ok(SymbolAdapter(*id)),
                    Some(Fact::External(id)) => match self.kernel.get(*id) {
                        _ if self.kernel.indices.is_some_and(|p| p.lookup.value == *id) => {
                            Ok(Lookup)
                        }
                        Node::Constructor(BOOL | UNIT_TYPE, _) | Node::Natural(_) => Ok(Scalar),
                        Node::Constructor(NAT, _) => Ok(Successor),
                        Node::Lam { .. } if self.contracts.contains_key(id) => {
                            Ok(Callable(self.named(*id)))
                        }
                        Node::Constructor(..) | Node::Lam { .. } | Node::App(..) => {
                            if let Some(ctor) = self.constructor(*id)? {
                                Ok(ctor)
                            } else if matches!(self.kernel.get(*id), Node::Lam { .. }) {
                                Err(error("function has no checked ownership contract"))
                            } else {
                                Err(unsupported())
                            }
                        }
                        _ => Err(unsupported()),
                    },
                    Some(Fact::Field(_)) if matches!(e.kind, Form::Project(..)) => {
                        self.projection(e, demand, d)
                    }
                    _ => Err(unsupported()),
                }
            }
            Form::Record(fields) => {
                let row = self
                    .record(fields, d, &e.span)
                    .map_err(|err| err.at(&e.span))?;
                self.check_parents(&row, &e.span)?;
                Ok(row)
            }
            Form::Number(_) | Form::Local(_) => Ok(Scalar),
            Form::Ascribe(value, _) => self.eval(value, demand, d),
            Form::Lambda(..) => self.closure(e, d),
            Form::Apply(..) => match self.call(e, d)? {
                Unique(sources) if demand == Demand::Shared => Ok(View(sources)),
                Ranged(loan) if demand == Demand::Shared => Ok(loan.access(false)),
                grant => Ok(grant),
            },
            Form::Match(subject, _, arms) => self.branches(subject, arms, demand, d),
            Form::Block(bindings, tail) => self.block(bindings, tail.as_deref(), demand, d),
            _ => Err(unsupported()),
        }
    }
}
