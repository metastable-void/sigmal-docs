// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::boxed::Box;
use core::{cell::RefCell, ops::Range};

type Origins = alloc::collections::BTreeSet<usize>;

#[derive(Clone, PartialEq, Eq)]
enum Input {
    Move,
    Into(Rc<Symbol>),
    Shared,
    Copy,
}

pub(super) struct Contract {
    value: Id,
    inputs: Vec<Input>,
    result: Grant,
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

#[derive(Default)]
struct Facts {
    opens: BTreeMap<usize, Option<Vec<Selector>>>,
    uses: BTreeMap<usize, Fact>,
    labels: BTreeMap<usize, Option<Rc<Symbol>>>,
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
fn remember<T: PartialEq>(map: &mut BTreeMap<usize, Option<T>>, at: usize, value: T) {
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

    pub(super) fn pattern(&mut self, symbol: &Symbol, key: &Key, ty: Id) {
        self.bind(symbol, key);
        self.note(key.span.start, Fact::Field(ty));
    }

    pub(super) fn selected(&self, hole: &Range<usize>, registration: &Range<usize>) {
        self.note(hole.start, Fact::Holder(Slot::Local(registration.start)));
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

    pub(super) fn checked(&self, e: &Expr, item: Item) {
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
        let Some((family, [level, ty, subject])) = self.kernel.split_args(item.ty) else {
            return Ok(());
        };
        let contract = self.field(lib, &"Contract".into())?;
        if !self.kernel.equal(family, contract.value, 0)? {
            return Ok(());
        }
        if !env.binders.is_empty() || !self.kernel.equal(level, ZERO, 0)? {
            return Err(Diagnostic::unsupported(
                "ownership needs a closed level-zero contract",
            ));
        }
        let contract = Contract::read(self.kernel, ty, subject, item.value)?;
        if let Some(prior) = self.contracts.get(&subject) {
            if !self.kernel.equal(prior.value, contract.value, 0)? {
                return Err(Diagnostic::new(
                    0..0,
                    "contract conflicts with the published contract",
                ));
            }
            return Ok(());
        }
        let body = bodies.get(&subject).ok_or_else(|| {
            Diagnostic::unsupported("publish a named function in its defining block")
        })?;
        // Adjacent lambdas are the expansion of a single binder group.
        // A computation between binders would need its own capture contract.
        let mut expr = body.lambda;
        let mut params = Vec::with_capacity(contract.inputs.len());
        while let Form::Lambda(group, _, tail) = &expr.kind {
            params.extend(group.iter().map(|(name, _)| name.as_ref()));
            expr = tail;
        }
        if params.len() != contract.inputs.len() {
            return Err(Diagnostic::new(
                0..0,
                "expected one use per function parameter",
            ));
        }
        let facts = body.facts.borrow();
        let mut usage = Usage {
            contracts: &self.contracts,
            recursive: match facts.get(&expr.span.start) {
                Some(Fact::Definition(id)) => Some((*id, &contract)),
                _ => None,
            },
            facts: &facts,
            slots: BTreeMap::new(),
            borrowed: Origins::new(),
            captures: None,
            kernel: self.kernel,
        };
        // Shared inputs can alias. Each index names a possible source at a call.
        for (i, (name, input)) in params.into_iter().zip(&contract.inputs).enumerate() {
            if let Some(name) = name {
                let grant = match input {
                    Input::Move | Input::Into(_) => Owner(i),
                    Input::Shared => View(Origins::from([i])),
                    Input::Copy => Scalar,
                };
                usage.slots.insert(Slot::Local(name.span.start), grant);
            }
        }
        let result = usage.eval(expr, false, 0)?;
        let valid = match (&result, &contract.result) {
            (Never, _) => true,
            (View(actual), View(allowed)) => actual.is_subset(allowed),
            (Parts(actual), Parts(allowed)) => actual.fields == allowed.fields,
            _ => result == contract.result,
        };
        if !valid {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "result does not provide the promised ownership",
            ));
        }
        self.contracts.insert(subject, contract);
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Grant {
    Owner(usize),
    View(Origins),
    Scalar,
    Callable(Box<Applied>),
    Parts(Box<RecordGrants>),
    Successor,
    Moved,
    Never,
}
use Grant::*;

// A matching record type alone never splits an opaque owner.
#[derive(Clone, Default, PartialEq, Eq)]
struct RecordGrants {
    fields: BTreeMap<Rc<Symbol>, Grant>,
    owners: Origins,
    loans: Origins,
    incomplete: bool,
    depth: usize,
    cost: usize,
}

impl RecordGrants {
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
    loans: Origins,
}

// Each arm starts with the same places. One can move a containing
// record where another arm moves just the owner inside it.
fn join_places<K: Ord>(left: &mut BTreeMap<K, Grant>, right: &BTreeMap<K, Grant>) -> bool {
    left.len() == right.len()
        && left.iter_mut().zip(right).all(|((k, a), (l, b))| {
            if k != l {
                return false;
            }
            match (&mut *a, b) {
                (Moved, Parts(r)) if r.incomplete && r.owners.is_empty() => true,
                (Parts(r), Moved) if r.incomplete && r.owners.is_empty() => {
                    *a = Moved;
                    true
                }
                (Parts(x), Parts(y)) if x.incomplete && y.incomplete && x.owners == y.owners => {
                    join_places(&mut x.fields, &y.fields)
                }
                _ => a == b,
            }
        })
}

impl Grant {
    fn owners(&self) -> impl Iterator<Item = usize> + '_ {
        let held = match self {
            Callable(call) => &call.result,
            other => other,
        };
        let (one, many) = match held {
            Owner(i) => (Some(*i), None),
            Parts(row) => (None, Some(&row.owners)),
            _ => (None, None),
        };
        one.into_iter().chain(many.into_iter().flatten().copied())
    }

    fn owns(&self) -> bool {
        self.owners().next().is_some()
    }

    fn loans(&self) -> Option<&Origins> {
        match self {
            View(origins) => Some(origins),
            Callable(call) => Some(&call.loans),
            Parts(row) => Some(&row.loans),
            _ => None,
        }
    }

    fn copy_cost(&self) -> usize {
        match self {
            View(origins) => origins.len(),
            Callable(call) => call.loans.len() + call.result.copy_cost(),
            Parts(row) => row.cost,
            _ => 0,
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

fn retains(k: &mut Kernel, value: Id) -> Result<Id> {
    let row = payload(k, value)?;
    let keeps = k.project(row, &"keeps".into())?;
    expect_tag(k, keeps, "Nil")?;
    k.project(row, &"retains".into())
}

fn origin(k: &mut Kernel, loan: Id) -> Result<usize> {
    let row = payload(k, loan)?;
    for (name, tag) in [
        ("access", "Shared"),
        ("until", "Release"),
        ("narrowed", "None"),
    ] {
        let field = k.project(row, &name.into())?;
        expect_tag(k, field, tag)?;
    }
    let index = k.project(row, &"from".into())?;
    if let Node::Natural(Nat::Small(i)) = k.get(index)
        && let Ok(i) = usize::try_from(*i)
    {
        return Ok(i);
    }
    Err(Diagnostic::new(0..0, "invalid loan source"))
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
        let failed = retains(k, *failure)?;
        expect_tag(k, failed, "Nil")?;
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
            if k.mentions(result, var)? {
                return Err(Diagnostic::unsupported("dependent ownership contract"));
            }
            let (tag, args) = fields(k, mode)?;
            inputs.push(match (tag, args.as_slice()) {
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
                ("Copy", []) if scalar(domain) => Input::Copy,
                ("Borrow", [access, extent]) => {
                    expect_tag(k, *access, "Shared")?;
                    expect_tag(k, *extent, "Whole")?;
                    Input::Shared
                }
                _ => return Err(Diagnostic::unsupported("unsupported parameter use")),
            });
            domains.push(domain);
            ty = result;
        }
        let retained = retains(k, *success)?;
        let mut sources = Origins::new();
        for loan in list(k, retained)? {
            let i = origin(k, loan)?;
            if inputs.get(i) != Some(&Input::Shared) || !sources.insert(i) {
                return Err(Diagnostic::new(
                    0..0,
                    "expected a distinct shared parameter for each loan",
                ));
            }
            if !k.equal(domains[i], ty, 0)? {
                return Err(Diagnostic::unsupported(
                    "expected a view of the whole argument",
                ));
            }
        }
        let result = if !packed.fields.is_empty() {
            if !sources.is_empty() {
                return Err(Diagnostic::unsupported(
                    "returning owners with borrowed fields",
                ));
            }
            packed.check_result(k, ty, &domains)?;
            Parts(Box::new(packed))
        } else if let Some(i) = moved {
            if !sources.is_empty() || !k.equal(domains[i], ty, 0)? {
                return Err(Diagnostic::unsupported(
                    "a move must return the owner without retained loans",
                ));
            }
            Owner(i)
        } else if !sources.is_empty() {
            View(sources)
        } else if scalar(ty) {
            Scalar
        } else {
            return Err(Diagnostic::unsupported("expected a copyable scalar result"));
        };
        Ok(Self {
            value,
            inputs,
            result,
        })
    }
}

#[derive(Default)]
struct Captures {
    moved: Origins,
    loans: Origins,
}

struct Usage<'a> {
    contracts: &'a BTreeMap<Id, Contract>,
    recursive: Option<(Id, &'a Contract)>,
    facts: &'a Facts,
    slots: BTreeMap<Slot, Grant>,
    borrowed: Origins,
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
        let result = match self.contract(id).result {
            View(_) => View(Origins::new()),
            Parts(_) => Parts(Box::default()),
            _ => Scalar,
        };
        Box::new(Applied {
            callee: Callee::Named(id),
            supplied: 0,
            result,
            loans: Origins::new(),
        })
    }

    fn arity(&self, callee: Callee) -> usize {
        match callee {
            Callee::Named(id) => self.contract(id).inputs.len(),
            Callee::Local(n) => n,
        }
    }

    fn parameter(&self, callee: Callee, i: usize) -> (Input, bool) {
        let Callee::Named(id) = callee else {
            return (Input::Copy, false);
        };
        let c = self.contract(id);
        (
            c.inputs[i].clone(),
            matches!(&c.result, View(formals) if formals.contains(&i)),
        )
    }

    // Earlier arguments have already transferred their grants. Compare
    // each remaining use and whether the result keeps that argument lent.
    fn same_usage(&mut self, a: &Applied, b: &Applied) -> Result<bool> {
        let n = self.arity(a.callee) - a.supplied;
        if n != self.arity(b.callee) - b.supplied {
            return Ok(false);
        }
        self.kernel.spend(n)?;
        Ok((0..n).all(|i| {
            self.parameter(a.callee, a.supplied + i) == self.parameter(b.callee, b.supplied + i)
        }))
    }

    fn capture(&mut self, grant: Grant) -> Result<Grant> {
        if let Some(captures) = &mut self.captures {
            for owner in grant.owners() {
                self.kernel.spend(1)?;
                captures.moved.insert(owner);
            }
            if let Some(loans) = grant.loans() {
                self.kernel.spend(loans.len())?;
                captures.loans.extend(loans);
            }
        }
        Ok(grant)
    }

    fn closure(&mut self, lambda: &Expr, d: usize) -> Result<Grant> {
        let mut body = lambda;
        let mut params = Vec::new();
        while let Form::Lambda(group, _, tail) = &body.kind {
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
                if !scalar(input) {
                    return Err(Diagnostic::unsupported(
                        "a local lambda needs copyable scalar parameters",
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
        // DECISION(2026-12-21): Check local captures at formation. Why: arguments are copies, loans are shared and any captured owner must be returned.
        let outer = self.captures.replace(Captures::default());
        let result = self.eval(body, false, d)?;
        let Captures { moved, mut loans } = core::mem::replace(&mut self.captures, outer).unwrap();
        let arity = params.len();
        for slot in params.into_iter().flatten() {
            self.slots.remove(&slot);
        }
        match &result {
            Owner(_) | Scalar => {}
            View(sources) => {
                self.kernel.spend(sources.len())?;
                if !sources.is_subset(&loans) {
                    return Err(
                        Diagnostic::unsupported("missing capture for a returned loan")
                            .at(&body.span),
                    );
                }
            }
            Parts(row) if row.fields.values().all(|g| matches!(g, Owner(_))) => {}
            _ => {
                return Err(
                    Diagnostic::unsupported("unsupported local lambda result").at(&body.span)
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
        }
        self.capture(Callable(Box::new(Applied {
            callee: Callee::Local(arity),
            supplied: 0,
            result,
            loans,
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
            match self.eval(head, false, d)? {
                Never => return Ok(Never),
                Callable(prefix) => prefix,
                Successor => {
                    let [(_, n)] = args.as_slice() else {
                        return Err(Diagnostic::new(e.span.clone(), "expected one predecessor"));
                    };
                    return match self.eval(n, false, d)? {
                        value @ (Scalar | Never) => Ok(value),
                        _ => Err(Diagnostic::new(
                            n.span.clone(),
                            "expected a copyable scalar",
                        )),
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
        self.kernel.spend(self.borrowed.len() + call.loans.len())?;
        let before = self.borrowed.clone();
        self.borrowed.extend(&call.loans);
        for (_, arg) in args {
            let (input, retained) = self.parameter(call.callee, call.supplied);
            let actual = self.eval(arg, input == Input::Shared, d)?;
            match (input, actual) {
                (_, Never) => {
                    self.borrowed = before;
                    return Ok(Never);
                }
                (Input::Move, grant @ Owner(_)) => call.result = grant,
                (Input::Into(key), Owner(i)) => {
                    let Parts(row) = &mut call.result else {
                        return Err(Diagnostic::unsupported("missing result record").at(&arg.span));
                    };
                    row.insert_owner(key, i).map_err(|err| err.at(&arg.span))?;
                }
                (Input::Shared, View(origins)) => {
                    self.kernel.spend(origins.len())?;
                    self.borrowed.extend(&origins);
                    if partial {
                        call.loans.extend(&origins);
                    }
                    if retained {
                        let View(sources) = &mut call.result else {
                            return Err(
                                Diagnostic::unsupported("missing shared result").at(&arg.span)
                            );
                        };
                        sources.extend(origins);
                    }
                }
                (Input::Copy, Scalar) => {}
                (input, _) => {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        match input {
                            Input::Move | Input::Into(_) => "expected ownership of the argument",
                            Input::Shared => "expected a live shared borrow",
                            Input::Copy => "expected a copyable scalar",
                        },
                    ));
                }
            }
            call.supplied += 1;
        }
        self.borrowed = before;
        if partial {
            Ok(Callable(call))
        } else {
            Ok(call.result)
        }
    }

    fn join_result(&mut self, result: &mut Grant, value: Grant, span: &Range<usize>) -> Result<()> {
        let incompatible =
            || Diagnostic::new(span.clone(), "match arms return incompatible grants");
        match (result, value) {
            (View(all), View(next)) => {
                self.kernel.spend(next.len())?;
                all.extend(next);
            }
            (Callable(a), Callable(b)) if self.same_usage(a, &b)? => {
                self.kernel.spend(b.loans.len())?;
                a.loans.extend(b.loans);
                self.join_result(&mut a.result, b.result, span)?;
            }
            (Parts(a), Parts(b)) if a.owners == b.owners && a.fields.len() == b.fields.len() => {
                self.kernel.spend(b.fields.len() + b.loans.len())?;
                a.loans.extend(b.loans);
                a.cost = a.loans.len() + a.owners.len();
                for ((key, grant), (other, next)) in a.fields.iter_mut().zip(b.fields) {
                    if *key != other {
                        return Err(incompatible());
                    }
                    self.join_result(grant, next, span)?;
                    a.cost += 1 + grant.copy_cost();
                }
            }
            (a, b) if *a == b => {}
            _ => return Err(incompatible()),
        }
        Ok(())
    }

    fn branches(&mut self, subject: &Expr, arms: &[Arm], borrow: bool, d: usize) -> Result<Grant> {
        let input = self.eval(subject, true, d)?;
        match input {
            Never => return Ok(Never),
            Scalar | View(_) => {}
            _ => {
                return Err(Diagnostic::unsupported(
                    "matching an owned temporary requires a split or cleanup",
                )
                .at(&subject.span));
            }
        }

        // Coverage has already proved every omitted constructor impossible.
        let mut joined = None;
        for arm in arms {
            self.kernel.spend(self.slots.len() + self.borrowed.len())?;
            for grant in self.slots.values() {
                self.kernel.spend(grant.copy_cost())?;
            }
            let mut path = Usage {
                contracts: self.contracts,
                recursive: self.recursive,
                facts: self.facts,
                slots: self.slots.clone(),
                borrowed: self.borrowed.clone(),
                captures: self.captures.take(),
                kernel: self.kernel,
            };
            for key in arm.binders.iter().flatten() {
                let grant = match (self.facts.get(&key.span.start), &input) {
                    (Some(Fact::Field(ty)), _) if scalar(*ty) => Scalar,
                    (Some(Fact::Field(_)), View(origins)) => {
                        path.kernel.spend(origins.len())?;
                        path.borrowed.extend(origins);
                        input.clone()
                    }
                    _ => {
                        return Err(
                            Diagnostic::unsupported("unknown pattern field usage").at(&key.span)
                        );
                    }
                };
                path.slots.insert(Slot::Local(key.span.start), grant);
            }
            let value = path.eval(&arm.body, borrow, d)?;
            self.captures = path.captures.take();
            if value == Never {
                continue;
            }
            for key in arm.binders.iter().flatten() {
                path.slots.remove(&Slot::Local(key.span.start));
            }
            let Some((slots, result)) = &mut joined else {
                joined = Some((path.slots, value));
                continue;
            };
            if !join_places(slots, &path.slots) {
                return Err(Diagnostic::new(
                    arm.body.span.clone(),
                    "match arms leave different owners",
                ));
            }
            path.join_result(result, value, &arm.body.span)?;
        }
        if let Some((slots, value)) = joined {
            self.slots = slots;
            Ok(value)
        } else {
            Ok(Never)
        }
    }

    fn record(&mut self, fields: &[(Key, Expr)], d: usize) -> Result<Grant> {
        self.kernel.spend(self.borrowed.len() + fields.len())?;
        let before = self.borrowed.clone();
        for (_, expr) in fields {
            let grant = self.eval(expr, false, d)?;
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
            if grant == Moved || matches!(&grant, Parts(p) if p.incomplete) {
                return Err(Diagnostic::new(
                    key.span.clone(),
                    "record contains a moved field",
                ));
            }
            if let Parts(p) = &grant {
                row.depth = row.depth.max(p.depth);
            }
            for owner in grant.owners() {
                self.kernel.spend(1)?;
                if !row.owners.insert(owner) {
                    return Err(Diagnostic::new(
                        key.span.clone(),
                        "duplicate owner in a record",
                    ));
                }
            }
            if let Some(loans) = grant.loans() {
                self.kernel.spend(loans.len())?;
                row.loans.extend(loans);
            }
            row.cost += 1 + grant.copy_cost();
            row.fields.insert(self.facts.label(key)?, grant);
        }
        self.borrowed = before;
        if !row.owners.is_disjoint(&row.loans) {
            return Err(Diagnostic::unsupported(
                "a record cannot retain a loan of its own owner",
            ));
        }
        // A long chain of local aliases can build a deeper row than the syntax.
        row.depth += 1;
        self.kernel.step(row.depth)?;
        row.cost += row.loans.len() + row.owners.len();
        Ok(Parts(Box::new(row)))
    }

    fn read(
        &mut self,
        grant: &mut Grant,
        path: &[Selector],
        borrow: bool,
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
            let value = self.read(field, rest, borrow, span)?;
            for owner in value.owners() {
                self.kernel.spend(1)?;
                row.owners.remove(&owner);
                row.incomplete = true;
            }
            return Ok(value);
        }
        let error = |message| Diagnostic::new(span.clone(), message);
        let actual = match grant {
            Moved => return Err(error("use of a moved handle")),
            Parts(p) if p.incomplete => return Err(error("use of a record with a moved field")),
            Owner(i) if borrow || !path.is_empty() => View(Origins::from([*i])),
            value if value.owns() => {
                if !self.borrowed.is_empty() {
                    for owner in value.owners() {
                        self.kernel.spend(1)?;
                        if self.borrowed.contains(&owner) {
                            return Err(error("cannot move a handle with a live shared view"));
                        }
                    }
                }
                core::mem::replace(value, Moved)
            }
            other => {
                self.kernel.spend(other.copy_cost())?;
                other.clone()
            }
        };
        let actual = self.capture(actual)?;
        // A projection inside an opaque handle can only read through a loan.
        match (actual, path.first()) {
            (value, None) => Ok(value),
            (View(_), Some((_, ty))) if scalar(*ty) => Ok(Scalar),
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

    fn receiver(&mut self, mut expr: &Expr, d: usize) -> Result<Receiver> {
        let mut path = Vec::new();
        while let Form::Project(base, key) = &expr.kind
            && let Some(Fact::Field(ty)) = self.facts.get(&key.span.start)
        {
            path.push((self.facts.label(key)?, *ty));
            expr = base;
        }
        let slot = self.holder(expr);
        let grant = if let Some(slot) = slot {
            self.slots
                .remove(&slot)
                .ok_or_else(|| Diagnostic::unsupported("missing local grant").at(&expr.span))?
        } else {
            self.eval(expr, true, d)?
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

    fn projection(&mut self, e: &Expr, borrow: bool, d: usize) -> Result<Grant> {
        let mut value = self.receiver(e, d)?;
        let result = self.read(&mut value.grant, &value.path, borrow, &e.span)?;
        self.finish_receiver(value, &e.span)?;
        Ok(result)
    }

    fn bind(&mut self, slot: Slot, grant: Grant) -> Result<()> {
        if let Some(loans) = grant.loans() {
            self.kernel.spend(loans.len())?;
            self.borrowed.extend(loans);
        }
        self.slots.insert(slot, grant);
        Ok(())
    }

    fn block(
        &mut self,
        bindings: &[Binding],
        tail: Option<&Expr>,
        borrow: bool,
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
                    let mut value = self.receiver(expr, d)?;
                    if value.grant == Never {
                        return Ok(Never);
                    }
                    self.kernel
                        .spend(selectors.len().saturating_mul(value.path.len() + 1))?;
                    for (i, field) in selectors.iter().enumerate() {
                        value.path.insert(0, field.clone());
                        let grant = self.read(&mut value.grant, &value.path, false, &expr.span)?;
                        value.path.remove(0);
                        let slot = Slot::Selected(at, i);
                        self.bind(slot, grant)?;
                        locals.push((slot, &expr.span));
                    }
                    self.finish_receiver(value, &expr.span)?;
                    continue;
                }
                Binding::Destructure(key, ..) => {
                    return Err(Diagnostic::unsupported(
                        "consuming constructor binding needs a usage contract",
                    )
                    .at(&key.span));
                }
            };
            let grant = self.eval(expr, false, d)?;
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
            Some(last) => self.eval(last, borrow, d)?,
            None => Scalar,
        };
        if result == Never {
            return Ok(Never);
        }
        for (slot, span) in locals {
            if let Some(grant) = self.slots.remove(&slot)
                && grant.owns()
            {
                if result
                    .loans()
                    .is_some_and(|origins| grant.owners().any(|i| origins.contains(&i)))
                {
                    return Err(Diagnostic::new(
                        tail.map_or_else(|| span.clone(), |expr| expr.span.clone()),
                        "shared view escapes its local owner",
                    ));
                }
                return Err(
                    Diagnostic::unsupported("leaving an owner behind requires cleanup").at(span),
                );
            }
        }
        self.borrowed = before;
        Ok(result)
    }

    fn eval(&mut self, e: &Expr, borrow: bool, depth: usize) -> Result<Grant> {
        self.kernel.step(depth)?;
        let d = depth + 1;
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
                        self.projection(e, borrow, d)
                    }
                    Some(Fact::External(id)) => match self.kernel.get(*id) {
                        Node::Constructor(BOOL | UNIT_TYPE, _) | Node::Natural(_) => Ok(Scalar),
                        Node::Constructor(NAT, _) => Ok(Successor),
                        Node::Lam { .. } if self.contracts.contains_key(id) => {
                            Ok(Callable(self.named(*id)))
                        }
                        Node::Lam { .. } => {
                            Err(error("function has no checked ownership contract"))
                        }
                        _ => Err(unsupported()),
                    },
                    Some(Fact::Field(_)) if matches!(e.kind, Form::Project(..)) => {
                        self.projection(e, borrow, d)
                    }
                    _ => Err(unsupported()),
                }
            }
            Form::Record(fields) => self.record(fields, d).map_err(|err| err.at(&e.span)),
            Form::Number(_) => Ok(Scalar),
            Form::Lambda(..) => self.closure(e, d),
            Form::Apply(..) => self.call(e, d),
            Form::Match(subject, _, arms) => self.branches(subject, arms, borrow, d),
            Form::Block(bindings, tail) => self.block(bindings, tail.as_deref(), borrow, d),
            _ => Err(unsupported()),
        }
    }
}
