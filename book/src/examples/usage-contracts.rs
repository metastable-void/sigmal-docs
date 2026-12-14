//! A call-site model of published usage contracts.
//! Run with `rustc --edition=2021 --test usage-contracts.rs -o check-usage && ./check-usage`.
// shortcut: take checked arithmetic facts as inputs until the model can derive them.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Access {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Extent {
    Whole,
    /// The parameters whose arguments give the first byte and the byte count.
    Bytes { start: usize, length: usize },
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Use {
    Static, // mentioned in types only
    Copy,
    Borrow(Access, Extent),
    Move,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Until {
    Release,    // the caller releases the result
    Completion, // the operation completes or confirms its cancellation
}

#[derive(Clone, Debug, PartialEq)]
struct Loan {
    from: usize, // parameter position, counted from zero
    access: Access,
    until: Until,
    narrowed: Option<Extent>, // a range inside the borrowed one, or `None` for all of it
}

#[derive(Clone, Debug, Default, PartialEq)]
struct Outcome {
    retains: Vec<Loan>, // loans that outlive the call, over the extent their parameter borrows
    keeps: Vec<usize>,  // moved parameters that stay with the caller on this path
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Retains {
    Never,
    Kept,     // the callee's result keeps the loan
    Released, // the callee ends the loan before it returns
}

/// What the callee does with a function it receives as a parameter.
#[derive(Clone, Debug, PartialEq)]
struct Callback {
    parameter: usize,
    supplies: Vec<Use>, // how the callee passes each argument of the callback
    repeats: bool,      // whether the callee may run it more than once
    from: Vec<Option<usize>>, // enclosing parameter for each argument, forwarded unchanged for Copy
    retains: Retains,   // whether the callback may retain loans, and who ends them
    /// Arguments that are functions the callee supplies: position, contract and invocation use.
    functions: Vec<(usize, Contract, Use)>,
}

#[derive(Clone, Debug, PartialEq)]
struct Contract {
    uses: Vec<Use>,
    success: Outcome,
    failure: Outcome,
    callbacks: Vec<Callback>,
}

/// Whether a function that needs `needed` can receive an argument passed as `supplied`.
fn supports(supplied: Use, needed: Use) -> bool {
    match (supplied, needed) {
        (_, Use::Static) | (Use::Move, Use::Move | Use::Borrow(..)) | (Use::Copy, Use::Copy) => true,
        (Use::Borrow(have, granted), Use::Borrow(want, needed)) =>
            want <= have && (granted == Extent::Whole || granted == needed),
        _ => false,
    }
}

/// Check both exits against one source, access mode, extent and (at the call) end condition.
fn keeps_borrow(c: &Contract, entry: &Callback, i: usize, until: Option<Until>) -> bool {
    let (Use::Borrow(access, supplied), Some(source)) = (entry.supplies[i], entry.from[i]) else { return false };
    // The producer verifies the same storage and byte origin at each invocation.
    let covers = |l: &Loan| l.from == source && l.access >= access
        && until.is_none_or(|end| l.until == end)
        && match (l.narrowed, supplied) {
            (None | Some(Extent::Whole), _) => true,
            (Some(Extent::Bytes { start, length }), Extent::Bytes { start: a, length: n }) =>
                entry.from[a] == Some(start) && entry.from[n] == Some(length),
            _ => false,
        };
    c.success.retains.iter().any(covers) && c.failure.retains.iter().any(covers)
}

/// Whether a function with contract `actual` can stand where a callee describes `entry`.
fn accepts(c: &Contract, entry: &Callback, actual: &Contract, invoke: Use, name: &str) -> Result<(), String> {
    if actual.uses.len() != entry.supplies.len() {
        return Err(format!("{name} takes another number of arguments"));
    }
    if actual.uses.iter().zip(&entry.supplies).any(|(needed, supplied)| !supports(*supplied, *needed)) {
        return Err(format!("{name} needs more than the call supplies"));
    }
    for loan in actual.success.retains.iter().chain(&actual.failure.retains) {
        match entry.retains {
            Retains::Never => return Err(format!("{name} retains a loan")),
            // shortcut: accept only release loans until the model can verify a wait before return.
            Retains::Released if loan.until == Until::Completion =>
                return Err(format!("{name} needs confirmation of completion")),
            Retains::Kept if !keeps_borrow(c, entry, loan.from, Some(loan.until)) =>
                return Err(format!("{name} retains a loan the callee does not cover")),
            _ => {}
        }
    }
    if entry.repeats && invoke == Use::Move {
        return Err(format!("{name} can run only once"));
    }
    if !supports(c.uses[entry.parameter], invoke) {
        return Err(format!("{name} needs more permission to run"));
    }
    // The function runs its own function parameters, so the callee must supply a function for each.
    for inner in &actual.callbacks {
        let supplied = entry.functions.iter().find(|f| f.0 == inner.parameter);
        let (_, contract, invoke) = supplied.ok_or(format!("{name} runs an argument that is not a function"))?;
        accepts(actual, inner, contract, *invoke, &format!("argument {} of {name}", inner.parameter))?;
    }
    Ok(())
}

fn callable(c: &Contract, invoke: Use) -> Result<(), &'static str> {
    match invoke {
        Use::Move | Use::Borrow(_, Extent::Whole) => well_formed(c),
        _ => Err("invocation needs a whole borrow or a move"),
    }
}

/// Check both published and imported contracts before interpreting positions.
fn well_formed(c: &Contract) -> Result<(), &'static str> {
    fn check_ranges(uses: &[Use]) -> Result<(), &'static str> {
        for usage in uses {
            let Use::Borrow(_, Extent::Bytes { start, length }) = usage else { continue };
            if uses.get(*start) != Some(&Use::Copy) || uses.get(*length) != Some(&Use::Copy) {
                return Err("a byte range needs two copied number parameters");
            }
        }
        Ok(())
    }
    check_ranges(&c.uses)?;
    let mut parameters = BTreeSet::new();
    for callback in &c.callbacks {
        if !parameters.insert(callback.parameter) {
            return Err("duplicate callback parameter");
        }
        if !matches!(c.uses.get(callback.parameter), Some(Use::Borrow(_, Extent::Whole) | Use::Move)) {
            return Err("a callback needs a whole borrow or a move");
        }
        check_ranges(&callback.supplies)?;
        if callback.from.len() != callback.supplies.len() {
            return Err("a callback gives one source for each argument");
        }
        for (&mode, &position) in callback.supplies.iter().zip(&callback.from) {
            let Some(i) = position else { continue };
            let source = c.uses.get(i).ok_or("a callback source names a missing parameter")?;
            if mode == Use::Copy && *source != Use::Copy {
                return Err("a copied callback argument needs a copied source");
            }
        }
        let mut positions = BTreeSet::new();
        for (position, contract, invoke) in &callback.functions {
            if !positions.insert(*position) {
                return Err("duplicate supplied function position");
            }
            if !matches!(callback.supplies.get(*position), Some(Use::Borrow(_, Extent::Whole) | Use::Move)) {
                return Err("a supplied function needs a whole borrow or a move");
            }
            callable(contract, *invoke)?;
        }
        if callback.retains == Retains::Kept {
            for (i, supplied) in callback.supplies.iter().enumerate() {
                if matches!(supplied, Use::Borrow(..)) && !keeps_borrow(c, callback, i, None) {
                    return Err("a callback may retain a loan that its callee does not keep");
                }
            }
        }
    }
    for outcome in [&c.success, &c.failure] {
        for loan in &outcome.retains {
            if let Some(Extent::Bytes { start, length }) = loan.narrowed {
                if c.uses.get(start) != Some(&Use::Copy) || c.uses.get(length) != Some(&Use::Copy) {
                    return Err("a byte range needs two copied number parameters");
                }
            }
            match c.uses.get(loan.from) {
                Some(Use::Borrow(_, Extent::Bytes { .. })) if loan.narrowed == Some(Extent::Whole) =>
                    return Err("a byte borrow cannot retain the whole owner"),
                Some(Use::Borrow(access, _)) if loan.access <= *access => {}
                Some(Use::Borrow(..)) => return Err("a result retains more access than its parameter borrows"),
                Some(_) => return Err("a result retains a parameter that the call does not borrow"),
                None => return Err("a loan names a missing parameter"),
            }
        }
        for kept in &outcome.keeps {
            if c.uses.get(*kept) != Some(&Use::Move) {
                return Err("an outcome keeps a parameter that the call does not move");
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Arg {
    Binding(&'static str),
    Number(u64),
    /// The caller has proved this window fits the actual byte view or allocation.
    /// A retained loan can cover more bytes than the view exposes.
    Window { owner: &'static str, base: u64, length: u64 },
}

impl Arg {
    fn binding(self) -> Result<&'static str, &'static str> {
        match self {
            Self::Binding(name) => Ok(name),
            Self::Number(_) => Err("a move or borrow needs a binding in this model"),
            Self::Window { .. } => Err("a window needs a byte or whole borrow"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Range {
    // Both bounds refer to one owner, even when the call used a local offset.
    Known(u64, u64),
    // Base, local start and count. At least one of the latter two is symbolic.
    Named(u64, Arg, Arg),
    // shortcut: forget the location until the checker can relate offsets across iterations.
    Unlocated(Option<Arg>),
}

impl Range {
    fn is_empty(self) -> bool {
        self.count() == Some(Arg::Number(0))
    }

    fn count(self) -> Option<Arg> {
        match self {
            Self::Known(start, end) => Some(Arg::Number(end - start)),
            Self::Named(_, _, count) => Some(count),
            Self::Unlocated(count) => count,
        }
    }

    fn in_scope(self, lost: impl Fn(Arg) -> bool) -> Self {
        match self {
            Self::Named(_, _, n) | Self::Unlocated(Some(n)) if lost(n) => Self::Unlocated(None),
            Self::Named(_, i, n) if lost(i) => Self::Unlocated(Some(n)),
            _ => self,
        }
    }
}

fn pair(a: Range, b: Range) -> (Range, Range) {
    // Adding a common base preserves and reflects overlap.
    let (a, b) = match (a, b) {
        (Range::Named(x, i, n), Range::Named(y, j, m)) if x == y =>
            (Range::Named(0, i, n), Range::Named(0, j, m)),
        pair => pair,
    };
    (a.min(b), a.max(b))
}

// Model inputs use fresh resolved binding IDs. No binding denotes the call or executor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Holder {
    Binding(&'static str),
    Call,
    Executor,
}

impl Holder {
    fn label(self) -> &'static str {
        match self {
            Self::Binding(id) => id,
            Self::Call => "the call",
            Self::Executor => "a pending operation",
        }
    }
}

/// Resolved constructors of the standard Result family. Spelling alone cannot supply a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ResultKey { Ok, Err }

/// A two-arm producer returning one borrowed parameter on each path.
#[derive(Debug)]
struct ViewLookup<'a>(&'a Contract);

impl<'a> ViewLookup<'a> {
    // The ordinary checker supplies both exits of this typed match. An unknown
    // constructor or a different family gives no evidence for this refinement.
    fn check(c: &'a Contract, exits: [(Option<ResultKey>, usize); 2]) -> Result<Self, String> {
        well_formed(c)?;
        let shared = Use::Borrow(Access::Shared, Extent::Whole);
        if c.uses != [shared, shared] || !c.callbacks.is_empty() {
            return Err("expected two shared input views".into());
        }
        for (key, from) in exits {
            let out = match key {
                Some(ResultKey::Ok) => &c.success,
                Some(ResultKey::Err) => &c.failure,
                None => return Err("missing checked Result constructor".into()),
            };
            let covers = |l: &Loan| l.from == from && l.until == Until::Release
                && matches!(l.narrowed, None | Some(Extent::Whole));
            if !out.retains.iter().any(covers) {
                return Err("the outcome omits the returned view's source".into());
            }
        }
        Ok(Self(c))
    }

    fn call(&self, caller: &Caller, args: [Arg; 2], result: &'static str) -> Result<Caller, String> {
        let (mut ok, mut err) = caller.apply(self.0, &args, result)?;
        for (state, key) in [(&mut ok, ResultKey::Ok), (&mut err, ResultKey::Err)] {
            for loan in &mut state.loans {
                if loan.holder == Holder::Binding(result) && loan.until == Until::Release {
                    loan.when = Some(key);
                }
            }
        }
        ok.join(&err)
    }
}

/// A live loan in the caller. `bytes` is `None` for the whole owner.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Held {
    owner: &'static str,
    holder: Holder,
    when: Option<ResultKey>, // conditional only while held by this Result
    access: Access,
    bytes: Option<Range>,
    until: Until,
}

impl Held {
    /// A disappearing handle can end only a release loan.
    fn survives_drop(&mut self) -> bool {
        if self.until == Until::Release {
            return false;
        }
        self.when = None;
        self.holder = Holder::Executor;
        true
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
struct Caller {
    moved: BTreeMap<&'static str, bool>,
    copyable: BTreeSet<&'static str>,
    loans: Vec<Held>,
    /// Checked inequalities start + count <= limit, using immutable binding IDs.
    fits: BTreeSet<(Arg, Arg, Arg)>,
    /// Pairs of ranges the caller has proved to share no byte.
    disjoint: BTreeSet<(Range, Range)>,
    /// Each function's contract and the permission needed to invoke it.
    functions: BTreeMap<&'static str, (Contract, Use)>,
}

impl Caller {
    // A later iteration can bind the same local name to a different number.
    fn forget_locals(&mut self) {
        let lost = |arg| matches!(arg, Arg::Binding(id) if !self.moved.contains_key(id));
        self.fits.retain(|&(i, n, limit)| !lost(i) && !lost(n) && !lost(limit));
        self.disjoint.retain(|&(a, b)| a.in_scope(lost) == a && b.in_scope(lost) == b);
        for loan in &mut self.loans {
            loan.bytes = loan.bytes.map(|r| r.in_scope(lost));
        }
    }

    fn own(&mut self, name: &'static str) -> Result<(), String> {
        if self.moved.contains_key(name) {
            return Err(format!("{name} is already bound"));
        }
        self.forget_locals();
        self.moved.insert(name, false);
        Ok(())
    }

    fn live(&self, name: &str) -> Result<(), String> {
        match self.moved.get(name) {
            Some(false) => Ok(()),
            Some(true) => Err(format!("{name} was moved")),
            None => Err(format!("{name} is not bound")),
        }
    }

    /// Requires that no live loan on `owner` conflicts with a new access to `bytes`.
    fn free(&self, owner: &str, wanted: Access, bytes: Option<Range>) -> Result<(), String> {
        let shares_a_byte = |held: Option<Range>| match (held, bytes) {
            (Some(Range::Known(a, b)), Some(Range::Known(c, d))) => a.max(c) < b.min(d),
            (Some(a), Some(b)) if a.is_empty() || b.is_empty() => false,
            (Some(Range::Unlocated(_)), _) | (_, Some(Range::Unlocated(_))) => true,
            // Two possibly nonempty ranges conflict unless the caller proved them apart.
            (Some(a), Some(b)) => !self.disjoint.contains(&pair(a, b)),
            _ => true,
        };
        let conflict = |l: &&Held| {
            l.owner == owner && (wanted == Access::Exclusive || l.access == Access::Exclusive) && shares_a_byte(l.bytes)
        };
        match self.loans.iter().find(conflict) {
            Some(l) => Err(format!("{owner} is borrowed by {}", l.holder.label())),
            None => Ok(()),
        }
    }

    /// A call whose arguments are all resolved bindings, regardless of their spelling.
    fn call<const N: usize>(&self, c: &Contract, names: &[&'static str; N], result: &'static str)
        -> Result<(Caller, Caller), String>
    {
        self.apply(c, &names.map(Arg::Binding), result)
    }

    /// Checks one call and returns the caller's state on success and on failure.
    /// A temporary needs a binding. A window borrows its existing owner directly.
    fn apply(&self, c: &Contract, args: &[Arg], result: &'static str) -> Result<(Caller, Caller), String> {
        well_formed(c)?;
        if c.uses.len() != args.len() {
            return Err("the contract requires another number of arguments".into());
        }
        let extent = |arg: Arg, usage: &Use| {
            let Use::Borrow(access, requested) = usage else { return Ok((arg.binding()?, None)) };
            let (owner, base, length) = match arg {
                Arg::Window { owner, base, length } => {
                    base.checked_add(length).ok_or("a window wraps")?;
                    (owner, base, Some(length))
                }
                _ => (arg.binding()?, 0, None),
            };
            if length.is_some() || matches!(requested, Extent::Bytes { .. }) {
                let parents = self.loans.iter().filter(|l| l.holder == Holder::Binding(owner));
                for (i, parent) in parents.enumerate() {
                    let (Some(size), Some(range)) = (length, parent.bytes) else {
                        return Err("reborrowing bytes needs an explicit window and a byte loan");
                    };
                    if parent.until != Until::Release || parent.when.is_some() {
                        return Err("reborrowing bytes needs unconditional release loans");
                    }
                    // shortcut: require an identifiable source until the model tracks exclusive alternatives.
                    if *access == Access::Exclusive && (i > 0 || matches!(range, Range::Unlocated(_))) {
                        return Err("an exclusive reborrow needs a single identifiable source");
                    }
                    if *access > parent.access { return Err("a reborrow exceeds its parent's access"); }
                    // The child uses the view's coordinates. The parent keeps its original range.
                    let fits = match range.count() {
                        Some(Arg::Number(n)) => base + size <= n,
                        _ if base + size == 0 => true,
                        Some(n @ Arg::Binding(_)) => self.fits.contains(&(Arg::Number(base), Arg::Number(size), n)),
                        _ => false,
                    };
                    if !fits { return Err("a window must fit its parent byte loan"); }
                }
            }
            let bytes = match *requested {
                Extent::Whole => length.map(|n| Range::Known(base, base + n)),
                Extent::Bytes { start, length: count } => {
                    let (i, n) = match (args[start], args[count]) {
                        (Arg::Number(i), Arg::Number(n)) => (i, n),
                        (Arg::Window { .. }, _) | (_, Arg::Window { .. }) => return Err("a window is not a number"),
                        (i, n) => {
                            if length.is_some_and(|size| !self.fits.contains(&(i, n, Arg::Number(size)))) {
                                return Err("a symbolic byte range needs a window bound");
                            }
                            return Ok((owner, Some(Range::Named(base, i, n))));
                        }
                    };
                    let end = i.checked_add(n).ok_or("a byte range wraps")?;
                    if length.is_some_and(|size| end > size) { return Err("a byte range exceeds its window"); }
                    Some(Range::Known(base + i, base + end))
                }
            };
            Ok::<_, &'static str>((owner, bytes))
        };
        for callback in &c.callbacks {
            let name = args[callback.parameter].binding()?;
            let (actual, invoke) = self.functions.get(name).ok_or(format!("{name} has no contract"))?;
            callable(actual, *invoke)?;
            accepts(c, callback, actual, *invoke, name)?;
        }
        let mut during = self.clone();
        // Check the arguments in order. A loan made for the call lasts until it returns.
        for (arg, usage) in args.iter().zip(&c.uses) {
            if matches!((arg, usage), (Arg::Number(_), Use::Copy | Use::Static)) {
                continue;
            }
            let (arg, bytes) = extent(*arg, usage)?;
            match usage {
                Use::Static => continue,
                Use::Copy if !self.copyable.contains(arg) => return Err(format!("{arg} is not copyable")),
                // shortcut: refuse a copy here until the call model can locate an escaping view.
                Use::Copy if during.loans.iter().any(|l| l.holder == Holder::Binding(arg)) =>
                    return Err(format!("{arg} needs a transfer contract for its loans")),
                Use::Copy => during.free(arg, Access::Shared, None)?,
                Use::Borrow(access, _) => {
                    during.free(arg, *access, bytes)?;
                    during.loans.push(Held { when: None, owner: arg, holder: Holder::Call, access: *access, bytes, until: Until::Release });
                }
                Use::Move => during.free(arg, Access::Exclusive, None)?,
            }
            during.live(arg)?;
            if *usage == Use::Move {
                during.moved.insert(arg, true);
            }
        }
        during.loans.retain(|l| l.holder != Holder::Call);
        let after = |outcome: &Outcome| -> Result<Caller, String> {
            let mut state = during.clone();
            state.own(result)?;
            for loan in &outcome.retains {
                let arg = args[loan.from];
                let (owner, borrowed) = extent(arg, &c.uses[loan.from])?;
                let bytes = match loan.narrowed {
                    None => borrowed,
                    Some(inner) => {
                        // The producer proves containment. Check the endpoints or lengths we know.
                        let (_, inner) = extent(arg, &Use::Borrow(loan.access, inner))?;
                        let fits = match (borrowed, inner) {
                            (None, _) => true,
                            (Some(_), None) => false,
                            (Some(Range::Known(a, b)), Some(Range::Known(i, j))) => a <= i && j <= b,
                            (Some(outer), Some(child)) => match (outer.count(), child.count()) {
                                (Some(Arg::Number(n)), Some(Arg::Number(m))) => m <= n,
                                (Some(Arg::Number(0)), _) => false,
                                _ => true,
                            },
                        };
                        if !fits { return Err("a result retains bytes the call did not borrow".into()); }
                        inner
                    }
                };
                state.loans.push(Held { when: None, owner, holder: Holder::Binding(result), access: loan.access, bytes, until: loan.until });
            }
            for (i, (arg, usage)) in args.iter().zip(&c.uses).enumerate() {
                if *usage != Use::Move { continue; }
                let arg = arg.binding()?;
                if outcome.keeps.contains(&i) {
                    state.moved.insert(arg, false);
                } else {
                    state.move_loans(arg, None)?;
                }
            }
            Ok(state)
        };
        Ok((after(&c.success)?, after(&c.failure)?))
    }

    /// The state where two branches meet. A binding is usable only if both paths left it
    /// usable. The loans of both paths remain after each arm releases its local handles.
    fn join(&self, other: &Caller) -> Result<Caller, String> {
        let mut state = self.clone();
        state.moved.retain(|name, _| other.moved.contains_key(name));
        for (name, moved) in &mut state.moved {
            *moved |= other.moved[name];
        }
        state.copyable.retain(|name| state.moved.contains_key(name) && other.copyable.contains(name));
        state.fits.retain(|p| other.fits.contains(p));
        state.disjoint.retain(|p| other.disjoint.contains(p));
        // shortcut: require identical checked summaries until the model checks common wrappers.
        state.functions.retain(|name, summary| {
            state.moved.contains_key(name) && other.functions.get(name) == Some(summary)
        });
        state.loans.extend(other.loans.iter().cloned());
        state.loans.retain_mut(|loan| match loan.holder {
            Holder::Binding(id) if !state.moved.contains_key(id) => loan.survives_drop(),
            Holder::Binding(id) if state.moved[id] && loan.until == Until::Completion => loan.survives_drop(),
            _ => true,
        });
        if state.loans.iter().any(|l| !state.moved.contains_key(l.owner)) {
            return Err("a live loan outlasts its owner".into());
        }
        state.forget_locals();
        state.loans.sort_unstable();
        state.loans.dedup();
        Ok(state)
    }

    /// Checks a loop that may run any number of times. `body` takes the state at the top
    /// of one iteration to the state at its end. The result holds before every iteration
    /// and after the loop: it is the first joined state that the body leaves unchanged.
    fn repeat(&self, body: impl Fn(&Caller) -> Result<Caller, String>) -> Result<Caller, String> {
        let mut entry = self.clone();
        loop {
            let next = entry.join(&body(&entry)?)?;
            // Loans and moves only accumulate. Evidence can only disappear.
            if next == entry {
                return Ok(next);
            }
            entry = next;
        }
    }

    /// Forms a closure. It holds a loan on each owner it borrows until it is released,
    /// takes each owner it moves, and has `contract` for its own parameters.
    fn capture(&mut self, name: &'static str, captures: &[(&'static str, Use)], contract: Contract, invoke: Use) -> Result<(), String> {
        callable(&contract, invoke)?;
        let mut next = self.clone();
        for (owner, usage) in captures {
            if *usage != Use::Static {
                next.live(owner)?;
            }
            match usage {
                Use::Static => {}
                Use::Copy if !next.copyable.contains(owner) => return Err(format!("{owner} is not copyable")),
                Use::Copy => {
                    next.free(owner, Access::Shared, None)?;
                    for loan in self.loans.iter().filter(|l| l.holder == Holder::Binding(owner)) {
                        if loan.access == Access::Exclusive || loan.until == Until::Completion {
                            return Err(format!("{owner} holds a loan that cannot be copied"));
                        }
                        next.loans.push(Held { when: None, holder: Holder::Binding(name), ..loan.clone() });
                    }
                }
                Use::Borrow(access, _) => {
                    next.free(owner, *access, None)?;
                    next.loans.push(Held { when: None, owner, holder: Holder::Binding(name), access: *access, bytes: None, until: Until::Release });
                }
                Use::Move => {
                    next.free(owner, Access::Exclusive, None)?;
                    next.move_loans(owner, Some(name))?;
                    next.moved.insert(owner, true);
                }
            }
        }
        next.own(name)?;
        next.functions.insert(name, (contract, invoke));
        *self = next;
        Ok(())
    }

    /// Forms a closure from the uses its body makes of outer bindings. Each binding is
    /// captured in the strongest mode any use needs, and nothing outside the body changes
    /// that mode. A body that moves a capture out can run only once.
    fn close_over(&mut self, name: &'static str, body: &[(&'static str, Use)], contract: Contract) -> Result<(), String> {
        let rank = |usage: &Use| match usage {
            Use::Static => 0,
            Use::Copy => 1,
            Use::Borrow(Access::Shared, _) => 2,
            Use::Borrow(Access::Exclusive, _) => 3,
            Use::Move => 4,
        };
        let mut captures: Vec<(&'static str, Use)> = Vec::new();
        for (owner, usage) in body {
            // A use of a copyable binding copies it, whatever the body then does with the copy.
            let usage = if self.copyable.contains(owner) && rank(usage) > 0 { Use::Copy } else { usage.clone() };
            match captures.iter_mut().find(|c| c.0 == *owner) {
                Some(c) if rank(&c.1) < rank(&usage) => c.1 = usage,
                Some(_) => {}
                None => captures.push((owner, usage)),
            }
        }
        let invoke = if captures.iter().any(|c| c.1 == Use::Move) {
            Use::Move
        } else if captures.iter().any(|c| matches!(c.1, Use::Borrow(Access::Exclusive, _))) {
            Use::Borrow(Access::Exclusive, Extent::Whole)
        } else {
            Use::Borrow(Access::Shared, Extent::Whole)
        };
        self.capture(name, &captures, contract, invoke)
    }

    /// A captured or consumed ticket leaves its pending loan with the executor.
    fn move_loans(&mut self, from: &'static str, closure: Option<&'static str>) -> Result<(), String> {
        for l in self.loans.iter_mut().filter(|l| l.holder == Holder::Binding(from)) {
            l.when = None;
            l.holder = match (l.until, closure) {
                (Until::Completion, _) => Holder::Executor,
                (Until::Release, Some(name)) => Holder::Binding(name),
                // shortcut: require a known destination until calls describe transfers of existing loans.
                (Until::Release, None) => return Err(format!("{from} needs a transfer contract for its loans")),
            };
        }
        Ok(())
    }

    /// Enter one arm of an already checked consuming match, using the current state.
    fn payload(&self, result: &'static str, key: ResultKey, name: &'static str) -> Result<Caller, String> {
        let mut arm = self.clone();
        arm.rename(result, name)?;
        arm.loans.retain_mut(|loan| {
            loan.holder != Holder::Binding(name) || loan.when.take().is_none_or(|k| k == key)
        });
        Ok(arm)
    }

    /// Moving a value into a new binding carries the loans it holds.
    fn rename(&mut self, from: &'static str, to: &'static str) -> Result<(), String> {
        self.live(from)?;
        self.free(from, Access::Exclusive, None)?;
        self.own(to)?;
        self.moved.insert(from, true);
        self.loans.iter_mut().filter(|l| l.holder == Holder::Binding(from))
            .for_each(|l| l.holder = Holder::Binding(to));
        if self.copyable.remove(from) {
            self.copyable.insert(to);
        }
        if let Some(function) = self.functions.remove(from) {
            self.functions.insert(to, function);
        }
        Ok(())
    }

    /// Dropping a handle ends its release loans. The executor keeps the others.
    fn release(&mut self, name: &'static str) -> Result<(), String> {
        self.live(name)?;
        self.free(name, Access::Exclusive, None)?;
        self.moved.insert(name, true);
        self.loans.retain_mut(|l| l.holder != Holder::Binding(name) || l.survives_drop());
        Ok(())
    }

    /// Every operation covered by this result completed or confirmed cancellation.
    fn complete(&mut self, holder: &'static str) -> Result<(), String> {
        self.live(holder)?;
        self.loans.retain(|l| l.holder != Holder::Binding(holder) || l.until != Until::Completion);
        Ok(())
    }

    /// Only after the target confirms quiescence for every request the executor took.
    fn executor_quiescent(&mut self) {
        self.loans.retain(|l| l.holder != Holder::Executor);
    }
}

#[cfg(test)]
mod tests {
    use super::Arg::{Binding, Number};
    use super::*;
    use Access::{Exclusive, Shared};

    fn borrow(access: Access) -> Use {
        Use::Borrow(access, Extent::Whole)
    }

    fn contract(uses: &[Use], retains: &[(usize, Access)]) -> Contract {
        let retains = retains.iter().map(|&(from, access)| Loan { from, access, until: Until::Release, narrowed: None }).collect();
        Contract { uses: uses.to_vec(), success: Outcome { retains, keeps: vec![] }, failure: Outcome::default(), callbacks: vec![] }
    }

    #[test]
    fn a_callee_keeps_the_loan_its_callback_retains() {
        // `keep f h` runs `f` once on a shared borrow of `h` and returns what `f` returned.
        let mut keep = contract(&[borrow(Shared), borrow(Shared)], &[(1, Shared)]);
        keep.failure = keep.success.clone();
        keep.callbacks.push(Callback { parameter: 0, supplies: vec![borrow(Shared)], repeats: false, from: vec![Some(1)], retains: Retains::Kept, functions: vec![] });
        well_formed(&keep).unwrap();
        let consume = contract(&[Use::Move], &[]);
        let mut caller = owner(&["h", "stash", "inspect", "keep"]);
        let stash = contract(&[borrow(Shared)], &[(0, Shared)]);
        caller.functions.insert("stash", (stash.clone(), borrow(Shared)));
        caller.functions.insert("inspect", (contract(&[borrow(Shared)], &[]), borrow(Shared)));
        caller.own("0").unwrap();
        caller.functions.insert("0", (stash.clone(), borrow(Shared)));
        assert!(caller.apply(&keep, &[Number(0), Binding("h")], "view").is_err());
        for function in ["stash", "inspect", "0"] {
            let (mut after, _) = caller.call(&keep, &[function, "h"], "view").unwrap();
            assert_eq!(after.call(&consume, &["h"], "x").unwrap_err(), "h is borrowed by view");
            after.release("view").unwrap();
            after.call(&consume, &["h"], "x").unwrap();
        }
        // The same check applies when an outer function supplies stash to keep.
        let mut outer = contract(&keep.uses, &[]);
        outer.callbacks.push(Callback {
            parameter: 0, supplies: keep.uses.clone(), repeats: false, from: vec![None, Some(1)],
            retains: Retains::Released, functions: vec![(0, stash, borrow(Shared))],
        });
        caller.functions.insert("keep", (keep.clone(), borrow(Shared)));
        caller.call(&outer, &["keep", "h"], "r").unwrap();
        outer.callbacks[0].functions[0].1.success.retains[0].until = Until::Completion;
        assert!(caller.call(&outer, &["keep", "h"], "r").is_err());

        // Moving h into the callback cannot hide a retained borrow when h is returned.
        let mut hand_over = contract(&[borrow(Shared), Use::Move], &[]);
        hand_over.success.keeps.push(1);
        hand_over.callbacks = keep.callbacks.clone();
        hand_over.callbacks[0].supplies[0] = Use::Move;
        assert!(caller.call(&hand_over, &["stash", "h"], "view").is_err());

        // A contract cannot let the callback keep a loan and then drop it.
        let mut drops = keep.clone();
        drops.failure = Outcome::default();
        assert!(well_formed(&drops).unwrap_err().contains("does not keep"));
        let mut unsourced = keep.clone();
        unsourced.callbacks[0].from = vec![None];
        assert!(well_formed(&unsourced).unwrap_err().contains("does not keep"));
        unsourced.callbacks[0].from = vec![];
        assert!(well_formed(&unsourced).unwrap_err().contains("one source"));
    }

    #[test]
    fn keeping_a_callback_result_preserves_its_release_condition() {
        let mut keep = contract(&[borrow(Shared), borrow(Exclusive)], &[(1, Exclusive)]);
        keep.callbacks.push(Callback {
            parameter: 0, supplies: vec![borrow(Exclusive)], repeats: false, from: vec![Some(1)],
            retains: Retains::Kept, functions: vec![],
        });
        let mut start = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        start.success.retains[0].until = Until::Completion;
        let mut caller = owner(&["start", "buffer"]);
        caller.functions.insert("start", (start.clone(), borrow(Shared)));
        keep.failure = keep.success.clone();
        let run = |c: &Caller, k: &Contract| c.call(k, &["start", "buffer"], "ticket");
        assert!(run(&caller, &keep).is_err());
        keep.success.retains[0].until = Until::Completion;
        assert!(run(&caller, &keep).is_err());
        keep.failure = keep.success.clone();
        let (mut ok, mut err) = run(&caller, &keep).unwrap();
        ok.release("ticket").unwrap();
        assert_eq!(ok.release("buffer").unwrap_err(), "buffer is borrowed by a pending operation");
        ok.executor_quiescent();
        ok.release("buffer").unwrap();
        err.complete("ticket").unwrap();
        err.release("buffer").unwrap();

        // The release loan has the right access, the pending loan the right end. Neither suffices.
        let mut split = keep.clone();
        split.failure.retains[0].access = Shared;
        split.failure.retains.push(Loan { from: 1, access: Exclusive, until: Until::Release, narrowed: None });
        assert!(run(&caller, &split).is_err());

        // A view can still be used after the operation has completed.
        start.failure.retains.push(Loan { from: 0, access: Exclusive, until: Until::Release, narrowed: None });
        caller.functions.insert("start", (start, borrow(Shared)));
        assert!(run(&caller, &keep).is_err());
    }

    #[test]
    fn keeping_a_callback_result_covers_the_supplied_range() {
        let source = Use::Borrow(Shared, Extent::Bytes { start: 2, length: 3 });
        let mut keep = contract(&[borrow(Shared), source, Use::Copy, Use::Copy, Use::Copy], &[(1, Shared)]);
        keep.callbacks.push(Callback {
            parameter: 0, supplies: bytes(Shared).to_vec(), repeats: false,
            from: vec![Some(1), Some(2), Some(3)], retains: Retains::Kept, functions: vec![],
        });
        keep.failure = keep.success.clone();
        let mut caller = owner(&["view", "buffer"]);
        caller.functions.insert("view", (contract(&bytes(Shared), &[(0, Shared)]), borrow(Shared)));
        let args = [Binding("view"), Binding("buffer"), Number(0), Number(8), Number(1)];
        let (after, _) = caller.apply(&keep, &args, "r").unwrap();
        let write = contract(&bytes(Exclusive), &[]);
        assert!(after.apply(&write, &[Binding("buffer"), Number(7), Number(1)], "x").is_err());
        after.apply(&write, &[Binding("buffer"), Number(8), Number(1)], "x").unwrap();
        // Failure names the length at 4, but the callback receives the length at 3.
        keep.failure.retains[0].narrowed = Some(Extent::Bytes { start: 2, length: 4 });
        assert_eq!(caller.apply(&keep, &args, "r").unwrap_err(), "a callback may retain a loan that its callee does not keep");
    }

    #[test]
    fn a_wrapper_keeps_only_the_range_it_lends_to_the_callback() {
        // keep(view, buffer, base, size, count, start) calls view(buffer, start, count).
        let source = Use::Borrow(Exclusive, Extent::Bytes { start: 2, length: 3 });
        let mut keep = contract(&[borrow(Shared), source, Use::Copy, Use::Copy, Use::Copy, Use::Copy], &[(1, Shared)]);
        keep.callbacks.push(Callback {
            parameter: 0, supplies: bytes(Shared).to_vec(), repeats: false,
            from: vec![Some(1), Some(5), Some(4)], retains: Retains::Kept, functions: vec![],
        });
        keep.success.retains[0].narrowed = Some(Extent::Bytes { start: 5, length: 4 });
        keep.failure = keep.success.clone();
        let mut caller = owner(&["view", "buffer"]);
        let view = contract(&bytes(Shared), &[(0, Shared)]);
        caller.functions.insert("view", (view.clone(), borrow(Shared)));
        let args = [Binding("view"), Binding("buffer"), Number(0), Number(8), Number(3), Number(2)];
        let (ok, err) = caller.apply(&keep, &args, "r").unwrap();
        let write = contract(&bytes(Exclusive), &[]);
        for mut state in [ok, err] {
            state.apply(&write, &[Binding("buffer"), Number(0), Number(2)], "x").unwrap();
            state.apply(&write, &[Binding("buffer"), Number(5), Number(3)], "x").unwrap();
            assert_eq!(state.apply(&write, &[Binding("buffer"), Number(4), Number(1)], "x").unwrap_err(), "buffer is borrowed by r");
            state.release("r").unwrap();
            state.apply(&write, &[Binding("buffer"), Number(0), Number(8)], "x").unwrap();
        }
        // The count is a parameter named "0". It may cover byte 2 on either exit.
        caller.own("0").unwrap();
        caller.copyable.insert("0");
        let mut symbolic = args;
        symbolic[4] = Binding("0");
        let (ok, err) = caller.apply(&keep, &symbolic, "r").unwrap();
        for state in [ok, err] {
            let access = state.apply(&write, &[Binding("buffer"), Number(2), Number(1)], "x");
            assert_eq!(access.unwrap_err(), "buffer is borrowed by r");
        }

        symbolic[3] = Number(0);
        symbolic[5] = Number(0);
        assert_eq!(caller.apply(&keep, &symbolic, "r").unwrap_err(), "a result retains bytes the call did not borrow");

        let outside = caller.apply(&keep, &[Binding("view"), Binding("buffer"), Number(0), Number(8), Number(3), Number(6)], "r");
        assert_eq!(outside.unwrap_err(), "a result retains bytes the call did not borrow");
        let mut full_on_failure = keep.clone();
        full_on_failure.failure.retains[0].narrowed = None;
        let (ok, err) = caller.apply(&full_on_failure, &args, "r").unwrap();
        ok.apply(&write, &[Binding("buffer"), Number(0), Number(2)], "x").unwrap();
        assert_eq!(err.apply(&write, &[Binding("buffer"), Number(0), Number(2)], "x").unwrap_err(), "buffer is borrowed by r");

        let uncovered = "a callback may retain a loan that its callee does not keep";
        for (start, count) in [(Some(4), Some(5)), (None, Some(4)), (Some(5), None)] {
            let mut other = keep.clone();
            other.callbacks[0].from = vec![Some(1), start, count];
            assert_eq!(well_formed(&other).unwrap_err(), uncovered);
        }
        let mut other = keep.clone();
        other.callbacks[0].from[1] = Some(1);
        assert_eq!(well_formed(&other).unwrap_err(), "a copied callback argument needs a copied source");
        other = keep.clone();
        other.callbacks[0].supplies[0] = borrow(Shared);
        assert_eq!(well_formed(&other).unwrap_err(), uncovered);

        // One more caller supplies view as an argument to keep.
        let mut outer = contract(&keep.uses, &[]);
        outer.callbacks.push(Callback {
            parameter: 0, supplies: keep.uses.clone(), repeats: false,
            from: vec![None, Some(1), Some(2), Some(3), Some(4), Some(5)],
            retains: Retains::Released, functions: vec![(0, view, borrow(Shared))],
        });
        caller.own("keep").unwrap();
        caller.functions.insert("keep", (keep.clone(), borrow(Shared)));
        let nested = [Binding("keep"), Binding("buffer"), Number(0), Number(8), Number(3), Number(2)];
        caller.apply(&outer, &nested, "x").unwrap();
        outer.callbacks[0].functions[0].1.success.retains[0].until = Until::Completion;
        assert_eq!(caller.apply(&outer, &nested, "x").unwrap_err(),
                   "argument 0 of keep retains a loan the callee does not cover");

        // The covering loan has the wrong end condition. The release loan stops one byte short.
        keep.failure.retains[0].until = Until::Completion;
        keep.failure.retains.push(Loan { from: 1, access: Shared, until: Until::Release,
            narrowed: Some(Extent::Bytes { start: 5, length: 5 }) });
        assert_eq!(caller.apply(&keep, &args, "r").unwrap_err(), "view retains a loan the callee does not cover");
    }

    #[test]
    fn a_loop_holds_its_state_before_every_iteration() {
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let consume = contract(&[Use::Move], &[]);
        let start = owner(&["a"]);
        // A view taken and released inside the body leaves the owner free after the loop.
        let after = start.repeat(|top| {
            let (mut state, _) = top.call(&view, &["a"], "v")?;
            state.release("v")?;
            Ok(state)
        }).unwrap();
        after.call(&consume, &["a"], "x").unwrap();
        // A body that moves the owner cannot run a second time.
        let moved = start.repeat(|top| Ok(top.call(&consume, &["a"], "x")?.0));
        assert_eq!(moved.unwrap_err(), "a was moved");
        // Each iteration starts a write on the same bytes, so the second start meets the first loan.
        let mut begin = contract(&bytes(Exclusive), &[]);
        begin.success.retains.push(Loan { from: 0, access: Exclusive, until: Until::Completion, narrowed: None });
        let started = start.repeat(|top| {
            let (mut state, _) = top.apply(&begin, &[Binding("a"), Number(0), Number(4)], "pending")?;
            state.release("pending")?;
            Ok(state)
        });
        assert_eq!(started.unwrap_err(), "a is borrowed by a pending operation");
        // Shared reads left with the executor accumulate without conflict, and the owner stays lent.
        let mut read = contract(&bytes(Shared), &[]);
        read.success.retains.push(Loan { from: 0, access: Shared, until: Until::Completion, narrowed: None });
        let reading = start.repeat(|top| {
            let (mut state, _) = top.apply(&read, &[Binding("a"), Number(0), Number(4)], "pending")?;
            state.release("pending")?;
            Ok(state)
        }).unwrap();
        assert_eq!(reading.call(&consume, &["a"], "x").unwrap_err(), "a is borrowed by a pending operation");
    }

    #[test]
    fn disjoint_offsets_in_one_iteration_can_overlap_across_iterations() {
        let mut read = contract(&bytes(Shared), &[(0, Shared)]);
        read.success.retains[0].until = Until::Completion;
        let write = contract(&bytes(Exclusive), &[]);
        let (i, j, one) = (Binding("i"), Binding("j"), Number(1));
        let run = owner(&["a"]).repeat(|top| {
            let mut state = top.clone();
            state.own("i")?;
            state.own("j")?;
            state.copyable.extend(["i", "j"]);
            // The two positions can swap on the next iteration.
            state.disjoint.insert(pair(Range::Named(0, i, one), Range::Named(0, j, one)));
            let (next, _) = state.apply(&write, &[Binding("a"), j, one], "written")?;
            let (mut busy, _) = next.apply(&read, &[Binding("a"), i, one], "ticket")?;
            busy.release("ticket")?;
            Ok(busy)
        });
        assert_eq!(run.unwrap_err(), "a is borrowed by a pending operation");
    }

    #[test]
    fn a_loan_keeps_its_byte_count_when_the_offset_leaves_scope() {
        let start = owner(&["a"]);
        let mut arm = start.clone();
        arm.own("i").unwrap();
        arm.copyable.insert("i");
        let hold = contract(&bytes(Shared), &[(0, Shared)]);
        let (held, _) = arm.apply(&hold, &[Binding("a"), Binding("i"), Number(1)], "v").unwrap();
        let other = window(&start, "a", 0, 1, Shared, "v").unwrap();
        let joined = other.join(&held).unwrap();
        window(&joined, "v", 0, 1, Shared, "child").unwrap();
        assert!(window(&joined, "v", 1, 1, Shared, "past").is_err());
        window(&joined, "a", 0, 0, Exclusive, "empty").unwrap();
        assert!(window(&joined, "a", 1, 1, Exclusive, "write").is_err());
    }

    #[test]
    fn two_scopes_can_hide_the_offset_then_the_count() {
        let start = owner(&["a"]);
        let mut outer = start.clone();
        outer.own("n").unwrap();
        outer.copyable.insert("n");
        let mut inner = outer.clone();
        inner.own("i").unwrap();
        inner.copyable.insert("i");
        let (i, n, one) = (Binding("i"), Binding("n"), Number(1));
        let lend = contract(&bytes(Shared), &[(0, Shared)]);
        let (arm, _) = inner.apply(&lend, &[Binding("a"), i, n], "v").unwrap();
        let mut joined = window(&outer, "a", 0, 1, Shared, "v").unwrap().join(&arm).unwrap();
        joined.fits.insert((Number(0), one, n));
        window(&joined, "v", 0, 1, Shared, "child").unwrap();
        let mut after = window(&start, "a", 0, 1, Shared, "v").unwrap().join(&joined).unwrap();
        after.own("n").unwrap();
        after.fits.insert((Number(0), one, n));
        assert!(window(&after, "v", 0, 1, Shared, "child").is_err());
        window(&after, "v", 0, 0, Shared, "empty").unwrap();
    }

    #[test]
    fn pending_reads_keep_only_offsets_that_survive_the_loop() {
        let (i, j, one) = (Binding("i"), Binding("j"), Number(1));
        let mut start = owner(&["a", "i", "j"]);
        start.copyable.extend(["i", "j"]);
        start.disjoint.insert(pair(Range::Named(0, i, one), Range::Named(0, j, one)));
        let mut read = contract(&bytes(Shared), &[(0, Shared)]);
        read.success.retains[0].until = Until::Completion;
        let pending = |count| start.repeat(|top| {
            let mut local = top.clone();
            local.own("k")?;
            local.copyable.insert("k");
            let (state, _) = local.apply(&read, &[Binding("a"), i, one], "stable")?;
            Ok(state.apply(&read, &[Binding("a"), Binding("k"), count], "local")?.0)
        }).unwrap();
        let write = |s: &Caller| s.apply(&contract(&bytes(Exclusive), &[]), &[Binding("a"), j, one], "w");
        let mut empty = pending(Number(0));
        write(&empty).unwrap();
        assert!(empty.release("a").is_err());
        let mut busy = pending(one);
        assert!(write(&busy).is_err());
        busy.executor_quiescent();
        write(&busy).unwrap();
    }

    #[test]
    fn forgetting_locations_cannot_turn_two_exclusive_sources_into_one() {
        let arm = |offset| {
            let mut state = owner(&["a", offset]);
            state.copyable.insert(offset);
            let lend = contract(&bytes(Exclusive), &[(0, Exclusive)]);
            state.apply(&lend, &[Binding("a"), Binding(offset), Number(1)], "v").unwrap().0
        };
        let joined = arm("i").join(&arm("j")).unwrap();
        window(&joined, "v", 0, 1, Shared, "child").unwrap();
        assert!(window(&joined, "v", 0, 1, Exclusive, "ambiguous").is_err());
        assert!(window(&joined, "a", 1, 1, Shared, "through_owner").is_err());
    }

    #[test]
    fn a_bound_cannot_precede_the_binding_it_mentions() {
        let mut state = owner(&["a"]);
        let (i, n) = (Binding("i"), Number(1));
        state.fits.insert((i, n, Number(2)));
        state.disjoint.insert(pair(Range::Named(0, i, n), Range::Known(0, 1)));
        let joined = state.join(&state).unwrap();
        assert!(joined.fits.is_empty() && joined.disjoint.is_empty());
        state.own("i").unwrap();
        assert!(state.fits.is_empty() && state.disjoint.is_empty());
    }

    #[test]
    fn a_child_cannot_outlive_a_local_view() {
        let lend = contract(&[borrow(Shared)], &[(0, Shared)]);
        let start = owner(&["h"]);
        let (parent, _) = start.call(&lend, &["h"], "v").unwrap();
        let (direct, _) = start.call(&lend, &["h"], "r").unwrap();
        let (child, _) = parent.call(&lend, &["v"], "r").unwrap();
        assert_eq!(child.join(&direct).unwrap_err(), "a live loan outlasts its owner");
        assert_eq!(direct.join(&child).unwrap_err(), "a live loan outlasts its owner");
        // A dropped ticket still needs the local view until completion.
        let mut start_read = lend.clone();
        start_read.success.retains[0].until = Until::Completion;
        let (busy, _) = parent.call(&start_read, &["v"], "ticket").unwrap();
        assert_eq!(busy.join(&start).unwrap_err(), "a live loan outlasts its owner");

        // Returning v itself transfers its existing loan on h to r.
        let mut returned = parent;
        returned.rename("v", "r").unwrap();
        let mut joined = returned.join(&direct).unwrap();
        assert_eq!(joined, direct);
        assert!(joined.release("h").is_err());
        joined.release("r").unwrap();
        joined.release("h").unwrap();
    }

    #[test]
    fn a_closure_holds_what_it_captures() {
        // `twice f h` runs `f` two times on a shared borrow of `h`.
        let mut twice = contract(&[borrow(Shared), borrow(Shared)], &[]);
        twice.callbacks.push(Callback { parameter: 0, supplies: vec![borrow(Shared)], repeats: true, from: vec![Some(1)], retains: Retains::Never, functions: vec![] });
        let consume = contract(&[Use::Move], &[]);
        let inspect = contract(&[borrow(Shared)], &[]);
        let mut caller = owner(&["log", "h", "key"]);
        // A closure that borrows `log` keeps it lent while the closure lives, also under a new name.
        caller.capture("f", &[("log", borrow(Exclusive))], inspect.clone(), borrow(Exclusive)).unwrap();
        assert_eq!(caller.call(&inspect, &["log"], "r").unwrap_err(), "log is borrowed by f");
        assert_eq!(caller.capture("g", &[("log", borrow(Shared))], inspect.clone(), borrow(Shared)).unwrap_err(), "log is borrowed by f");
        assert_eq!(caller.call(&twice, &["f", "h"], "r").unwrap_err(), "f needs more permission to run");
        twice.uses[0] = borrow(Exclusive);
        caller.call(&twice, &["f", "h"], "r").unwrap();
        let mut aliased = twice.clone();
        let mut other = aliased.callbacks[0].clone();
        other.parameter = 1;
        aliased.callbacks.push(other);
        aliased.uses[1] = borrow(Exclusive);
        assert_eq!(caller.call(&aliased, &["f", "f"], "r").unwrap_err(), "f is borrowed by the call");
        twice.success.retains.push(Loan { from: 0, access: Exclusive, until: Until::Release, narrowed: None });
        let (lent, _) = caller.call(&twice, &["f", "h"], "pending").unwrap();
        assert_eq!(lent.call(&twice, &["f", "h"], "r").unwrap_err(), "f is borrowed by pending");
        twice.success.retains.clear();
        caller.rename("f", "saved").unwrap();
        assert_eq!(caller.call(&consume, &["log"], "x").unwrap_err(), "log is borrowed by saved");
        caller.call(&twice, &["saved", "h"], "r").unwrap();
        caller.release("saved").unwrap();
        caller.call(&consume, &["log"], "x").unwrap();
        // A closure that takes `key` leaves the old binding unusable. One that gives the key
        // away when it runs can run only once.
        caller.capture("spend", &[("key", Use::Move)], inspect.clone(), Use::Move).unwrap();
        assert_eq!(caller.call(&inspect, &["key"], "r").unwrap_err(), "key was moved");
        assert_eq!(caller.call(&twice, &["spend", "h"], "r").unwrap_err(), "spend can run only once");
        assert_eq!(caller.capture("late", &[("key", borrow(Shared))], inspect, borrow(Shared)).unwrap_err(), "key was moved");
    }

    #[test]
    fn a_failed_capture_preserves_the_original_loans() {
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (mut state, _) = owner(&["a"]).call(&view, &["a"], "view").unwrap();
        let before = state.clone();
        let bad = [("view", Use::Move), ("a", borrow(Exclusive))];
        assert!(state.close_over("bad", &bad, contract(&[], &[])).is_err());
        assert_eq!(state, before);
    }

    #[test]
    fn a_copied_view_keeps_its_source_borrowed() {
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (mut state, _) = owner(&["a"]).call(&view, &["a"], "original").unwrap();
        state.copyable.insert("original");
        state.rename("original", "view").unwrap();
        let pass = contract(&[Use::Move], &[]);
        assert_eq!(state.call(&pass, &["view"], "out").unwrap_err(), "view needs a transfer contract for its loans");
        assert!(state.call(&contract(&[Use::Copy], &[]), &["view"], "out").is_err());
        state.close_over("reader", &[("view", borrow(Shared))], contract(&[], &[])).unwrap();
        let mut other = state.clone();
        other.release("reader").unwrap();
        assert_eq!(other.release("a").unwrap_err(), "a is borrowed by view");
        state.release("view").unwrap();
        assert_eq!(state.release("a").unwrap_err(), "a is borrowed by reader");
        state.release("reader").unwrap();
        state.release("a").unwrap();
    }

    #[test]
    fn a_closure_takes_the_loans_held_by_a_moved_capture() {
        let defer = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        let empty = contract(&[], &[]);
        let start = owner(&["byte"]);
        let (mut left, _) = start.call(&defer, &["byte"], "local").unwrap();
        left.close_over("middle", &[("local", Use::Move)], empty.clone()).unwrap();
        left.close_over("out", &[("middle", Use::Move)], empty.clone()).unwrap();
        let mut right = start.clone();
        right.capture("out", &[], empty, Use::Move).unwrap();
        let mut joined = left.join(&right).unwrap();
        assert_eq!(joined.release("byte").unwrap_err(), "byte is borrowed by out");
        joined.release("out").unwrap();
        joined.release("byte").unwrap();
        // If the source was local too, the closure cannot escape at all.
        assert_eq!(left.join(&owner(&["out"])).unwrap_err(), "a live loan outlasts its owner");
        left.release("out").unwrap();
        left.release("byte").unwrap();
        // Only the type mentions the moved binding.
        left.close_over("proof", &[("local", Use::Static)], contract(&[], &[])).unwrap();
    }

    #[test]
    fn moving_a_ticket_cannot_confirm_completion() {
        let start = owner(&["byte"]);
        let mut start_read = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        start_read.success.retains[0].until = Until::Completion;
        let (mut pending, _) = start.call(&start_read, &["byte"], "ticket").unwrap();
        let mut accept = contract(&[Use::Move], &[]);
        accept.failure.keeps.push(0);
        let (mut sent, mut kept) = pending.call(&accept, &["ticket"], "result").unwrap();
        sent.complete("result").unwrap();
        assert!(sent.release("byte").is_err());
        sent.executor_quiescent();
        sent.release("byte").unwrap();
        kept.complete("ticket").unwrap();
        kept.release("byte").unwrap();

        let mut invalid = pending.clone();
        invalid.copyable.insert("ticket");
        assert!(invalid.close_over("copy", &[("ticket", Use::Copy)], contract(&[], &[])).is_err());
        pending.close_over("later", &[("ticket", Use::Move)], contract(&[], &[])).unwrap();
        pending.complete("later").unwrap();
        assert!(pending.release("byte").is_err());
        pending.release("later").unwrap();
        assert_eq!(pending.release("byte").unwrap_err(), "byte is borrowed by a pending operation");
        pending.executor_quiescent();
        pending.release("byte").unwrap();
    }

    #[test]
    fn a_body_decides_how_each_binding_is_captured() {
        let mut twice = contract(&[borrow(Shared), borrow(Shared)], &[]);
        twice.callbacks.push(Callback { parameter: 0, supplies: vec![borrow(Shared)], repeats: true, from: vec![Some(1)], retains: Retains::Never, functions: vec![] });
        let inspect = contract(&[borrow(Shared)], &[]);
        let mut caller = owner(&["log", "key", "count", "shape", "h"]);
        caller.copyable.insert("count");
        // One read and one write of `log` need an exclusive borrow. `shape` appears in a type only.
        let body = [("log", borrow(Shared)), ("log", borrow(Exclusive)), ("count", Use::Move), ("shape", Use::Static)];
        caller.close_over("f", &body, inspect.clone()).unwrap();
        assert_eq!(caller.call(&inspect, &["log"], "r").unwrap_err(), "log is borrowed by f");
        caller.call(&inspect, &["count"], "r").unwrap();
        // The capture covers the whole owner, so a write to one byte range of it is refused too.
        assert_eq!(caller.apply(&contract(&bytes(Exclusive), &[]), &[Binding("log"), Number(0), Number(1)], "w").unwrap_err(), "log is borrowed by f");
        caller.call(&contract(&[Use::Move], &[]), &["shape"], "x").unwrap();
        assert_eq!(caller.call(&twice, &["f", "h"], "r").unwrap_err(), "f needs more permission to run");
        twice.uses[0] = borrow(Exclusive);
        caller.call(&twice, &["f", "h"], "r").unwrap();
        // Two shared readers can coexist. A third closure that writes cannot join them.
        let mut readers = owner(&["log"]);
        readers.close_over("a", &[("log", borrow(Shared))], inspect.clone()).unwrap();
        readers.close_over("b", &[("log", borrow(Shared))], inspect.clone()).unwrap();
        assert_eq!(readers.close_over("c", &[("log", borrow(Exclusive))], inspect.clone()).unwrap_err(), "log is borrowed by a");
        // A body that gives `key` away takes it, even if it also reads it, and runs once.
        caller.close_over("spend", &[("key", borrow(Shared)), ("key", Use::Move)], inspect.clone()).unwrap();
        assert_eq!(caller.call(&inspect, &["key"], "r").unwrap_err(), "key was moved");
        assert_eq!(caller.call(&twice, &["spend", "h"], "r").unwrap_err(), "spend can run only once");
    }

    #[test]
    fn ranges_known_only_by_name() {
        let mut begin = contract(&bytes(Exclusive), &[]);
        begin.success.retains.push(Loan { from: 0, access: Exclusive, until: Until::Completion, narrowed: None });
        let mut caller = owner(&["a", "i", "n", "j", "m"]);
        caller.copyable.extend(["i", "n", "j", "m"]);
        let (mut first, _) = caller.call(&begin, &["a", "i", "n"], "p").unwrap();
        // Without a proof, a second named range may share a byte with the first.
        assert_eq!(first.call(&begin, &["a", "j", "m"], "q").unwrap_err(), "a is borrowed by p");
        assert_eq!(first.apply(&begin, &[Binding("a"), Number(0), Number(1)], "q").unwrap_err(), "a is borrowed by p");
        first.apply(&begin, &[Binding("a"), Number(0), Number(0)], "empty").unwrap();
        first.disjoint.insert(pair(Range::Named(0, Binding("i"), Binding("n")), Range::Known(0, 1)));
        first.apply(&begin, &[Binding("a"), Number(0), Number(1)], "q").unwrap();
        // The proof names the two ranges, in either order.
        first.disjoint.insert(pair(Range::Named(0, Binding("j"), Binding("m")), Range::Named(0, Binding("i"), Binding("n"))));
        let (both, _) = first.call(&begin, &["a", "j", "m"], "q").unwrap();
        // It says nothing about a third range or about the whole owner.
        assert_eq!(both.call(&begin, &["a", "i", "m"], "r").unwrap_err(), "a is borrowed by p");
        assert_eq!(both.call(&contract(&[Use::Move], &[]), &["a"], "x").unwrap_err(), "a is borrowed by p");
        // The call has no proof that this range is empty.
        assert_eq!(both.call(&begin, &["a", "i", "n"], "r").unwrap_err(), "a is borrowed by p");
    }

    #[test]
    fn a_join_cannot_choose_the_weaker_callback() {
        let mut run = contract(&[borrow(Shared)], &[]);
        run.callbacks.push(Callback {
            parameter: 0, supplies: vec![], from: vec![], repeats: false,
            retains: Retains::Never, functions: vec![],
        });
        let mut read = owner(&["f"]);
        read.functions.insert("f", (contract(&[], &[]), borrow(Shared)));
        let mut spend = owner(&["f"]);
        spend.functions.insert("f", (contract(&[], &[]), Use::Move));
        let met = read.join(&spend).unwrap();
        assert_eq!(met, spend.join(&read).unwrap());
        assert_eq!(met.join(&met).unwrap(), met);
        assert!(met.call(&run, &["f"], "result").is_err());
        read.join(&read).unwrap().call(&run, &["f"], "result").unwrap();

        // Losing the common summary cannot release either closure's borrow.
        let mut left = owner(&["a", "b"]);
        let mut right = left.clone();
        left.close_over("cb", &[("a", borrow(Shared))], contract(&[Use::Move], &[])).unwrap();
        right.close_over("cb", &[("b", borrow(Shared))], contract(&[borrow(Shared)], &[])).unwrap();
        let mut met = left.join(&right).unwrap();
        assert!(!met.functions.contains_key("cb"));
        let take = contract(&[Use::Move], &[]);
        for name in ["a", "b"] {
            assert!(met.call(&take, &[name], "gone").is_err());
        }
        met.release("cb").unwrap();
        for name in ["a", "b"] {
            met.call(&take, &[name], "gone").unwrap();
        }
        // Losing only the summary still requires another check of the loop body.
        let result = read.repeat(|top| {
            top.call(&run, &["f"], "result")?;
            Ok(spend.clone())
        });
        assert_eq!(result.unwrap_err(), "f has no contract");
    }

    #[test]
    fn branch_local_evidence_cannot_escape() {
        let mut start = owner(&["x", "a", "i", "n", "j", "m"]);
        start.copyable.extend(["i", "n", "j", "m"]);
        let mut proven = start.clone();
        proven.copyable.insert("x");
        proven.disjoint.insert(pair(Range::Named(0, Binding("i"), Binding("n")), Range::Named(0, Binding("j"), Binding("m"))));
        let mut reversed = proven.clone();
        reversed.disjoint.clear();
        reversed.disjoint.insert(pair(Range::Named(0, Binding("j"), Binding("m")), Range::Named(0, Binding("i"), Binding("n"))));
        assert_eq!(proven.join(&reversed).unwrap(), proven);
        for met in [proven.join(&start).unwrap(), start.join(&proven).unwrap()] {
            assert!(met.call(&contract(&[Use::Copy], &[]), &["x"], "copy").is_err());
            assert!(met.disjoint.is_empty());
        }
    }

    #[test]
    fn a_branch_local_handle_does_not_end_pending_work() {
        let mut begin = contract(&[borrow(Exclusive)], &[]);
        begin.success.retains.push(Loan { from: 0, access: Exclusive, until: Until::Completion, narrowed: None });
        let start = owner(&["b"]);
        let (started, _) = start.call(&begin, &["b"], "local").unwrap();
        let mut met = start.join(&started).unwrap();
        let take = contract(&[Use::Move], &[]);
        assert_eq!(met, started.join(&start).unwrap());
        assert_eq!(met.call(&take, &["b"], "gone").unwrap_err(), "b is borrowed by a pending operation");
        assert_eq!(met.complete("local").unwrap_err(), "local is not bound");
        assert_eq!(started.join(&Caller::default()).unwrap_err(), "a live loan outlasts its owner");
        met.executor_quiescent();
        met.call(&take, &["b"], "gone").unwrap();

        // Completion on only one path leaves a possible pending request.
        let mut finished = started.clone();
        finished.complete("local").unwrap();
        assert!(finished.join(&started).unwrap().call(&take, &["b"], "x").is_err());
        let mut renamed = started.clone();
        renamed.rename("local", "next").unwrap();
        assert!(renamed.complete("local").is_err());
        renamed.complete("next").unwrap();
        renamed.call(&take, &["b"], "x").unwrap();

        // No explicit drop is needed at the end of the loop body.
        let repeated = start.repeat(|top| Ok(top.call(&begin, &["b"], "local")?.0));
        assert_eq!(repeated.unwrap_err(), "b is borrowed by a pending operation");
    }

    #[test]
    fn a_binding_cannot_name_an_internal_holder() {
        let start = owner(&["a", "b", "x"]);
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let mut begin = contract(&[borrow(Shared)], &[]);
        begin.success.retains.push(Loan { from: 0, access: Shared, until: Until::Completion, narrowed: None });
        let take = contract(&[Use::Move], &[]);
        let (state, _) = start.call(&view, &["x"], "the call").unwrap();
        let (mut state, _) = state.call(&begin, &["a"], "handle").unwrap();
        assert!(state.call(&take, &["x"], "gone").is_err());
        state.release("handle").unwrap();
        let (mut state, _) = state.call(&begin, &["b"], "a pending operation").unwrap();
        state.complete("a pending operation").unwrap();
        state.call(&take, &["b"], "gone").unwrap();
        assert!(state.call(&take, &["a"], "gone").is_err());
        assert!(state.call(&begin, &["b"], "handle").is_err());
    }

    #[test]
    fn branches_meet() {
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let consume = contract(&[Use::Move], &[]);
        let start = owner(&["a", "b"]);
        // One arm views `a` and the other views `b`. After the join the view holds both.
        let (left, _) = start.call(&view, &["a"], "v").unwrap();
        let (right, _) = start.call(&view, &["b"], "v").unwrap();
        let mut met = left.join(&right).unwrap();
        for name in ["a", "b"] {
            assert_eq!(met.call(&consume, &[name], "x").unwrap_err(), format!("{name} is borrowed by v"));
        }
        met.release("v").unwrap();
        met.call(&consume, &["a"], "x").unwrap();
        // A move on one path leaves the binding unusable after the join.
        let (moved, _) = start.call(&consume, &["a"], "x").unwrap();
        let met = moved.join(&start).unwrap();
        assert_eq!(met.call(&view, &["a"], "v").unwrap_err(), "a was moved");
        met.call(&view, &["b"], "v").unwrap();
        // A view bound in one arm alone ends with that arm.
        let (local, _) = start.call(&view, &["a"], "inner").unwrap();
        local.join(&start).unwrap().call(&consume, &["a"], "x").unwrap();
        // The two outcomes of a fallible call are two paths: only the failure kept the buffer.
        let mut reserve = contract(&[Use::Move], &[]);
        reserve.failure.keeps = vec![0];
        let (ok, failed) = start.call(&reserve, &["a"], "r").unwrap();
        failed.call(&consume, &["a"], "x").unwrap();
        assert_eq!(ok.join(&failed).unwrap().call(&consume, &["a"], "x").unwrap_err(), "a was moved");
    }

    #[test]
    fn a_callee_releases_the_loan_its_callback_retains() {
        // `measure f h` runs `f` on a shared borrow of `h`, reads the view, and drops it.
        let mut measure = contract(&[borrow(Shared), borrow(Shared)], &[]);
        measure.callbacks.push(Callback {
            parameter: 0, supplies: vec![borrow(Shared)], repeats: false, from: vec![Some(1)],
            retains: Retains::Released, functions: vec![],
        });
        well_formed(&measure).unwrap();
        let mut caller = owner(&["h", "stash"]);
        caller.functions.insert("stash", (contract(&[borrow(Shared)], &[(0, Shared)]), borrow(Shared)));
        let (after, _) = caller.call(&measure, &["stash", "h"], "n").unwrap();
        after.call(&contract(&[Use::Move], &[]), &["h"], "x").unwrap();
        // Dropping a result cannot by itself discharge a pending request.
        let mut start = contract(&[borrow(Shared)], &[(0, Shared)]);
        start.failure = start.success.clone();
        start.failure.retains[0].until = Until::Completion;
        caller.own("start").unwrap();
        caller.functions.insert("start", (start, borrow(Shared)));
        assert_eq!(caller.call(&measure, &["start", "h"], "n").unwrap_err(), "start needs confirmation of completion");
        // Without the promise to release, the same callback is refused.
        measure.callbacks[0].retains = Retains::Never;
        assert_eq!(caller.call(&measure, &["stash", "h"], "n").unwrap_err(), "stash retains a loan");
    }

    #[test]
    fn waiting_for_a_ticket_still_leaves_the_view_on_loan() {
        // One shared input, no captures. Both exits of start deliver an awaitable ticket.
        let lend = contract(&[borrow(Shared)], &[(0, Shared)]);
        let mut start = lend.clone();
        start.success.retains.push(Loan { from: 0, access: Shared, until: Until::Completion, narrowed: None });
        start.failure = start.success.clone();

        // A shared caller may already have a reader. The adapter must leave it alone.
        let (entry, _) = owner(&["h"]).call(&lend, &["h"], "peer").unwrap();
        type Exit = fn(&mut Caller) -> Result<(), String>;
        let outcome = |mut state: Caller, finish: Exit| -> Result<Outcome, String> {
            finish(&mut state)?;
            state.live("h")?;
            state.live("peer")?;
            state.live("out")?;
            if state.moved.iter().any(|(&id, &moved)| !moved && id != "out" && !entry.moved.contains_key(id)) {
                return Err("adapter still holds a local".into());
            }
            let mut result = Outcome::default();
            let mut rest = Vec::new();
            for l in state.loans {
                if l.holder == Holder::Binding("out") && l.owner == "h" && l.bytes.is_none() {
                    result.retains.push(Loan { from: 0, access: l.access, until: l.until, narrowed: None });
                } else {
                    rest.push(l);
                }
            }
            if rest != entry.loans { return Err("unaccounted loan on return".into()); }
            Ok(result)
        };
        let publish = |f: &Contract, success: Exit, failure: Exit| -> Result<Contract, String> {
            let (ok, err) = entry.call(f, &["h"], "ticket")?;
            let c = Contract { uses: lend.uses.clone(), callbacks: vec![],
                success: outcome(ok, success)?, failure: outcome(err, failure)? };
            well_formed(&c)?;
            Ok(c)
        };

        // complete records the executor's confirmation for this ticket.
        let forward = |s: &mut Caller| { s.complete("ticket")?; s.rename("ticket", "out") };
        fn drop_ticket(s: &mut Caller) -> Result<(), String> { s.release("ticket")?; s.own("out") }
        let discard = |s: &mut Caller| { s.complete("ticket")?; drop_ticket(s) };
        let adapter = publish(&start, forward, discard).unwrap();
        assert_eq!(adapter, lend);
        let (mut held, _) = owner(&["h"]).call(&adapter, &["h"], "view").unwrap();
        held.call(&contract(&[borrow(Shared)], &[]), &["h"], "read").unwrap();
        assert_eq!(held.release("h").unwrap_err(), "h is borrowed by view");
        held.release("view").unwrap();
        held.release("h").unwrap();
        assert_eq!(publish(&start, discard, discard).unwrap(), contract(&[borrow(Shared)], &[]));

        for needed in [borrow(Exclusive), Use::Move] {
            let stronger = contract(&[needed], &[]);
            owner(&["h"]).call(&stronger, &["h"], "ticket").unwrap();
            assert_eq!(publish(&stronger, forward, discard).unwrap_err(), "h is borrowed by peer");
        }
        assert_eq!(publish(&start, drop_ticket, discard).unwrap_err(), "unaccounted loan on return");
        assert_eq!(publish(&start, forward, drop_ticket).unwrap_err(), "unaccounted loan on return");
        let leave = |s: &mut Caller| { s.complete("ticket")?; s.own("out") };
        assert_eq!(publish(&start, forward, leave).unwrap_err(), "adapter still holds a local");
        let wrong = publish(&start, discard, |s| {
            // Confirmation for a different reader discharges nothing on ticket.
            s.complete("peer")?;
            s.rename("ticket", "out")
        }).unwrap();
        assert_eq!(wrong.failure, start.failure);

        let run = |actual: Contract, retains| {
            let mut wrapper = contract(&[borrow(Shared), borrow(Shared)], &[]);
            wrapper.callbacks.push(Callback {
                parameter: 0, supplies: vec![borrow(Shared)], repeats: false, from: vec![Some(1)],
                retains, functions: vec![],
            });
            let mut caller = owner(&["h", "read"]);
            caller.functions.insert("read", (actual, borrow(Shared)));
            caller.call(&wrapper, &["read", "h"], "n")
        };
        let on_error = publish(&start, discard, forward).unwrap();
        for f in [start, wrong] {
            assert_eq!(run(f, Retains::Released).unwrap_err(), "read needs confirmation of completion");
        }
        for f in [adapter.clone(), on_error] {
            assert_eq!(run(f, Retains::Never).unwrap_err(), "read retains a loan");
        }
        let (mut ok, mut err) = run(adapter, Retains::Released).unwrap();
        ok.release("h").unwrap();
        err.release("h").unwrap();
    }

    #[test]
    fn a_callback_that_takes_a_function() {
        // `scoped body` runs `body log`, where `log` is a function of the callee.
        let log = contract(&[borrow(Shared)], &[]);
        let scoped = |log: &Contract, invoke: Use| {
            let mut scoped = contract(&[borrow(Shared)], &[]);
            scoped.callbacks.push(Callback {
                parameter: 0, supplies: vec![borrow(Shared)], repeats: false, from: vec![None],
                retains: Retains::Never, functions: vec![(0, log.clone(), invoke)],
            });
            well_formed(&scoped).unwrap();
            scoped
        };
        // `work log` calls `log` several times on a shared borrow.
        let mut work = contract(&[borrow(Shared)], &[]);
        work.callbacks.push(Callback {
            parameter: 0, supplies: vec![borrow(Shared)], repeats: true, from: vec![None],
            retains: Retains::Never, functions: vec![],
        });
        let mut caller = owner(&["work"]);
        caller.functions.insert("work", (work.clone(), borrow(Shared)));
        caller.call(&scoped(&log, borrow(Shared)), &["work"], "r").unwrap();
        assert_eq!(caller.call(&scoped(&log, Use::Move), &["work"], "r").unwrap_err(), "argument 0 of work can run only once");
        let mut single = work.clone();
        single.callbacks[0].repeats = false;
        caller.own("single").unwrap();
        caller.functions.insert("single", (single.clone(), borrow(Shared)));
        let mut transfer = scoped(&log, Use::Move);
        transfer.callbacks[0].supplies[0] = Use::Move;
        assert_eq!(caller.call(&transfer, &["single"], "r").unwrap_err(), "argument 0 of single needs more permission to run");
        single.uses[0] = Use::Move;
        caller.functions.insert("single", (single, borrow(Shared)));
        caller.call(&transfer, &["single"], "r").unwrap();
        transfer.callbacks[0].functions[0].2 = Use::Copy;
        assert_eq!(well_formed(&transfer), Err("invocation needs a whole borrow or a move"));

        // scoped passes log to work, work passes tap to log, then log calls tap.
        let mut via = work.clone();
        via.callbacks[0].supplies[0] = borrow(Exclusive);
        via.callbacks[0].functions.push((0, contract(&[], &[]), borrow(Exclusive)));
        caller.functions.insert("work", (via, borrow(Shared)));
        let mut logger = log.clone();
        logger.callbacks.push(Callback {
            parameter: 0, supplies: vec![], repeats: false, from: vec![],
            retains: Retains::Never, functions: vec![],
        });
        assert_eq!(caller.call(&scoped(&logger, borrow(Shared)), &["work"], "r").unwrap_err(),
                   "argument 0 of argument 0 of work needs more permission to run");
        logger.uses[0] = borrow(Exclusive);
        caller.call(&scoped(&logger, borrow(Shared)), &["work"], "r").unwrap();
        caller.functions.insert("work", (work.clone(), borrow(Shared)));

        // Reordering two incompatible offers must not change the answer.
        let mut ambiguous = scoped(&log, borrow(Shared));
        ambiguous.callbacks[0].functions.push((0, log.clone(), Use::Move));
        for _ in 0..2 {
            assert_eq!(caller.call(&ambiguous, &["work"], "r").unwrap_err(), "duplicate supplied function position");
            ambiguous.callbacks[0].functions.reverse();
        }
        let mut nested = scoped(&log, borrow(Shared));
        nested.callbacks[0].functions[0].1 = ambiguous.clone();
        assert_eq!(well_formed(&nested), Err("duplicate supplied function position"));
        let mut imported = caller.clone();
        imported.functions.insert("work", (ambiguous, borrow(Shared)));
        assert_eq!(imported.call(&scoped(&log, borrow(Shared)), &["work"], "r").unwrap_err(), "duplicate supplied function position");
        let exclusive = contract(&[borrow(Exclusive)], &[]);
        assert_eq!(caller.call(&scoped(&exclusive, borrow(Shared)), &["work"], "r").unwrap_err(), "argument 0 of work needs more than the call supplies");
        // A callee that supplies a plain value cannot take a callback that runs it.
        let mut plain = scoped(&log, borrow(Shared));
        plain.callbacks[0].functions.clear();
        assert_eq!(caller.call(&plain, &["work"], "r").unwrap_err(), "work runs an argument that is not a function");
        let mut misplaced = scoped(&log, borrow(Shared));
        misplaced.callbacks[0].functions[0].0 = 1;
        assert!(well_formed(&misplaced).unwrap_err().contains("supplied function"));
    }

    #[test]
    fn a_callback_must_support_every_use_its_parameter_permits() {
        // `twice f h` borrows `f`, keeps `h`, and runs `f` on a shared borrow of `h` two times.
        let mut twice = contract(&[borrow(Shared), borrow(Shared)], &[]);
        twice.callbacks.push(Callback { parameter: 0, supplies: vec![borrow(Shared)], repeats: true, from: vec![Some(1)], retains: Retains::Never, functions: vec![] });
        well_formed(&twice).unwrap();
        let mut once = twice.clone();
        once.callbacks[0].repeats = false;
        let mut hand_over = contract(&[borrow(Shared), Use::Move], &[]);
        hand_over.callbacks.push(Callback { parameter: 0, supplies: vec![Use::Move], repeats: false, from: vec![Some(1)], retains: Retains::Never, functions: vec![] });
        let mut caller = owner(&["h", "inspect", "consume", "stash", "fire", "pair"]);
        caller.functions.insert("inspect", (contract(&[borrow(Shared)], &[]), borrow(Shared)));
        caller.functions.insert("consume", (contract(&[Use::Move], &[]), borrow(Shared)));
        caller.functions.insert("stash", (contract(&[borrow(Shared)], &[(0, Shared)]), borrow(Shared)));
        caller.functions.insert("fire", (contract(&[borrow(Shared)], &[]), Use::Move));
        caller.functions.insert("pair", (contract(&[borrow(Shared), borrow(Shared)], &[]), borrow(Shared)));
        let (after, _) = caller.call(&twice, &["inspect", "h"], "r").unwrap();
        after.call(&twice, &["inspect", "h"], "again").unwrap();
        for (function, message) in [
            ("consume", "consume needs more than the call supplies"),
            ("stash", "stash retains a loan"),
            ("fire", "fire can run only once"),
            ("pair", "pair takes another number of arguments"),
            ("h", "h has no contract"),
        ] {
            assert_eq!(caller.call(&twice, &[function, "h"], "r").unwrap_err(), message);
        }
        let mut duplicate = once.clone();
        duplicate.callbacks.push(once.callbacks[0].clone());
        assert_eq!(caller.call(&duplicate, &["fire", "h"], "r").unwrap_err(), "duplicate callback parameter");
        let mut bad_source = once.clone();
        bad_source.callbacks[0].from[0] = Some(2);
        assert_eq!(caller.call(&bad_source, &["fire", "h"], "r").unwrap_err(), "a callback source names a missing parameter");
        for mode in [borrow(Shared), borrow(Exclusive)] {
            once.uses[0] = mode;
            assert_eq!(caller.call(&once, &["fire", "h"], "r").unwrap_err(), "fire needs more permission to run");
        }
        once.uses[0] = Use::Move;
        let (done, failed) = caller.call(&once, &["fire", "h"], "r").unwrap();
        for after in [done, failed] {
            assert_eq!(after.call(&once, &["fire", "h"], "again").unwrap_err(), "fire was moved");
        }
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (lent, _) = caller.call(&view, &["fire"], "alias").unwrap();
        assert_eq!(lent.call(&once, &["fire", "h"], "r").unwrap_err(), "fire is borrowed by alias");
        once.callbacks[0].repeats = true;
        assert_eq!(caller.call(&once, &["fire", "h"], "r").unwrap_err(), "fire can run only once");
        caller.call(&once, &["inspect", "h"], "r").unwrap();
        // A callee that moves the handle into its callback accepts both kinds of function.
        for function in ["inspect", "consume"] {
            let (after, _) = caller.call(&hand_over, &[function, "h"], "r").unwrap();
            assert_eq!(after.call(&twice, &["inspect", "h"], "x").unwrap_err(), "h was moved");
        }
        let mut stray = contract(&[Use::Static], &[]);
        stray.callbacks.push(Callback { parameter: 0, supplies: vec![], repeats: false, from: vec![], retains: Retains::Never, functions: vec![] });
        assert!(well_formed(&stray).unwrap_err().contains("callback"));
        assert!(caller.call(&twice, &["fire"], "r").unwrap_err().contains("number of arguments"));
    }

    fn owner(names: &[&'static str]) -> Caller {
        let mut caller = Caller::default();
        names.iter().for_each(|n| caller.own(n).unwrap());
        caller
    }

    #[test]
    fn a_deferred_write_keeps_its_exclusive_loan() {
        let defer_write = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        let write = contract(&[borrow(Exclusive)], &[]);
        well_formed(&defer_write).unwrap();
        let (caller, _) = owner(&["byte"]).call(&defer_write, &["byte"], "action").unwrap();
        assert_eq!(caller.call(&write, &["byte"], "done").unwrap_err(), "byte is borrowed by action");
        let lend = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (mut caller, _) = caller.call(&lend, &["action"], "view").unwrap();
        assert_eq!(caller.release("action").unwrap_err(), "action is borrowed by view");
        caller.release("view").unwrap();
        assert_eq!(caller.call(&write, &["byte"], "done").unwrap_err(), "byte is borrowed by action");
        // A move alone does not say whether the result receives the original action.
        let take = contract(&[Use::Move], &[]);
        assert_eq!(caller.call(&take, &["action"], "out").unwrap_err(),
                   "action needs a transfer contract for its loans");
        caller.rename("action", "next").unwrap();
        assert_eq!(caller.call(&write, &["byte"], "done").unwrap_err(), "byte is borrowed by next");
        assert_eq!(caller.rename("byte", "elsewhere").unwrap_err(), "byte is borrowed by next");
        caller.release("next").unwrap();
        caller.call(&write, &["byte"], "done").unwrap();
        // A write that borrows only for the call leaves no loan behind.
        let (after, _) = owner(&["byte"]).call(&write, &["byte"], "first").unwrap();
        after.call(&write, &["byte"], "second").unwrap();
    }

    #[test]
    fn two_runs_of_one_borrowed_action_consume_two_bytes() {
        let defer = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        let mut start = contract(&[borrow(Exclusive)], &[(0, Exclusive)]);
        start.success.retains[0].until = Until::Completion;
        let mut device = [17u8, 42].into_iter();
        let mut byte = 0;
        let (mut state, _) = owner(&["byte"]).call(&defer, &["byte"], "read").unwrap();
        assert_eq!(device.len(), 2);
        let mut request = |state: &Caller, action, ticket| {
            let (pending, _) = state.call(&start, &[action], ticket)?;
            Ok::<_, String>((pending, device.next().unwrap()))
        };
        for (action, ticket, expected) in [("read", "first", 17), ("next", "second", 42)] {
            let (mut pending, reply) = request(&state, action, ticket).unwrap();
            assert!(request(&pending, action, "overlap").is_err());
            assert!(pending.release(action).is_err());
            assert!(pending.release("byte").is_err());
            assert_eq!(pending.rename(action, "out").unwrap_err(), format!("{action} is borrowed by {ticket}"));
            let mut dropped = pending.clone();
            dropped.release(ticket).unwrap();
            assert!(request(&dropped, action, "again").is_err());
            assert_eq!(dropped.rename(action, "out").unwrap_err(), format!("{action} is borrowed by a pending operation"));
            byte = reply;
            pending.complete(ticket).unwrap();
            assert_eq!(byte, expected);
            assert!(pending.release("byte").is_err());
            if action == "read" {
                pending.rename("read", "next").unwrap();
                assert_eq!(pending.release("byte").unwrap_err(), "byte is borrowed by next");
                assert_eq!(request(&pending, "read", "stale").unwrap_err(), "read was moved");
            }
            state = pending;
        }
        state.release("next").unwrap();
        assert_eq!((byte, device.len()), (42, 0));
        state.release("byte").unwrap();
    }

    #[test]
    fn lending_a_view_keeps_its_source_live_through_both_calls() {
        let lend = contract(&[borrow(Shared)], &[(0, Shared)]);
        let pass = contract(&[Use::Move], &[]);
        let tag = contract(&[borrow(Shared)], &[]);
        let (first, _) = owner(&["h"]).call(&lend, &["h"], "v").unwrap();
        let (mut second, _) = first.call(&lend, &["v"], "r").unwrap();
        assert_eq!(second.call(&pass, &["h"], "u").unwrap_err(), "h is borrowed by v");
        assert_eq!(second.release("v").unwrap_err(), "v is borrowed by r");
        second.call(&tag, &["r"], "mark").unwrap();
        second.release("r").unwrap();
        assert!(second.call(&pass, &["h"], "u").is_err());
        second.release("v").unwrap();
        second.call(&pass, &["h"], "u").unwrap();
    }

    fn lookup_contract() -> Contract {
        let mut lookup = contract(&[borrow(Shared), borrow(Shared)], &[(0, Shared)]);
        lookup.failure = contract(&lookup.uses, &[(1, Shared)]).success;
        lookup
    }

    const LOOKUP_EXITS: [(Option<ResultKey>, usize); 2] =
        [(Some(ResultKey::Ok), 0), (Some(ResultKey::Err), 1)];

    #[test]
    fn a_lookup_borrows_the_entry_on_success_and_the_key_on_failure() {
        let c = lookup_contract();
        let lookup = ViewLookup::check(&c, LOOKUP_EXITS).unwrap();
        let take = contract(&[Use::Move], &[]);
        let inspect = contract(&[borrow(Shared)], &[]);
        let caller = owner(&["entry", "key"]);
        let state = lookup.call(&caller, [Binding("entry"), Binding("key")], "result").unwrap();
        let err = state.payload("result", ResultKey::Err, "view").unwrap();
        let ok = state.payload("result", ResultKey::Ok, "view").unwrap();
        for (arm, borrowed, free) in [(&ok, "entry", "key"), (&err, "key", "entry")] {
            assert_eq!(arm.call(&take, &[borrowed], "m").unwrap_err(), format!("{borrowed} is borrowed by view"));
            let (after, _) = arm.call(&take, &[free], "m").unwrap();
            after.call(&inspect, &["view"], "tag").unwrap();
        }

        // Return just the view from either arm. The caller has lost the outcome.
        let mut joined = ok.join(&err).unwrap();
        for name in ["entry", "key"] {
            assert_eq!(joined.call(&take, &[name], "m").unwrap_err(), format!("{name} is borrowed by view"));
        }
        joined.release("view").unwrap();
        joined.call(&take, &["entry"], "m").unwrap();
        joined.call(&take, &["key"], "m").unwrap();

        // A successful reborrow keeps both possible sources of the entry in play.
        let either = contract(&c.uses, &[(0, Shared), (1, Shared)]);
        let (state, _) = owner(&["a", "b", "key"]).call(&either, &["a", "b"], "entry").unwrap();
        let state = lookup.call(&state, [Binding("entry"), Binding("key")], "result").unwrap();
        let mut ok = state.payload("result", ResultKey::Ok, "view").unwrap();
        let mut err = state.payload("result", ResultKey::Err, "view").unwrap();
        assert_eq!(ok.release("entry").unwrap_err(), "entry is borrowed by view");
        err.release("entry").unwrap();
        for name in ["a", "b"] {
            assert_eq!(ok.call(&take, &[name], "m").unwrap_err(), format!("{name} is borrowed by entry"));
            err.call(&take, &[name], "m").unwrap();
        }

        // Disjoint bytes still belong to one owner.
        let at = |base| Arg::Window { owner: "entry", base, length: 1 };
        let state = lookup.call(&caller, [at(0), at(1)], "result").unwrap();
        for key in [ResultKey::Ok, ResultKey::Err] {
            let arm = state.payload("result", key, "view").unwrap();
            assert_eq!(arm.call(&take, &["entry"], "m").unwrap_err(), "entry is borrowed by view");
        }
    }

    #[test]
    fn only_a_checked_constructor_can_justify_an_outcome() {
        let c = lookup_contract();
        let [ok, err] = LOOKUP_EXITS;
        ViewLookup::check(&c, [err, ok]).unwrap();
        assert!(ViewLookup::check(&c, [(ok.0, 1), err]).is_err());
        assert!(ViewLookup::check(&c, [ok, (None, 1)]).is_err());

        // No constructor evidence travels with a join of unmarked exits.
        let (a, b) = owner(&["a", "b"]).call(&c, &["a", "b"], "r").unwrap();
        let mut state = a.join(&b).unwrap().payload("r", ResultKey::Ok, "hit").unwrap();
        assert!(state.rename("b", "out").is_err());
    }

    #[test]
    fn matching_a_saved_result_does_not_restore_a_moved_binding() {
        let c = lookup_contract();
        let lookup = ViewLookup::check(&c, LOOKUP_EXITS).unwrap();
        let mut state = lookup.call(&owner(&["a", "b", "z"]), [Binding("a"), Binding("b")], "r").unwrap();
        state.rename("r", "saved").unwrap();
        state.rename("z", "moved").unwrap();
        assert!(state.rename("a", "out").is_err());
        assert!(state.rename("b", "out").is_err());
        assert!(state.payload("r", ResultKey::Ok, "hit").is_err());

        // A live view of the saved result prevents consuming it to get the payload.
        let hold = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (mut holding, _) = state.call(&hold, &["saved"], "loan").unwrap();
        assert!(holding.payload("saved", ResultKey::Ok, "hit").is_err());
        holding.release("loan").unwrap();

        let mut ok = holding.payload("saved", ResultKey::Ok, "hit").unwrap();
        assert!(ok.loans.iter().all(|l| l.when.is_none()));
        assert!(ok.live("z").is_err());
        ok.live("moved").unwrap();
        assert!(ok.payload("saved", ResultKey::Err, "miss").is_err());
        ok.rename("b", "out").unwrap();
        let err = holding.payload("saved", ResultKey::Err, "miss").unwrap();
        let joined = ok.join(&err).unwrap();
        assert!(joined.live("b").is_err());
        assert!(joined.live("z").is_err());
    }

    #[test]
    fn a_match_only_refines_loans_held_by_its_scrutinee() {
        let c = lookup_contract();
        let lookup = ViewLookup::check(&c, LOOKUP_EXITS).unwrap();
        let args = [Binding("a"), Binding("b")];
        let state = lookup.call(&owner(&["a", "b"]), args, "first").unwrap();
        let two = lookup.call(&state, args, "second").unwrap();
        assert_eq!(two.payload("first", ResultKey::Ok, "second").unwrap_err(), "second is already bound");
        let hit = two.payload("first", ResultKey::Ok, "hit").unwrap();
        let mut both = hit.payload("second", ResultKey::Ok, "again").unwrap();
        both.rename("b", "out").unwrap();
        let mut miss = hit.payload("second", ResultKey::Err, "miss").unwrap();
        assert_eq!(miss.rename("b", "out").unwrap_err(), "b is borrowed by miss");
        miss.release("miss").unwrap();
        miss.rename("b", "out").unwrap();

        let aliased = lookup.call(&owner(&["a"]), [Binding("a"); 2], "r").unwrap();
        for key in [ResultKey::Ok, ResultKey::Err] {
            let mut arm = aliased.payload("r", key, "view").unwrap();
            assert!(arm.rename("a", "out").is_err());
            arm.release("view").unwrap();
            arm.rename("a", "out").unwrap();
        }
    }

    #[test]
    fn a_closure_keeps_both_possible_sources_of_a_captured_result() {
        let c = lookup_contract();
        let lookup = ViewLookup::check(&c, LOOKUP_EXITS).unwrap();
        for usage in [Use::Copy, Use::Move] {
            let mut state = lookup.call(&owner(&["a", "b"]), [Binding("a"), Binding("b")], "r").unwrap();
            state.copyable.insert("r");
            state.capture("f", &[("r", usage)], contract(&[], &[]), borrow(Shared)).unwrap();
            assert!(state.loans.iter().filter(|l| l.holder == Holder::Binding("f")).all(|l| l.when.is_none()));
            if usage == Use::Copy {
                state = state.payload("r", ResultKey::Ok, "hit").unwrap();
            }
            assert!(state.rename("b", "out").is_err());
            state.release("f").unwrap();
            state.rename("b", "out").unwrap();
        }
    }

    #[test]
    fn a_view_with_one_or_two_possible_sources() {
        let consume = contract(&[Use::Move], &[]);
        let read = contract(&[borrow(Shared)], &[]);
        let either = contract(&[borrow(Shared), borrow(Shared)], &[(0, Shared), (1, Shared)]);
        let (mut caller, _) = owner(&["a", "b"]).call(&either, &["a", "b"], "view").unwrap();
        caller.call(&read, &["a"], "x").unwrap();
        for source in ["a", "b"] {
            assert_eq!(caller.call(&consume, &[source], "gone").unwrap_err(), format!("{source} is borrowed by view"));
        }
        caller.release("view").unwrap();
        caller.call(&consume, &["b"], "gone").unwrap();
        // A contract that names the first source leaves the second free at once.
        let first = contract(&[borrow(Shared), borrow(Shared)], &[(0, Shared)]);
        let (caller, _) = owner(&["a", "b"]).call(&first, &["a", "b"], "view").unwrap();
        caller.call(&consume, &["b"], "gone").unwrap();
        assert_eq!(caller.call(&consume, &["a"], "gone").unwrap_err(), "a is borrowed by view");
    }

    fn window(caller: &Caller, parent: &'static str, base: u64, length: u64,
              access: Access, view: &'static str) -> Result<Caller, String> {
        let lend = contract(&[borrow(access)], &[(0, access)]);
        let (next, _) = caller.apply(&lend, &[Arg::Window { owner: parent, base, length }], view)?;
        Ok(next)
    }

    fn within(owner: &'static str, length: u64) -> Arg {
        Arg::Window { owner, base: 0, length }
    }

    #[test]
    fn named_views_protect_their_own_ranges_and_their_parent() {
        let left = window(&owner(&["a"]), "a", 0, 4, Exclusive, "l").unwrap();
        assert!(window(&left, "a", 3, 4, Shared, "overlap").is_err());
        let both = window(&left, "a", 4, 4, Exclusive, "r").unwrap();

        let at = Use::Borrow(Shared, Extent::Bytes { start: 2, length: 3 });
        let mut either = contract(&[at, at, Use::Copy, Use::Copy], &[(0, Shared), (1, Shared)]);
        either.failure = either.success.clone();
        let (mut ok, err) = both.apply(&either, &[within("l", 4), within("r", 4), Number(1), Number(1)], "v").unwrap();
        assert_eq!(ok, err);
        let write = contract(&bytes(Exclusive), &[]);
        let put = |s: &Caller, arg, i| s.apply(&write, &[arg, Number(i), Number(1)], "w");
        let mut child = window(&ok, "v", 0, 1, Shared, "child").unwrap();
        assert!(child.release("v").is_err());
        assert!(child.release("l").is_err());
        assert!(child.release("r").is_err());
        for parent in ["l", "r"] {
            assert!(ok.release(parent).is_err());
            assert!(put(&ok, within(parent, 4), 1).is_err());
            put(&ok, within(parent, 4), 2).unwrap();
        }
        assert!(put(&ok, Binding("a"), 2).is_err());
        ok.release("v").unwrap();
        put(&ok, within("r", 4), 1).unwrap();
        ok.release("l").unwrap();
        put(&ok, Binding("a"), 2).unwrap();
        assert!(put(&ok, Binding("a"), 5).is_err());
        ok.release("r").unwrap();
        put(&ok, Binding("a"), 5).unwrap();
    }

    #[test]
    fn nested_views_keep_the_weaker_grant_and_local_bounds_after_a_move() {
        let mut state = window(&owner(&["a"]), "a", 4, 4, Exclusive, "v").unwrap();
        state.rename("v", "m").unwrap();
        assert!(window(&state, "m", 3, 2, Shared, "past").is_err());
        let mut nested = window(&state, "m", 1, 2, Shared, "child").unwrap();
        let write = contract(&bytes(Exclusive), &[]);
        let put = |s: &Caller, i| s.apply(&write, &[within("m", 4), Number(i), Number(1)], "w");
        assert!(nested.apply(&write, &[Binding("child"), Number(0), Number(1)], "w").is_err());
        assert!(state.apply(&write, &[within("m", 5), Number(0), Number(1)], "w").is_err());
        assert!(window(&nested, "child", 0, 1, Exclusive, "upgrade").is_err());
        assert!(window(&nested, "child", 3, 0, Shared, "past").is_err());
        let mut end = window(&nested, "child", 2, 0, Shared, "end").unwrap();
        assert!(end.release("child").is_err());
        assert!(end.release("m").is_err());
        assert!(put(&nested, 1).is_err());
        put(&nested, 3).unwrap();
        nested.release("child").unwrap();
        put(&nested, 1).unwrap();
    }

    #[test]
    fn a_returned_view_can_be_shorter_than_both_retained_intervals() {
        // A chooser protects a[1,5) and a[6,10). Its checked result has two bytes.
        let either = contract(&[borrow(Shared), borrow(Shared)], &[(0, Shared), (1, Shared)]);
        let at = |base| Arg::Window { owner: "a", base, length: 4 };
        let (parent, _) = owner(&["a"]).apply(&either, &[at(1), at(6)], "v").unwrap();
        let read = contract(&bytes(Shared), &[(0, Shared)]);
        let child = |i, n| parent.apply(&read, &[within("v", 2), Number(i), Number(n)], "child");
        assert!(child(2, 1).is_err());
        assert!(child(3, 0).is_err());
        let (mut end, _) = child(2, 0).unwrap();
        assert!(end.release("v").is_err());

        let (mut state, mut failed) = child(1, 1).unwrap();
        failed.release("v").unwrap();
        failed.release("a").unwrap();
        assert!(state.release("v").is_err());
        let write = contract(&bytes(Exclusive), &[]);
        let put = |s: &Caller, i| s.apply(&write, &[Binding("a"), Number(i), Number(1)], "w").is_ok();
        for i in 0..10 {
            assert_eq!(put(&state, i), i == 0 || i == 5);
        }
        state.release("child").unwrap();
        assert!(!put(&state, 9));
        state.release("v").unwrap();
        assert!(put(&state, 9));
    }

    #[test]
    fn a_pending_child_keeps_all_three_possible_sources_live() {
        let choose = contract(&[borrow(Shared), borrow(Shared)], &[(0, Shared), (1, Shared)]);
        let caller = owner(&["a", "b", "c"]);
        let (first, _) = caller.apply(&choose, &[within("a", 1), within("b", 1)], "ab").unwrap();
        let (second, _) = first.apply(&choose, &[within("ab", 1), within("c", 1)], "abc").unwrap();
        let mut read = contract(&[borrow(Shared)], &[(0, Shared)]);
        read.success.retains[0].until = Until::Completion;
        let (mut state, _) = second.apply(&read, &[within("abc", 1)], "ticket").unwrap();
        state.release("ticket").unwrap();
        assert!(state.join(&caller).is_err());
        assert!(state.rename("abc", "moved").is_err());
        for name in ["abc", "ab", "a", "b", "c"] {
            assert!(state.release(name).is_err());
        }
        state.executor_quiescent();
        for name in ["abc", "ab", "a", "b", "c"] {
            state.release(name).unwrap();
        }
    }

    #[test]
    fn byte_reborrows_check_every_possible_source() {
        let caller = owner(&["a", "b"]);
        let view = window(&caller, "a", 1, 2, Shared, "v").unwrap();
        let alternate = window(&caller, "b", 1, 2, Shared, "v").unwrap();
        let joined = view.join(&alternate).unwrap();
        window(&joined, "v", 0, 1, Shared, "sub").unwrap();
        for arg in [Binding("v"), Binding("b")] {
            let shared = within("v", 2);
            let mixed = contract(&[borrow(Shared), borrow(Exclusive)], &[]);
            assert!(joined.apply(&mixed, &[shared, arg], "w").is_err());
            let moved = contract(&[Use::Move, borrow(Shared)], &[]);
            assert!(joined.apply(&moved, &[arg, shared], "w").is_err());
        }
        let short = window(&caller, "b", 1, 1, Shared, "v").unwrap();
        let unequal = view.join(&short).unwrap();
        window(&unequal, "v", 0, 1, Shared, "fits").unwrap();
        assert!(window(&unequal, "v", 0, 2, Shared, "past").is_err());

        let left = window(&caller, "a", 1, 2, Exclusive, "x").unwrap();
        let right = window(&caller, "b", 1, 2, Exclusive, "x").unwrap();
        assert!(window(&left.join(&right).unwrap(), "x", 0, 1, Exclusive, "ambiguous").is_err());

        let lookup = lookup_contract();
        let choose = ViewLookup::check(&lookup, LOOKUP_EXITS).unwrap();
        let result = choose.call(&caller, [within("a", 2), within("b", 2)], "r").unwrap();
        assert!(window(&result, "r", 0, 1, Shared, "before").is_err());
        let hit = result.payload("r", ResultKey::Ok, "hit").unwrap();
        window(&hit, "hit", 0, 1, Shared, "after").unwrap();

        let mut request = contract(&[borrow(Shared)], &[(0, Shared)]);
        request.success.retains[0].until = Until::Completion;
        let (pending, _) = caller.apply(&request, &[within("a", 2)], "ticket").unwrap();
        assert!(window(&pending, "ticket", 0, 1, Shared, "early").is_err());

        // Evidence on one path cannot cover a different kind of loan on another.
        let (ticket, _) = caller.apply(&request, &[within("b", 2)], "v").unwrap();
        let (handle, _) = caller.call(&contract(&[borrow(Shared)], &[(0, Shared)]), &["b"], "v").unwrap();
        for other in [ticket, handle] {
            assert!(window(&view.join(&other).unwrap(), "v", 0, 1, Shared, "mixed").is_err());
        }
    }

    #[test]
    fn local_byte_checks_agree_with_positions_in_an_eight_byte_allocation() {
        let root = owner(&["a"]);
        let write = contract(&bytes(Exclusive), &[]);
        let put = |s: &Caller, arg, i| s.apply(&write, &[arg, Number(i), Number(1)], "w").is_ok();
        let intervals = |max: u64| (0..=max).flat_map(move |i| (i..=max).map(move |j| (i, j)));
        for (start, end) in intervals(8) {
            let len = end - start;
            for grant in [Shared, Exclusive] {
                let parent = window(&root, "a", start, len, grant, "v").unwrap();
                for (base, limit) in intervals(9) {
                    let absolute = start + base..start + limit;
                    for access in [Shared, Exclusive] {
                        let got = window(&parent, "v", base, limit - base, access, "child");
                        assert_eq!(got.is_ok(), absolute.end <= end && (access == Shared || grant == Exclusive));
                        let Ok(state) = got else { continue };
                        for i in 0..8 {
                            assert_eq!(put(&state, Binding("a"), i), !(start..end).contains(&i));
                            let allowed = grant == Exclusive && i < len && !absolute.contains(&(start + i));
                            assert_eq!(put(&state, within("v", len), i), allowed);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn one_offset_can_refer_to_two_different_bytes() {
        // Both parameters borrow [start, start+count) in their own coordinates.
        let at = Use::Borrow(Shared, Extent::Bytes { start: 2, length: 3 });
        let mut either = contract(&[at, at, Use::Copy, Use::Copy], &[(0, Shared), (1, Shared)]);
        either.failure = either.success.clone();
        let write = contract(&bytes(Exclusive), &[]);
        let a = |base| Arg::Window { owner: "a", base, length: 4 };
        let b = Arg::Window { owner: "b", base: 4, length: 4 };
        let caller = owner(&["a", "b"]);
        let pick = |other| {
            let (ok, err) = caller.apply(&either, &[a(0), other, Number(1), Number(1)], "v").unwrap();
            assert_eq!(ok, err);
            ok
        };
        let put = |state: &Caller, name, i| state.apply(&write, &[Binding(name), Number(i), Number(1)], "w");
        let apart = pick(b);
        put(&apart, "a", 5).unwrap();
        assert!(put(&apart, "a", 1).is_err());
        assert!(put(&apart, "b", 5).is_err());
        let mut same = pick(a(4));
        put(&same, "a", 3).unwrap();
        assert!(put(&same, "a", 5).is_err());
        same.release("v").unwrap();
        put(&same, "a", 5).unwrap();
    }

    #[test]
    fn overlapping_views_use_the_same_origin_during_and_after_the_call() {
        let a = |base| Arg::Window { owner: "a", base, length: 4 };
        let caller = owner(&["a"]);
        let mut keep = contract(&[borrow(Exclusive), borrow(Shared), Use::Copy, Use::Copy], &[]);
        keep.failure.retains.push(Loan { from: 0, access: Shared, until: Until::Release,
            narrowed: Some(Extent::Bytes { start: 2, length: 3 }) });
        let call = |x, y, i, n| caller.apply(&keep, &[x, y, Number(i), Number(n)], "v");
        assert!(call(a(4), a(7), 1, 1).is_err());
        let (ok, fail) = call(a(4), a(8), 1, 1).unwrap();
        let write = contract(&bytes(Exclusive), &[]);
        let put = |state: &Caller, i| state.apply(&write, &[Binding("a"), Number(i), Number(1)], "w");
        put(&ok, 5).unwrap();
        put(&fail, 1).unwrap();
        assert!(put(&fail, 5).is_err());
        put(&fail, 6).unwrap();
        assert!(call(a(4), a(8), 0, 8).is_err());
        let (_, empty) = call(a(4), a(8), 4, 0).unwrap();
        put(&empty, 7).unwrap();
        assert!(empty.call(&contract(&[Use::Move], &[]), &["a"], "m").is_err());
        assert!(call(a(4), a(8), 5, 0).is_err());
        assert!(call(a(u64::MAX), a(8), 0, 0).is_err());
    }

    #[test]
    fn symbolic_windows_need_containment_even_for_zero_bytes() {
        let mut caller = owner(&["a", "i", "n"]);
        caller.copyable.extend(["i", "n"]);
        let read = contract(&bytes(Shared), &[(0, Shared)]);
        let (i, n) = (Binding("i"), Binding("n"));
        let at = |base, length| Arg::Window { owner: "a", base, length };
        let get = |s: &Caller, length, count| s.apply(&read, &[at(3, length), i, count], "v");
        let mut checked = caller.clone();
        checked.fits.insert((i, n, Number(5)));
        get(&checked, 5, n).unwrap();
        get(&checked.join(&checked).unwrap(), 5, n).unwrap();
        assert!(checked.apply(&read, &[at(3, 5), n, i], "v").is_err());
        assert!(get(&checked, 4, n).is_err());
        assert!(get(&checked, 5, Number(0)).is_err());
        assert!(checked.apply(&read, &[at(u64::MAX, 5), i, n], "v").is_err());
        for joined in [caller.join(&checked), checked.join(&caller)] {
            assert!(get(&joined.unwrap(), 5, n).is_err());
        }

        checked.fits.insert((i, Number(0), Number(5)));
        let (mut empty, _) = get(&checked, 5, Number(0)).unwrap();
        empty.apply(&contract(&bytes(Exclusive), &[]), &[at(3, 5), Number(0), Number(5)], "w").unwrap();
        assert!(empty.release("a").is_err());
    }

    #[test]
    fn a_common_base_preserves_a_local_proof_but_different_bases_can_alias() {
        let mut caller = owner(&["a", "i", "j"]);
        caller.copyable.extend(["i", "j"]);
        let (i, j, one) = (Binding("i"), Binding("j"), Number(1));
        caller.fits.extend([(i, one, Number(5)), (j, one, Number(5))]);
        let at = |base| Arg::Window { owner: "a", base, length: 5 };
        let mut read = contract(&bytes(Shared), &[(0, Shared)]);
        read.failure = read.success.clone();
        let (mut held, failed) = caller.apply(&read, &[at(3), i, one], "v").unwrap();
        assert_eq!(held, failed);
        let write = contract(&bytes(Exclusive), &[]);
        let put = |s: &Caller, b| s.apply(&write, &[at(b), j, one], "w");
        assert!(put(&held, 3).is_err());
        // i = 4 and j = 2 satisfy these facts. 3 + i and 5 + j both designate byte 7.
        let apart = |x, y| pair(Range::Named(x, i, one), Range::Named(y, j, one));
        held.disjoint.insert(apart(0, 0));
        put(&held, 3).unwrap();
        assert!(put(&held, 5).is_err());
        held.disjoint.insert(apart(3, 6));
        put(&held, 6).unwrap();
        assert!(put(&held, 5).is_err());
        assert_eq!(apart(0, 0), apart(3, 3));
        let sub = Arg::Window { owner: "v", base: 0, length: 1 };
        assert!(window(&held, "v", 1, 1, Shared, "past").is_err());
        assert!(window(&held, "v", 0, 1, Exclusive, "upgrade").is_err());
        let (mut nested, _) = held.apply(&read, &[sub, Number(0), one], "child").unwrap();
        assert!(put(&nested, 5).is_err());
        put(&nested, 3).unwrap();
        assert!(nested.release("v").is_err());
        nested.release("child").unwrap();
        nested.release("v").unwrap();
        put(&nested, 5).unwrap();
    }

    #[test]
    fn a_symbolic_offset_does_not_hide_a_second_exclusive_source() {
        let mut caller = owner(&["a", "b", "i"]);
        caller.copyable.insert("i");
        let (i, one) = (Binding("i"), Number(1));
        caller.fits.insert((i, one, Number(5)));
        let lend = contract(&bytes(Exclusive), &[(0, Exclusive)]);
        let (left, _) = caller.apply(&lend, &[within("a", 5), i, one], "v").unwrap();
        let right = window(&caller, "b", 2, 1, Exclusive, "v").unwrap();
        window(&left, "v", 0, 1, Exclusive, "child").unwrap();
        let choice = left.join(&right).unwrap();
        window(&choice, "v", 0, 1, Shared, "child").unwrap();
        assert!(window(&choice, "v", 0, 1, Exclusive, "child").is_err());
    }

    #[test]
    fn a_child_needs_a_bound_for_each_possible_parent_count() {
        let mut caller = owner(&["a", "i", "n", "m"]);
        caller.copyable.extend(["i", "n", "m"]);
        let (i, n, m) = (Binding("i"), Binding("n"), Binding("m"));
        caller.fits.extend([(i, n, Number(5)), (i, m, Number(5))]);
        let read = contract(&bytes(Shared), &[(0, Shared)]);
        let lend = |count| caller.apply(&read, &[within("a", 5), i, count], "v").unwrap().0;
        let choice = lend(n).join(&lend(m)).unwrap();
        let child = |s: &Caller| window(s, "v", 1, 2, Shared, "child");
        assert!(child(&choice).is_err());
        window(&choice, "v", 0, 0, Shared, "empty").unwrap();
        assert!(window(&choice, "v", 1, 0, Shared, "past").is_err());
        let mut checked = choice.clone();
        for count in [n, m] {
            let bound = (Number(1), Number(2), count);
            let mut partial = choice.clone();
            partial.fits.insert(bound);
            assert!(child(&partial).is_err());
            checked.fits.insert(bound);
        }
        child(&checked).unwrap();
        assert!(window(&checked, "v", 2, 2, Shared, "past").is_err());
        assert!(child(&checked.join(&choice).unwrap()).is_err());
    }

    #[test]
    fn a_symbolic_result_keeps_its_base_on_failure() {
        let mut caller = owner(&["a", "i"]);
        caller.copyable.insert("i");
        let (i, one) = (Binding("i"), Number(1));
        let mut keep = contract(&[borrow(Exclusive), Use::Copy, Use::Copy], &[]);
        keep.failure.retains.push(Loan { from: 0, access: Shared, until: Until::Release,
            narrowed: Some(Extent::Bytes { start: 1, length: 2 }) });
        let args = [Arg::Window { owner: "a", base: 3, length: 5 }, i, one];
        assert!(caller.apply(&keep, &args, "v").is_err());
        caller.fits.insert((i, one, Number(5)));
        let (ok, mut fail) = caller.apply(&keep, &args, "v").unwrap();
        let put = |s: &Caller| s.apply(&contract(&bytes(Exclusive), &[]), &[Binding("a"), Number(2), one], "w");
        put(&ok).unwrap();
        fail.disjoint.insert(pair(Range::Named(0, i, one), Range::Known(2, 3)));
        assert!(put(&fail).is_err());
        fail.disjoint.insert(pair(Range::Named(3, i, one), Range::Known(2, 3)));
        put(&fail).unwrap();
    }

    #[test]
    fn a_window_only_borrows_its_live_owner() {
        let w = Arg::Window { owner: "a", base: 4, length: 4 };
        let write = contract(&bytes(Exclusive), &[]);
        let mut caller = owner(&["a", "i"]);
        caller.copyable.insert("i");
        let put = |state: &Caller, start| state.apply(&write, &[w, start, Number(1)], "w");
        put(&caller, Number(3)).unwrap();
        assert!(put(&caller, Number(4)).is_err());
        assert!(put(&caller, Binding("i")).is_err());
        assert!(caller.apply(&write, &[Binding("a"), w, Number(1)], "w").is_err());
        assert!(caller.apply(&contract(&[Use::Move], &[]), &[w], "m").is_err());
        let read = contract(&bytes(Shared), &[(0, Shared)]);
        let (lent, _) = caller.apply(&read, &[Binding("a"), Number(7), Number(1)], "v").unwrap();
        assert_eq!(put(&lent, Number(3)).unwrap_err(), "a is borrowed by v");
        put(&lent, Number(2)).unwrap();
        caller.rename("a", "b").unwrap();
        assert_eq!(put(&caller, Number(3)).unwrap_err(), "a was moved");
    }

    #[test]
    fn moves_copies_and_static_mentions() {
        let consume = contract(&[Use::Move], &[]);
        let (caller, _) = owner(&["h"]).call(&consume, &["h"], "r").unwrap();
        assert_eq!(caller.call(&consume, &["h"], "again").unwrap_err(), "h was moved");
        // A type-level mention of the moved handle costs no access.
        caller.call(&contract(&[Use::Static], &[]), &["h"], "stamp").unwrap();
        let both = contract(&[Use::Move, borrow(Shared)], &[]);
        assert_eq!(owner(&["h"]).call(&both, &["h", "h"], "r").unwrap_err(), "h was moved");
        let pair = contract(&[borrow(Exclusive), borrow(Shared)], &[]);
        assert_eq!(owner(&["h"]).call(&pair, &["h", "h"], "r").unwrap_err(), "h is borrowed by the call");
        let twice = contract(&[Use::Copy, Use::Copy], &[]);
        assert_eq!(owner(&["h"]).call(&twice, &["h", "h"], "r").unwrap_err(), "h is not copyable");
        let mut stamps = owner(&["s"]);
        stamps.copyable.insert("s");
        let (after, _) = stamps.call(&twice, &["s", "s"], "r").unwrap();
        after.call(&twice, &["s", "s"], "again").unwrap();
    }

    #[test]
    fn a_failed_reserve_leaves_the_buffer_with_its_caller() {
        let consume = contract(&[Use::Move], &[]);
        let mut reserve = contract(&[Use::Move], &[]);
        reserve.failure.keeps.push(0);
        well_formed(&reserve).unwrap();
        let (grown, failed) = owner(&["buffer"]).call(&reserve, &["buffer"], "result").unwrap();
        assert_eq!(grown.call(&consume, &["buffer"], "x").unwrap_err(), "buffer was moved");
        failed.call(&consume, &["buffer"], "x").unwrap();
    }

    fn bytes(access: Access) -> [Use; 3] {
        [Use::Borrow(access, Extent::Bytes { start: 1, length: 2 }), Use::Copy, Use::Copy]
    }

    #[test]
    fn a_binding_named_zero_can_be_borrowed_and_moved_once() {
        let take = contract(&[Use::Move], &[]);
        let view = contract(&[borrow(Shared)], &[(0, Shared)]);
        let (mut state, _) = owner(&["0"]).call(&view, &["0"], "v").unwrap();
        let write = contract(&[borrow(Exclusive)], &[]);
        assert_eq!(state.call(&write, &["0"], "write").unwrap_err(), "0 is borrowed by v");
        assert_eq!(state.call(&take, &["0"], "taken").unwrap_err(), "0 is borrowed by v");
        state.release("v").unwrap();
        let (after, _) = state.call(&take, &["0"], "taken").unwrap();
        assert_eq!(after.call(&take, &["0"], "again").unwrap_err(), "0 was moved");
        assert!(after.apply(&take, &[Number(0)], "number").is_err());
        let (after, _) = owner(&["+5"]).call(&take, &["+5"], "taken").unwrap();
        assert_eq!(after.live("+5").unwrap_err(), "+5 was moved");
    }

    #[test]
    fn the_name_of_a_count_does_not_prove_the_range_empty() {
        let mut caller = owner(&["buffer", "0"]);
        caller.copyable.insert("0");
        let view = contract(&bytes(Shared), &[(0, Shared)]);
        let write = contract(&bytes(Exclusive), &[]);
        let hold = |count| caller.apply(&view, &[Binding("buffer"), Number(0), count], "v").unwrap().0;
        let first = [Binding("buffer"), Number(0), Number(1)];
        assert_eq!(hold(Binding("0")).apply(&write, &first, "w").unwrap_err(), "buffer is borrowed by v");
        hold(Number(0)).apply(&write, &first, "w").unwrap();
    }

    #[test]
    fn a_view_of_some_bytes_leaves_the_others_writable() {
        let view = contract(&bytes(Shared), &[(0, Shared)]);
        let write = contract(&bytes(Exclusive), &[]);
        well_formed(&view).unwrap();
        let (mut caller, _) = owner(&["a"]).apply(&view, &[Binding("a"), Number(1), Number(1)], "v").unwrap();
        caller.apply(&write, &[Binding("a"), Number(5), Number(1)], "w").unwrap();
        caller.apply(&write, &[Binding("a"), Number(2), Number(3)], "w").unwrap();
        caller.apply(&write, &[Binding("a"), Number(1), Number(0)], "w").unwrap(); // an empty range shares no byte
        caller.apply(&view, &[Binding("a"), Number(0), Number(8)], "second").unwrap();
        for range in [[Binding("a"), Number(1), Number(1)], [Binding("a"), Number(0), Number(2)], [Binding("a"), Number(0), Number(8)]] {
            assert_eq!(caller.apply(&write, &range, "w").unwrap_err(), "a is borrowed by v");
        }
        // A whole-value write or a move conflicts whichever byte it finally touches.
        let whole = contract(&[borrow(Exclusive)], &[]);
        assert_eq!(caller.call(&whole, &["a"], "w").unwrap_err(), "a is borrowed by v");
        assert_eq!(caller.rename("a", "b").unwrap_err(), "a is borrowed by v");
        // A range known only by name conflicts until the caller proves it apart.
        caller.copyable.insert("n");
        assert_eq!(caller.apply(&write, &[Binding("a"), Binding("n"), Number(1)], "w").unwrap_err(), "a is borrowed by v");
        caller.release("v").unwrap();
        caller.apply(&write, &[Binding("a"), Number(1), Number(1)], "w").unwrap();
        let unbound = contract(&[Use::Borrow(Shared, Extent::Bytes { start: 1, length: 2 }), Use::Copy, Use::Static], &[]);
        assert!(well_formed(&unbound).unwrap_err().contains("byte range"));
    }

    #[test]
    fn zero_length_needs_no_disjointness_proof_for_its_start() {
        let view = contract(&bytes(Shared), &[(0, Shared)]);
        let write = contract(&bytes(Exclusive), &[]);
        let mut start = owner(&["a", "i", "n"]);
        start.copyable.extend(["i", "n"]);
        let last = Number(u64::MAX);
        start.apply(&view, &[Binding("a"), last, Number(0)], "end").unwrap();
        assert_eq!(start.apply(&view, &[Binding("a"), last, Number(1)], "end").unwrap_err(), "a byte range wraps");
        let (mut empty, _) = start.apply(&view, &[Binding("a"), Binding("i"), Number(0)], "v").unwrap();
        empty.apply(&write, &[Binding("a"), Number(0), Number(8)], "w").unwrap();
        empty.call(&write, &["a", "i", "n"], "w").unwrap();
        assert!(empty.call(&contract(&[borrow(Exclusive)], &[]), &["a"], "w").is_err());
        assert!(empty.rename("a", "b").is_err());
        assert_eq!(empty.release("a").unwrap_err(), "a is borrowed by v");
        empty.release("v").unwrap();
        empty.release("a").unwrap();

        for held in [[Binding("a"), Number(1), Number(1)], [Binding("a"), Binding("i"), Binding("n")]] {
            let (lent, _) = start.apply(&view, &held, "v").unwrap();
            lent.apply(&write, &[Binding("a"), Binding("i"), Number(0)], "w").unwrap();
            assert_eq!(lent.apply(&write, &[Binding("a"), Binding("i"), Number(1)], "w").unwrap_err(), "a is borrowed by v");
        }
    }

    #[test]
    fn a_pending_empty_loan_keeps_the_owner_live() {
        let mut begin = contract(&bytes(Exclusive), &[(0, Exclusive)]);
        begin.success.retains[0].until = Until::Completion;
        let mut start = owner(&["a", "i"]);
        start.copyable.insert("i");
        let (mut busy, _) = start.apply(&begin, &[Binding("a"), Binding("i"), Number(0)], "p").unwrap();
        busy.apply(&begin, &[Binding("a"), Binding("i"), Number(0)], "q").unwrap();
        busy.apply(&begin, &[Binding("a"), Number(1), Number(1)], "q").unwrap();
        busy.release("p").unwrap();
        assert_eq!(busy.release("a").unwrap_err(), "a is borrowed by a pending operation");
        busy.executor_quiescent();
        busy.release("a").unwrap();
    }

    #[test]
    fn retaining_the_whole_owner_cannot_widen_a_byte_borrow() {
        let mut c = contract(&bytes(Shared), &[(0, Shared)]);
        c.success.retains[0].narrowed = Some(Extent::Whole);
        let reason = "a byte borrow cannot retain the whole owner";
        assert_eq!(well_formed(&c), Err(reason));
        std::mem::swap(&mut c.success, &mut c.failure);
        assert_eq!(well_formed(&c), Err(reason));
        c.uses[0] = borrow(Shared);
        well_formed(&c).unwrap();
    }

    #[test]
    fn an_empty_view_still_needs_a_valid_position() {
        let mut part = contract(&[Use::Borrow(Shared, Extent::Bytes { start: 1, length: 2 }),
                                  Use::Copy, Use::Copy, Use::Copy, Use::Copy], &[]);
        part.success.retains.push(Loan { from: 0, access: Shared, until: Until::Release,
            narrowed: Some(Extent::Bytes { start: 3, length: 4 }) });
        let start = owner(&["a"]);
        for offset in [Number(2), Number(10)] {
            start.apply(&part, &[Binding("a"), Number(2), Number(8), offset, Number(0)], "view").unwrap();
        }
        for offset in [Number(1), Number(11)] {
            assert!(start.apply(&part, &[Binding("a"), Number(2), Number(8), offset, Number(0)], "view").is_err());
        }
    }

    #[test]
    fn a_result_keeps_a_prefix_of_the_bytes_it_borrowed() {
        // `fill buffer start capacity kept` writes up to `capacity` bytes and returns a view of `kept`.
        let narrowed = Some(Extent::Bytes { start: 1, length: 3 });
        let mut fill = contract(&[Use::Borrow(Exclusive, Extent::Bytes { start: 1, length: 2 }), Use::Copy, Use::Copy, Use::Copy], &[]);
        fill.success.retains.push(Loan { from: 0, access: Shared, until: Until::Release, narrowed });
        well_formed(&fill).unwrap();
        let write = contract(&bytes(Exclusive), &[]);
        let (mut caller, failed) = owner(&["a"]).apply(&fill, &[Binding("a"), Number(0), Number(8), Number(2)], "view").unwrap();
        caller.apply(&write, &[Binding("a"), Number(2), Number(6)], "w").unwrap();
        assert_eq!(caller.apply(&write, &[Binding("a"), Number(1), Number(1)], "w").unwrap_err(), "a is borrowed by view");
        failed.apply(&write, &[Binding("a"), Number(0), Number(8)], "w").unwrap();
        caller.release("view").unwrap();
        caller.apply(&write, &[Binding("a"), Number(0), Number(8)], "w").unwrap();
        // An empty result still has a position, but covers no byte.
        let outside = owner(&["a"]).apply(&fill, &[Binding("a"), Number(0), Number(8), Number(9)], "view").unwrap_err();
        assert_eq!(outside, "a result retains bytes the call did not borrow");
        let (empty, _) = owner(&["a"]).apply(&fill, &[Binding("a"), Number(0), Number(8), Number(0)], "view").unwrap();
        empty.apply(&write, &[Binding("a"), Number(0), Number(8)], "w").unwrap();
        let mut start = owner(&["a", "i", "k"]);
        start.copyable.extend(["i", "k"]);
        assert!(start.apply(&fill, &[Binding("a"), Binding("i"), Number(2), Number(3)], "v").is_err());
        let hold = contract(&bytes(Exclusive), &[(0, Exclusive)]);
        let (busy, _) = start.apply(&hold, &[Binding("a"), Number(1), Number(1)], "held").unwrap();
        for caller in [start, busy] {
            caller.apply(&fill, &[Binding("a"), Binding("i"), Number(0), Number(0)], "v").unwrap();
            for bad in [[Binding("a"), Binding("i"), Number(0), Number(8)], [Binding("a"), Number(3), Number(0), Binding("k")]] {
                assert_eq!(caller.apply(&fill, &bad, "v").unwrap_err(), "a result retains bytes the call did not borrow");
            }
        }
        fill.uses[3] = Use::Static;
        assert!(well_formed(&fill).unwrap_err().contains("byte range"));
    }

    #[test]
    fn a_started_write_holds_its_bytes_until_completion() {
        let mut start = contract(&bytes(Exclusive), &[]);
        start.success.retains.push(Loan { from: 0, access: Exclusive, until: Until::Completion, narrowed: None });
        let write = contract(&bytes(Exclusive), &[]);
        let (mut caller, failed) = owner(&["a"]).apply(&start, &[Binding("a"), Number(0), Number(4)], "pending").unwrap();
        // A start that fails retains nothing.
        failed.apply(&write, &[Binding("a"), Number(0), Number(4)], "w").unwrap();
        assert_eq!(caller.apply(&write, &[Binding("a"), Number(3), Number(1)], "w").unwrap_err(), "a is borrowed by pending");
        caller.apply(&write, &[Binding("a"), Number(4), Number(1)], "w").unwrap();
        // Dropping the handle leaves the loan with the executor.
        let mut dropped = caller.clone();
        dropped.release("pending").unwrap();
        assert_eq!(dropped.apply(&write, &[Binding("a"), Number(3), Number(1)], "w").unwrap_err(), "a is borrowed by a pending operation");
        assert!(dropped.complete("pending").is_err());
        dropped.executor_quiescent();
        dropped.apply(&write, &[Binding("a"), Number(3), Number(1)], "w").unwrap();
        caller.complete("pending").unwrap();
        caller.apply(&write, &[Binding("a"), Number(3), Number(1)], "w").unwrap();
    }

    #[test]
    fn contracts_a_producer_cannot_publish() {
        let range = Use::Borrow(Shared, Extent::Bytes { start: 1, length: 2 });
        assert!(!supports(range, borrow(Shared)));
        assert!(supports(borrow(Shared), range));
        assert!(supports(range, range));
        let cases = [
            (contract(&[Use::Move], &[(0, Shared)]), "does not borrow"),
            (contract(&[borrow(Shared)], &[(0, Exclusive)]), "more access"),
            (contract(&[borrow(Shared)], &[(1, Shared)]), "missing parameter"),
        ];
        for (c, message) in cases {
            assert!(well_formed(&c).unwrap_err().contains(message));
        }
        let mut keeps = contract(&[borrow(Shared)], &[]);
        keeps.failure.keeps.push(0);
        assert!(well_formed(&keeps).unwrap_err().contains("does not move"));
    }
}
