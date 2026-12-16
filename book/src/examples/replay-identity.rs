//! Derive constructor types and check the independently requested theorem of UnitReplay.
use super::{Declaration, Definition, Header, Level, Reading, Selection, Term};
use alloc::{boxed::Box, format, string::String, vec::Vec};
use core::ffi::c_void;

#[derive(Clone, Copy)]
pub enum Endpoint {
    Zero,
    Successor,
}

#[derive(Debug, PartialEq)]
pub enum Failure {
    Unsupported,
    FixtureLimit,
    InvalidUtf8,
    Declarations,
    EscapingIndex,
    IllTyped,
    WrongClaim,
    Incomplete,
}

use Failure::*;
type Result<T> = core::result::Result<T, Failure>;

#[derive(PartialEq)]
enum Normal {
    U(Level),
    Var(usize),
    Pi(Box<Normal>, Box<Normal>),
    Lam(Box<Normal>, Box<Normal>),
    App(Box<Normal>, Box<Normal>),
}

use Normal::*;

struct Binding {
    ty: Normal,
    value: Option<Normal>,
    family: Option<(usize, Vec<String>)>,
}

impl Binding {
    fn opaque(ty: Normal) -> Self {
        Self {
            ty,
            value: None,
            family: None,
        }
    }
}

#[derive(Clone, Copy)]
enum Change<'a> {
    Lift(usize),
    Replace(&'a Normal),
}

pub(super) struct Budget {
    remaining: u32,
    at: core::ops::Range<usize>,
}
impl Budget {
    pub(super) fn new(remaining: u32) -> Self {
        Self {
            remaining,
            at: 0..0,
        }
    }

    pub(super) fn step(&mut self) -> Result<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Incomplete)?;
        Ok(())
    }

    // Substitution into an application can expose another beta redex.
    fn apply(&mut self, fun: Normal, arg: Normal) -> Result<Normal> {
        match fun {
            Lam(_, body) => self.change(&body, 0, Change::Replace(&arg)),
            _ => Ok(App(Box::new(fun), Box::new(arg))),
        }
    }

    fn change(&mut self, term: &Normal, depth: usize, op: Change<'_>) -> Result<Normal> {
        self.step()?;
        match term {
            U(i) => Ok(U(i.clone())),
            Var(i) if *i < depth => Ok(Var(*i)),
            Var(i) => match op {
                Change::Lift(n) => Ok(Var(i + n)),
                Change::Replace(v) if *i == depth => self.change(v, 0, Change::Lift(depth)),
                Change::Replace(_) => Ok(Var(i - 1)),
            },
            App(f, a) => {
                let fun = self.change(f, depth, op)?;
                let arg = self.change(a, depth, op)?;
                self.apply(fun, arg)
            }
            // A lambda stores its full product annotation outside its binder.
            Pi(a, b) | Lam(a, b) => {
                let x = Box::new(self.change(a, depth, op)?);
                let y = Box::new(self.change(b, depth + 1, op)?);
                Ok(if matches!(term, Pi(..)) {
                    Pi(x, y)
                } else {
                    Lam(x, y)
                })
            }
        }
    }

    fn formation(&mut self, ctx: &mut Vec<Binding>, term: &Term) -> Result<(Level, Normal)> {
        match self.infer(ctx, term)? {
            (U(i), ty) => Ok((i, ty)),
            _ => Err(IllTyped),
        }
    }

    // Infer a normal type and value together. Each binding lives just outside its own slot.
    fn infer(&mut self, ctx: &mut Vec<Binding>, term: &Term) -> Result<(Normal, Normal)> {
        self.step()?;
        match term {
            Term::U(i) => Ok((U(i.successor()), U(i.clone()))),
            Term::ProfileUnit(_) | Term::Row(_) | Term::Get(..) | Term::Literal(_) => {
                Err(Unsupported)
            }
            Term::Select(site) => self.select(ctx, site),
            Term::Var(i) => {
                let entry = ctx.iter().rev().nth(*i).ok_or(IllTyped)?;
                let lift = Change::Lift(i + 1);
                let ty = self.change(&entry.ty, 0, lift)?;
                let value = match &entry.value {
                    None => Var(*i),
                    Some(v) => self.change(v, 0, lift)?,
                };
                Ok((ty, value))
            }
            Term::Pi(a, b) => {
                let (i, domain) = self.formation(ctx, a)?;
                ctx.push(Binding::opaque(domain));
                let (j, result) = self.formation(ctx, b)?;
                let domain = ctx.pop().unwrap().ty;
                Ok((U(i.max(j)), Pi(Box::new(domain), Box::new(result))))
            }
            Term::Lam(h, body) => self.abstraction(ctx, &h.domains, &h.result, body),
            Term::App(f, a) => {
                let (Pi(domain, result), fun) = self.infer(ctx, f)? else {
                    return Err(IllTyped);
                };
                let (ty, arg) = self.infer(ctx, a)?;
                if ty != *domain {
                    return Err(IllTyped);
                }
                let ty = self.change(&result, 0, Change::Replace(&arg))?;
                Ok((ty, self.apply(fun, arg)?))
            }
        }
    }

    fn select(&mut self, ctx: &mut Vec<Binding>, site: &Selection) -> Result<(Normal, Normal)> {
        let enclosing = core::mem::replace(&mut self.at, site.span.clone());
        let (ty, mut receiver) = self.infer(ctx, &site.receiver)?;
        let mut head = &mut receiver;
        let mut supplied = 0;
        while let App(f, _) = head {
            supplied += 1;
            head = f;
        }
        let Var(i) = head else { return Err(IllTyped) };
        let (params, keys) = ctx
            .iter()
            .rev()
            .nth(*i)
            .and_then(|binding| binding.family.as_ref())
            .ok_or(IllTyped)?;
        if supplied > *params {
            return Err(IllTyped);
        }
        let offset = keys
            .iter()
            .position(|key| *key == site.key)
            .ok_or(IllTyped)?;
        // The first constructor immediately follows the checked family.
        *i = i.checked_sub(offset + 1).ok_or(IllTyped)?;
        let call = self.quote(&receiver)?;
        let checked = self.infer(ctx, &call)?;
        let annotation = self.quote(&ty)?;
        let body = call.shift(0, Shift::Add(1), self)?;
        let _ = site.expansion.set((annotation, body));
        self.at = enclosing;
        Ok(checked)
    }

    fn quote(&mut self, value: &Normal) -> Result<Term> {
        self.step()?;
        Ok(match value {
            Var(i) => Term::Var(*i),
            U(i) => Term::U(i.clone()),
            App(f, x) => self.quote(f)?.app(self.quote(x)?),
            Pi(a, b) => Term::pi(self.quote(a)?, self.quote(b)?),
            Lam(ty, body) => {
                let Pi(domain, result) = &**ty else {
                    return Err(IllTyped);
                };
                let header = Header {
                    domains: alloc::vec![self.quote(domain)?],
                    result: self.quote(result)?,
                };
                Term::Lam(Box::new(header), Box::new(self.quote(body)?))
            }
        })
    }

    fn abstraction(
        &mut self,
        ctx: &mut Vec<Binding>,
        domains: &[Term],
        result: &Term,
        body: &Term,
    ) -> Result<(Normal, Normal)> {
        if let Some((a, rest)) = domains.split_first() {
            let (_, domain) = self.formation(ctx, a)?;
            ctx.push(Binding::opaque(domain));
            let (inner, value) = self.abstraction(ctx, rest, result, body)?;
            let domain = ctx.pop().unwrap().ty;
            let ty = Pi(Box::new(domain), Box::new(inner));
            let annotation = self.change(&ty, 0, Change::Lift(0))?;
            return Ok((ty, Lam(Box::new(annotation), Box::new(value))));
        }
        let (_, ty) = self.formation(ctx, result)?;
        let (actual, value) = self.infer(ctx, body)?;
        if actual != ty {
            return Err(IllTyped);
        }
        Ok((ty, value))
    }
}

impl Normal {
    fn uses(&self, slot: usize) -> bool {
        match self {
            U(_) => false,
            Var(i) => *i == slot,
            App(f, a) => f.uses(slot) || a.uses(slot),
            Pi(a, b) | Lam(a, b) => a.uses(slot) || b.uses(slot + 1),
        }
    }

    // The family head is outside the header variables and the local fields.
    fn prefix(&self, width: usize, mut locals: usize, field: bool) -> Result<usize> {
        let mut t = self;
        if field {
            if !t.uses(locals + width) {
                return Ok(width);
            }
            while let Pi(a, b) = t {
                if a.uses(locals + width) {
                    return Err(IllTyped);
                }
                locals += 1;
                t = b;
            }
        }
        let head = locals + width;
        let mut agreed = width;
        // Peel from the right. The leftmost differing argument ends the prefix.
        for i in (0..width).rev() {
            let App(f, a) = t else { return Err(IllTyped) };
            if a.uses(head) {
                return Err(IllTyped);
            }
            if **a != Var(head - 1 - i) {
                agreed = i;
            }
            t = f;
        }
        if *t != Var(head) {
            return Err(IllTyped);
        }
        Ok(agreed)
    }
}

// Move the original syntax. Reduction may discard a reference to an index.
#[derive(Clone, Copy)]
pub(super) enum Shift<'a> {
    Add(usize),
    Remove(usize),
    // A field initializer may refer to earlier fields in the same literal.
    Fields(&'a [&'a [super::Field]], usize),
}

impl Term {
    pub(super) fn shift(&self, depth: usize, by: Shift<'_>, budget: &mut Budget) -> Result<Term> {
        budget.step()?;
        let (remove, add) = match by {
            Shift::Add(n) => (0, n),
            Shift::Remove(n) => (n, 0),
            Shift::Fields(frames, n) => (frames.iter().map(|s| s.len() - 1).sum(), n),
        };
        let mut here = |t: &Term| t.shift(depth, by, budget);
        Ok(match self {
            Self::Var(i) if *i < depth => Self::Var(*i),
            Self::Var(i) if *i < depth + remove => {
                let Shift::Fields(frames, _) = by else {
                    return Err(EscapingIndex);
                };
                let mut receiver = Self::Var(depth + add - 1);
                let mut pos = depth + remove - 1 - i;
                for fields in frames {
                    budget.step()?;
                    let selected = fields.len() - 1;
                    receiver = Self::Get(fields[pos.min(selected)].0, Box::new(receiver));
                    if pos < selected {
                        break;
                    }
                    pos -= selected;
                }
                receiver
            }
            Self::Var(i) => Self::Var(i - remove + add),
            Self::U(i) => Self::U(i.clone()),
            Self::ProfileUnit(n) if !matches!(by, Shift::Remove(1..)) => {
                Self::ProfileUnit(n - remove + add)
            }
            Self::ProfileUnit(_) => return Err(Unsupported),
            Self::Get(k, r) => Self::Get(*k, Box::new(here(r)?)),
            Self::Row(fields) | Self::Literal(fields) => {
                let mut moved = Vec::new();
                for (i, (k, ty)) in fields.iter().enumerate() {
                    moved.push((*k, alloc::rc::Rc::new(ty.shift(depth + i, by, budget)?)));
                }
                match self {
                    Self::Literal(_) => Self::Literal(moved),
                    _ => Self::Row(moved),
                }
            }
            Self::App(f, a) => here(f)?.app(here(a)?),
            Self::Select(site) => Self::Select(alloc::rc::Rc::new(Selection {
                receiver: here(&site.receiver)?,
                key: site.key.clone(),
                span: site.span.clone(),
                expansion: Default::default(),
            })),
            Self::Pi(a, b) => Self::pi(here(a)?, b.shift(depth + 1, by, budget)?),
            Self::Lam(h, body) => Self::Lam(
                Box::new(h.shift(depth, by, budget)?),
                Box::new(body.shift(depth + h.domains.len(), by, budget)?),
            ),
        })
    }
}

impl Header {
    fn shift(&self, depth: usize, by: Shift<'_>, budget: &mut Budget) -> Result<Self> {
        let mut domains = Vec::new();
        for (i, a) in self.domains.iter().enumerate() {
            domains.push(a.shift(depth + i, by, budget)?);
        }
        let result = self.result.shift(depth + domains.len(), by, budget)?;
        Ok(Self { domains, result })
    }

    fn callable(&self, params: usize, ctor: &Header, budget: &mut Budget) -> Result<Term> {
        let mut ty = ctor
            .shift(0, Shift::Remove(self.domains.len() - params), budget)?
            .signature();
        for (i, a) in self.domains[..params].iter().enumerate().rev() {
            ty = Term::pi(a.shift(i, Shift::Add(1), budget)?, ty);
        }
        Ok(ty)
    }
}

impl Budget {
    fn define(&mut self, ctx: &mut Vec<Binding>, definition: &Definition) -> Result<()> {
        let (ty, value) = match definition {
            Definition::Given(h, body) => self.abstraction(ctx, &h.domains, &h.result, body)?,
            Definition::Packed(..) => return Err(Unsupported),
            Definition::Inferred(annotation, body) => {
                let (ty, value) = self.infer(ctx, body)?;
                let _ = annotation.set(self.quote(&ty)?);
                (ty, value)
            }
        };
        ctx.push(Binding {
            ty,
            value: Some(value),
            family: None,
        });
        Ok(())
    }

    fn derive(
        &mut self,
        unit: &Reading,
        through: Option<usize>,
        mut installed: impl FnMut(&str, &dyn core::fmt::Display) -> Result<()>,
    ) -> core::result::Result<(Vec<Binding>, Vec<usize>), InstallError> {
        let mut ctx = Vec::new();
        let mut splits = Vec::new();
        for (i, entry) in unit.declarations.iter().enumerate() {
            self.at = unit.spans[i].clone();
            let family = match entry {
                Declaration::Define(d) => {
                    self.define(&mut ctx, d)?;
                    installed("local", d)?;
                    continue;
                }
                Declaration::Family(family) => family,
            };
            let h = &family.header;
            let signature = h.clone().signature();
            let (_, kind) = self.formation(&mut ctx, &signature)?;
            let mut header = self.change(&kind, 0, Change::Lift(1))?;
            ctx.push(Binding::opaque(kind));
            let base = ctx.len();
            let width = h.domains.len();
            for _ in 0..width {
                let Pi(a, b) = header else {
                    return Err(IllTyped.into());
                };
                ctx.push(Binding::opaque(*a));
                header = *b;
            }
            let U(result_level) = header else {
                return Err(IllTyped.into());
            };
            let mut params = width;
            for (_, ctor) in &family.constructors {
                for (i, field) in ctor.domains.iter().enumerate() {
                    let (level, ty) = self.formation(&mut ctx, field)?;
                    if level > result_level {
                        return Err(IllTyped.into());
                    }
                    params = params.min(ty.prefix(width, i, true)?);
                    ctx.push(Binding::opaque(ty));
                }
                let (_, ty) = self.formation(&mut ctx, &ctor.result)?;
                params = params.min(ty.prefix(width, ctor.domains.len(), false)?);
                ctx.truncate(base + width);
            }

            let ordinal = splits.len();
            if let Some(q) = unit
                .qualifications
                .iter()
                .find(|q| q.family == ordinal && q.supplied > params)
            {
                return Err(InstallError::Receiver(q.key.clone()));
            }
            installed("param", &signature)?;

            // Derive in the scope of self, then shift past earlier constructors.
            ctx.truncate(base);
            for (i, (_, ctor)) in family.constructors.iter().enumerate() {
                let mut callable = h.callable(params, ctor, self)?;
                if i != 0 {
                    callable = callable.shift(0, Shift::Add(i), self)?;
                }
                let (_, ty) = self.formation(&mut ctx, &callable)?;
                ctx.push(Binding::opaque(ty));
                installed("param", &callable)?;
            }
            if unit.needs_inference {
                let keys = family.constructors.iter().map(|(k, _)| k.clone()).collect();
                ctx[base - 1].family = Some((params, keys));
            }
            splits.push(params);
            if through == Some(ordinal) {
                break;
            }
        }
        Ok((ctx, splits))
    }
}

enum InstallError {
    Declaration(Failure),
    Receiver(core::ops::Range<usize>),
}

impl From<Failure> for InstallError {
    fn from(reason: Failure) -> Self {
        Self::Declaration(reason)
    }
}

impl Term {
    fn computes_receiver(&self) -> bool {
        match self {
            Self::Select(_) => true,
            Self::Pi(a, b) | Self::App(a, b) => a.computes_receiver() || b.computes_receiver(),
            Self::Lam(h, v) => h.computes_receiver() || v.computes_receiver(),
            _ => false,
        }
    }
}

impl Header {
    fn computes_receiver(&self) -> bool {
        self.domains.iter().any(Term::computes_receiver) || self.result.computes_receiver()
    }
}

impl Reading {
    // Resolve inferred types and check the parameter boundary before printing.
    pub(super) fn resolve(&self) -> super::Checked<()> {
        let mut budget = Budget::new(WORK_LIMIT);
        let through = if self.needs_inference {
            None
        } else if let Some(last) = self.qualifications.iter().map(|q| q.family).max() {
            Some(last)
        } else {
            return Ok(());
        };
        let checked = budget
            .derive(self, through, |_, _| Ok(()))
            .and_then(|(mut ctx, _)| {
                self.resolve_tail(&mut budget, &mut ctx)?;
                Ok(())
            });
        match checked {
            Ok(_) => Ok(()),
            Err(InstallError::Receiver(range)) => Err(super::Diagnostic {
                range,
                message: "constructor receiver supplies an index or too many arguments".into(),
            }),
            Err(InstallError::Declaration(reason)) => Err(super::Diagnostic {
                range: budget.at,
                message: match reason {
                    Incomplete => "type inference exceeded the fixture work limit".into(),
                    _ => format!("cannot check this term while resolving the unit ({reason:?})"),
                },
            }),
        }
    }

    fn resolve_tail(&self, budget: &mut Budget, ctx: &mut Vec<Binding>) -> Result<()> {
        if !self.needs_inference {
            return Ok(());
        }
        // Check through the last inferred binding or computed selection.
        let body = self.body.computes_receiver();
        let needed = if body {
            self.definitions.len()
        } else {
            self.definitions
                .iter()
                .rposition(|d| match d {
                    Definition::Given(h, v) => h.computes_receiver() || v.computes_receiver(),
                    Definition::Inferred(..) | Definition::Packed(..) => true,
                })
                .map_or(0, |i| i + 1)
        };
        let spans = &self.spans[self.declarations.len()..];
        for (i, d) in self.definitions[..needed].iter().enumerate() {
            budget.at = spans[i].clone();
            budget.define(ctx, d)?;
        }
        if body {
            budget.at = spans[needed].clone();
            budget.infer(ctx, &self.body)?;
        }
        Ok(())
    }

    fn install(
        &self,
        budget: &mut Budget,
        installed: impl FnMut(&str, &dyn core::fmt::Display) -> Result<()>,
    ) -> Result<(Vec<Binding>, Vec<usize>)> {
        budget
            .derive(self, None, installed)
            .map_err(|error| match error {
                InstallError::Receiver(_) => IllTyped,
                InstallError::Declaration(reason) => reason,
            })
    }
}

fn diagonal(head: usize, carrier: usize, x: impl Fn() -> Term) -> Term {
    Term::Var(head).app(Term::Var(carrier)).app(x()).app(x())
}

fn requested(unit: &Reading, endpoint: Endpoint) -> Result<Term> {
    use Term::Var as v;

    let [Declaration::Family(unary), Declaration::Family(same)] = unit.declarations.as_slice()
    else {
        return Err(Declarations);
    };
    let [first, second] = unary.constructors.as_slice() else {
        return Err(Declarations);
    };
    let (zero, next, z, n) = match (first.0.as_str(), second.0.as_str()) {
        ("Zero", "Next") => (&first.1, &second.1, 3, 2),
        ("Next", "Zero") => (&second.1, &first.1, 2, 3),
        _ => return Err(Declarations),
    };
    let [refl] = same.constructors.as_slice() else {
        return Err(Declarations);
    };
    let small = || Term::U(Level::default());
    if unary.header != Header::plain(small())
        || *zero != Header::plain(v(0))
        || next.domains != [v(0)]
        || next.result != v(1)
        || same.header.domains != [small(), v(0), v(1)]
        || same.header.result != small()
        || refl.0 != "Refl"
        || refl.1 != Header::plain(diagonal(3, 2, || v(1)))
    {
        return Err(Declarations);
    }

    Ok(diagonal(1, 4, || match endpoint {
        Endpoint::Zero => v(z),
        Endpoint::Successor => v(n).app(v(z)),
    }))
}

// The claim sees everything through the last family, before the trailing lets.
pub(super) fn check_at(unit: &Reading, claim: &Term, allowance: u32) -> Result<()> {
    let mut budget = Budget::new(allowance);
    let (mut ctx, _) = unit.install(&mut budget, |_, _| Ok(()))?;
    let (_, expected) = budget.formation(&mut ctx, claim)?;
    for d in &unit.definitions {
        budget.define(&mut ctx, d)?;
    }
    let (actual, _) = budget.infer(&mut ctx, &unit.body)?;
    if actual != budget.change(&expected, 0, Change::Lift(unit.definitions.len()))? {
        return Err(WrongClaim);
    }
    Ok(())
}

pub(super) const WORK_LIMIT: u32 = 1024;

fn read_bounded(input: &[u8]) -> Result<Reading> {
    let text = core::str::from_utf8(input).map_err(|_| InvalidUtf8)?;
    if input.len() > 512 {
        return Err(FixtureLimit);
    }
    let mut names = Vec::new();
    let stream = super::proof_tokens(text, &mut names).map_err(|_| Unsupported)?;
    if stream.len() > 160 {
        return Err(FixtureLimit);
    }
    super::parse_tokens(&stream, input.len()).map_err(|e| {
        if matches!(e.message.as_str(), super::LEVEL_LIMIT | super::COPY_LIMIT) {
            FixtureLimit
        } else {
            Unsupported
        }
    })
}

/// Return the complete reading and its checked type, separated by a newline.
/// The source and work ceilings also bound recursion in this small Wasm host.
pub fn check(input: &[u8], endpoint: Endpoint, allowance: u32) -> Result<String> {
    let unit = read_bounded(input)?;
    let claim = requested(&unit, endpoint)?;
    match check_at(&unit, &claim, allowance.min(WORK_LIMIT)) {
        Err(Incomplete) if allowance >= WORK_LIMIT => return Err(FixtureLimit),
        result => result?,
    };
    use core::fmt::Write;
    let mut pair = String::new();
    write!(pair, "{unit}\n{claim}").map_err(|_| Unsupported)?;
    Ok(pair)
}

// The hosted test compares every installed type with independently derived Agda terms.
#[cfg(not(any(identity_reader_library, identity_reader_no_std)))]
pub(super) fn declarations(input: &[u8]) -> Result<String> {
    let unit = read_bounded(input)?;
    let mut context = String::from("nil");
    let mut budget = Budget::new(WORK_LIMIT);
    let installed = unit.install(&mut budget, |op, entry| {
        use core::fmt::Write;
        context.insert_str(0, &format!("({op} "));
        write!(context, " {entry})").map_err(|_| Unsupported)
    });
    let splits = match installed.and_then(|(mut ctx, splits)| {
        unit.resolve_tail(&mut budget, &mut ctx)?;
        Ok(splits)
    }) {
        Err(IllTyped) => return Ok("invalid".into()),
        Err(EscapingIndex) => return Ok("unavailable".into()),
        Err(Incomplete) => return Err(FixtureLimit),
        other => other?,
    };
    let mut params = String::new();
    for n in splits {
        use core::fmt::Write;
        write!(params, "{n} ∷ ").unwrap();
    }
    Ok(format!("ready (installed ({params}[]) {context})"))
}

impl Failure {
    pub fn status(&self) -> i32 {
        match self {
            Unsupported | FixtureLimit => 5,
            Incomplete => 2,
            _ => 1,
        }
    }
}

/// Deliver the checked pair or a diagnostic to the receiver exactly once.
///
/// # Safety
/// For nonzero len, lend len immutable initialized bytes in a single allocation
/// within Rust's slice size limit. The receiver must copy any bytes it needs
/// before returning normally and accept the supplied context.
#[no_mangle]
pub unsafe extern "C" fn fixture_check_identity(
    input: *const u8,
    len: usize,
    endpoint: u32,
    allowance: u32,
    context: *mut c_void,
    receive: unsafe extern "C" fn(*mut c_void, *const u8, usize),
) -> i32 {
    let source = if len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(input, len) }
    };
    let result = match endpoint {
        0 => check(source, Endpoint::Zero, allowance),
        1 => check(source, Endpoint::Successor, allowance),
        _ => Err(Unsupported),
    };
    let (status, bytes) = match result {
        Ok(output) => (0, output),
        Err(reason) => (reason.status(), format!("{reason:?}")),
    };
    unsafe { receive(context, bytes.as_ptr(), bytes.len()) };
    status
}
