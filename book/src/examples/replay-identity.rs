//! Derive constructor types and check the independently requested theorem of UnitReplay.
use super::{Family, Header, Level, Reading, Term};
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
}

impl Binding {
    fn opaque(ty: Normal) -> Self {
        Self { ty, value: None }
    }
}

#[derive(Clone, Copy)]
enum Change<'a> {
    Lift(usize),
    Replace(&'a Normal),
}

struct Budget(u32);
impl Budget {
    fn step(&mut self) -> Result<()> {
        self.0 = self.0.checked_sub(1).ok_or(Incomplete)?;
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
            Term::ProfileUnit(_) => Err(Unsupported),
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

    fn binding(
        &mut self,
        ctx: &mut Vec<Binding>,
        domains: &[Term],
        result: &Term,
        body: Option<&Term>,
    ) -> Result<Binding> {
        if let Some((a, rest)) = domains.split_first() {
            let (_, domain) = self.formation(ctx, a)?;
            ctx.push(Binding::opaque(domain));
            let inner = self.binding(ctx, rest, result, body)?;
            let domain = ctx.pop().unwrap().ty;
            let ty = Pi(Box::new(domain), Box::new(inner.ty));
            let value = match inner.value {
                None => None,
                Some(v) => Some(Lam(
                    Box::new(self.change(&ty, 0, Change::Lift(0))?),
                    Box::new(v),
                )),
            };
            return Ok(Binding { ty, value });
        }
        let (_, ty) = self.formation(ctx, result)?;
        let Some(body) = body else {
            return Ok(Binding::opaque(ty));
        };
        let (actual, value) = self.infer(ctx, body)?;
        if actual != ty {
            return Err(IllTyped);
        }
        Ok(Binding {
            ty,
            value: Some(value),
        })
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

    // Remove header indices under the constructor's own binders. Nothing
    // may refer to a removed slot, even inside a function-valued field.
    fn lower(&self, depth: usize, count: usize) -> Result<Term> {
        Ok(match self {
            Var(i) if *i < depth => Term::Var(*i),
            Var(i) if *i < depth + count => return Err(EscapingIndex),
            Var(i) => Term::Var(i - count),
            U(i) => Term::U(i.clone()),
            App(f, a) => f.lower(depth, count)?.app(a.lower(depth, count)?),
            Pi(a, b) => Term::pi(a.lower(depth, count)?, b.lower(depth + 1, count)?),
            Lam(..) => return Err(Unsupported),
        })
    }
}

impl Budget {
    // Families precede definitions. With only opaque entries, their signatures
    // cannot reduce away a reference to an index before the scope check.
    fn derive(&mut self, families: &[Family]) -> Result<(Vec<Binding>, Vec<usize>)> {
        let mut ctx = Vec::new();
        let mut splits = Vec::new();
        for family in families {
            let h = &family.header;
            let Term::U(result_level) = &h.result else {
                return Err(IllTyped);
            };
            let kind = self.binding(&mut ctx, &h.domains, &h.result, None)?;
            let mut header = self.change(&kind.ty, 0, Change::Lift(1))?;
            ctx.push(kind);
            let base = ctx.len();
            while let Pi(a, b) = header {
                ctx.push(Binding::opaque(*a));
                header = *b;
            }
            let width = h.domains.len();
            let mut params = width;
            let mut signatures = Vec::new();
            for (_, ctor) in &family.constructors {
                for (i, field) in ctor.domains.iter().enumerate() {
                    let (level, ty) = self.formation(&mut ctx, field)?;
                    if &level > result_level {
                        return Err(IllTyped);
                    }
                    params = params.min(ty.prefix(width, i, true)?);
                    ctx.push(Binding::opaque(ty));
                }
                let (_, mut ty) = self.formation(&mut ctx, &ctor.result)?;
                params = params.min(ty.prefix(width, ctor.domains.len(), false)?);
                while ctx.len() > base + width {
                    ty = Pi(Box::new(ctx.pop().unwrap().ty), Box::new(ty));
                }
                signatures.push(ty);
            }

            // Check each callable with only the family in scope before installing siblings.
            let header = ctx.split_off(base);
            let mut siblings = Vec::new();
            for signature in signatures {
                let mut callable = signature.lower(0, width - params)?;
                for a in header[..params].iter().rev() {
                    callable = Term::pi(a.ty.lower(0, 0)?, callable);
                }
                let (_, ty) = self.formation(&mut ctx, &callable)?;
                let ty = self.change(&ty, 0, Change::Lift(siblings.len()))?;
                siblings.push(Binding::opaque(ty));
            }
            ctx.extend(siblings);
            splits.push(params);
        }
        Ok((ctx, splits))
    }
}

fn diagonal(head: usize, carrier: usize, x: impl Fn() -> Term) -> Term {
    Term::Var(head).app(Term::Var(carrier)).app(x()).app(x())
}

fn requested(unit: &Reading, endpoint: Endpoint) -> Result<Term> {
    use Term::Var as v;

    let [unary, same] = unit.families.as_slice() else {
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

// The caller supplies the claim in the scope after all family declarations.
pub(super) fn check_at(unit: &Reading, claim: &Term, allowance: u32) -> Result<()> {
    let mut budget = Budget(allowance);
    let (mut ctx, _) = budget.derive(&unit.families)?;
    let (_, expected) = budget.formation(&mut ctx, claim)?;
    for (h, value) in &unit.definitions {
        let entry = budget.binding(&mut ctx, &h.domains, &h.result, Some(value))?;
        ctx.push(entry);
    }
    let (actual, _) = budget.infer(&mut ctx, &unit.body)?;
    if actual != budget.change(&expected, 0, Change::Lift(unit.definitions.len()))? {
        return Err(WrongClaim);
    }
    Ok(())
}

const WORK_LIMIT: u32 = 1024;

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
        if e.message == super::LEVEL_LIMIT {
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
    Ok(format!("{unit}\n{claim}"))
}

// The hosted test compares every installed type with independently derived Agda terms.
#[cfg(not(any(identity_reader_library, identity_reader_no_std)))]
pub(super) fn declarations(input: &[u8]) -> Result<String> {
    let unit = read_bounded(input)?;
    let (ctx, splits) = match Budget(WORK_LIMIT).derive(&unit.families) {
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
    let mut context = String::from("nil");
    for entry in ctx {
        context = format!("(param {context} {})", entry.ty.lower(0, 0)?);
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
