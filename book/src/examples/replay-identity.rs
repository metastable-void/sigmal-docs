//! Check the two declarations and the independently requested theorem of UnitReplay.
use super::{Header, Reading, Term};
use alloc::{boxed::Box, format, string::String, vec, vec::Vec};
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
    IllTyped,
    WrongClaim,
    Incomplete,
}

use Failure::*;
type Result<T> = core::result::Result<T, Failure>;

#[derive(PartialEq)]
enum Normal {
    U(u8),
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
            U(i) => Ok(U(*i)),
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

    fn formation(&mut self, ctx: &mut Vec<Binding>, term: &Term) -> Result<(u8, Normal)> {
        match self.infer(ctx, term)? {
            (U(i), ty) => Ok((i, ty)),
            _ => Err(IllTyped),
        }
    }

    // Infer a normal type and value together. Each binding lives just outside its own slot.
    fn infer(&mut self, ctx: &mut Vec<Binding>, term: &Term) -> Result<(Normal, Normal)> {
        self.step()?;
        match term {
            Term::U => Ok((U(1), U(0))),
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

fn diagonal(head: usize, carrier: usize, x: impl Fn() -> Term) -> Term {
    Term::Var(head).app(Term::Var(carrier)).app(x()).app(x())
}

fn replay(unit: &Reading, endpoint: Endpoint, mut budget: Budget) -> Result<Term> {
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
    if unary.header != Header::plain(Term::U)
        || *zero != Header::plain(v(0))
        || next.domains != [v(0)]
        || next.result != v(1)
        || same.header.domains != [Term::U, v(0), v(1)]
        || same.header.result != Term::U
        || refl.0 != "Refl"
        || refl.1 != Header::plain(diagonal(3, 2, || v(1)))
    {
        return Err(Declarations);
    }

    let mut ctx = vec![Binding::opaque(U(0))];
    // Both constructor signatures see Unary alone. Weaken the second under the first.
    let a = budget.binding(&mut ctx, &first.1.domains, &first.1.result, None)?;
    let b = budget.binding(&mut ctx, &second.1.domains, &second.1.result, None)?;
    ctx.push(a);
    ctx.push(Binding::opaque(budget.change(&b.ty, 0, Change::Lift(1))?));
    let family = budget.binding(&mut ctx, &same.header.domains, &same.header.result, None)?;
    ctx.push(family);
    // The pinned Refl has no y binder in its callable signature.
    let ctor = budget.binding(
        &mut ctx,
        &same.header.domains[..2],
        &diagonal(2, 1, || v(0)),
        None,
    )?;
    ctx.push(ctor);
    let claim = diagonal(1, 4, || match endpoint {
        Endpoint::Zero => v(z),
        Endpoint::Successor => v(n).app(v(z)),
    });
    let (_, expected) = budget.formation(&mut ctx, &claim)?;
    for (h, value) in &unit.definitions {
        let entry = budget.binding(&mut ctx, &h.domains, &h.result, Some(value))?;
        ctx.push(entry);
    }
    let (actual, _) = budget.infer(&mut ctx, &unit.body)?;
    if actual != budget.change(&expected, 0, Change::Lift(unit.definitions.len()))? {
        return Err(WrongClaim);
    }
    Ok(claim)
}

/// Return the complete reading and its checked type, separated by a newline.
/// The source and work ceilings also bound recursion in this small Wasm host.
pub fn check(input: &[u8], endpoint: Endpoint, allowance: u32) -> Result<String> {
    const WORK_LIMIT: u32 = 1024;
    let text = core::str::from_utf8(input).map_err(|_| InvalidUtf8)?;
    if input.len() > 512 {
        return Err(FixtureLimit);
    }
    let stream =
        super::reader_tokens::scan(text, |_, _| {}, |_, _| Ok(None)).map_err(|_| Unsupported)?;
    if stream.len() > 160 {
        return Err(FixtureLimit);
    }
    let unit = super::parse_tokens(&stream, input.len()).map_err(|_| Unsupported)?;
    let claim = match replay(&unit, endpoint, Budget(allowance.min(WORK_LIMIT))) {
        Err(Incomplete) if allowance >= WORK_LIMIT => return Err(FixtureLimit),
        result => result?,
    };
    Ok(format!("{unit}\n{claim}"))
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
