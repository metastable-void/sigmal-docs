// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use core::{cell::RefCell, ops::Range};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Transfer,
    Inspect,
    Share,
}

// DECISION(2026-12-21): Track holders by binder and calls by declaration. Why: reduction can erase a move or equate functions with different contracts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Holder(usize),
    External(Id),
    Field(Id),
    Ambiguous,
}

type Facts = BTreeMap<usize, Fact>;

#[derive(Clone, Default)]
pub(super) struct Trace {
    holders: BTreeMap<Symbol, usize>,
    facts: Rc<RefCell<Facts>>,
}

impl Trace {
    pub(super) fn bind(&mut self, symbol: &Symbol, key: &Key) {
        self.holders.insert(symbol.clone(), key.span.start);
    }

    pub(super) fn selected(&self, hole: &Range<usize>, registration: &Range<usize>) {
        self.note(hole.start, Fact::Holder(registration.start));
    }

    fn note(&self, at: usize, fact: Fact) {
        let mut facts = self.facts.borrow_mut();
        let old = facts.entry(at).or_insert(fact);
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
            Form::Project(base, key) => {
                // A projection can name a callee only along a chain of external names.
                // A block or call in the receiver can itself move a grant.
                let external = match &base.kind {
                    Form::Root(k) | Form::Var(k) | Form::Project(_, k) => matches!(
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
    parameter: usize,
    expr: &'a Expr,
    facts: Rc<RefCell<Facts>>,
}

impl<'a> Body<'a> {
    pub(super) fn record(env: &mut Env, param: &Key, expr: &'a Expr) -> Self {
        let trace = Trace::default();
        let facts = trace.facts.clone();
        env.usage = Some(alloc::boxed::Box::new(trace));
        Self {
            parameter: param.span.start,
            expr,
            facts,
        }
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
        let (head, args) = self.kernel.spine(item.value)?;
        if !matches!(self.kernel.get(head), Node::Constructor(_, _)) {
            return Err(Diagnostic::unsupported(
                "ownership needs a concrete Publish value",
            ));
        }
        if !matches!(&args[..], [.., f, _, _, _, _] if *f == subject) {
            return Err(Diagnostic::new(
                0..0,
                "contract names a different function declaration",
            ));
        }
        let mode = self.contract_mode(lib, ty, subject, item.value)?;
        if let Some(prior) = self.contracts.get(&subject) {
            if *prior != mode {
                return Err(Diagnostic::new(
                    0..0,
                    "contract conflicts with the published contract",
                ));
            }
            return Ok(());
        }
        let body = bodies.get(&subject).ok_or_else(|| {
            Diagnostic::unsupported("publish a named unary function in its defining block")
        })?;
        let mut usage = Usage {
            contracts: &self.contracts,
            facts: &body.facts.borrow(),
            slots: BTreeMap::new(),
            borrowed: false,
            kernel: self.kernel,
        };
        usage.slots.insert(body.parameter, mode.input());
        let result = usage.eval(body.expr, false, 0)?;
        if result != mode.result() {
            return Err(Diagnostic::new(
                body.expr.span.clone(),
                "result does not provide the promised ownership",
            ));
        }
        self.contracts.insert(subject, mode);
        Ok(())
    }

    fn contract_mode(&mut self, lib: Item, ty: Id, subject: Id, value: Id) -> Result<Mode> {
        let Node::Pi {
            var,
            domain,
            result,
        } = *self.kernel.get(ty)
        else {
            return Err(Diagnostic::new(
                0..0,
                "expected a function for an ownership contract",
            ));
        };
        if !self.kernel.mentions(result, var)? {
            if self.kernel.equal(domain, result, 0)? {
                for (name, mode) in [("transfer", Mode::Transfer), ("share", Mode::Share)] {
                    let builder = self.field(lib, &name.into())?;
                    let expected = self
                        .kernel
                        .specialize(builder.value, &[domain, subject], 0)?;
                    if self.kernel.equal(value, expected, 0)? {
                        return Ok(mode);
                    }
                }
            }
            if scalar(result) {
                let inspect = self.field(lib, &"inspect".into())?;
                let expected =
                    self.kernel
                        .specialize(inspect.value, &[domain, result, subject], 0)?;
                if self.kernel.equal(value, expected, 0)? {
                    return Ok(Mode::Inspect);
                }
            }
        }
        Err(Diagnostic::unsupported(
            "expected a transfer, inspect or share contract",
        ))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Grant {
    Owner,
    View,
    Scalar,
    Callable(Mode),
    Moved,
}
use Grant::*;

impl Mode {
    fn input(self) -> Grant {
        match self {
            Self::Transfer => Owner,
            Self::Share | Self::Inspect => View,
        }
    }

    fn result(self) -> Grant {
        match self {
            Self::Transfer => Owner,
            Self::Share => View,
            Self::Inspect => Scalar,
        }
    }
}

struct Usage<'a> {
    contracts: &'a BTreeMap<Id, Mode>,
    facts: &'a Facts,
    slots: BTreeMap<usize, Grant>,
    borrowed: bool,
    kernel: &'a mut Kernel,
}

// A default takes the grant at registration, even if no hole ever selects it.
fn local(binding: &Binding) -> Option<(Option<&Range<usize>>, &Expr)> {
    match binding {
        Binding::Define(name, _, expr) => Some((name.as_ref().map(|k| &k.span), expr)),
        Binding::Register(span, _, expr) => Some((Some(span), expr)),
        _ => None,
    }
}

impl Usage<'_> {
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
                let slot = match self.facts.get(&at) {
                    Some(Fact::Holder(slot)) if matches!(e.kind, Form::Var(_) | Form::Hole) => slot,
                    Some(Fact::External(id))
                        if matches!(self.kernel.get(*id), Node::Lam { .. }) =>
                    {
                        let mode = self
                            .contracts
                            .get(id)
                            .ok_or_else(|| error("function has no checked ownership contract"))?;
                        return Ok(Callable(*mode));
                    }
                    Some(Fact::Field(ty)) if scalar(*ty) => {
                        if let Form::Project(base, _) = &e.kind
                            && self.eval(base, true, d)? == View
                        {
                            return Ok(Scalar);
                        }
                        return Err(unsupported());
                    }
                    _ => return Err(unsupported()),
                };
                let grant = self.slots.get_mut(slot).ok_or_else(unsupported)?;
                match *grant {
                    Moved => Err(error("use of a moved handle")),
                    Owner if borrow => Ok(View),
                    Owner if self.borrowed => {
                        Err(error("cannot move a handle with a live shared view"))
                    }
                    Owner => {
                        *grant = Moved;
                        Ok(Owner)
                    }
                    other => Ok(other),
                }
            }
            Form::Number(_) => Ok(Scalar),
            Form::Apply(f, arg) => {
                let Callable(mode) = self.eval(f, false, d)? else {
                    return Err(unsupported());
                };
                let shared = mode.input() == View;
                if self.eval(arg, shared, d)? != mode.input() {
                    return Err(Diagnostic::new(
                        arg.span.clone(),
                        if shared {
                            "expected a live shared borrow"
                        } else {
                            "expected ownership of the argument"
                        },
                    ));
                }
                Ok(mode.result())
            }
            Form::Block(bindings, Some(tail)) => {
                let before = self.borrowed;
                for binding in bindings {
                    let (name, expr) = local(binding).ok_or_else(unsupported)?;
                    let grant = self.eval(expr, false, d)?;
                    if let Some(span) = name {
                        self.slots.insert(span.start, grant);
                        self.borrowed |= grant == View;
                    } else if grant == Owner {
                        return Err(Diagnostic::unsupported(
                            "discarding an owner requires cleanup",
                        )
                        .at(&expr.span));
                    }
                }
                let result = self.eval(tail, borrow, d)?;
                for binding in bindings {
                    if let Some((Some(span), _)) = local(binding)
                        && self.slots.remove(&span.start) == Some(Owner)
                    {
                        if result == View {
                            return Err(Diagnostic::new(
                                tail.span.clone(),
                                "shared view escapes its local owner",
                            ));
                        }
                        return Err(Diagnostic::unsupported(
                            "leaving an owner behind requires cleanup",
                        )
                        .at(span));
                    }
                }
                self.borrowed = before;
                Ok(result)
            }
            _ => Err(unsupported()),
        }
    }
}
