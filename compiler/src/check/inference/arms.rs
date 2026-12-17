// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// An ordinary match has one result type. Inspect only expressions that
// contribute to that result. A local initializer has its own inference
// boundary, and an explicit motive already supplies the type.
// Earlier variants provide more information. Among bare numerals,
// any decimal spelling selects Rat for the group.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::check) enum Outcome {
    Typed,
    Call,
    Record,
    Decimal,
    Whole,
    Empty,
}

impl Outcome {
    pub(in crate::check) fn of(expr: &Expr) -> Self {
        match &expr.kind {
            Form::Block(_, Some(tail)) => Self::of(tail),
            Form::Match(_, None, arms) => arms
                .iter()
                .map(|a| Self::of(&a.body))
                .min()
                .unwrap_or(Self::Empty),
            Form::Number(text) if numeral::decimal(text) => Self::Decimal,
            Form::Number(_) => Self::Whole,
            Form::Record(_) => Self::Record,
            Form::Apply(..) if has_hole(expr) => Self::Call,
            _ => Self::Typed,
        }
    }

    pub(super) fn numeric(self) -> Option<bool> {
        match self {
            Self::Whole => Some(false),
            Self::Decimal => Some(true),
            _ => None,
        }
    }
}

// In a synthesized match, one arm supplies the result type. It may
// still contain holes from a generic call several matches deep.
#[derive(Default)]
pub(in crate::check) struct ArmResults<'a> {
    call: Call<'a>,
    arms: Vec<(&'a Expr, cases::Pattern, Item)>,
    bare_records: bool,
}

impl<'a> ArmResults<'a> {
    pub(in crate::check) fn push(
        &mut self,
        c: &mut Checker<'_>,
        pattern: cases::Pattern,
        expr: &'a Expr,
        mut scope: Env,
        depth: usize,
    ) -> Result<()> {
        // Each bare record infers its concrete fields independently
        // unless a typed sibling supplies the expected record type.
        let outcome = Outcome::of(expr);
        if self.arms.is_empty() {
            self.bare_records = outcome == Outcome::Record;
        }
        let expected = self
            .arms
            .first()
            .filter(|_| !self.bare_records || outcome != Outcome::Record)
            .map(|(_, _, item)| item.ty);
        let item = if let Some(ty) = expected
            && self.call.open(c.kernel, ty)?
        {
            self.call.private.extend(&pattern.vars);
            let value = self.call.delay(c.kernel, expr, ty, None, depth)?;
            self.call.scopes.push(scope);
            Item { value, ty }
        } else if expected.is_none() && outcome == Outcome::Call {
            self.call.private.extend(&pattern.vars);
            let mut scopes = Vec::new();
            let i = self.call.expand(c, expr, scope, depth, &mut scopes, None)?;
            self.call.scopes = scopes;
            let p = self.call.pending[i];
            Item {
                value: p.var,
                ty: p.domain,
            }
        } else {
            c.term(expr, &mut scope, expected, depth)?
        };
        if !self.call.open(c.kernel, item.ty)? {
            c.closed_result(item.ty, &pattern, expr)?;
        }
        self.arms.push((expr, pattern, item));
        Ok(())
    }

    pub(in crate::check) fn finish(
        mut self,
        c: &mut Checker<'_>,
        env: &Env,
    ) -> Result<(Id, Vec<(cases::Pattern, Id)>)> {
        if !self.call.pending.is_empty() {
            self.call.solve(c, &mut env.clone(), &[])?;
        }
        let resolve = |k: &mut Kernel, id| cases::specialize_type(k, id, &self.call.solved);
        let common = resolve(c.kernel, self.arms[0].2.ty)?;
        let mut values = Vec::with_capacity(self.arms.len());
        for (expr, pattern, item) in self.arms {
            let ty = resolve(c.kernel, item.ty)?;
            let value = resolve(c.kernel, item.value)?;
            c.closed_result(ty, &pattern, expr)?;
            c.expect_type(expr, Item { value, ty }, common)?;
            values.push((pattern, value));
        }
        Ok((common, values))
    }
}

impl<'a> Call<'a> {
    // Open just enough of an expression to get its result type. With no
    // enclosing domain, follow the first generic arm to a real signature.
    // Every sibling can then contribute constraints at that same type.
    pub(super) fn expand(
        &mut self,
        c: &mut Checker<'_>,
        expr: &'a Expr,
        mut local: Env,
        depth: usize,
        scopes: &mut Vec<Env>,
        pending: Option<usize>,
    ) -> Result<usize> {
        let mut d = depth;
        let mut tail = expr;
        let mut blocks = Vec::new();
        while let Form::Block(bindings, Some(result)) = &tail.kind {
            c.source_step(d)?;
            d += 1;
            blocks.extend(c.block_bindings(bindings, &mut local, d, None)?);
            tail = result;
        }
        c.source_step(d)?;
        let d = d + 1;
        let mut domain = pending.map(|i| self.pending[i].domain);
        let mut suspended = None;
        let mut supplied = None;
        match tail.kind {
            Form::Match(_, None, _) => {
                let m = c.defer_match(tail, &mut local, d, |c, body, scope| {
                    if let Some(ty) = domain {
                        let slot = self.delay(c.kernel, body, ty, None, d)?;
                        self.pending.last_mut().unwrap().scope = scopes.len();
                        scopes.push(scope);
                        Ok(slot)
                    } else {
                        let i = self.expand(c, body, scope, d, scopes, None)?;
                        domain = Some(self.pending[i].domain);
                        Ok(self.pending[i].var)
                    }
                })?;
                for (pattern, _) in &m.arms {
                    self.private.extend(&pattern.vars);
                }
                suspended = Some(m);
            }
            Form::Apply(..) => {
                let mut inner = Call::default();
                let app = inner.collect(c, tail, &mut local, d, None, None)?;
                let item = app.finish(c.kernel)?;
                domain.get_or_insert(item.ty);
                for mut arg in inner.pending {
                    arg.scope = scopes.len();
                    self.pending.push(arg);
                }
                supplied = Some(item);
            }
            _ => unreachable!("only generic calls and matches contribute call constraints"),
        }
        let i = if let Some(i) = pending {
            i
        } else {
            self.delay(
                c.kernel,
                expr,
                domain.expect("a generic arm has a result type"),
                None,
                depth,
            )?;
            self.pending.len() - 1
        };
        self.pending[i].supplied = supplied;
        self.pending[i].scope = scopes.len();
        scopes.push(local);
        let slot = self.pending[i].var;
        if !blocks.is_empty() {
            for (_, _, pattern) in &blocks {
                self.private.extend(&pattern.vars);
            }
            self.blocks.insert(slot, (blocks, None));
        }
        if let Some(m) = suspended {
            self.matches.insert(slot, m);
        }
        Ok(i)
    }
}
