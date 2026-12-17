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

// Calls in different arms can constrain the same result, but neither
// arm's pattern variables are in scope in the other. Retain the scope
// only for an arm with work left for the argument solver.
#[derive(Default)]
pub(in crate::check) struct ArmResults<'a> {
    call: Call<'a>,
    arms: Vec<(&'a Expr, cases::Pattern, Item, block::Eliminations)>,
    private: BTreeMap<Id, usize>,
    bare_records: bool,
}

impl<'a> ArmResults<'a> {
    pub(in crate::check) fn push(
        &mut self,
        c: &mut Checker<'_>,
        pattern: cases::Pattern,
        expr: &'a Expr,
        mut scope: Env,
        mut depth: usize,
    ) -> Result<()> {
        // A typed sibling can supply a record type. If all the records
        // are bare literals, each infers concrete fields in its own
        // scope. Turning the first one into an annotation would make
        // exchanging the arms change a field's numeric type.
        let outcome = Outcome::of(expr);
        if self.arms.is_empty() {
            self.bare_records = outcome == Outcome::Record;
        }
        let expected = self
            .arms
            .first()
            .filter(|_| !self.bare_records || outcome != Outcome::Record)
            .map(|(_, _, item, _)| item.ty);
        let start = self.call.pending.len();
        let mut blocks = Vec::new();
        let item = if let Some(ty) = expected
            && !self.call.open(c.kernel, ty)?
        {
            c.term(expr, &mut scope, Some(ty), depth)?
        } else if outcome == Outcome::Call && field_call(expr) {
            let mut tail = expr;
            while let Form::Block(bindings, Some(result)) = &tail.kind {
                c.source_step(depth)?;
                depth += 1;
                blocks.extend(c.block_bindings(bindings, &mut scope, depth, None)?);
                tail = result;
            }
            c.source_step(depth)?;
            // Unlike successive record initializers, an arm cannot refer
            // to a value or an unresolved argument in a preceding arm.
            let mut local = Call::default();
            let app = local.collect(c, tail, &mut scope, depth + 1, None, None)?;
            for mut argument in local.pending {
                argument.scope = self.call.scopes.len();
                self.call.pending.push(argument);
            }
            app.finish(c.kernel)?
        } else if let Some(ty) = expected {
            let value = self.call.delay(c.kernel, expr, ty, None, depth)?;
            Item { value, ty }
        } else {
            c.term(expr, &mut scope, None, depth)?
        };
        if !self.call.open(c.kernel, item.ty)? {
            // Only closed results may supply an expected type to a sibling.
            c.closed_result(item.ty, &pattern, expr)?;
            for (_, _, p) in &blocks {
                c.closed_result(item.ty, p, expr)?;
            }
        }
        if self.call.pending.len() > start {
            let slot = self.call.scopes.len();
            for p in core::iter::once(&pattern).chain(blocks.iter().map(|(_, _, p)| p)) {
                for &var in &p.vars {
                    self.private.insert(var, slot);
                }
            }
            self.call.scopes.push(scope);
        }
        self.arms.push((expr, pattern, item, blocks));
        Ok(())
    }

    pub(in crate::check) fn finish(
        mut self,
        c: &mut Checker<'_>,
        env: &Env,
    ) -> Result<(Id, Vec<(cases::Pattern, Id)>)> {
        let common = self.arms[0].2.ty;
        if !self.call.pending.is_empty() {
            let equations: Vec<_> = self
                .arms
                .iter()
                .skip(1)
                .map(|(_, _, item, _)| (common, item.ty))
                .collect();
            // Keys in the eliminator are ordered by constructor. Lexical
            // defaults are always selected in source order.
            self.call.pending.sort_by_key(|p| p.source.span.start);
            let holes: Vec<_> = self
                .call
                .pending
                .iter()
                .copied()
                .filter(|p| matches!(p.source.kind, Form::Hole))
                .collect();
            self.call.solve(c, &mut env.clone(), &equations)?;
            // Even an erased argument must be a legal solution at its
            // own occurrence. Check aliases after all substitutions.
            for p in holes {
                for var in c.kernel.free_variables(self.call.solved[&p.var])? {
                    if self.private.get(var).is_some_and(|&slot| slot != p.scope) {
                        return Err(Diagnostic::new(
                            p.source.span.clone(),
                            "inferred argument needs a field from another match arm",
                        ));
                    }
                }
            }
        }
        let resolve = |k: &mut Kernel, id| cases::specialize_type(k, id, &self.call.solved);
        let common = resolve(c.kernel, common)?;
        let mut values = Vec::with_capacity(self.arms.len());
        for (expr, pattern, item, blocks) in self.arms {
            let ty = resolve(c.kernel, item.ty)?;
            let value = resolve(c.kernel, item.value)?;
            let item = c.close_block(expr, Item { value, ty }, &blocks)?;
            c.closed_result(item.ty, &pattern, expr)?;
            c.expect_type(expr, item, common)?;
            values.push((pattern, item.value));
        }
        Ok((common, values))
    }
}
