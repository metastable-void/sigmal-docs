// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod coverage;
mod transport;

pub(super) use coverage::{Coverage, Patterns};
pub(super) use transport::specialize_type;

use super::functions::{Definition, Hypothesis, Recursion};
use super::*;
use crate::ErrorKind;
use alloc::collections::BTreeSet;

pub(super) struct Instance {
    input: Item,
    pub(super) head: Id,
    args: Vec<Id>,
    parameters: usize,
}

#[derive(Clone)]
pub(super) struct Pattern {
    pub(super) vars: Vec<Id>,
    fields: Vec<Id>,
    constructor: Item,
}

pub(super) struct DeferredMatch {
    pub(super) family: Instance,
    pub(super) coverage: Coverage,
    pub(super) arms: Vec<(Pattern, Id)>,
}

struct Fold {
    fixed: Rc<[usize]>,
    retry_motive: Option<Id>,
    trailing: Vec<(Id, Id)>,
    covered: bool,
    selected: Vec<bool>,
}

struct Branches<'a, 's> {
    family: &'a Instance,
    subject: &'a Expr,
    ordered: Vec<Option<&'s Arm>>,
    coverage: Coverage,
    definition: Option<&'a Definition>,
    env: &'a Env,
    expected: Option<Id>,
    depth: usize,
}

impl<'s> Branches<'_, 's> {
    fn inference_order(&self) -> Result<(usize, Vec<(usize, &'s Arm)>)> {
        let mut arms: Vec<_> = self
            .ordered
            .iter()
            .enumerate()
            .filter_map(|(i, arm)| arm.map(|a| (i, a)))
            .collect();
        let (first, _) = arms
            .iter()
            .enumerate()
            .min_by_key(|(_, (_, a))| (inference::Outcome::of(&a.body), a.body.span.start))
            .ok_or_else(|| {
                Diagnostic::new(
                    self.subject.span.clone(),
                    "an empty match requires an expected type",
                )
            })?;
        arms.swap(0, first);
        Ok((first, arms))
    }
}

impl Checker<'_> {
    pub(super) fn instance(&mut self, input: Item) -> Result<Instance> {
        let (head, args) = self.kernel.spine(input.ty)?;
        if self.kernel.is_symbol_type(head) {
            return Err(Diagnostic::new(0..0, "symbol constructors are private"));
        }
        let parameters = self.kernel.family(head)?.parameters;
        Ok(Instance {
            input,
            head,
            args,
            parameters,
        })
    }

    pub(super) fn abstract_fields(&mut self, pattern: Pattern, mut body: Id) -> Result<Id> {
        for var in pattern.vars.into_iter().rev() {
            body = self.kernel.put(Node::Lam { var, body })?;
        }
        Ok(body)
    }

    pub(super) fn closed_result(&mut self, ty: Id, pattern: &Pattern, at: &Expr) -> Result<()> {
        for &var in &pattern.vars {
            if self.kernel.mentions(ty, var)? {
                return Err(Diagnostic::new(
                    at.span.clone(),
                    "match result depends on a field; supply a motive",
                ));
            }
        }
        Ok(())
    }

    // Validate the entire motive at arbitrary indices, even if the scrutinee
    // is already a known constructor at a concrete index.
    fn motive(
        &mut self,
        family: &Instance,
        source: &Expr,
        env: &mut Env,
        depth: usize,
    ) -> Result<Id> {
        let motive = self.term(source, env, None, depth)?;
        let level = self
            .motive_level(family, motive)
            .map_err(|e| e.at(&source.span))?;
        // DECISION(2026-12-28): Require finite levels for written motives. Why: omitted motives and nominal wrappers may use inferred higher levels.
        if !self.kernel.finite_level(level)? && self.wrapper(family.input.ty)?.is_none() {
            return Err(Diagnostic::new(
                source.span.clone(),
                "a caller-supplied match needs a finite motive universe",
            ));
        }
        Ok(motive.value)
    }

    pub(super) fn motive_level(&mut self, family: &Instance, motive: Item) -> Result<Id> {
        let mut ty = motive.ty;
        let mut family_ty = self.kernel.family(family.head)?.head_type;
        let mut instance = family.head;
        let mut locals = Vec::new();
        for (i, &arg) in family.args.iter().enumerate() {
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.kernel.get(family_ty)
            else {
                return Err(Diagnostic::new(0..0, "wrong family arity"));
            };
            let arg = if i < family.parameters {
                arg
            } else {
                let slot = self.kernel.put(Node::Var)?;
                locals.push(slot);
                ty = self.motive_argument(ty, domain, slot)?;
                slot
            };
            family_ty = self.kernel.replace(result, var, arg, 0)?;
            instance = self.kernel.apply(instance, arg, 0)?;
        }
        let subject = self.kernel.put(Node::Var)?;
        locals.push(subject);
        ty = self.motive_argument(ty, instance, subject)?;
        let Node::Sort(level) = *self.kernel.get(ty) else {
            return Err(Diagnostic::new(0..0, "match motive must return a type"));
        };
        for local in locals {
            if self.kernel.mentions(level, local)? {
                return Err(Diagnostic::new(
                    0..0,
                    "motive universe varies with the subject or its indices",
                ));
            }
        }
        Ok(level)
    }

    fn motive_argument(&mut self, ty: Id, expected: Id, arg: Id) -> Result<Id> {
        if let Node::Pi {
            domain,
            var,
            result,
        } = *self.kernel.get(ty)
            && self.kernel.equal(domain, expected, 0)?
        {
            return self.kernel.replace(result, var, arg, 0);
        }
        Err(Diagnostic::new(0..0, "motive has the wrong domain"))
    }

    pub(super) fn finish_match(
        &mut self,
        family: &Instance,
        motive: Option<Id>,
        ty: Id,
        arms: Vec<Id>,
        recursive: bool,
    ) -> Result<Item> {
        let motive = if let Some(value) = motive {
            value
        } else {
            let mut body = ty;
            for _ in family.parameters..=family.args.len() {
                let var = self.kernel.put(Node::Var)?;
                body = self.kernel.put(Node::Lam { var, body })?;
            }
            body
        };
        let elim = alloc::boxed::Box::new(Eliminator {
            family: family.input.ty,
            motive,
            arms,
            recursive,
        });
        let value = self.kernel.cases(family.input.value, elim, 0)?;
        Ok(Item { value, ty })
    }

    // Split the header into fixed arguments, indices, subject and the
    // arguments accepted by each recursive answer.
    #[expect(
        clippy::too_many_arguments,
        reason = "fold inputs come from separate checked contexts"
    )]
    fn fold_header(
        &mut self,
        f: &mut Definition,
        levels: &[Id],
        family: &Instance,
        coverage: &mut Coverage,
        subject: &Expr,
        ordered: &[Option<&Arm>],
        motive: Option<Id>,
    ) -> Result<Option<Fold>> {
        let (params, indices) = family.args.split_at(family.parameters);
        let Some(subject_index) = f
            .binders
            .iter()
            .position(|&(var, _)| var == family.input.value)
        else {
            return Ok(None);
        };
        // The recursor takes indices in family order. Removing each variable
        // once also rules out repeated indices and computed arguments.
        let mut fixed: BTreeMap<_, _> = f.binders[..subject_index]
            .iter()
            .enumerate()
            .map(|(i, &(var, _))| (var, i))
            .collect();
        let mut varying = Vec::with_capacity(indices.len() + 1);
        let mut selected = Vec::with_capacity(indices.len());
        for index in indices {
            let Some(i) = fixed.remove(index) else {
                if !self.kernel.free_variables(*index)?.is_empty() {
                    return Ok(None);
                }
                selected.push(true);
                continue;
            };
            selected.push(false);
            varying.push(f.binders[i]);
        }
        let closed_index = selected.contains(&true);
        varying.push(f.binders[subject_index]);
        let arity = subject_index + 1;
        let trailing = &f.binders[arity..];
        // A changing accumulator may itself be a type. Close the universe
        // of the entire product just as for an explicit function result.
        let mut level = f.level;
        for (&(var, domain), &a) in trailing.iter().zip(&levels[arity..]).rev() {
            let bound = self.kernel.bound(var, domain, level)?;
            level = self.kernel.max(a, bound)?;
        }
        let result = self.kernel.products(trailing, f.result)?;
        let lifted = if let Some(motive) = motive.filter(|_| closed_index && !trailing.is_empty()) {
            if !self.kernel.finite_level(level)? {
                return Ok(None);
            }
            // DECISION(2026-12-28): Reindex accumulator domains only when the motive leaves changed binders alone and each used generic index keeps its type. Why: substitution then preserves the checked domains at every child. Rejected: reindexing a captured changed binder (the motive may use its original type).
            if self.kernel.mentions(motive, family.input.value)? {
                return Ok(None);
            }
            for &(_, domain) in trailing {
                if self.kernel.mentions(domain, family.input.value)? {
                    return Ok(None);
                }
            }
            for &index in indices {
                if matches!(self.kernel.get(index), Node::Var)
                    && self.kernel.mentions(motive, index)?
                {
                    return Ok(None);
                }
            }
            let mut changing = Vec::new();
            for &(var, domain) in trailing {
                let mut depends = false;
                for &index in indices {
                    if matches!(self.kernel.get(index), Node::Var)
                        && self.kernel.mentions(domain, index)?
                    {
                        depends = true;
                    }
                }
                for &previous in &changing {
                    if self.kernel.mentions(domain, previous)? {
                        depends = true;
                    }
                }
                if depends {
                    if self.kernel.mentions(motive, var)? {
                        return Ok(None);
                    }
                    changing.push(var);
                }
            }
            let indexed_trailing = !changing.is_empty();
            let written = self.kernel.apply_motive(motive, family.input, 0)?;
            if !self.kernel.equal(written, f.result, 0)? {
                return Err(Diagnostic::new(
                    subject.span.clone(),
                    "match does not have the declared result type",
                ));
            }
            let mut family_ty = self.kernel.family(family.head)?.head_type;
            let mut instance = family.head;
            let mut generic = Vec::new();
            let mut reindex = BTreeMap::new();
            for (i, &arg) in family.args.iter().enumerate() {
                let Node::Pi {
                    var,
                    domain,
                    result,
                } = *self.kernel.get(family_ty)
                else {
                    return Err(Diagnostic::new(subject.span.clone(), "wrong family arity"));
                };
                let arg = if i < family.parameters {
                    arg
                } else {
                    let var = self.kernel.put(Node::Var)?;
                    if indexed_trailing
                        && let Some(&(_, original_domain)) = f.binders[..subject_index]
                            .iter()
                            .find(|&&(candidate, _)| candidate == arg)
                    {
                        let original_domain = self.kernel.rewrite(original_domain, &reindex, 0)?;
                        if self.kernel.equal(original_domain, domain, 0)? {
                            reindex.insert(arg, var);
                        }
                    }
                    generic.push((var, domain));
                    var
                };
                family_ty = self.kernel.replace(result, var, arg, 0)?;
                instance = self.kernel.apply(instance, arg, 0)?;
            }
            if indexed_trailing {
                for &index in indices {
                    if matches!(self.kernel.get(index), Node::Var) && !reindex.contains_key(&index)
                    {
                        for &(_, domain) in trailing {
                            if self.kernel.mentions(domain, index)? {
                                return Ok(None);
                            }
                        }
                    }
                }
            }
            let child = self.kernel.put(Node::Var)?;
            let at_child = self.kernel.apply_motive(
                motive,
                Item {
                    value: child,
                    ty: instance,
                },
                0,
            )?;
            let body = if indexed_trailing {
                let mut rewritten = Vec::with_capacity(trailing.len());
                for &(var, domain) in trailing {
                    rewritten.push((var, self.kernel.rewrite(domain, &reindex, 0)?));
                }
                self.kernel.products(&rewritten, at_child)?
            } else {
                self.kernel.products(trailing, at_child)?
            };
            let body = self.kernel.put(Node::Lam { var: child, body })?;
            Some(self.kernel.lambdas(&generic, body)?)
        } else {
            None
        };
        // DECISION(2026-12-23): Keep an independent trailing product as a closed-index fold result. Why: the recursor already returns the accumulator function. Rejected: abstracting it again (that blocks fixed-index coverage).
        let mut abstract_result = !trailing.is_empty() && !closed_index;
        for &(var, _) in &varying {
            if self.kernel.mentions(level, var)? {
                return Ok(None);
            }
            if self.kernel.mentions(motive.unwrap_or(result), var)? {
                if motive.is_some() {
                    return Ok(None);
                }
                abstract_result = true;
            }
        }
        if closed_index && abstract_result {
            // DECISION(2026-12-23): Reject a reindexed result that uses a carrier dependent on a fixed index. Why: its motive needs transport before the fixed-index equality is available.
            // shortcut: reject scrutinee-dependent results and carriers needing transport; upgrade when inferred motives can check that transport.
            let Some(binders) = coverage.index_binders() else {
                return Ok(None);
            };
            if varying.len() == 1 || self.kernel.mentions(result, family.input.value)? {
                return Ok(None);
            }
            if binders.len() != selected.len() {
                return Ok(None);
            }
            let mut fixed_dependent = Vec::new();
            for (j, &closed) in selected.iter().enumerate() {
                let mut depends = closed;
                for &var in &fixed_dependent {
                    if self.kernel.mentions(binders[j].1, var)? {
                        depends = true;
                        break;
                    }
                }
                if depends {
                    if !closed && self.kernel.mentions(result, indices[j])? {
                        return Ok(None);
                    }
                    fixed_dependent.push(binders[j].0);
                }
            }
        }
        // DECISION(2026-12-28): Check fixed-argument independence only against variable indices. Why: a closed index may share an arena ID with an unrelated numeral or type. Rejected: treating every index as a binder (it rejects valid folds).
        for (&index, &closed) in indices.iter().zip(&selected) {
            if closed {
                continue;
            }
            // A fixed argument must keep its type at every child index.
            for &i in fixed.values() {
                if self.kernel.mentions(f.binders[i].1, index)? {
                    return Ok(None);
                }
            }
            if self.kernel.mentions(family.head, index)? {
                return Ok(None);
            }
            for &param in params {
                if self.kernel.mentions(param, index)? {
                    return Ok(None);
                }
            }
        }
        if closed_index && varying.len() != 1 && coverage.specialized() {
            // DECISION(2026-12-28): Recompute selected coverage for complete mixed folds too. Why: a supplied arm can still refine a field. Rejected: requiring an omitted arm (it rejects valid recursion).
            // DECISION(2026-12-23): Compare only fixed indices for coverage in a mixed recursive fold. Why: a child may change a varying index. Rejected: packing every index (it fixes the child's varying index to the parent's).
            let selected_coverage = self.coverage_selected(
                family,
                subject,
                Patterns::Match {
                    arms: ordered,
                    explicit_motive: motive.is_some(),
                },
                Some(&selected),
            )?;
            if selected_coverage
                .index_binders()
                .is_none_or(|binders| binders.len() != indices.len())
            {
                return Ok(None);
            }
            *coverage = selected_coverage;
        }
        let retry_motive = if let Some(lifted) = lifted {
            Some(lifted)
        } else if abstract_result {
            if closed_index {
                // DECISION(2026-12-23): Reindex the result over the full family telescope before packing fixed-index evidence. Why: a recursive child can change another index. Rejected: abstracting only source binders (the kernel motive needs every family index).
                let Some(binders) = coverage.index_binders() else {
                    return Ok(None);
                };
                let mut map = BTreeMap::new();
                for ((&index, &(var, _)), &closed) in indices.iter().zip(binders).zip(&selected) {
                    if !closed {
                        map.insert(index, var);
                    }
                }
                let value = self.kernel.put(Node::Var)?;
                map.insert(family.input.value, value);
                let body = self.kernel.rewrite(result, &map, 0)?;
                let body = self.kernel.put(Node::Lam { var: value, body })?;
                Some(self.kernel.lambdas(binders, body)?)
            } else {
                Some(self.kernel.lambdas(&varying, result)?)
            }
        } else {
            None
        };
        let trailing = f.binders.split_off(arity);
        f.result = result;
        Ok(Some(Fold {
            fixed: fixed.into_values().collect(),
            retry_motive,
            trailing,
            covered: closed_index && coverage.specialized(),
            selected,
        }))
    }

    // Keep index equations local to the arm. Static key lookup also
    // needs a concrete symbol for the refined variable.
    pub(super) fn refine_arm(
        &mut self,
        family: &Instance,
        pattern: &Pattern,
        scope: &mut Env,
        extra: &mut [transport::Argument],
    ) -> Result<()> {
        if family.args.len() == family.parameters {
            return Ok(());
        }
        let mut indices = BTreeMap::new();
        let mut keys = scope.key_refinements.clone();
        let (_, args) = self.kernel.spine(pattern.constructor.ty)?;
        let mut conflicts = BTreeSet::new();
        for (&var, &value) in family.args.iter().zip(&args).skip(family.parameters) {
            if !matches!(self.kernel.get(var), Node::Var) || conflicts.contains(&var) {
                continue;
            }
            if !self.kernel.mentions(value, var)? {
                indices.entry(var).or_insert(value);
            }
            let Some(key) = self.resolved_symbol(scope, value)? else {
                continue;
            };
            if keys.get(&var).is_some_and(|old| *old != key) {
                keys.remove(&var);
                conflicts.insert(var);
            } else {
                keys.insert(var, key);
            }
        }
        scope.key_refinements = keys;
        self.transport_arm(extra, scope, indices)
    }

    fn match_layout<'s>(
        &mut self,
        expr: &'s Expr,
        env: &mut Env,
        depth: usize,
    ) -> Result<(Instance, Vec<Option<&'s Arm>>, Coverage)> {
        let Form::Match(subject, motive, arms) = &expr.kind else {
            unreachable!()
        };
        let input = self.term(subject, env, None, depth)?;
        let family = self.instance(input)?;
        let count = self.kernel.family(family.head)?.constructors.len();
        let mut ordered = alloc::vec![None; count];
        for arm in arms {
            let key = self.key(&arm.key, env, depth)?;
            let i = self
                .kernel
                .family(family.head)?
                .index(&key)
                .map_err(|err| err.at(&arm.key.span))?;
            if let Some(trace) = &env.usage {
                trace.label(&arm.key, &key);
            }
            if ordered[i].replace(arm).is_some() {
                return Err(Diagnostic::new(arm.key.span.clone(), "duplicate match arm"));
            }
        }
        let coverage = self.coverage(
            &family,
            subject,
            Patterns::Match {
                arms: &ordered,
                explicit_motive: motive.is_some(),
            },
        )?;
        Ok((family, ordered, coverage))
    }

    // The enclosing call has an open result type. Each arm contributes
    // one argument at that type, checked in its own pattern scope.
    pub(super) fn defer_match<'s>(
        &mut self,
        expr: &'s Expr,
        env: &mut Env,
        depth: usize,
        mut defer: impl FnMut(&mut Self, &'s Expr, Env) -> Result<Id>,
    ) -> Result<DeferredMatch> {
        let (family, ordered, coverage) = self.match_layout(expr, env, depth)?;
        let plan = Branches {
            family: &family,
            subject: expr,
            ordered,
            coverage,
            definition: None,
            env,
            expected: None,
            depth,
        };
        let (first, ordered) = plan.inference_order()?;
        let mut arms = Vec::new();
        for (i, arm) in ordered {
            let (mut scope, pattern) = self.arm_scope(&plan, i, arm, 0)?;
            self.refine_arm(&family, &pattern, &mut scope, &mut [])?;
            let slot = defer(self, &arm.body, scope)?;
            arms.push((pattern, slot));
        }
        arms.swap(0, first);
        Ok(DeferredMatch {
            coverage: plan.coverage,
            family,
            arms,
        })
    }

    pub(super) fn cases(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
        mut definition: Option<(Definition, &[Id])>,
    ) -> Result<(Item, usize)> {
        let Form::Match(subject, motive, _) = &expr.kind else {
            unreachable!()
        };
        let (family, ordered, mut coverage) = self.match_layout(expr, env, depth)?;
        let motive = motive
            .as_deref()
            .map(|m| self.motive(&family, m, env, depth))
            .transpose()?;
        let fold = match &mut definition {
            Some((f, levels)) if matches!(subject.kind, Form::Var(_)) => {
                self.fold_header(f, levels, &family, &mut coverage, subject, &ordered, motive)?
            }
            _ => None,
        };
        let fold_expected = if fold
            .as_ref()
            .is_some_and(|f| !f.trailing.is_empty() && f.retry_motive.is_none())
        {
            definition.as_ref().map(|(f, _)| f.result)
        } else {
            expected
        };
        let plan = Branches {
            family: &family,
            subject,
            ordered,
            coverage,
            definition: definition.as_ref().map(|(f, _)| f),
            env,
            expected: fold_expected,
            depth,
        };
        let mut called = false;
        let retryable = |e: &Diagnostic| {
            e.unit.is_none() && matches!(e.kind, ErrorKind::Invalid | ErrorKind::Unsupported)
        };
        let Some(
            fold @ Fold {
                retry_motive: Some(retry_motive),
                ..
            },
        ) = fold.as_ref()
        else {
            let initial = self.check_arms(&plan, motive, fold.as_ref(), &mut called);
            if let (Err(error), Some(fold), Some(motive)) = (&initial, fold.as_ref(), motive)
                && retryable(error)
                && fold.trailing.is_empty()
                && fold.selected.contains(&true)
            {
                // DECISION(2026-12-28): Refine written motives only after an existing recursive fold fails. Why: changing an ordinary match's motive changes conversion. Rejected: refining every written match (it changes already checked terms).
                let refined = match self.coverage_selected(
                    &family,
                    subject,
                    Patterns::Match {
                        arms: &plan.ordered,
                        explicit_motive: false,
                    },
                    Some(&fold.selected),
                ) {
                    Ok(value) => Some(value),
                    Err(error) if retryable(&error) => None,
                    Err(error) => return Err(error),
                };
                if let Some(refined) = refined
                    && refined.specialized()
                {
                    let retry_fold = Fold {
                        fixed: fold.fixed.clone(),
                        retry_motive: None,
                        trailing: Vec::new(),
                        covered: true,
                        selected: fold.selected.clone(),
                    };
                    let retry_plan = Branches {
                        family: &family,
                        subject,
                        ordered: plan.ordered.clone(),
                        coverage: refined,
                        definition: plan.definition,
                        env,
                        expected: plan.expected,
                        depth,
                    };
                    let mut refined_call = false;
                    match self.check_arms(
                        &retry_plan,
                        Some(motive),
                        Some(&retry_fold),
                        &mut refined_call,
                    ) {
                        Ok(item) if refined_call => return Ok((item, 0)),
                        Err(error) if !retryable(&error) => return Err(error),
                        _ => {}
                    }
                }
            }
            return initial.map(|item| (item, fold.as_ref().map_or(0, |f| f.trailing.len())));
        };

        // Check an ordinary match at its written motive or fixed result
        // before moving any arguments into the recursive answer.
        let original = match self.check_arms(&plan, motive, None, &mut called) {
            Ok(item) => return Ok((item, 0)),
            Err(e) => e,
        };
        if !retryable(&original) {
            return Err(original);
        }

        // The written motive describes the match with the accumulators in
        // scope. Only abstract the declared result if it agrees there, while
        // all indices, the subject and the accumulators are still arbitrary.
        if let (Some(m), Some(ty)) = (motive, expected) {
            let written = self.kernel.apply_motive(m, family.input, 0)?;
            if !self.kernel.equal(written, ty, 0)? {
                return Err(Diagnostic::new(
                    expr.span.clone(),
                    "match does not have the declared result type",
                ));
            }
        }

        // Only a call resolved to this definition justifies the fold.
        // A shadowing binder can have exactly the same spelling.
        let mut recursive_call = false;
        match self.check_arms(&plan, Some(*retry_motive), Some(fold), &mut recursive_call) {
            // Preserve failures in dependencies and interrupted lookups
            // even if only the second check reaches that unit.
            Err(e) if called || !retryable(&e) => Err(e),
            result if recursive_call => result.map(|item| (item, fold.trailing.len())),
            // Both checks may fail before reaching the first self-call.
            // Keep the ordinary diagnostic and identify the other failure
            // without copying a stack of nested alternative diagnostics.
            Err(e)
                if motive.is_none()
                    && e.unit == original.unit
                    && !e.span.is_empty()
                    && e.span != original.span
                    && !original.message.contains('\n') =>
            {
                Err(Diagnostic {
                    message: format!(
                        "{}\nWith an inferred recursive motive, {} (bytes {}..{})",
                        original.message,
                        e.message.lines().next().unwrap_or_default(),
                        e.span.start,
                        e.span.end,
                    ),
                    ..original
                })
            }
            _ => Err(original),
        }
    }

    // Open the specialized product after the fields and hypotheses. Use the
    // original binder identities so a pattern that shadows a name wins.
    fn arm_arguments(
        &mut self,
        scope: &mut Env,
        trailing: &[(Id, Id)],
        mut target: Id,
    ) -> Result<(Vec<(Id, Id)>, Id)> {
        let mut names = BTreeMap::new();
        let mut args = Vec::with_capacity(trailing.len());
        for &(old, _) in trailing {
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.kernel.get(target)
            else {
                return Err(Diagnostic::new(
                    0..0,
                    "expected a function-valued recursive answer",
                ));
            };
            let value = scope.fresh_binder(self.kernel, domain, None)?;
            names.insert(old, Item { value, ty: domain });
            args.push((value, domain));
            target = self.kernel.replace(result, var, value, 0)?;
        }
        for item in scope.names.values_mut() {
            if let Some(&arg) = names.get(&item.value) {
                *item = arg;
            }
        }
        Ok((args, target))
    }

    fn arm_scope(
        &mut self,
        plan: &Branches<'_, '_>,
        index: usize,
        arm: &Arm,
        trailing: usize,
    ) -> Result<(Env, Pattern)> {
        let mut scope = plan.env.clone();
        let names = self.pattern_names(&arm.binders, &mut scope, plan.depth)?;
        scope.binders.truncate(scope.binders.len() - trailing);
        if let Some(f) = plan.definition {
            // DECISION(2026-12-28): Forget the outer holder under a recursive name. Why: the recursive answer cannot inherit an outer ownership contract.
            if let Some(trace) = &mut scope.usage {
                trace.shadow(&f.name);
            }
            scope.names.insert(f.name.clone(), f.marker);
        }
        let mut defined = BTreeSet::new();
        let pattern = plan.coverage.bind(
            self,
            index,
            &arm.binders,
            &names,
            &mut scope,
            &mut defined,
            &arm.body,
            plan.depth,
        )?;
        scope.trace_pattern(&arm.binders, names);
        Ok((scope, pattern))
    }

    // A match with neither a motive nor an expected type must find one
    // result type outside all its patterns. Start with the most informative
    // arm, then restore constructor order for coverage and reduction.
    fn infer_arms(&mut self, plan: &Branches<'_, '_>) -> Result<Item> {
        let (first, arms) = plan.inference_order()?;
        let mut results = inference::ArmResults::default();
        for (i, arm) in arms {
            let (mut scope, pattern) = self.arm_scope(plan, i, arm, 0)?;
            self.refine_arm(plan.family, &pattern, &mut scope, &mut [])?;
            results.push(self, pattern, &arm.body, scope, plan.depth)?;
        }
        let (ty, mut values) = results.finish(self, plan.env)?;
        values.swap(0, first);
        self.covered_result(plan.family, &plan.coverage, ty, None, false, values)
    }

    fn check_arms(
        &mut self,
        plan: &Branches<'_, '_>,
        motive: Option<Id>,
        fold: Option<&Fold>,
        called: &mut bool,
    ) -> Result<Item> {
        let Branches {
            family,
            subject: _,
            ref ordered,
            ref coverage,
            definition,
            env,
            expected,
            depth,
        } = *plan;
        let input = family.input;
        let fixed = fold.map(|f| &f.fixed);
        let trailing = fold.map_or(&[][..], |f| f.trailing.as_slice());
        let result = match motive {
            Some(m) => self.kernel.apply_motive(m, input, 0)?,
            None => match expected {
                Some(ty) => ty,
                None => return self.infer_arms(plan),
            },
        };
        // DECISION(2026-12-23): Pack fixed-index evidence into the recursive motive. Why: every constructor, including an impossible one, needs a checked branch and hypotheses. Rejected: dropping unreachable arms (the kernel recursor requires them).
        let packed = if fold.is_some_and(|f| f.covered) {
            Some(self.covered_fold(coverage, result, motive)?)
        } else {
            None
        };
        let answer_motive = packed.map_or(motive, |p| Some(p.motive));
        let mut extra = match (motive, fixed, expected) {
            (None, None, Some(ty)) if !coverage.specialized() => {
                self.transport_arguments(family, env, ty)?
            }
            _ => Vec::new(),
        };
        let mut checked = Vec::with_capacity(ordered.len());
        let mut recursive = false;
        for (index, arm) in ordered.iter().enumerate() {
            let Some(arm) = arm else { continue };
            let (mut scope, pattern) = self.arm_scope(plan, index, arm, trailing.len())?;
            let target = match motive {
                Some(m) => self.kernel.apply_motive(m, pattern.constructor, 0)?,
                None => result,
            };
            self.refine_arm(family, &pattern, &mut scope, &mut extra)?;
            let mut answers = Vec::new();
            if let Some(f) = definition
                && fixed.is_some()
            {
                for (root, children) in self.kernel.children(input.ty, index, &pattern.fields, 0)? {
                    // A local declaration may depend on a recursive answer.
                    // Give that answer the same type as the replayed arm.
                    let ty = children.hypothesis(
                        self.kernel,
                        &|k, child, d| match answer_motive {
                            Some(m) => k.apply_motive(m, child, d),
                            None => Ok(f.result),
                        },
                        0,
                    )?;
                    let var = scope.fresh_binder(self.kernel, ty, None)?;
                    answers.push(Hypothesis {
                        root,
                        children,
                        var,
                    });
                }
            }
            let (accumulators, target) = if trailing.is_empty() {
                (Vec::new(), target)
            } else {
                self.arm_arguments(&mut scope, trailing, target)?
            };
            if let Some(f) = definition {
                self.recursion.push(Recursion {
                    definition: f.clone(),
                    fixed: fixed.cloned(),
                    motive: answer_motive,
                    reflexive: packed.map(|p| p.reflexive),
                    answers,
                    called: false,
                });
            }
            let item = self.term(&arm.body, &mut scope, Some(target), depth);
            let mut slots = Vec::new();
            if definition.is_some() {
                let call = self.recursion.pop().unwrap();
                *called |= call.called;
                slots.extend(call.answers.into_iter().map(|answer| answer.var));
            }
            let item = item?;
            if let Some(f) = definition {
                if self.kernel.mentions(item.value, f.marker.value)? {
                    return Err(Diagnostic::new(
                        arm.body.span.clone(),
                        "recursive function escaped its defining match",
                    ));
                }
                for &slot in &slots {
                    recursive |= self.kernel.mentions(item.value, slot)?;
                }
            }
            let body = self.kernel.lambdas(&accumulators, item.value)?;
            checked.push((pattern, slots, body, arm.body.span.clone()));
        }
        let mut values = Vec::with_capacity(checked.len());
        for (mut pattern, slots, mut body, at) in checked {
            if recursive {
                // Each unfolding sees its own constructor, even when an arm
                // refers to the original parameter by name.
                let (_, args) = self.kernel.spine(pattern.constructor.ty)?;
                let mut map = BTreeMap::from([(input.value, pattern.constructor.value)]);
                let uniform = family.parameters;
                // DECISION(2026-12-28): Rewrite only variable indices in recursive arms. Why: a closed index is a value and shared occurrences must retain that value. Rejected: rewriting every index by arena ID (it changes unrelated proof terms).
                for (&old, &new) in family.args[uniform..].iter().zip(&args[uniform..]) {
                    if matches!(self.kernel.get(old), Node::Var) {
                        map.insert(old, new);
                    }
                }
                // DECISION(2026-12-28): Check each referenced parameter before recursive-arm substitution. Why: a constructor at another index may change its type. Rejected: checking only the subject (a varying index can also change type).
                // shortcut: require conversion here; admit other cases only with checked transport.
                if self.kernel.mentions(body, input.value)? {
                    let ty = self.kernel.rewrite(input.ty, &map, 0)?;
                    if !self.kernel.equal(ty, pattern.constructor.ty, 0)? {
                        return Err(Diagnostic::new(
                            at,
                            "recursive arm substitutes a value of the wrong type",
                        ));
                    }
                }
                if let Some(f) = definition {
                    let mut ty = self.kernel.family(family.head)?.head_type;
                    for (i, &new) in args.iter().enumerate() {
                        let Node::Pi {
                            var,
                            domain,
                            result,
                        } = *self.kernel.get(ty)
                        else {
                            return Err(Diagnostic::new(at, "invalid family index arguments"));
                        };
                        if i >= uniform {
                            let old = family.args[i];
                            if matches!(self.kernel.get(old), Node::Var)
                                && self.kernel.mentions(body, old)?
                            {
                                let Some(&(_, old_ty)) = f.binders.iter().find(|&&(v, _)| v == old)
                                else {
                                    return Err(Diagnostic::new(at, "missing index binder"));
                                };
                                let rewritten = self.kernel.rewrite(old_ty, &map, 0)?;
                                if !self.kernel.equal(rewritten, domain, 0)? {
                                    return Err(Diagnostic::new(
                                        at,
                                        "recursive arm substitutes a value of the wrong type",
                                    ));
                                }
                            }
                        }
                        ty = self.kernel.replace(result, var, new, 0)?;
                    }
                }
                body = self.kernel.rewrite(body, &map, 0)?;
                pattern.vars.extend(slots);
            }
            values.push((pattern, body));
        }
        if coverage.specialized() {
            debug_assert!(extra.is_empty());
            return self.covered_result(family, coverage, result, motive, recursive, values);
        }
        self.transport_result(family, result, values, motive, recursive, extra)
    }
}
