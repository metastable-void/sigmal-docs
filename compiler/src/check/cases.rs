// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod transport;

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

pub(super) struct Pattern {
    vars: Vec<Id>,
    constructor: Item,
}

struct Fold {
    fixed: usize,
    inferred: Option<Id>,
}

struct Branches<'a> {
    family: &'a Instance,
    subject: &'a Expr,
    ordered: Vec<Option<&'a Arm>>,
    definition: Option<&'a Definition>,
    env: &'a Env,
    expected: Option<Id>,
    depth: usize,
}

impl Checker<'_> {
    pub(super) fn instance(&mut self, input: Item) -> Result<Instance> {
        let (head, args) = self.kernel.spine(input.ty)?;
        let parameters = self.kernel.family(head)?.parameters;
        Ok(Instance {
            input,
            head,
            args,
            parameters,
        })
    }

    pub(super) fn pattern(
        &mut self,
        family: &Instance,
        index: usize,
        names: &[Option<String>],
        scope: &mut Env,
        defined: &mut BTreeSet<String>,
        at: &Expr,
    ) -> Result<Pattern> {
        let mut constructor =
            self.kernel
                .constructor(family.head, index, &family.args[..family.parameters])?;
        let mut vars = Vec::new();
        for name in names {
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.kernel.get(constructor.ty)
            else {
                return Err(Diagnostic::new(
                    at.span.clone(),
                    "too many constructor field binders",
                ));
            };
            let slot = scope.fresh_binder(self.kernel, domain)?;
            if let Some(key) = name {
                define(
                    scope,
                    defined,
                    key,
                    Item {
                        value: slot,
                        ty: domain,
                    },
                    &at.span,
                )?;
            }
            constructor.value = self.kernel.apply(constructor.value, slot, 0)?;
            constructor.ty = self.kernel.replace(result, var, slot, 0)?;
            vars.push(slot);
        }
        if matches!(self.kernel.get(constructor.ty), Node::Pi { .. }) {
            return Err(Diagnostic::new(
                at.span.clone(),
                "missing constructor field binder",
            ));
        }
        Ok(Pattern { vars, constructor })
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
                return Err(Diagnostic::new(source.span.clone(), "wrong family arity"));
            };
            let arg = if i < family.parameters {
                arg
            } else {
                let slot = self.kernel.put(Node::Var)?;
                locals.push(slot);
                ty = self.motive_argument(ty, domain, slot, source)?;
                slot
            };
            family_ty = self.kernel.replace(result, var, arg, 0)?;
            instance = self.kernel.apply(instance, arg, 0)?;
        }
        let subject = self.kernel.put(Node::Var)?;
        locals.push(subject);
        ty = self.motive_argument(ty, instance, subject, source)?;
        let Node::Sort(level) = *self.kernel.get(ty) else {
            return Err(Diagnostic::new(
                source.span.clone(),
                "match motive must return a type",
            ));
        };
        for local in locals {
            if self.kernel.mentions(level, local)? {
                return Err(Diagnostic::new(
                    source.span.clone(),
                    "motive universe varies with the subject or its indices",
                ));
            }
        }
        Ok(motive.value)
    }

    fn motive_argument(&mut self, ty: Id, expected: Id, arg: Id, at: &Expr) -> Result<Id> {
        if let Node::Pi {
            domain,
            var,
            result,
        } = *self.kernel.get(ty)
            && self.kernel.equal(domain, expected, 0)?
        {
            return self.kernel.replace(result, var, arg, 0);
        }
        Err(Diagnostic::new(
            at.span.clone(),
            "motive has the wrong domain",
        ))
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

    // The last parameters of a fold are exactly the index variables followed
    // by the value. The family parameters and motive stay fixed as we descend.
    fn fold_header(
        &mut self,
        f: &Definition,
        family: &Instance,
        motive: Option<Id>,
    ) -> Result<Option<Fold>> {
        let (params, indices) = family.args.split_at(family.parameters);
        let Some((subject, prefix)) = f.binders.split_last() else {
            return Ok(None);
        };
        let Some(fixed) = prefix.len().checked_sub(indices.len()) else {
            return Ok(None);
        };
        if subject.0 != family.input.value
            || !prefix[fixed..].iter().map(|(var, _)| var).eq(indices)
        {
            return Ok(None);
        }
        let varying = &f.binders[fixed..];
        let mut dependent = false;
        for &(var, _) in varying {
            if self.kernel.mentions(f.level, var)? {
                return Ok(None);
            }
            if self.kernel.mentions(motive.unwrap_or(f.result), var)? {
                if motive.is_some() {
                    return Ok(None);
                }
                dependent = true;
            }
        }
        for &index in indices {
            if self.kernel.mentions(family.head, index)? {
                return Ok(None);
            }
            for &param in params {
                if self.kernel.mentions(param, index)? {
                    return Ok(None);
                }
            }
        }
        let inferred = if dependent {
            Some(self.kernel.lambdas(varying, f.result)?)
        } else {
            None
        };
        Ok(Some(Fold { fixed, inferred }))
    }

    // Keep index equations local to the arm. Static key lookup also
    // needs a concrete symbol for the refined variable.
    pub(super) fn refine_arm(
        &mut self,
        family: &Instance,
        pattern: &Pattern,
        scope: &mut Env,
    ) -> Result<BTreeMap<Id, Symbol>> {
        let mut keys = self.key_refinements.clone();
        if family.args.len() == family.parameters {
            return Ok(keys);
        }
        let (_, args) = self.kernel.spine(pattern.constructor.ty)?;
        let mut conflicts = BTreeSet::new();
        for (&var, &value) in family.args.iter().zip(&args).skip(family.parameters) {
            if !matches!(self.kernel.get(var), Node::Var) || conflicts.contains(&var) {
                continue;
            }
            if !self.kernel.mentions(value, var)? {
                scope.lookup_indices.push((var, value));
            }
            let Some(key) = self.resolved_symbol(value) else {
                continue;
            };
            if keys.get(&var).is_some_and(|old| *old != key) {
                keys.remove(&var);
                conflicts.insert(var);
            } else {
                keys.insert(var, key);
            }
        }
        Ok(keys)
    }

    pub(super) fn cases(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
        definition: Option<Definition>,
    ) -> Result<Item> {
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
            if ordered[i].replace(arm).is_some() {
                return Err(Diagnostic::new(arm.key.span.clone(), "duplicate match arm"));
            }
        }
        if let Some(i) = ordered.iter().position(Option::is_none) {
            return Err(Diagnostic::new(
                subject.span.clone(),
                format!(
                    "missing match arm for {}",
                    self.kernel.family(family.head)?.constructors[i].0
                ),
            ));
        }
        let motive = motive
            .as_deref()
            .map(|m| self.motive(&family, m, env, depth))
            .transpose()?;
        let fold = match &definition {
            Some(f) if matches!(subject.kind, Form::Var(_)) => {
                self.fold_header(f, &family, motive)?
            }
            _ => None,
        };
        let plan = Branches {
            family: &family,
            subject,
            ordered,
            definition: definition.as_ref(),
            env,
            expected,
            depth,
        };
        let fixed = fold.as_ref().map(|f| f.fixed);
        let mut called = false;
        let Some(inferred) = fold.and_then(|f| f.inferred) else {
            return self.check_arms(&plan, motive, fixed, &mut called);
        };

        // An ordinary match keeps the enclosing result fixed. A branch
        // can fail before the first recursive call, even in a valid fold.
        let original = match self.check_arms(&plan, None, None, &mut called) {
            Ok(item) => return Ok(item),
            Err(e) => e,
        };
        if original.unit.is_some()
            || !matches!(original.kind, ErrorKind::Invalid | ErrorKind::Unsupported)
        {
            return Err(original);
        }

        // Only a call resolved to this definition justifies the inferred
        // motive. A shadowing binder can have exactly the same spelling.
        let mut recursive_call = false;
        match self.check_arms(&plan, Some(inferred), fixed, &mut recursive_call) {
            Err(e) if called || e.kind == ErrorKind::Limit => Err(e),
            result if recursive_call => result,
            // Both checks may fail before reaching the first self-call.
            // Keep the ordinary diagnostic and identify the other failure
            // without copying a stack of nested alternative diagnostics.
            Err(e)
                if e.unit == original.unit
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

    fn check_arms(
        &mut self,
        plan: &Branches<'_>,
        motive: Option<Id>,
        fixed: Option<usize>,
        called: &mut bool,
    ) -> Result<Item> {
        let Branches {
            family,
            subject,
            ref ordered,
            definition,
            env,
            expected,
            depth,
        } = *plan;
        let input = family.input;
        let mut result = match motive {
            Some(m) => Some(self.kernel.apply_motive(m, input, 0)?),
            None => expected,
        };
        let mut extra = match (motive, fixed, expected) {
            (None, None, Some(ty)) => self.transport_arguments(family, env, ty)?,
            _ => Vec::new(),
        };
        let mut checked = Vec::with_capacity(ordered.len());
        let mut recursive = false;
        for (index, arm) in ordered.iter().flatten().enumerate() {
            let mut scope = env.clone();
            if let Some(f) = definition {
                scope.names.insert(f.name.clone(), f.marker);
            }
            let mut defined = BTreeSet::new();
            let pattern = self.pattern(
                family,
                index,
                &arm.binders,
                &mut scope,
                &mut defined,
                &arm.body,
            )?;
            let target = match motive {
                Some(m) => Some(self.kernel.apply_motive(m, pattern.constructor, 0)?),
                None => expected,
            };
            self.transport_arm(&mut extra, &mut scope, &pattern)?;
            let keys = self.refine_arm(family, &pattern, &mut scope)?;
            let mut answers = Vec::new();
            if let Some(f) = definition {
                if fixed.is_some() {
                    for (root, children) in
                        self.kernel.children(input.ty, index, &pattern.vars, 0)?
                    {
                        let var = self.kernel.put(Node::Var)?;
                        answers.push(Hypothesis {
                            root,
                            children,
                            var,
                        });
                    }
                }
                self.recursion.push(Recursion {
                    definition: f.clone(),
                    fixed,
                    motive,
                    answers,
                    called: false,
                });
            }
            let outer = core::mem::replace(&mut self.key_refinements, keys);
            let item = self.term(&arm.body, &mut scope, target, depth);
            self.key_refinements = outer;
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
            if target.is_none() {
                self.closed_result(item.ty, &pattern, &arm.body)?;
                if let Some(ty) = result
                    && !self.kernel.equal(item.ty, ty, 0)?
                {
                    return Err(Diagnostic::new(
                        arm.body.span.clone(),
                        "match arms have different types",
                    ));
                }
                result = Some(item.ty);
            }
            checked.push((pattern, slots, item.value));
        }
        let mut values = Vec::with_capacity(checked.len());
        for (mut pattern, slots, mut body) in checked {
            if recursive {
                // Each unfolding sees its own constructor, even when an arm
                // refers to the original parameter by name.
                let (_, args) = self.kernel.spine(pattern.constructor.ty)?;
                let mut map = BTreeMap::from([(input.value, pattern.constructor.value)]);
                let uniform = family.parameters;
                map.extend(
                    family.args[uniform..]
                        .iter()
                        .copied()
                        .zip(args[uniform..].iter().copied()),
                );
                body = self.kernel.rewrite(body, &map, 0)?;
                pattern.vars.extend(slots);
            }
            values.push((pattern, body));
        }
        let ty = result.ok_or_else(|| {
            Diagnostic::new(
                subject.span.clone(),
                "an empty match requires an expected type",
            )
        })?;
        self.transport_result(family, ty, values, motive, recursive, extra)
    }
}
