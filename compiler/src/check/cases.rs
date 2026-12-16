// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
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
            let slot = self.kernel.put(Node::Var)?;
            if let Some(key) = name {
                define(
                    scope,
                    defined,
                    key,
                    Item {
                        value: slot,
                        ty: domain,
                    },
                    at,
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

    fn at_constructor(&mut self, motive: Id, parameters: usize, item: Item) -> Result<Id> {
        let (_, args) = self.kernel.spine(item.ty)?;
        let f = self.kernel.specialize(motive, &args[parameters..], 0)?;
        self.kernel.apply(f, item.value, 0)
    }

    pub(super) fn finish_match(
        &mut self,
        family: &Instance,
        motive: Option<Id>,
        ty: Id,
        arms: Vec<Id>,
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
        let value = self
            .kernel
            .cases(family.input.ty, family.input.value, ty, motive, arms, 0)?;
        Ok(Item { value, ty })
    }

    pub(super) fn cases(
        &mut self,
        subject: &Expr,
        motive: Option<&Expr>,
        arms: &[Arm],
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        let input = self.term(subject, env, None, depth)?;
        let family = self.instance(input)?;
        let def = self.kernel.family(family.head)?;
        let mut ordered = alloc::vec![None; def.constructors.len()];
        for arm in arms {
            let i = def.index(&arm.key)?;
            if ordered[i].replace(arm).is_some() {
                return Err(Diagnostic::new(
                    arm.body.span.clone(),
                    "duplicate match arm",
                ));
            }
        }
        if let Some(i) = ordered.iter().position(Option::is_none) {
            return Err(Diagnostic::new(
                subject.span.clone(),
                format!("missing match arm for {:?}", def.constructors[i].0),
            ));
        }
        let motive = motive
            .map(|m| self.motive(&family, m, env, depth))
            .transpose()?;
        let mut result = match motive {
            Some(m) => Some(self.at_constructor(m, family.parameters, input)?),
            None => expected,
        };
        let mut values = Vec::with_capacity(ordered.len());
        for (index, arm) in ordered.into_iter().flatten().enumerate() {
            let mut scope = env.clone();
            let mut defined = BTreeSet::new();
            let pattern = self.pattern(
                &family,
                index,
                &arm.binders,
                &mut scope,
                &mut defined,
                &arm.body,
            )?;
            let target = match motive {
                Some(m) => Some(self.at_constructor(m, family.parameters, pattern.constructor)?),
                None => expected,
            };
            let item = self.term(&arm.body, &mut scope, target, depth)?;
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
            values.push(self.abstract_fields(pattern, item.value)?);
        }
        let ty = result.ok_or_else(|| {
            Diagnostic::new(
                subject.span.clone(),
                "an empty match requires an expected type",
            )
        })?;
        self.finish_match(&family, motive, ty, values)
    }
}
