// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::rc::Rc;

// A multi-parameter lambda shares each inner annotation with the corresponding
// product in its result type. Stop before a separately written lambda.
pub(super) fn body_of(mut e: &Expr) -> &Expr {
    while let Form::Lambda(_, _, result, body) = &e.kind {
        if let Form::Lambda(_, dom, cod, _) = &body.kind
            && !matches!(&result.kind, Form::Pi(_, a, b) if Rc::ptr_eq(dom,a) && Rc::ptr_eq(cod,b))
        {
            return body;
        }
        e = body;
    }
    e
}

#[derive(Clone)]
pub(super) struct Definition {
    pub name: String,
    pub marker: Item,
    binders: Vec<(Id, Id)>,
    result: Id,
}

pub(super) struct Recursion {
    pub definition: Definition,
    pub answers: Vec<(Id, Id)>,
}

impl Checker<'_> {
    pub(super) fn lambda(
        &mut self,
        mut name: Option<&str>,
        mut expr: &Expr,
        env: &Env,
        depth: usize,
    ) -> Result<Item> {
        let body = body_of(expr);
        let mut scope = env.clone();
        let mut binders = Vec::new();
        let result = loop {
            let Form::Lambda(param, domain, annotation, inner) = &expr.kind else {
                unreachable!()
            };
            let (ty, _) = self.type_of(domain, &mut scope, depth)?;
            let var = self.kernel.put(Node::Var)?;
            if let Some(key) = param {
                if name == Some(key) {
                    name = None;
                }
                scope.insert(key.clone(), Item { value: var, ty });
            }
            binders.push((var, ty));
            if core::ptr::eq(body, inner.as_ref()) {
                break self.type_of(annotation, &mut scope, depth)?.0;
            }
            expr = inner;
        };
        let ty = self.kernel.products(&binders, result)?;
        let subject = binders.last().unwrap().0;
        let item = if let Some(name) = name
            && let Form::Match(input, None, _) = &body.kind
            && let Form::Var(key) = &input.kind
            && scope.get(key).is_some_and(|v| v.value == subject)
            && !self.kernel.mentions(result, subject)?
        {
            let definition = Definition {
                name: name.into(),
                marker: Item {
                    value: self.kernel.put(Node::Var)?,
                    ty,
                },
                binders: binders.clone(),
                result,
            };
            self.cases(body, &mut scope, Some(result), depth, Some(definition))?
        } else {
            self.term(body, &mut scope, Some(result), depth)?
        };
        let mut value = item.value;
        for (var, _) in binders.into_iter().rev() {
            value = self.kernel.put(Node::Lam { var, body: value })?;
        }
        Ok(Item { value, ty })
    }

    // An exact call to the defining name denotes an answer supplied by the
    // recursor. Extra arguments apply to that answer in the ordinary way.
    pub(super) fn recursive_call(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        depth: usize,
    ) -> Result<Option<Item>> {
        let mut head = expr;
        let mut args = Vec::new();
        while let Form::Apply(f, arg) = &head.kind {
            args.push(arg.as_ref());
            head = f;
        }
        let Form::Var(key) = &head.kind else {
            return Ok(None);
        };
        let Some(item) = env.get(key) else {
            return Ok(None);
        };
        let Some(call) = self
            .recursion
            .iter()
            .rev()
            .find(|c| c.definition.marker.value == item.value)
        else {
            return Ok(None);
        };
        if args.len() > call.definition.binders.len() {
            return Ok(None);
        }
        if args.len() < call.definition.binders.len() {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "recursive call needs every parameter",
            ));
        }
        // Check source arguments now, including any the surrounding term
        // might later discard by beta reduction or an unused local binding.
        let answers = call.answers.clone();
        let definition = call.definition.clone();
        for (i, (arg, &(slot, ty))) in args.into_iter().rev().zip(&definition.binders).enumerate() {
            let value = self.term(arg, env, Some(ty), depth)?.value;
            if i + 1 == definition.binders.len() {
                for (child, answer) in answers {
                    if self.kernel.equal(value, child, 0)? {
                        return Ok(Some(Item {
                            value: answer,
                            ty: definition.result,
                        }));
                    }
                }
                return Err(Diagnostic::new(
                    arg.span.clone(),
                    "recursive argument must be a direct child",
                ));
            }
            if !self.kernel.equal(value, slot, 0)? {
                return Err(Diagnostic::new(
                    arg.span.clone(),
                    "recursive call changes a fixed argument",
                ));
            }
        }
        unreachable!()
    }
}
