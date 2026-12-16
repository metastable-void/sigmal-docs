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
    pub binders: Vec<(Id, Id)>,
    pub result: Id,
    pub level: Id,
}

pub(super) struct Recursion {
    pub definition: Definition,
    pub fixed: Option<usize>,
    pub answers: Vec<(Item, Item)>,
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
        let (result, level) = loop {
            let Form::Lambda(param, domain, annotation, inner) = &expr.kind else {
                unreachable!()
            };
            let (ty, _) = self.type_of(domain, &mut scope, depth)?;
            let var = scope.fresh_binder(self.kernel, ty)?;
            if let Some(key) = param {
                if name == Some(key) {
                    name = None;
                }
                scope.names.insert(key.clone(), Item { value: var, ty });
            }
            binders.push((var, ty));
            if core::ptr::eq(body, inner.as_ref()) {
                break self.type_of(annotation, &mut scope, depth)?;
            }
            expr = inner;
        };
        let ty = self.kernel.products(&binders, result)?;
        // A defining match owns the name in its arms even if this version
        // cannot yet elaborate a recursive call with its particular header.
        let item = if let Some(name) = name
            && matches!(body.kind, Form::Match(..))
        {
            let definition = Definition {
                name: name.into(),
                marker: Item {
                    value: self.kernel.put(Node::Var)?,
                    ty,
                },
                binders: binders.clone(),
                result,
                level,
            };
            let item = self.cases(body, &mut scope, Some(result), depth, Some(definition))?;
            if !self.kernel.equal(item.ty, result, 0)? {
                return Err(Diagnostic::new(
                    body.span.clone(),
                    "match does not have the declared result type",
                ));
            }
            item
        } else {
            self.term(body, &mut scope, Some(result), depth)?
        };
        let mut value = item.value;
        for (var, _) in binders.into_iter().rev() {
            value = self.kernel.put(Node::Lam { var, body: value })?;
        }
        Ok(Item { value, ty })
    }

    pub(super) fn recursive_head(&self, mut head: &Expr, env: &Env) -> Option<&Recursion> {
        while let Form::Apply(f, _) = &head.kind {
            head = f;
        }
        let Form::Var(name) = &head.kind else {
            return None;
        };
        let item = env.names.get(name)?;
        self.recursion
            .iter()
            .rev()
            .find(|c| c.definition.marker.value == item.value)
    }

    // An exact call to the defining name denotes an answer supplied by the
    // recursor. Extra arguments apply to that answer in the ordinary way.
    pub(super) fn recursive_call(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Option<Item>> {
        let Some(call) = self.recursive_head(expr, env) else {
            return Ok(None);
        };
        let mut head = expr;
        let mut args = Vec::new();
        while let Form::Apply(f, arg) = &head.kind {
            args.push(arg.as_ref());
            head = f;
        }
        let Some(fixed) = call.fixed else {
            return Err(Diagnostic {
                span: expr.span.clone(),
                ..Diagnostic::unsupported(
                    "recursive calls need a match on the final parameter, with its indices just before it and a uniform motive",
                )
            });
        };
        if args.len() < call.definition.binders.len() {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "recursive call needs every parameter",
            ));
        }
        // Use the ordinary argument checker, keeping the defining name
        // neutral. The temporary application can never escape this method.
        let answers = call.answers.clone();
        let definition = call.definition.clone();
        let checked = self.inferred_call(expr, env, expected, depth, Some(definition.marker))?;
        let (marker, values) = self.kernel.spine(checked.value)?;
        debug_assert_eq!(marker, definition.marker.value);
        args.reverse();
        let (prefix, extra) = values.split_at(definition.binders.len());
        let mut supplied = BTreeMap::new();
        for (i, (&value, &(var, _))) in prefix.iter().zip(&definition.binders).enumerate() {
            if i < fixed && !self.kernel.equal(value, var, 0)? {
                return Err(Diagnostic::new(
                    args[i].span.clone(),
                    "recursive call changes a fixed argument",
                ));
            }
            supplied.insert(var, value);
        }
        let &(var, domain) = definition.binders.last().unwrap();
        let instance = self.kernel.rewrite(domain, &supplied, 0)?;
        for (child, answer) in answers {
            if self.kernel.equal(supplied[&var], child.value, 0)?
                && self.kernel.equal(instance, child.ty, 0)?
            {
                // A left fold applies its recursive answer to the updated
                // accumulator. Check the answer's type before that application.
                let ty = self.kernel.rewrite(definition.result, &supplied, 0)?;
                if !self.kernel.equal(ty, answer.ty, 0)? {
                    return Err(Diagnostic::new(
                        expr.span.clone(),
                        "recursive result has the wrong type",
                    ));
                }
                return Ok(Some(Item {
                    value: self.kernel.specialize(answer.value, extra, 0)?,
                    ty: checked.ty,
                }));
            }
        }
        Err(Diagnostic::new(
            args[prefix.len() - 1].span.clone(),
            "recursive argument must be a direct child",
        ))
    }
}
