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

pub(super) struct Hypothesis {
    pub root: Id,
    pub children: Children,
    pub var: Id,
}

pub(super) struct Recursion {
    pub definition: Definition,
    pub fixed: Option<usize>,
    pub motive: Option<Id>,
    pub answers: Vec<Hypothesis>,
    pub called: bool,
}

impl Recursion {
    // The checked child is neutral: a pattern variable followed by its
    // applications and projections. Aliases have already reduced away.
    fn answer(&self, k: &mut Kernel, subject: Item) -> Result<Option<Item>> {
        let mut root = subject.value;
        let mut path = Vec::new();
        while let Node::App(parent, _) | Node::Projection(parent, _) = *k.get(root) {
            k.step(0)?;
            path.push(root);
            root = parent;
        }
        let Some(h) = self.answers.iter().find(|h| h.root == root) else {
            return Ok(None);
        };
        let mut tree = &h.children;
        let mut value = h.var;
        let mut selectors = BTreeMap::new();
        for step in path.into_iter().rev() {
            match (tree, k.get(step)) {
                (Children::Function(var, result), Node::App(_, arg)) => {
                    let arg = *arg;
                    selectors.insert(*var, arg);
                    value = k.apply(value, arg, 0)?;
                    tree = result;
                }
                (Children::Record(fields), Node::Projection(_, key)) => {
                    let Some((key, child)) = fields.iter().find(|(name, _)| name == key) else {
                        return Ok(None);
                    };
                    // A single contributing field supplies its answer directly.
                    if fields.len() > 1 {
                        value = k.project(value, key)?;
                    }
                    tree = child;
                }
                _ => return Ok(None),
            }
        }
        let Children::Leaf(child) = tree else {
            return Ok(None);
        };
        let child_type = k.rewrite(child.ty, &selectors, 0)?;
        if !k.equal(child_type, subject.ty, 0)? {
            return Ok(None);
        }
        let ty = match self.motive {
            Some(m) => k.apply_motive(m, subject, 0)?,
            None => self.definition.result,
        };
        Ok(Some(Item { value, ty }))
    }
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
        let item = if matches!(body.kind, Form::Decrease(..)) {
            self.decrease(
                body,
                &mut scope,
                *binders.last().unwrap(),
                result,
                level,
                depth,
            )?
        } else if let Some(name) = name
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
        let value = self.kernel.lambdas(&binders, item.value)?;
        Ok(Item { value, ty })
    }

    pub(super) fn recursive_head(&self, mut head: &Expr, env: &Env) -> Option<usize> {
        while let Form::Apply(f, _) = &head.kind {
            head = f;
        }
        let Form::Var(name) = &head.kind else {
            return None;
        };
        let item = env.names.get(name)?;
        self.recursion
            .iter()
            .rposition(|c| c.definition.marker.value == item.value)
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
        let Some(index) = self.recursive_head(expr, env) else {
            return Ok(None);
        };
        let call = &mut self.recursion[index];
        call.called = true;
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
        let subject = Item {
            value: supplied[&var],
            ty: instance,
        };
        if let Some(answer) = self.recursion[index].answer(self.kernel, subject)? {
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
        Err(Diagnostic::new(
            args[prefix.len() - 1].span.clone(),
            "recursive argument must select a child of this constructor",
        ))
    }
}
