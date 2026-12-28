// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// Keep each operator with its operand so a type error still identifies
// the exact prefix of the call that failed. Check arguments in source order.
pub(super) fn split_call(mut e: &Expr) -> (&Expr, Vec<(&Expr, &Expr)>) {
    let mut args = Vec::new();
    while let Form::Apply(f, x) = &e.kind {
        args.push((f.as_ref(), x.as_ref()));
        e = f;
    }
    args.reverse();
    (e, args)
}

pub(super) fn body_of(mut e: &Expr) -> &Expr {
    if matches!(e.kind, Form::Lambda(..)) {
        while let Form::Lambda(_, _, body) | Form::Ascribe(body, _) = &e.kind {
            e = body;
        }
    }
    e
}

#[derive(Clone)]
pub(super) struct Definition {
    pub name: Symbol,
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
    pub fixed: Option<Rc<[usize]>>,
    pub motive: Option<Id>,
    pub reflexive: Option<Item>,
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
                (Children::Function(var, _, result), Node::App(_, arg)) => {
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
        let mut ty = match self.motive {
            Some(m) => k.apply_motive(m, subject, 0)?,
            None => self.definition.result,
        };
        if let Some(refl) = self.reflexive {
            let Node::Pi {
                var,
                domain,
                result,
            } = *k.get(ty)
            else {
                return Ok(None);
            };
            if !k.equal(domain, refl.ty, 0)? {
                return Ok(None);
            }
            value = k.apply(value, refl.value, 0)?;
            ty = k.replace(result, var, refl.value, 0)?;
        }
        Ok(Some(Item { value, ty }))
    }
}

impl Checker<'_> {
    // The parser represents a product as nested arrows. Only its domains
    // and final result need recursive source checks. Bind names left to
    // right, then close each level over its own variable from right to left.
    pub(super) fn product(&mut self, mut e: &Expr, env: &Env, d: usize) -> Result<Item> {
        let mut scope = env.clone();
        let mut binders = Vec::new();
        while let Form::Pi(name, dom, result) = &e.kind {
            if !binders.is_empty() {
                self.source_step(d)?;
            }
            let (ty, level) = self.type_of(dom, &mut scope, d)?;
            let value = scope.fresh_binder(self.kernel, ty, Some(level))?;
            if let Some(key) = self.binder(name, &mut scope, d)? {
                scope.names.insert(key, Item { value, ty });
            }
            binders.push((value, ty, level));
            e = result;
        }
        let (mut result, mut level) = self.type_of(e, &mut scope, d)?;
        for (var, domain, a) in binders.into_iter().rev() {
            let bound = self.kernel.bound(var, domain, level)?;
            level = self.kernel.max(a, bound)?;
            result = self.kernel.put(Node::Pi {
                var,
                domain,
                result,
            })?;
        }
        Ok(Item {
            value: result,
            ty: self.kernel.put(Node::Sort(level))?,
        })
    }

    pub(super) fn lambda(
        &mut self,
        mut name: Option<&Symbol>,
        expr: &Expr,
        env: &Env,
        depth: usize,
    ) -> Result<Item> {
        let Form::Lambda(..) = &expr.kind else {
            unreachable!()
        };
        let mut last = expr;
        loop {
            last = match &last.kind {
                Form::Lambda(_, _, body) | Form::Ascribe(body, _) => body,
                _ => break,
            };
        }
        // DECISION(2026-12-28): Flatten named lambdas and checked ascriptions ending in a match. Why: direct-child calls need one parameter header across both spellings.
        let flatten = name.is_some() && matches!(last.kind, Form::Match(..));
        let mut scope = env.clone();
        let mut binders = Vec::new();
        let mut levels = Vec::new();
        let mut annotations = Vec::new();
        let mut inner_lambdas = Vec::new();
        let mut source = expr;
        let mut current_depth = depth;
        let (body, result, level) = loop {
            let Form::Lambda(parameters, annotation, body) = &source.kind else {
                unreachable!()
            };
            if !core::ptr::eq(source, expr) {
                inner_lambdas.push((source, binders.len()));
            }
            for (param, domain) in parameters {
                let (ty, level) = self.type_of(domain, &mut scope, current_depth)?;
                if name.is_some() && (flatten || matches!(body.kind, Form::Match(..))) {
                    levels.push(level);
                }
                let var = scope.fresh_binder(self.kernel, ty, Some(level))?;
                if let Some(key) = self.binder(param, &mut scope, current_depth)? {
                    if name == Some(&key) {
                        name = None;
                    }
                    if let (Some(trace), Some(param)) = (&mut scope.usage, param) {
                        trace.bind(&key, param);
                    }
                    scope.names.insert(key, Item { value: var, ty });
                }
                binders.push((var, ty));
            }
            let (result, level) = self.type_of(annotation, &mut scope, current_depth)?;
            if flatten && matches!(body.kind, Form::Lambda(..) | Form::Ascribe(..)) {
                annotations.push((result, binders.len(), annotation.span.clone()));
                self.source_step(current_depth)?;
                current_depth += 1;
                let mut next = body.as_ref();
                while let Form::Ascribe(inner, annotation) = &next.kind {
                    let written = self.type_of(annotation, &mut scope, current_depth)?.0;
                    annotations.push((written, binders.len(), annotation.span.clone()));
                    next = inner;
                    if matches!(next.kind, Form::Match(..)) {
                        break;
                    }
                    self.source_step(current_depth)?;
                    current_depth += 1;
                }
                if matches!(next.kind, Form::Lambda(..)) {
                    source = next;
                    continue;
                }
                break (next, result, level);
            }
            break (body.as_ref(), result, level);
        };
        for (written, after, span) in annotations {
            let expanded = self.kernel.products(&binders[after..], result)?;
            if !self.kernel.equal(written, expanded, 0)? {
                return Err(Diagnostic::new(
                    span,
                    "function type does not match its annotation",
                ));
            }
        }
        if let Some(trace) = &scope.usage {
            for (inner, after) in inner_lambdas {
                let ty = self.kernel.products(&binders[after..], result)?;
                trace.lambda(inner, ty);
            }
        }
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
                current_depth,
            )?
        } else if let Some(name) = name
            && matches!(body.kind, Form::Match(..))
        {
            let definition = Definition {
                name: name.clone(),
                marker: Item {
                    value: self.kernel.put(Node::Var)?,
                    ty,
                },
                binders: binders.clone(),
                result,
                level,
            };
            if let Some(trace) = &scope.usage {
                trace.definition(body, definition.marker.value);
            }
            let (item, trailing) = self.cases(
                body,
                &mut scope,
                Some(result),
                current_depth,
                Some((definition, &levels)),
            )?;
            // The recursor already returns the function of these arguments.
            let outer = binders.len() - trailing;
            let result = self.kernel.products(&binders[outer..], result)?;
            binders.truncate(outer);
            if !self.kernel.equal(item.ty, result, 0)? {
                return Err(Diagnostic::new(
                    body.span.clone(),
                    "match does not have the declared result type",
                ));
            }
            item
        } else {
            self.term(body, &mut scope, Some(result), current_depth)?
        };
        let value = self.kernel.lambdas(&binders, item.value)?;
        Ok(Item { value, ty })
    }

    pub(super) fn recursive_marker(&self, item: Item) -> Option<usize> {
        self.recursion
            .iter()
            .rposition(|c| c.definition.marker.value == item.value)
    }

    // An exact call to the defining name denotes an answer supplied by the
    // recursor. Extra arguments apply to that answer in the ordinary way.
    pub(super) fn recursive_call(
        &mut self,
        index: usize,
        expr: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        let call = &mut self.recursion[index];
        call.called = true;
        let (_, args) = split_call(expr);
        let Some(fixed) = call.fixed.clone() else {
            return Err(Diagnostic {
                span: expr.span.clone(),
                ..Diagnostic::unsupported(
                    "recursive calls need a matched parameter with independent variable indices or closed indices, independent fixed arguments and a uniform motive",
                )
            });
        };
        if args.len() < call.definition.binders.len() {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "recursive call needs every parameter through the matched value",
            ));
        }
        // Use the ordinary argument checker, keeping the defining name
        // neutral. The temporary application can never escape this method.
        let definition = call.definition.clone();
        let checked = self.inferred_call(expr, env, expected, depth, Some(definition.marker))?;
        let (marker, values) = self.kernel.spine(checked.value)?;
        if marker != definition.marker.value || values.len() != args.len() {
            return Err(Diagnostic::new(
                expr.span.clone(),
                "invalid recursive application",
            ));
        }
        let (prefix, extra) = values.split_at(definition.binders.len());
        for &i in fixed.iter() {
            if !self.kernel.equal(prefix[i], definition.binders[i].0, 0)? {
                return Err(Diagnostic::new(
                    args[i].1.span.clone(),
                    "recursive call changes a fixed argument",
                ));
            }
        }
        let supplied = definition
            .binders
            .iter()
            .zip(prefix)
            .map(|(&(var, _), &value)| (var, value))
            .collect::<BTreeMap<_, _>>();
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
            return Ok(Item {
                value: self.kernel.specialize(answer.value, extra, 0)?,
                ty: checked.ty,
            });
        }
        Err(Diagnostic::new(
            args[prefix.len() - 1].1.span.clone(),
            "recursive argument must select a child of this constructor",
        ))
    }
}
