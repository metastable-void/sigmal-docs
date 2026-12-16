// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

impl Checker<'_> {
    pub(super) fn block(
        &mut self,
        e: &Expr,
        env: &Env,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Item> {
        let Form::Block(bindings, result) = &e.kind else {
            unreachable!()
        };
        let mut scope = env.clone();
        let mut defined = alloc::collections::BTreeSet::new();
        let mut pending = Vec::new();
        let base = scope.defaults.len();
        for binding in bindings {
            match binding {
                Binding::Register(span, ty, expr) => {
                    let ty = self.type_of(ty, &mut scope, d)?.0;
                    let item = self.term(expr, &mut scope, Some(ty), d)?;
                    self.register(&mut scope, base, item, span)?;
                }
                Binding::Define(name, ann, expr) => {
                    let ty = ann
                        .as_ref()
                        .map(|a| self.type_of(a, &mut scope, d).map(|(t, _)| t))
                        .transpose()?;
                    let item = self.named_term(expr, &mut scope, ty, d, name.as_deref())?;
                    if let Some(key) = name {
                        define(&mut scope, &mut defined, key, item, &expr.span)?;
                    }
                }
                Binding::Destructure(key, names, expr) => {
                    let input = self.term(expr, &mut scope, None, d)?;
                    let family = self.instance(input).map_err(|err| err.at(&expr.span))?;
                    let name = self.key(key, &mut scope, d)?;
                    let def = self.kernel.family(family.head)?;
                    def.index(&name).map_err(|err| err.at(&key.span))?;
                    if def.constructors.len() != 1 {
                        return Err(Diagnostic::new(
                            expr.span.clone(),
                            "binding requires a single possible constructor",
                        ));
                    }
                    let pattern =
                        self.pattern(&family, 0, names, &mut scope, &mut defined, expr)?;
                    self.key_refinements = self.refine_arm(&family, &pattern, &mut scope)?;
                    pending.push((family, pattern));
                }
                Binding::Open(keys, expr) => {
                    let obj = self.term(expr, &mut scope, None, d)?;
                    let obj = self.payload(obj).map_err(|err| err.at(&expr.span))?;
                    let mut selections = Vec::new();
                    if let Some(keys) = keys {
                        for (key, target) in keys {
                            let name = self.key(key, &mut scope, d)?;
                            selections.push((name, &key.span, target));
                        }
                    }
                    let Node::Row(row) = self.kernel.get(obj.ty) else {
                        return Err(Diagnostic::new(
                            expr.span.clone(),
                            "expected a record to open",
                        ));
                    };
                    if keys.is_none() {
                        selections.extend(
                            row.iter()
                                .map(|f| (f.name.clone(), &expr.span, &Target::Same)),
                        );
                    }
                    // Resolve every selector before introducing the first name.
                    // A discard checks membership without projecting a value.
                    for (key, span, _) in &selections {
                        if !scope_contains(row, key) {
                            return Err(Diagnostic::new(
                                (*span).clone(),
                                format!("unknown field {key}"),
                            ));
                        }
                    }
                    for (key, span, target) in selections {
                        let (name, at) = match target {
                            Target::Discard => continue,
                            Target::Named(name, at) => (name, at),
                            Target::Same => {
                                let Symbol::Text(name) = &key else {
                                    return Err(Diagnostic::new(
                                        span.clone(),
                                        "nontext field needs an explicit local name",
                                    ));
                                };
                                (name, span)
                            }
                        };
                        let field = self.field(obj, &key).map_err(|err| err.at(span))?;
                        define(&mut scope, &mut defined, name, field, at)?;
                    }
                }
            }
        }
        let mut tail = match result {
            Some(last) => self.term(last, &mut scope, expected, d),
            None => Ok(Item {
                value: UNIT,
                ty: UNIT_TYPE,
            }),
        }?;
        for (family, pattern) in pending.into_iter().rev() {
            self.closed_result(tail.ty, &pattern, e)?;
            let branch = self.abstract_fields(pattern, tail.value)?;
            tail = self.finish_match(&family, None, tail.ty, alloc::vec![branch], false)?;
        }
        Ok(tail)
    }
}
