// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// One tree per constructor field that contributes a hypothesis. Keep
// single-field records here: the path to a child still needs every key.
pub enum Children {
    Leaf(Item),
    Function(Id, Box<Children>),
    Record(Vec<(Symbol, Children)>),
}

impl Kernel {
    // Classify children in the declaration, before substitution can make an
    // ordinary field's type look like the family being eliminated.
    pub fn children(
        &mut self,
        instance: Id,
        index: usize,
        fields: &[Id],
        depth: usize,
    ) -> Result<Vec<(Id, Children)>> {
        let (head, args) = self.spine(instance)?;
        let def = self.family(head)?;
        let (binder, parameters) = (def.self_var, def.parameters);
        let mut signature = def.constructors[index].1;
        let mut children = Vec::new();
        let mut map = BTreeMap::from([(binder, head)]);
        // Track actual arguments in telescope order. A recursive field may
        // have different indices from the parent, even in a neutral result.
        for (position, &value) in args[..parameters].iter().chain(fields).enumerate() {
            self.step(depth)?;
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.get(signature)
            else {
                return Err(Diagnostic::new(0..0, "invalid constructor arity"));
            };
            if position >= parameters
                && let Some(tree) = self.field_children(binder, domain, value, &map, depth)?
            {
                children.push((value, tree));
            }
            map.insert(var, value);
            signature = result;
        }
        Ok(children)
    }

    // Follow the checked positive shape in the declaration. Instantiate
    // each leaf with actual arguments and earlier field projections.
    fn field_children(
        &mut self,
        binder: Id,
        ty: Id,
        value: Id,
        map: &BTreeMap<Id, Id>,
        depth: usize,
    ) -> Result<Option<Children>> {
        self.step(depth)?;
        if !self.mentions(ty, binder)? {
            return Ok(None);
        }
        let d = depth + 1;
        let tree = match *self.get(ty) {
            Node::Pi { var, result, .. } => {
                let arg = self.put(Node::Var)?;
                let child = self.apply(value, arg, d)?;
                let mut inner = map.clone();
                inner.insert(var, arg);
                let Some(body) = self.field_children(binder, result, child, &inner, d)? else {
                    return Ok(None);
                };
                Children::Function(arg, Box::new(body))
            }
            Node::Row(ref fields) => {
                let mut inner = map.clone();
                let mut children = Vec::new();
                for field in fields.clone() {
                    let v = self.project(value, &field.name)?;
                    if let Some(child) = self.field_children(binder, field.ty, v, &inner, d)? {
                        children.push((field.name, child));
                    }
                    inner.insert(field.var, v);
                }
                if children.is_empty() {
                    return Ok(None);
                }
                Children::Record(children)
            }
            _ => {
                if self.spine(ty)?.0 != binder {
                    return Err(Diagnostic::new(0..0, "expected a positive recursive field"));
                }
                let ty = self.rewrite(ty, map, depth)?;
                Children::Leaf(Item { value, ty })
            }
        };
        Ok(Some(tree))
    }

    // Each visit leaves one answer. A constructor arm consumes its fields
    // followed by the answers in declaration order. Child indices may change
    // at each visit, while the motive and the arms stay the same.
    pub(super) fn reduce(&mut self, subject: Id, elim: &Eliminator, depth: usize) -> Result<Id> {
        enum Build {
            Arm(Id),
            Lambda(Id),
            Record(Vec<Symbol>),
        }
        enum Task {
            Visit(Children),
            Finish(Build, core::ops::Range<usize>),
        }

        let root = Item {
            value: subject,
            ty: elim.family,
        };
        let mut work = alloc::vec![Task::Visit(Children::Leaf(root))];
        let mut values = Vec::new();
        let mismatch = || Diagnostic::new(0..0, "wrong number of recursive answers");
        while let Some(task) = work.pop() {
            self.step(depth)?;
            let start = values.len();
            match task {
                Task::Visit(Children::Leaf(Item { value, ty })) => {
                    // Recursion visits every predecessor. Reject an impossible
                    // budget before expanding a compact integer into frames.
                    if let Node::Natural(n) = *self.get(value) {
                        if n > self.remaining as u128 {
                            return Err(Diagnostic::limit("checking step limit exceeded"));
                        }
                        if n.saturating_sub(1) > (self.max_nodes - self.terms.len()) as u128 {
                            return Err(Diagnostic::limit("term limit exceeded"));
                        }
                    }
                    let Some((index, fields)) = self.select_arm(value)? else {
                        let mut next = elim.clone();
                        next.family = ty;
                        values.push(self.put(Node::Cases {
                            subject: value,
                            elim: Box::new(next),
                        })?);
                        continue;
                    };
                    let branch = elim.arm(index)?;
                    let children = self.children(ty, index, &fields, depth + 1)?;
                    if children.is_empty() {
                        values.push(self.apply_arm(branch, &fields, depth)?);
                    } else {
                        values.extend(fields);
                        let args = start..values.len() + children.len();
                        work.push(Task::Finish(Build::Arm(branch), args));
                        work.extend(
                            children
                                .into_iter()
                                .rev()
                                .map(|(_, child)| Task::Visit(child)),
                        );
                    }
                }
                Task::Visit(Children::Function(var, body)) => {
                    work.push(Task::Finish(Build::Lambda(var), start..start + 1));
                    work.push(Task::Visit(*body));
                }
                Task::Visit(Children::Record(fields)) => {
                    // A single contributing field supplies its answer directly.
                    let (keys, children): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
                    if keys.len() > 1 {
                        let args = start..start + keys.len();
                        work.push(Task::Finish(Build::Record(keys), args));
                    }
                    work.extend(children.into_iter().rev().map(Task::Visit));
                }
                Task::Finish(build, args) => {
                    if values.len() != args.end {
                        return Err(mismatch());
                    }
                    let base = args.start;
                    let inputs = &values[args];
                    let result = match build {
                        Build::Arm(branch) => self.apply_arm(branch, inputs, depth)?,
                        Build::Lambda(var) => self.put(Node::Lam {
                            var,
                            body: inputs[0],
                        })?,
                        Build::Record(keys) => {
                            let fields = keys.into_iter().zip(inputs.iter().copied()).collect();
                            self.put(Node::Record(fields))?
                        }
                    };
                    values.truncate(base);
                    values.push(result);
                }
            }
        }
        match values.as_slice() {
            &[value] => Ok(value),
            _ => Err(mismatch()),
        }
    }
}
