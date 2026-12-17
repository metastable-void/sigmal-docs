// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Turn a path down recursive fields into a comparison of natural numbers.
use super::*;

// An arm gets one answer per recursive field. A record with several
// recursive children gives a record of answers under the same keys.
#[derive(Clone, PartialEq)]
struct Edge {
    arm: usize,
    answer: usize,
    keys: Vec<Symbol>,
}

impl Edge {
    // Check the selected answer against the generic branch before using it.
    // A path found on a specialized value must end at a recursive leaf here too.
    fn read(&self, k: &mut Kernel, answers: &[Item], result: Id) -> Result<Id> {
        let invalid = || Diagnostic::new(0..0, "expected an induction hypothesis at this path");
        let mut child = *answers.get(self.answer).ok_or_else(invalid)?;
        for key in &self.keys {
            let Node::Row(fields) = k.get(child.ty).clone() else {
                return Err(invalid());
            };
            child.ty = k.field_type(&fields, child.value, key, 0)?;
            child.value = k.project(child.value, key)?;
        }
        if !k.equal(child.ty, result, 0)? {
            return Err(invalid());
        }
        Ok(child.value)
    }

    fn enqueue(
        &mut self,
        k: &mut Kernel,
        tree: Children,
        depth: usize,
        work: &mut Vec<(Item, usize, Self)>,
    ) -> Result<()> {
        k.step(0)?;
        match tree {
            Children::Leaf(child) => {
                k.spend(self.keys.len())?;
                work.push((child, depth, self.clone()));
            }
            Children::Record(fields) => {
                let multiple = fields.len() > 1;
                for (key, child) in fields {
                    if multiple {
                        self.keys.push(key);
                    }
                    self.enqueue(k, child, depth, work)?;
                    if multiple {
                        self.keys.pop();
                    }
                }
            }
            // A positive function field would need a checked argument.
            Children::Function(..) => {}
        }
        Ok(())
    }
}

fn path(k: &mut Kernel, mut parent: Item, needle: Item) -> Result<Vec<Edge>> {
    if matches!(k.get(needle.value), Node::Var) && !k.mentions(parent.value, needle.value)? {
        return Ok(Vec::new());
    }
    let mut path = Vec::new();
    let mut work = Vec::new();
    let mut seen = BTreeSet::new();
    loop {
        k.step(0)?;
        if seen.insert(parent.value)
            && !matches!(
                k.get(parent.value),
                Node::Count(_) | Node::Literal(_) | Node::Position { .. }
            )
            && let Some((arm, args)) = k.select_arm(parent.value, 0)?
        {
            let children = k.children(parent.ty, arm, &args, 0)?;
            for (answer, (_, tree)) in children.into_iter().enumerate() {
                Edge {
                    arm,
                    answer,
                    keys: Vec::new(),
                }
                .enqueue(k, tree, path.len(), &mut work)?;
            }
        }
        let Some((child, depth, edge)) = work.pop() else {
            return Ok(Vec::new());
        };
        path.truncate(depth);
        path.push(edge);
        if k.equal(child.ty, needle.ty, 0)? && k.equal(child.value, needle.value, 0)? {
            return Ok(path);
        }
        parent = child;
    }
}

fn key(i: usize) -> Symbol {
    Symbol::Nat(Nat::Small(i as u128))
}

// Each position asks for the next position in the child's answer. The
// final one asks for position zero, so a whole path adds its length to
// the very same observation of the descendant.
fn rank(k: &mut Kernel, ty: Id, path: &[Edge]) -> Result<Id> {
    let (head, args) = k.spine(ty)?;
    let params = k.family(head)?.parameters;
    let mut row = Vec::new();
    for i in 0..path.len() {
        row.push(Field {
            name: key(i),
            var: k.put(Node::Var)?,
            ty: NAT,
        });
    }
    let result = k.put(Node::Row(row))?;
    let mut motive = result;
    for _ in 0..=args.len() - params {
        let var = k.put(Node::Var)?;
        motive = k.put(Node::Lam { var, body: motive })?;
    }
    let mut arms = Vec::new();
    for arm in 0..k.family(head)?.constructors.len() {
        let branch = views::instantiate_constructor(k, head, &args[..params], arm)?;
        let fields: Vec<_> = branch.fields.iter().map(|&(var, _)| var).collect();
        let mut answers = Vec::new();
        for (_, tree) in k.children(ty, arm, &fields, 0)? {
            answers.push(Item {
                value: k.put(Node::Var)?,
                ty: tree.hypothesis(k, &|_, _, _| Ok(result), 0)?,
            });
        }
        let mut values = Vec::new();
        for (i, edge) in path.iter().enumerate() {
            k.step(0)?;
            let value = if arm == edge.arm {
                let child = edge.read(k, &answers, result)?;
                let next = k.project(child, &key((i + 1) % path.len()))?;
                k.next(next)?
            } else {
                ZERO
            };
            values.push((key(i), value));
        }
        let mut body = k.put(Node::Record(values))?;
        for Item { value: var, .. } in answers.into_iter().rev() {
            body = k.put(Node::Lam { var, body })?;
        }
        arms.push(k.lambdas(&branch.fields, body)?);
    }
    let var = k.put(Node::Var)?;
    let answer = k.cases(
        var,
        Box::new(Eliminator {
            family: ty,
            motive,
            arms,
            recursive: true,
        }),
        0,
    )?;
    let body = k.project(answer, &key(0))?;
    k.put(Node::Lam { var, body })
}

impl Comparison {
    pub(super) fn later(
        mut self,
        k: &mut Kernel,
        indices: &Indices,
        pack: Id,
        at_constructor: bool,
    ) -> Result<Option<Later>> {
        if self.ty == NAT {
            return Later::find(&self, k, at_constructor);
        }
        let left = constructor_head(k, self.a)?;
        if self.ty == BOOL || left == constructor_head(k, self.b)? || !small_family(k, self.ty)? {
            return Ok(None);
        }

        let y = indices.y;
        let start = if at_constructor {
            pack
        } else {
            indices.target.value
        };
        let end = if self.from == self.to { pack } else { start };
        let a = Item {
            value: self.a,
            ty: k.replace(self.ty, y, start, 0)?,
        };
        let b = Item {
            value: self.b,
            ty: k.replace(self.ty, y, end, 0)?,
        };
        let mut steps = if left { path(k, a, b)? } else { path(k, b, a)? };
        let Some(first) = steps.first() else {
            return Ok(None);
        };
        // A unary chain needs only one position regardless of its length.
        if steps.iter().all(|edge| edge == first) {
            steps.truncate(1);
        }
        let measure = rank(k, self.ty, &steps)?;
        (self.from, self.to) = self.observe(k, measure)?;
        self.a = k.replace(self.from, y, start, 0)?;
        self.b = k.replace(self.to, y, end, 0)?;
        self.ty = NAT;
        Later::find(&self, k, at_constructor)
    }
}
