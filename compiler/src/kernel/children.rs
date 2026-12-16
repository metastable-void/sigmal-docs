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
}

impl Children {
    pub(super) fn reduce(self, k: &mut Kernel, elim: &Eliminator, depth: usize) -> Result<Id> {
        match self {
            Self::Leaf(child) => {
                let mut next = elim.clone();
                next.family = child.ty;
                k.cases(child.value, Box::new(next), depth)
            }
            Self::Function(var, result) => {
                let body = result.reduce(k, elim, depth + 1)?;
                k.put(Node::Lam { var, body })
            }
            Self::Record(mut fields) if fields.len() == 1 => {
                fields.pop().unwrap().1.reduce(k, elim, depth + 1)
            }
            Self::Record(fields) => {
                let mut answers = Vec::with_capacity(fields.len());
                for (key, child) in fields {
                    answers.push((key, child.reduce(k, elim, depth + 1)?));
                }
                k.put(Node::Record(answers))
            }
        }
    }
}
