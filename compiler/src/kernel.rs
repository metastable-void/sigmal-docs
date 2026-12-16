// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Terms and types share the same arena. Each parameter has a unique slot.
//! A function body is checked once with a neutral parameter. Application
//! substitutes an argument into that open normal form and contracts new redexes.
use crate::{Diagnostic, Limits, Result};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};

pub type Id = usize;

#[derive(Clone, Copy, Debug)]
pub struct Item {
    pub value: Id,
    pub ty: Id,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Eq,
    Lt,
}

impl Op {
    pub fn result(self) -> Id {
        match self {
            Op::Eq | Op::Lt => BOOL,
            _ => U32,
        }
    }

    fn eval(self, a: u32, b: u32) -> Node {
        Node::Word(match self {
            Op::Eq => return Node::Constructor(BOOL, bool_index(a == b)),
            Op::Lt => return Node::Constructor(BOOL, bool_index(a < b)),
            Op::Add => a.wrapping_add(b),
            Op::Sub => a.wrapping_sub(b),
            Op::Mul => a.wrapping_mul(b),
            Op::And => a & b,
            Op::Or => a | b,
            Op::Xor => a ^ b,
        })
    }
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub var: Id,
    pub ty: Id,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Brand {
    Unit,
    Bool,
}

#[derive(Clone, Debug)]
pub enum Node {
    Var,
    Nat,
    Natural(u128),
    U32,
    Word(u32),
    Family(Option<Brand>, Vec<String>),
    Constructor(Id, usize),
    Cases {
        family: Id,
        subject: Id,
        result: Id,
        arms: Vec<Id>,
    },
    Sort(Id),
    Next(Id),
    Max(Id, Id),
    Bound(Id, Id),
    Pi {
        var: Id,
        domain: Id,
        result: Id,
    },
    Lam {
        var: Id,
        body: Id,
    },
    App(Id, Id),
    Builtin(Op),
    Binary(Op, Id, Id),
    Row(Vec<Field>),
    Record(Vec<(String, Id)>),
    Projection(Id, String),
}

pub const NAT: Id = 0;
pub const U32: Id = 1;
pub const UNIT_TYPE: Id = 2;
pub const UNIT: Id = 3;
pub const ZERO: Id = 4;
pub const TYPE: Id = 5;
pub const BOOL: Id = 6;
const BOOL_KEYS: [&str; 2] = ["False", "True"];

pub fn bool_index(value: bool) -> usize {
    let key = if value { "True" } else { "False" };
    BOOL_KEYS
        .binary_search(&key)
        .expect("standard Bool constructor")
}

#[derive(Debug, Clone)]
pub struct Kernel {
    terms: Vec<Node>,
    max_nodes: usize,
    remaining: usize,
}

impl Kernel {
    pub fn new(limits: Limits) -> Result<Self> {
        let mut k = Self {
            terms: Vec::new(),
            max_nodes: limits.nodes,
            remaining: limits.steps,
        };
        for node in [
            Node::Nat,
            Node::U32,
            Node::Family(Some(Brand::Unit), alloc::vec!["unit".into()]),
            Node::Constructor(UNIT_TYPE, 0),
            Node::Natural(0),
            Node::Sort(ZERO),
            Node::Family(
                Some(Brand::Bool),
                BOOL_KEYS.into_iter().map(String::from).collect(),
            ),
        ] {
            k.put(node)?;
        }
        Ok(k)
    }

    pub fn get(&self, id: Id) -> &Node {
        &self.terms[id]
    }

    pub fn step(&mut self, depth: usize) -> Result<()> {
        if depth > 80 {
            return Err(Diagnostic::limit("normalization depth limit exceeded"));
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| Diagnostic::limit("checking step limit exceeded"))?;
        Ok(())
    }

    pub fn put(&mut self, node: Node) -> Result<Id> {
        if self.terms.len() >= self.max_nodes {
            return Err(Diagnostic::limit("term limit exceeded"));
        }
        let mut keys = BTreeSet::new();
        let duplicate = match &node {
            Node::Row(fields) => fields.iter().any(|f| !keys.insert(&f.name)),
            Node::Record(fields) => fields.iter().any(|(key, _)| !keys.insert(key)),
            _ => false,
        };
        if duplicate {
            return Err(Diagnostic::new(0..0, "duplicate record key"));
        }
        let id = self.terms.len();
        self.terms.push(node);
        Ok(id)
    }

    pub fn next(&mut self, a: Id) -> Result<Id> {
        match self.get(a) {
            Node::Natural(n) => {
                self.put(Node::Natural(n.checked_add(1).ok_or_else(|| {
                    Diagnostic::limit("universe level exceeds this implementation")
                })?))
            }
            _ => self.put(Node::Next(a)),
        }
    }

    pub fn max(&mut self, a: Id, b: Id) -> Result<Id> {
        if a == b {
            return Ok(a);
        }
        match (self.get(a), self.get(b)) {
            (Node::Natural(0), _) => Ok(b),
            (_, Node::Natural(0)) => Ok(a),
            (Node::Natural(x), Node::Natural(y)) => Ok(if x > y { a } else { b }),
            _ => self.put(Node::Max(a, b)),
        }
    }

    pub fn bound(&mut self, var: Id, level: Id) -> Result<Id> {
        if level < var || matches!(self.get(level), Node::Natural(_)) {
            Ok(level)
        } else {
            self.put(Node::Bound(var, level))
        }
    }

    pub fn apply(&mut self, f: Id, arg: Id, depth: usize) -> Result<Id> {
        self.step(depth)?;
        match *self.get(f) {
            Node::Lam { var, body } => self.replace(body, var, arg, depth + 1),
            Node::App(head, a) if matches!(self.get(head), Node::Builtin(_)) => {
                let Node::Builtin(op) = *self.get(head) else {
                    unreachable!()
                };
                self.binary(op, a, arg)
            }
            _ => self.put(Node::App(f, arg)),
        }
    }

    fn binary(&mut self, op: Op, a: Id, b: Id) -> Result<Id> {
        match (self.get(a), self.get(b)) {
            (Node::Word(x), Node::Word(y)) => self.put(op.eval(*x, *y)),
            _ => self.put(Node::Binary(op, a, b)),
        }
    }

    // Constructor positions and arm vectors use the family's sorted key order.
    pub fn cases(&mut self, family: Id, subject: Id, result: Id, arms: Vec<Id>) -> Result<Id> {
        if let Node::Constructor(_, index) = self.get(subject) {
            return arms
                .get(*index)
                .copied()
                .ok_or_else(|| Diagnostic::new(0..0, "missing match arm"));
        }
        self.put(Node::Cases {
            family,
            subject,
            result,
            arms,
        })
    }

    pub fn project(&mut self, obj: Id, key: &str) -> Result<Id> {
        if let Node::Record(fields) = self.get(obj) {
            return fields
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| *v)
                .ok_or_else(|| Diagnostic::new(0..0, "missing value field"));
        }
        self.put(Node::Projection(obj, key.into()))
    }

    pub fn field_type(&mut self, row: &[Field], obj: Id, key: &str, depth: usize) -> Result<Id> {
        let mut mapping = BTreeMap::new();
        for field in row {
            self.step(0)?;
            if field.name == key {
                return self.rewrite(field.ty, &mapping, depth);
            }
            mapping.insert(field.var, self.project(obj, &field.name)?);
        }
        Err(Diagnostic::new(
            0..0,
            alloc::format!("unknown field {key:?}"),
        ))
    }

    pub fn replace(&mut self, body: Id, var: Id, arg: Id, depth: usize) -> Result<Id> {
        if body < var {
            return Ok(body);
        }
        self.rewrite(body, &BTreeMap::from([(var, arg)]), depth)
    }

    // A cached result is valid only for one substitution. Entering a binder
    // changes that substitution, even if the original term is shared.
    pub fn rewrite(&mut self, id: Id, map: &BTreeMap<Id, Id>, depth: usize) -> Result<Id> {
        self.rebuild(id, map, &mut BTreeMap::new(), depth)
    }

    fn rebuild(
        &mut self,
        id: Id,
        map: &BTreeMap<Id, Id>,
        memo: &mut BTreeMap<Id, Id>,
        depth: usize,
    ) -> Result<Id> {
        self.step(depth)?;
        if let Some(&v) = map.get(&id).or_else(|| memo.get(&id)) {
            return Ok(v);
        }
        if map.first_key_value().is_none_or(|(&min, _)| id < min) {
            return Ok(id);
        }
        let d = depth + 1;
        let v = match self.get(id).clone() {
            Node::Var
            | Node::Nat
            | Node::Natural(_)
            | Node::Word(_)
            | Node::U32
            | Node::Family(..)
            | Node::Constructor(..)
            | Node::Builtin(_) => return Ok(id),
            Node::Lam { var, body } | Node::Bound(var, body) => {
                let fresh = self.put(Node::Var)?;
                let mut inner = map.clone();
                inner.insert(var, fresh);
                let body = self.rewrite(body, &inner, d)?;
                if matches!(self.get(id), Node::Lam { .. }) {
                    self.put(Node::Lam { var: fresh, body })?
                } else {
                    self.bound(fresh, body)?
                }
            }
            Node::Pi {
                var,
                domain,
                result,
            } => {
                let domain = self.rebuild(domain, map, memo, d)?;
                let fresh = self.put(Node::Var)?;
                let mut inner = map.clone();
                inner.insert(var, fresh);
                let result = self.rewrite(result, &inner, d)?;
                self.put(Node::Pi {
                    var: fresh,
                    domain,
                    result,
                })?
            }
            Node::App(f, x) => {
                let f = self.rebuild(f, map, memo, d)?;
                let x = self.rebuild(x, map, memo, d)?;
                self.apply(f, x, d)?
            }
            Node::Binary(op, a, b) => {
                let a = self.rebuild(a, map, memo, d)?;
                let b = self.rebuild(b, map, memo, d)?;
                self.binary(op, a, b)?
            }
            Node::Sort(n) => {
                let n = self.rebuild(n, map, memo, d)?;
                self.put(Node::Sort(n))?
            }
            Node::Next(n) => {
                let n = self.rebuild(n, map, memo, d)?;
                self.next(n)?
            }
            Node::Max(a, b) => {
                let a = self.rebuild(a, map, memo, d)?;
                let b = self.rebuild(b, map, memo, d)?;
                self.max(a, b)?
            }
            Node::Row(mut row) => {
                let mut inner = map.clone();
                for f in &mut row {
                    f.ty = self.rewrite(f.ty, &inner, d)?;
                    let var = self.put(Node::Var)?;
                    inner.insert(f.var, var);
                    f.var = var;
                }
                self.put(Node::Row(row))?
            }
            Node::Record(mut fields) => {
                for (_, value) in &mut fields {
                    *value = self.rebuild(*value, map, memo, d)?;
                }
                self.put(Node::Record(fields))?
            }
            Node::Cases {
                family,
                subject,
                result,
                mut arms,
            } => {
                let subject = self.rebuild(subject, map, memo, d)?;
                if let Node::Constructor(_, index) = self.get(subject) {
                    self.rebuild(arms[*index], map, memo, d)?
                } else {
                    let result = self.rebuild(result, map, memo, d)?;
                    for branch in &mut arms {
                        *branch = self.rebuild(*branch, map, memo, d)?;
                    }
                    self.cases(family, subject, result, arms)?
                }
            }
            Node::Projection(obj, key) => {
                let obj = self.rebuild(obj, map, memo, d)?;
                self.project(obj, &key)?
            }
        };
        memo.insert(id, v);
        Ok(v)
    }

    pub fn equal(&mut self, a: Id, b: Id, depth: usize) -> Result<bool> {
        self.step(depth)?;
        if a == b {
            return Ok(true);
        }
        let d = depth + 1;
        use Node::*;
        Ok(match (self.get(a).clone(), self.get(b).clone()) {
            (Natural(x), Natural(y)) => x == y,
            (Family(p, xs), Family(q, ys)) => p == q && xs == ys,
            (Constructor(p, i), Constructor(q, j)) => i == j && self.equal(p, q, d)?,
            (
                Cases {
                    family: a,
                    subject: x,
                    result: p,
                    arms: xs,
                },
                Cases {
                    family: b,
                    subject: y,
                    result: q,
                    arms: ys,
                },
            ) => {
                if xs.len() != ys.len()
                    || !self.equal(a, b, d)?
                    || !self.equal(x, y, d)?
                    || !self.equal(p, q, d)?
                {
                    return Ok(false);
                }
                for (l, r) in xs.into_iter().zip(ys) {
                    if !self.equal(l, r, d)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Word(x), Word(y)) => x == y,
            (Builtin(x), Builtin(y)) => x == y,
            (Sort(x), Sort(y)) | (Next(x), Next(y)) => self.equal(x, y, d)?,
            (
                Pi {
                    var: x,
                    domain: u,
                    result: s,
                },
                Pi {
                    var: y,
                    domain: v,
                    result: t,
                },
            ) => self.equal(u, v, d)? && self.equal_under(x, s, y, t, d)?,
            (Lam { var: x, body: s }, Lam { var: y, body: t }) | (Bound(x, s), Bound(y, t)) => {
                self.equal_under(x, s, y, t, d)?
            }
            (App(f, x), App(g, y)) | (Max(f, x), Max(g, y)) => {
                self.equal(f, g, d)? && self.equal(x, y, d)?
            }
            (Binary(p, u, x), Binary(q, v, y)) => {
                p == q && self.equal(u, v, d)? && self.equal(x, y, d)?
            }
            (Projection(u, x), Projection(v, y)) => x == y && self.equal(u, v, d)?,
            (Row(xs), Row(ys)) if xs.len() == ys.len() => {
                let receiver = self.put(Var)?;
                for x in &xs {
                    if !ys.iter().any(|y| y.name == x.name) {
                        return Ok(false);
                    }
                    let t = self.field_type(&xs, receiver, &x.name, d)?;
                    let u = self.field_type(&ys, receiver, &x.name, d)?;
                    if !self.equal(t, u, d)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Record(xs), Record(ys)) if xs.len() == ys.len() => {
                for (key, x) in xs {
                    let Some((_, y)) = ys.iter().find(|(k, _)| *k == key) else {
                        return Ok(false);
                    };
                    if !self.equal(x, *y, d)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    fn equal_under(&mut self, x: Id, s: Id, y: Id, t: Id, d: usize) -> Result<bool> {
        let fresh = self.put(Node::Var)?;
        let a = self.replace(s, x, fresh, d)?;
        let b = self.replace(t, y, fresh, d)?;
        self.equal(a, b, d)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shared_subterm_under_a_binder_keeps_its_bound_variable() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let y = k.put(Node::Var)?;
        let g = k.put(Node::Var)?;
        let shared = k.put(Node::App(g, y))?;
        let product = k.put(Node::Pi {
            var: y,
            domain: NAT,
            result: shared,
        })?;
        let pair = k.put(Node::Record(alloc::vec![
            ("outside".into(), shared),
            ("inside".into(), product),
        ]))?;
        let replaced = k.replace(pair, y, ZERO, 0)?;
        let outside = k.project(replaced, "outside")?;
        let inside = k.project(replaced, "inside")?;
        assert!(matches!(k.get(outside), Node::App(_, ZERO)));
        let Node::Pi { var, result, .. } = *k.get(inside) else {
            panic!("expected product")
        };
        assert!(matches!(k.get(result), Node::App(_, arg) if *arg == var));
        Ok(())
    }

    #[test]
    fn even_internal_records_need_distinct_keys() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        assert!(
            k.put(Node::Record(alloc::vec![
                ("a".into(), ZERO),
                ("a".into(), UNIT)
            ]))
            .is_err()
        );
        let f = Field {
            name: "a".into(),
            var: k.put(Node::Var)?,
            ty: NAT,
        };
        assert!(k.put(Node::Row(alloc::vec![f.clone(), f])).is_err());
        Ok(())
    }
}
