// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Terms and types share the same arena. Each parameter has a unique slot.
//! A function body is checked once with a neutral parameter. Application
//! substitutes an argument into that open normal form and contracts new redexes.
mod family;
pub use family::{Eliminator, FamilyDef};

use crate::{Diagnostic, Limits, Result, syntax::Literal};
use alloc::boxed::Box;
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

/// A resolved key contains no variables. Local symbols use the declaring
/// site's arena slot for the lifetime of this checking request.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Symbol {
    Text(String),
    Nat(u128),
    Bytes(Vec<u8>),
    Local(Id),
}

impl core::fmt::Display for Symbol {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Text(s) => write!(f, "{s:?}"),
            Self::Nat(n) => write!(f, "@{{ NatSym {n} }}"),
            Self::Bytes(bytes) => {
                f.write_str("@{ BytesSym b\"")?;
                for byte in bytes {
                    write!(f, "\\x{byte:02x}")?;
                }
                f.write_str("\" }")
            }
            Self::Local(_) => f.write_str("(local symbol)"),
        }
    }
}

impl From<&str> for Symbol {
    fn from(name: &str) -> Self {
        Self::Text(name.into())
    }
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: Symbol,
    pub var: Id,
    pub ty: Id,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Brand {
    Unit,
    Bool,
    Nat,
}

#[derive(Clone, Debug)]
pub enum Node {
    Var,
    // Opaque constants compare by their arena slot, which survives substitution.
    Atom,
    LocalSymbol,
    Literal(Literal),
    Natural(u128),
    U32,
    Word(u32),
    Family(Box<FamilyDef>),
    Constructor(Id, usize),
    Cases { subject: Id, elim: Box<Eliminator> },
    Sort(Id),
    Next(Id),
    Max(Id, Id),
    Bound(Id, Id),
    Pi { var: Id, domain: Id, result: Id },
    Lam { var: Id, body: Id },
    App(Id, Id),
    Builtin(Op),
    Binary(Op, Id, Id),
    Row(Vec<Field>),
    Record(Vec<(Symbol, Id)>),
    Projection(Id, Symbol),
}

pub const U32: Id = 0;
pub const ZERO: Id = 1;
pub const TYPE: Id = 2;
pub const UNIT_TYPE: Id = 4;
pub const UNIT: Id = 5;
pub const BOOL: Id = 7;
pub const NAT: Id = 11;
pub const SYM: Id = 12;
pub const TEXT: Id = 13;
pub const BYTE_STRING: Id = 14;
pub const C_STRING: Id = 15;
pub const TEXT_SYM: Id = 16;
pub const NAT_SYM: Id = 17;
pub const BYTES_SYM: Id = 18;
// Constructor slots follow the same sorted key order as user families.
const NAT_SUCCESSOR: usize = 0;
const NAT_ZERO: usize = 1;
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
    // Only the closed, checked prelude definition can take this shortcut.
    pub(crate) gcd: Option<Id>,
}

impl Kernel {
    pub fn new(limits: Limits) -> Result<Self> {
        let mut k = Self {
            terms: Vec::new(),
            max_nodes: limits.nodes,
            remaining: limits.steps,
            gcd: None,
        };
        assert_eq!(k.put(Node::U32)?, U32);
        assert_eq!(k.put(Node::Natural(0))?, ZERO);
        assert_eq!(k.put(Node::Sort(ZERO))?, TYPE);
        for (brand, keys) in [(Brand::Unit, &["unit"][..]), (Brand::Bool, &BOOL_KEYS[..])] {
            let self_var = k.put(Node::Var)?;
            let family = k.put(Node::Family(Box::new(FamilyDef {
                brand: Some(brand),
                head_type: TYPE,
                self_var,
                parameters: 0,
                constructors: keys.iter().map(|&key| (key.into(), self_var)).collect(),
            })))?;
            if brand == Brand::Unit {
                assert_eq!(family, UNIT_TYPE);
                let unit = k.put(Node::Constructor(family, 0))?;
                assert_eq!(unit, UNIT);
            } else {
                assert_eq!(family, BOOL);
            }
        }
        let self_var = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let successor = k.put(Node::Pi {
            var,
            domain: self_var,
            result: self_var,
        })?;
        let nat = k.put(Node::Family(Box::new(FamilyDef {
            brand: Some(Brand::Nat),
            head_type: TYPE,
            self_var,
            parameters: 0,
            constructors: alloc::vec![("S".into(), successor), ("Zero".into(), self_var)],
        })))?;
        assert_eq!(nat, NAT);
        for id in [
            SYM,
            TEXT,
            BYTE_STRING,
            C_STRING,
            TEXT_SYM,
            NAT_SYM,
            BYTES_SYM,
        ] {
            assert_eq!(k.put(Node::Atom)?, id);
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
        debug_assert!(!matches!(node, Node::Constructor(NAT, NAT_ZERO)));
        debug_assert!(!matches!(node, Node::Next(x) if matches!(self.get(x), Node::Natural(_))));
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

    pub fn natural(&mut self, n: u128) -> Result<Id> {
        if n == 0 {
            Ok(ZERO)
        } else {
            self.put(Node::Natural(n))
        }
    }

    pub fn next(&mut self, a: Id) -> Result<Id> {
        match self.get(a) {
            Node::Natural(n) => self.put(Node::Natural(n.checked_add(1).ok_or_else(|| {
                Diagnostic::limit("natural number exceeds this compiler's 128-bit limit")
            })?)),
            _ => self.put(Node::Next(a)),
        }
    }

    pub fn max(&mut self, a: Id, b: Id) -> Result<Id> {
        if a == b || b == ZERO {
            Ok(a)
        } else if a == ZERO || self.fits(a, b, 0)? {
            Ok(b)
        } else if self.fits(b, a, 0)? {
            Ok(a)
        } else {
            self.put(Node::Max(a, b))
        }
    }

    pub fn bound(&mut self, var: Id, level: Id) -> Result<Id> {
        if !self.mentions(level, var)? {
            Ok(level)
        } else {
            self.put(Node::Bound(var, level))
        }
    }

    pub fn apply(&mut self, f: Id, arg: Id, depth: usize) -> Result<Id> {
        self.step(depth)?;
        match *self.get(f) {
            Node::Constructor(NAT, NAT_SUCCESSOR) => self.next(arg),
            Node::Lam { .. } if Some(f) == self.gcd => self.put(Node::App(f, arg)),
            Node::Lam { var, body } => self.replace(body, var, arg, depth + 1),
            Node::App(head, a) if Some(head) == self.gcd => {
                if let (Node::Natural(x), Node::Natural(y)) = (self.get(a), self.get(arg)) {
                    let (mut x, mut y) = (*x, *y);
                    while y != 0 {
                        self.step(depth)?;
                        (x, y) = (y, x % y);
                    }
                    return self.natural(x);
                }
                // The checked definition recurses on the second argument.
                // If it exposes a constructor, unfold even for an unknown
                // dividend. Otherwise keep the call for later substitution.
                if matches!(self.get(arg), Node::Natural(_) | Node::Next(_)) {
                    let partial = self.unfold_gcd(f, depth + 1)?;
                    return self.apply(partial, arg, depth + 1);
                }
                self.put(Node::App(f, arg))
            }
            Node::App(head, a) if matches!(self.get(head), Node::Builtin(_)) => {
                let Node::Builtin(op) = *self.get(head) else {
                    unreachable!()
                };
                self.binary(op, a, arg)
            }
            _ => self.put(Node::App(f, arg)),
        }
    }

    // Conversion can compare a suspended call with the ordinary recursor.
    fn unfold_gcd(&mut self, term: Id, depth: usize) -> Result<Id> {
        let Some(gcd) = self.gcd else { return Ok(term) };
        let Node::App(f, arg) = *self.get(term) else {
            return Ok(term);
        };
        if f == gcd {
            let Node::Lam { var, body } = *self.get(gcd) else {
                return Err(Diagnostic::new(0..0, "expected the checked gcd function"));
            };
            return self.replace(body, var, arg, depth);
        }
        if matches!(*self.get(f), Node::App(head, _) if head == gcd) {
            let partial = self.unfold_gcd(f, depth + 1)?;
            return self.apply(partial, arg, depth + 1);
        }
        Ok(term)
    }

    fn binary(&mut self, op: Op, a: Id, b: Id) -> Result<Id> {
        match (self.get(a), self.get(b)) {
            (Node::Word(x), Node::Word(y)) => self.put(op.eval(*x, *y)),
            _ => self.put(Node::Binary(op, a, b)),
        }
    }

    // Expose one layer of a constructor value. Even a very large literal only
    // supplies one predecessor. A neutral successor already knows its arm.
    fn select_arm(&mut self, subject: Id) -> Result<Option<(usize, Vec<Id>)>> {
        let (index, fields) = match *self.get(subject) {
            Node::Natural(0) => (NAT_ZERO, Vec::new()),
            Node::Natural(n) => (NAT_SUCCESSOR, alloc::vec![self.natural(n - 1)?]),
            Node::Next(x) => (NAT_SUCCESSOR, alloc::vec![x]),
            _ => {
                let (head, mut args) = self.spine(subject)?;
                let Node::Constructor(owner, index) = *self.get(head) else {
                    return Ok(None);
                };
                let parameters = self.family(owner)?.parameters;
                if args.len() < parameters {
                    return Err(Diagnostic::new(0..0, "missing constructor parameters"));
                }
                args.drain(..parameters);
                (index, args)
            }
        };
        Ok(Some((index, fields)))
    }

    pub fn cases(&mut self, subject: Id, elim: Box<Eliminator>, depth: usize) -> Result<Id> {
        self.step(depth)?;
        let Some((index, fields)) = self.select_arm(subject)? else {
            return self.put(Node::Cases { subject, elim });
        };
        let branch = *elim
            .arms
            .get(index)
            .ok_or_else(|| Diagnostic::new(0..0, "missing match arm"))?;
        let mut body = self.specialize(branch, &fields, depth + 1)?;
        if elim.recursive {
            for child in self.direct_children(elim.family, index, &fields, depth + 1)? {
                let mut child_elim = elim.clone();
                child_elim.family = child.ty;
                let answer = self.cases(child.value, child_elim, depth + 1)?;
                body = self.apply(body, answer, depth + 1)?;
            }
        }
        Ok(body)
    }

    /// The caller has checked the expression at Sym and reduced it.
    pub fn symbol(&self, value: Id) -> Option<Symbol> {
        match *self.get(value) {
            Node::LocalSymbol => Some(Symbol::Local(value)),
            Node::App(head, arg) => match (head, self.get(arg)) {
                (TEXT_SYM, Node::Literal(Literal::Text(s))) => Some(Symbol::Text(s.clone())),
                (NAT_SYM, Node::Natural(n)) => Some(Symbol::Nat(*n)),
                (BYTES_SYM, Node::Literal(Literal::Bytes(b))) => Some(Symbol::Bytes(b.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn project(&mut self, obj: Id, key: &Symbol) -> Result<Id> {
        if let Node::Record(fields) = self.get(obj) {
            return fields
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| *v)
                .ok_or_else(|| Diagnostic::new(0..0, "missing value field"));
        }
        self.put(Node::Projection(obj, key.clone()))
    }

    pub fn field_type(&mut self, row: &[Field], obj: Id, key: &Symbol, depth: usize) -> Result<Id> {
        let mut mapping = BTreeMap::new();
        for field in row {
            self.step(0)?;
            if &field.name == key {
                return self.rewrite(field.ty, &mapping, depth);
            }
            mapping.insert(field.var, self.project(obj, &field.name)?);
        }
        Err(Diagnostic::new(0..0, alloc::format!("unknown field {key}")))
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
        if self.gcd == Some(id) || map.first_key_value().is_none_or(|(&min, _)| id < min) {
            return Ok(id);
        }
        let d = depth + 1;
        let v = match *self.get(id) {
            Node::Var
            | Node::Atom
            | Node::LocalSymbol
            | Node::Literal(_)
            | Node::Natural(_)
            | Node::Word(_)
            | Node::U32
            | Node::Builtin(_) => {
                return Ok(id);
            }
            Node::Family(ref def) if def.brand.is_some() => return Ok(id),
            Node::Family(ref def) => self.rebuild_family(def.clone(), map, d)?,
            Node::Constructor(family, index) => {
                let family = self.rebuild(family, map, memo, d)?;
                self.put(Node::Constructor(family, index))?
            }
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
            Node::Row(ref row) => {
                let mut row = row.clone();
                let mut inner = map.clone();
                for f in &mut row {
                    f.ty = self.rewrite(f.ty, &inner, d)?;
                    let var = self.put(Node::Var)?;
                    inner.insert(f.var, var);
                    f.var = var;
                }
                self.put(Node::Row(row))?
            }
            Node::Record(ref fields) => {
                let mut fields = fields.clone();
                for (_, value) in &mut fields {
                    *value = self.rebuild(*value, map, memo, d)?;
                }
                self.put(Node::Record(fields))?
            }
            Node::Cases { subject, ref elim } => {
                let mut elim = elim.clone();
                let subject = self.rebuild(subject, map, memo, d)?;
                if !elim.recursive
                    && let Some((index, fields)) = self.select_arm(subject)?
                {
                    let branch = *elim
                        .arms
                        .get(index)
                        .ok_or_else(|| Diagnostic::new(0..0, "missing match arm"))?;
                    let branch = self.rebuild(branch, map, memo, d)?;
                    self.specialize(branch, &fields, d)?
                } else {
                    // A child can take another arm. Substitute the fixed arguments
                    // in every branch before reducing a recursive match.
                    elim.family = self.rebuild(elim.family, map, memo, d)?;
                    elim.motive = self.rebuild(elim.motive, map, memo, d)?;
                    for branch in &mut elim.arms {
                        *branch = self.rebuild(*branch, map, memo, d)?;
                    }
                    self.cases(subject, elim, d)?
                }
            }
            Node::Projection(obj, ref key) => {
                let key = key.clone();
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
        let a = self.unfold_gcd(a, d)?;
        let b = self.unfold_gcd(b, d)?;
        use Node::*;
        match (self.get(a), self.get(b)) {
            (Literal(x), Literal(y)) => return Ok(x == y),
            (Literal(_), _) | (_, Literal(_)) => return Ok(false),
            _ => {}
        }
        Ok(match (self.get(a).clone(), self.get(b).clone()) {
            (Natural(x), Natural(y)) => x == y,
            (Family(x), Family(y)) => self.equal_families(&x, &y, d)?,
            (Constructor(p, i), Constructor(q, j)) => i == j && self.equal(p, q, d)?,
            (
                Cases {
                    subject: x,
                    elim: a,
                },
                Cases {
                    subject: y,
                    elim: b,
                },
            ) => {
                if a.recursive != b.recursive
                    || a.arms.len() != b.arms.len()
                    || !self.equal(a.family, b.family, d)?
                    || !self.equal(x, y, d)?
                    || !self.equal(a.motive, b.motive, d)?
                {
                    return Ok(false);
                }
                for (l, r) in a.arms.into_iter().zip(b.arms) {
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
        let outside = k.project(replaced, &"outside".into())?;
        let inside = k.project(replaced, &"inside".into())?;
        assert!(matches!(k.get(outside), Node::App(_, ZERO)));
        let Node::Pi { var, result, .. } = *k.get(inside) else {
            panic!("expected product")
        };
        assert!(matches!(k.get(result), Node::App(_, arg) if *arg == var));
        Ok(())
    }

    #[test]
    fn accelerated_gcd_agrees_with_the_checked_recursor() -> Result<()> {
        let profile = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = profile.gcd.unwrap();
        let grid = (0..=10).flat_map(|a| (0..=10).map(move |b| (a, b)));
        for (a, b) in grid.chain([(13, 8), (8, 13), (21, 13), (21, 1), (21, 2)]) {
            let mut k = profile.clone();
            let pair = [k.natural(a)?, k.natural(b)?];
            let fast = k.specialize(gcd, &pair, 0)?;
            k.gcd = None;
            let ordinary = k.specialize(gcd, &pair, 0)?;
            assert!(k.equal(fast, ordinary, 0)?, "{a}, {b}");
        }
        Ok(())
    }

    #[test]
    fn gcd_suspensions_convert_and_resume_after_substitution() -> Result<()> {
        let mut k = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = k.gcd.unwrap();
        let a = k.put(Node::Var)?;
        let b = k.put(Node::Var)?;
        let successor = k.next(b)?;
        let partial = k.apply(gcd, a, 0)?;
        let suspended = k.apply(partial, b, 0)?;
        let duplicate = k.specialize(gcd, &[a, b], 0)?;
        let step = k.apply(partial, successor, 0)?;
        k.gcd = None;
        let slow = k.apply(gcd, a, 0)?;
        let original = k.apply(slow, b, 0)?;
        let slow_step = k.apply(slow, successor, 0)?;
        k.gcd = Some(gcd);
        assert!(k.equal(partial, slow, 0)?);
        assert!(k.equal(original, suspended, 0)?);
        assert!(k.equal(suspended, duplicate, 0)?);
        assert!(k.equal(step, slow_step, 0)?);
        let inputs = BTreeMap::from([(a, k.natural(6)?), (b, k.natural(3)?)]);
        let result = k.rewrite(step, &inputs, 0)?;
        assert!(matches!(k.get(result), Node::Natural(2)));
        let large = k.natural(10u128.pow(34))?;
        let small = k.natural(15)?;
        let closed = k.rewrite(suspended, &BTreeMap::from([(a, small), (b, large)]), 0)?;
        assert!(matches!(k.get(closed), Node::Natural(5)));
        let open = k.apply(gcd, large, 0)?;
        k.remaining = 1;
        assert_eq!(
            k.apply(open, small, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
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
