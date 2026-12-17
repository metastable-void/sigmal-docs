// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::{boxed::Box, format, vec};

/// The self variable scopes over the constructor types. Each constructor
/// binds its uniform parameters first and its stored fields second.
#[derive(Debug, Clone)]
pub struct FamilyDef {
    // A compact standard family retains its checked nominal application.
    // This closed reference is metadata, outside the constructor telescope.
    pub expansion: Option<Id>,
    pub head_type: Id,
    pub self_var: Id,
    pub parameters: usize,
    pub constructors: Vec<(Symbol, Id)>,
}

/// A plain match binds just the fields. A recursive match then binds one
/// hypothesis per field containing children, in constructor order.
#[derive(Debug, Clone)]
pub struct Eliminator {
    pub family: Id,
    pub motive: Id,
    pub arms: Vec<Id>,
    pub recursive: bool,
}

impl Eliminator {
    pub(super) fn arm(&self, index: usize) -> Result<Id> {
        self.arms
            .get(index)
            .copied()
            .ok_or_else(|| Diagnostic::new(0..0, "missing match arm"))
    }

    // Substitution visits the family and motive before the constructor arms.
    pub(super) fn part_mut(&mut self, index: usize) -> Option<&mut Id> {
        match index {
            0 => Some(&mut self.family),
            1 => Some(&mut self.motive),
            _ => self.arms.get_mut(index - 2),
        }
    }
}

impl FamilyDef {
    pub fn index(&self, key: &Symbol) -> Result<usize> {
        self.constructors
            .binary_search_by(|(k, _)| k.cmp(key))
            .map_err(|_| Diagnostic::new(0..0, format!("unknown constructor {key}")))
    }
}

impl Kernel {
    // W (b : Sym) (R : U l) : U l, with Wrap : R -> W b R.
    pub fn record_wrapper(&mut self, sort: Id) -> Result<Id> {
        let self_var = self.put(Node::Var)?;
        let key = self.put(Node::Var)?;
        let payload = self.put(Node::Var)?;
        let value = self.put(Node::Var)?;
        let parameters = [(key, self.key_profile()?.sym), (payload, sort)];
        let head_type = self.products(&parameters, sort)?;
        let result = self.specialize(self_var, &[key, payload], 0)?;
        let wrap = self.put(Node::Pi {
            var: value,
            domain: payload,
            result,
        })?;
        let signature = self.products(&parameters, wrap)?;
        self.put(Node::Family(Box::new(FamilyDef {
            expansion: None,
            head_type,
            self_var,
            parameters: parameters.len(),
            constructors: vec![("Wrap".into(), signature)],
        })))
    }

    pub fn lambdas(&mut self, binders: &[(Id, Id)], mut body: Id) -> Result<Id> {
        for &(var, _) in binders.iter().rev() {
            body = self.put(Node::Lam { var, body })?;
        }
        Ok(body)
    }

    pub fn arrows(&mut self, domains: &[Id], mut result: Id) -> Result<Id> {
        for &domain in domains.iter().rev() {
            let var = self.put(Node::Var)?;
            result = self.put(Node::Pi {
                var,
                domain,
                result,
            })?;
        }
        Ok(result)
    }

    pub fn products(&mut self, binders: &[(Id, Id)], mut result: Id) -> Result<Id> {
        for &(var, domain) in binders.iter().rev() {
            result = self.put(Node::Pi {
                var,
                domain,
                result,
            })?;
        }
        Ok(result)
    }

    pub fn fits(&mut self, mut level: Id, mut bound: Id, depth: usize) -> Result<bool> {
        loop {
            self.step(depth)?;
            if level == bound {
                return Ok(true);
            }
            // Two successor levels compare exactly as their predecessors.
            // Peel them together before comparing the remaining terms.
            if let (Node::Next { prev: a, .. }, Node::Next { prev: b, .. }) =
                (self.get(level), self.get(bound))
            {
                (level, bound) = (*a, *b);
                continue;
            }
            if self.equal(level, bound, depth)? {
                return Ok(true);
            }
            let d = depth + 1;
            match (self.get(level), self.get(bound)) {
                (Node::Natural(Nat::Small(0)), _) => return Ok(true),
                (Node::Natural(x), Node::Natural(y)) => return Ok(x <= y),
                (Node::Max(a, b), _) => {
                    let (a, b) = (*a, *b);
                    return Ok(self.fits(a, bound, d)? && self.fits(b, bound, d)?);
                }
                (_, Node::Max(a, b)) => {
                    let (a, b) = (*a, *b);
                    return Ok(self.fits(level, a, d)? || self.fits(level, b, d)?);
                }
                (Node::Natural(n), Node::Next { prev: b, .. }) => {
                    bound = *b;
                    level = self.predecessor(n.clone())?;
                }
                (_, Node::Next { prev: b, .. }) => bound = *b,
                _ => return Ok(false),
            }
        }
    }

    pub fn family(&self, head: Id) -> Result<&FamilyDef> {
        match self.get(head) {
            Node::Family(def) => Ok(def),
            _ => Err(Diagnostic::new(0..0, "expected an inductive family")),
        }
    }

    pub fn spine(&mut self, mut term: Id) -> Result<(Id, Vec<Id>)> {
        let mut args = Vec::new();
        while let Node::App(f, x) = *self.get(term) {
            self.step(0)?;
            args.push(x);
            term = f;
        }
        args.reverse();
        Ok((term, args))
    }

    // A motive takes the indices of this particular value, then the value.
    // Branches, induction hypotheses and code generation share this rule.
    pub fn apply_motive(&mut self, motive: Id, item: Item, depth: usize) -> Result<Id> {
        let (head, args) = self.spine(item.ty)?;
        let parameters = self.family(head)?.parameters;
        let f = self.specialize(motive, &args[parameters..], depth)?;
        self.apply(f, item.value, depth)
    }

    pub fn specialize(&mut self, mut f: Id, args: &[Id], depth: usize) -> Result<Id> {
        for &arg in args {
            f = self.apply(f, arg, depth)?;
        }
        Ok(f)
    }

    // The caller has already checked the receiver's arguments at the family
    // header. Qualification accepts just a prefix of the uniform arguments.
    pub fn constructor(&mut self, head: Id, index: usize, supplied: &[Id]) -> Result<Item> {
        let def = self.family(head)?;
        if supplied.len() > def.parameters {
            return Err(Diagnostic::new(
                0..0,
                "cannot select a constructor after supplying an index",
            ));
        }
        let mut ty = self.replace(def.constructors[index].1, def.self_var, head, 0)?;
        for &arg in supplied {
            let Node::Pi { var, result, .. } = *self.get(ty) else {
                return Err(Diagnostic::new(
                    0..0,
                    "constructor lacks a uniform parameter",
                ));
            };
            ty = self.replace(result, var, arg, 0)?;
        }
        let ctor = match (head, index) {
            (NAT, NAT_ZERO) => ZERO,
            _ => self.put(Node::Constructor(head, index))?,
        };
        Ok(Item {
            value: self.specialize(ctor, supplied, 0)?,
            ty,
        })
    }

    pub(super) fn rebuild_family(
        &mut self,
        mut def: Box<FamilyDef>,
        map: &BTreeMap<Id, Id>,
        d: usize,
    ) -> Result<Id> {
        def.head_type = self.rewrite(def.head_type, map, d)?;
        let fresh = self.put(Node::Var)?;
        let mut inner = map.clone();
        inner.insert(def.self_var, fresh);
        def.self_var = fresh;
        for (_, sig) in &mut def.constructors {
            *sig = self.rewrite(*sig, &inner, d)?;
        }
        self.put(Node::Family(def))
    }

    pub(super) fn equal_families(
        &mut self,
        a: &FamilyDef,
        b: &FamilyDef,
        d: usize,
    ) -> Result<bool> {
        if a.expansion != b.expansion
            || a.parameters != b.parameters
            || a.constructors.len() != b.constructors.len()
            || !self.equal(a.head_type, b.head_type, d)?
        {
            return Ok(false);
        }
        for ((k, x), (l, y)) in a.constructors.iter().zip(&b.constructors) {
            if k != l || !self.equal_under(a.self_var, *x, b.self_var, *y, d)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Look for a free occurrence. Entering a binder with the queried
    // slot hides it in the body but leaves the domain in scope.
    pub fn mentions(&mut self, term: Id, var: Id) -> Result<bool> {
        use Node::*;
        if matches!(self.get(var), Var) {
            self.spend(1)?;
            return Ok(self.terms[term].free.binary_search(&var).is_ok());
        }
        // A branch assumption can refer to a whole expression in the emitter.
        let mut seen = BTreeSet::new();
        let mut work = vec![term];
        while let Some(id) = work.pop() {
            if id == var {
                return Ok(true);
            }
            if id < var || !seen.insert(id) {
                continue;
            }
            self.step(0)?;
            match self.get(id) {
                Var
                | Atom
                | Parameter(_)
                | Count(_)
                | Literal(_)
                | Natural(_)
                | Position { .. }
                | Word(..)
                | Cast(..)
                | Float32(_)
                | Float64(_)
                | Builtin(_) => {}
                Next { prev: t, .. } | Sort(t) | Projection(t, _) | Constructor(t, _) => {
                    work.push(*t)
                }
                Bound(x, t) | Lam { var: x, body: t } => {
                    if *x != var {
                        work.push(*t);
                    }
                }
                Max(l, r) | App(l, r) | Binary(_, l, r) => work.extend([*l, *r]),
                Pi {
                    var: x,
                    domain,
                    result,
                } => {
                    work.push(*domain);
                    if *x != var {
                        work.push(*result);
                    }
                }
                Row(row) => {
                    for f in row {
                        work.push(f.ty);
                        if f.var == var {
                            break;
                        }
                    }
                }
                Record(fields) => work.extend(fields.iter().map(|(_, v)| *v)),
                Cases { subject, elim } => {
                    work.extend([elim.family, *subject, elim.motive]);
                    work.extend(&elim.arms);
                }
                Family(def) => {
                    work.push(def.head_type);
                    if def.self_var != var {
                        work.extend(def.constructors.iter().map(|(_, sig)| *sig));
                    }
                }
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn storage_bounds_for_open_levels() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let u = k.put(Node::Var)?;
        let v = k.put(Node::Var)?;
        let one = k.next(ZERO)?;
        let two = k.next(one)?;
        let successor = k.next(u)?;
        let both = k.max(u, v)?;
        assert!(k.fits(u, both, 0)? && k.fits(v, both, 0)?);
        assert!(!k.fits(both, u, 0)?);
        assert!(k.fits(one, successor, 0)?);
        assert!(!k.fits(two, successor, 0)?);
        assert_eq!(k.max(u, successor)?, successor);
        assert_eq!(k.max(successor, u)?, successor);
        assert_eq!(k.max(one, successor)?, successor);
        Ok(())
    }
}
