// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::{boxed::Box, format, vec};

/// The self variable scopes over the constructor types. Each constructor
/// binds its uniform parameters first and its stored fields second.
#[derive(Debug, Clone)]
pub struct FamilyDef {
    pub brand: Option<Brand>,
    pub head_type: Id,
    pub self_var: Id,
    pub parameters: usize,
    pub constructors: Vec<(Symbol, Id)>,
}

/// A plain match binds just the fields. A recursive match then binds one
/// answer per direct child, in the order given by the constructor signature.
#[derive(Debug, Clone)]
pub struct Eliminator {
    pub family: Id,
    pub motive: Id,
    pub arms: Vec<Id>,
    pub recursive: bool,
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
        let parameters = [(key, SYM), (payload, sort)];
        let head_type = self.products(&parameters, sort)?;
        let result = self.specialize(self_var, &[key, payload], 0)?;
        let wrap = self.put(Node::Pi {
            var: value,
            domain: payload,
            result,
        })?;
        let signature = self.products(&parameters, wrap)?;
        self.put(Node::Family(Box::new(FamilyDef {
            brand: None,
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

    pub fn fits(&mut self, level: Id, bound: Id, depth: usize) -> Result<bool> {
        self.step(depth)?;
        if self.equal(level, bound, depth)? {
            return Ok(true);
        }
        let d = depth + 1;
        Ok(match (self.get(level), self.get(bound)) {
            (Node::Natural(0), _) => true,
            (Node::Natural(x), Node::Natural(y)) => x <= y,
            (Node::Max(a, b), _) => {
                let (a, b) = (*a, *b);
                self.fits(a, bound, d)? && self.fits(b, bound, d)?
            }
            (_, Node::Max(a, b)) => {
                let (a, b) = (*a, *b);
                self.fits(level, a, d)? || self.fits(level, b, d)?
            }
            (Node::Natural(n), Node::Next(b)) => {
                let b = *b;
                let predecessor = self.natural(n - 1)?;
                self.fits(predecessor, b, d)?
            }
            (Node::Next(a), Node::Next(b)) => self.fits(*a, *b, d)?,
            (_, Node::Next(b)) => self.fits(level, *b, d)?,
            _ => false,
        })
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

    // Classify children in the declaration, before substitution can make an
    // ordinary field's type look like the family being eliminated.
    pub fn direct_children(
        &mut self,
        instance: Id,
        index: usize,
        fields: &[Id],
        depth: usize,
    ) -> Result<Vec<Item>> {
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
            if position >= parameters && self.spine(domain)?.0 == binder {
                let ty = self.rewrite(domain, &map, depth)?;
                children.push(Item { value, ty });
            }
            map.insert(var, value);
            signature = result;
        }
        Ok(children)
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
        if a.brand != b.brand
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

    // Query a fresh outer slot, never a binder introduced by the term.
    pub fn mentions(&mut self, term: Id, var: Id) -> Result<bool> {
        use Node::*;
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
                Var | Atom | LocalSymbol | Literal(_) | Natural(_) | U32 | Word(_) | Builtin(_) => {
                }
                Next(t) | Sort(t) | Projection(t, _) | Constructor(t, _) => work.push(*t),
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
