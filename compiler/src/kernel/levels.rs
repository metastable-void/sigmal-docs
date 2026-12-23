// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Inferred universe levels. Only finite Nat expressions have source syntax.
use super::*;

impl Kernel {
    // Close each field's contribution separately. A selector can depend
    // on earlier fields through its type, as in i : Fin n. Give it a
    // higher rank so we bind i before binding n around the whole result.
    pub fn record_level(&mut self, fields: &[Field], levels: &[Id]) -> Result<Id> {
        debug_assert_eq!(fields.len(), levels.len());
        if levels.iter().all(|&l| l == ZERO) {
            return Ok(ZERO);
        }
        let mut selectors = BTreeMap::<Id, (usize, &Symbol, Id, Id)>::new();
        let mut result = ZERO;
        for (field, &level) in fields.iter().zip(levels) {
            let mut pending = BTreeSet::new();
            let mut contribution = level;
            let mut term = level;
            loop {
                for slot in self.free_variables(term)? {
                    if let Some(&selector) = selectors.get(slot) {
                        pending.insert(selector);
                    }
                }
                // Equal ranks are independent. The key breaks ties the
                // same way even if the source lists the fields differently.
                let Some((_, _, var, domain)) = pending.pop_last() else {
                    break;
                };
                contribution = self.bound(var, domain, contribution)?;
                term = domain;
            }
            result = self.max(result, contribution)?;
            let rank = self
                .free_variables(field.ty)?
                .iter()
                .filter_map(|var| selectors.get(var).map(|s| s.0 + 1))
                .max()
                .unwrap_or(0);
            selectors.insert(field.var, (rank, &field.name, field.var, field.ty));
        }
        Ok(result)
    }

    pub fn bound(&mut self, var: Id, domain: Id, level: Id) -> Result<Id> {
        if !self.mentions(level, var)? {
            return Ok(level);
        }
        if !self.below_omega(level, true)? {
            return Err(Diagnostic::unsupported(
                "dependent level is not structurally bounded by omega",
            ));
        }
        // sup(n : Nat. S^k n) = sup(n : Nat. n) = ω. A successor
        // outside the bound stays outside, including after substitution.
        let result = if domain == NAT && self.open_successors(level).0 == var {
            var
        } else {
            level
        };
        self.put(Node::Bound {
            var,
            domain,
            result,
        })
    }

    // Open with disjoint slots, keeping outer variables fixed. A binder
    // can occur in the domains to its right as well as in the final level.
    fn open_bound(&mut self, mut term: Id, depth: usize) -> Result<(Vec<Item>, Id)> {
        let mut binders = Vec::new();
        let mut renaming = BTreeMap::new();
        while let Node::Bound {
            var,
            domain,
            result,
        } = *self.get(term)
        {
            self.step(depth)?;
            let ty = if self.free_variables(domain)?.is_empty() {
                domain
            } else {
                self.spend(renaming.len())?;
                self.rewrite(domain, &renaming, depth)?
            };
            let value = self.put(Node::Var)?;
            binders.push(Item { value, ty });
            renaming.insert(var, value);
            term = result;
        }
        // Rewrite the body just once. Renaming one variable at a time
        // would keep a copy of each intermediate telescope in the arena.
        self.spend(renaming.len())?;
        Ok((binders, self.rewrite(term, &renaming, depth)?))
    }

    // Test necessary consequences of a bijection only after the first
    // full comparison fails. All selector domains must be independent.
    fn marked_levels(
        &mut self,
        sides: [(&[Item], Id); 2],
        depth: usize,
    ) -> Result<Option<BTreeMap<Id, Id>>> {
        let mut domains = Vec::new();
        let mut substitutions = BTreeMap::new();
        let mut marks = BTreeMap::new();
        for (slots, _) in sides {
            self.spend(slots.len())?;
            for slot in slots {
                // Equal domains may have different node IDs, as in Fin n.
                let mut pair = None;
                for &(ty, vars) in &domains {
                    if self.equal(ty, slot.ty, depth)? {
                        pair = Some(vars);
                        break;
                    }
                }
                let (common, special) = match pair {
                    Some(vars) => vars,
                    None => {
                        let vars = (self.put(Node::Var)?, self.put(Node::Var)?);
                        domains.push((slot.ty, vars));
                        vars
                    }
                };
                substitutions.insert(slot.value, common);
                marks.insert(slot.value, special);
            }
        }
        // Every permutation gives the same substitution on the diagonal.
        self.spend(2 * substitutions.len())?;
        let x = self.rewrite(sides[0].1, &substitutions, depth)?;
        let y = self.rewrite(sides[1].1, &substitutions, depth)?;
        if !self.equal(x, y, depth)? {
            return Ok(None);
        }
        // Mark one position at a time. Its partner must give the same body.
        let mut marked = BTreeMap::new();
        for (slots, body) in sides {
            for slot in slots {
                self.spend(substitutions.len())?;
                let common = substitutions[&slot.value];
                substitutions.insert(slot.value, marks[&slot.value]);
                marked.insert(slot.value, self.rewrite(body, &substitutions, depth)?);
                substitutions.insert(slot.value, common);
            }
        }
        Ok(Some(marked))
    }

    // Specialization can remove a dependency between selectors. Try the
    // original order first, then other typed bijections. The search uses
    // the checking budget and an explicit stack, even for a very wide row.
    pub(super) fn equal_bounds(&mut self, a: Id, b: Id, depth: usize) -> Result<bool> {
        let (left, x) = self.open_bound(a, depth)?;
        let (right, y) = self.open_bound(b, depth)?;
        if left.len() != right.len() {
            return Ok(false);
        }
        let slots: BTreeSet<_> = right.iter().map(|s| s.value).collect();
        let left_slots: BTreeSet<_> = left.iter().map(|s| s.value).collect();
        // Renaming preserves the successor count and arguments of f i j
        // and p.level i j when the head cannot reduce.
        let mut forced = BTreeMap::new();
        let mut reserved = BTreeMap::new();
        let (a, m) = self.open_successors(x);
        let (b, n) = self.open_successors(y);
        let (f, args) = self.spine(a)?;
        let (g, other) = self.spine(b)?;
        let rigid = |id| match self.get(id) {
            Node::Var => true,
            Node::Projection(receiver, _) => matches!(self.get(*receiver), Node::Var),
            _ => false,
        };
        if rigid(f) && rigid(g) {
            if m != n || args.len() != other.len() {
                return Ok(false);
            }
            for (u, v) in core::iter::once((f, g)).chain(args.into_iter().zip(other)) {
                if u == v || !matches!((self.get(u), self.get(v)), (Node::Var, Node::Var)) {
                    continue;
                }
                if !left_slots.contains(&u)
                    || !slots.contains(&v)
                    || forced.insert(u, v).is_some_and(|old| old != v)
                    || reserved.insert(v, u).is_some_and(|old| old != u)
                {
                    return Ok(false);
                }
            }
        }
        let mut can_mark = forced.len() < left.len();
        for slot in left.iter().chain(&right) {
            if self
                .free_variables(slot.ty)?
                .iter()
                .any(|v| slots.contains(v) || left_slots.contains(v))
            {
                can_mark = false;
                break;
            }
        }
        let mut marked = None;
        let mut pairs = Vec::new();
        let mut map = BTreeMap::new();
        let mut next = 0;
        loop {
            self.step(depth)?;
            if pairs.len() == left.len() {
                self.spend(map.len())?;
                let renamed = self.rewrite(y, &map, depth)?;
                if self.equal(x, renamed, depth)? {
                    return Ok(true);
                }
                if can_mark && marked.is_none() {
                    marked = self.marked_levels([(&left, x), (&right, y)], depth)?;
                    if marked.is_none() {
                        return Ok(false);
                    }
                    pairs.clear();
                    map.clear();
                    next = 0;
                    continue;
                }
            } else if let Some(&r) = right.get(next) {
                let index = next;
                next += 1;
                let l = left[pairs.len()];
                if forced.get(&l.value).is_some_and(|&v| v != r.value)
                    || reserved.get(&r.value).is_some_and(|&v| v != l.value)
                    || map.contains_key(&r.value)
                    || self
                        .free_variables(r.ty)?
                        .iter()
                        .any(|v| slots.contains(v) && !map.contains_key(v))
                {
                    continue;
                }
                if let Some(bodies) = &marked
                    && !self.equal(bodies[&l.value], bodies[&r.value], depth)?
                {
                    continue;
                }
                self.spend(map.len())?;
                let domain = self.rewrite(r.ty, &map, depth)?;
                if self.equal(l.ty, domain, depth)? {
                    pairs.push(index);
                    map.insert(r.value, l.value);
                    next = 0;
                }
                continue;
            }
            // Before marking, unreserved slots of equal independent domains are interchangeable.
            if can_mark && marked.is_none() {
                return Ok(false);
            }
            let Some(index) = pairs.pop() else {
                return Ok(false);
            };
            map.remove(&right[index].value);
            next = index + 1;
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

    // A shared maximum can occur on both sides of a larger one.
    // Visit it once and keep user-written Nat computations opaque.
    fn components(&mut self, level: Id) -> Result<Vec<Id>> {
        let mut pending = alloc::vec![level];
        let mut seen = BTreeSet::new();
        let mut parts = Vec::new();
        while let Some(part) = pending.pop() {
            self.spend(1)?;
            if seen.insert(part) {
                if let Node::Max(a, b) = *self.get(part) {
                    pending.extend([a, b]);
                } else {
                    parts.push(part);
                }
            }
        }
        Ok(parts)
    }

    // A maximum or successor of finite levels can be passed to wfRec.
    // A bound still waiting for a selector might reach ω.
    pub fn finite_level(&mut self, level: Id) -> Result<bool> {
        self.below_omega(level, false)
    }

    // A supremum of levels at most ω is itself at most ω. Under a
    // successor we need the stronger guarantee that the base is finite.
    fn below_omega(&mut self, level: Id, inclusive: bool) -> Result<bool> {
        let mut pending = alloc::vec![(level, inclusive)];
        let mut seen = BTreeSet::new();
        while let Some((term, inclusive)) = pending.pop() {
            self.spend(1)?;
            if !seen.insert((term, inclusive)) {
                continue;
            }
            match *self.get(term) {
                Node::Max(a, b) => pending.extend([(a, inclusive), (b, inclusive)]),
                Node::Next { base, .. } => pending.push((base, false)),
                Node::Bound { result, .. } if inclusive => pending.push((result, true)),
                Node::Bound { .. } => return Ok(false),
                _ => {}
            }
        }
        Ok(true)
    }

    pub fn fits(&mut self, mut level: Id, mut bound: Id, depth: usize) -> Result<bool> {
        loop {
            self.step(depth)?;
            if level == bound {
                return Ok(true);
            }
            if matches!(*self.get(bound), Node::Bound { var, domain: NAT, result } if var == result)
            {
                return self.below_omega(level, true);
            }
            // Two successor levels compare exactly as their predecessors.
            // Peel them together before comparing the remaining terms.
            if let (Node::Next { prev: a, .. }, Node::Next { prev: b, .. }) =
                (self.get(level), self.get(bound))
            {
                (level, bound) = (*a, *b);
                continue;
            }
            // Split before conversion. Equality of maxima asks for this
            // comparison in both directions, always on smaller terms.
            if matches!(self.get(level), Node::Max(..)) || matches!(self.get(bound), Node::Max(..))
            {
                let left = self.components(level)?;
                let right = self.components(bound)?;
                'part: for a in left {
                    for &b in &right {
                        if self.fits(a, b, depth + 1)? {
                            continue 'part;
                        }
                    }
                    return Ok(false);
                }
                return Ok(true);
            }
            if self.equal(level, bound, depth)? {
                return Ok(true);
            }
            match (self.get(level), self.get(bound)) {
                (Node::Natural(Nat::Small(0)), _) => return Ok(true),
                (Node::Natural(x), Node::Natural(y)) => return Ok(x <= y),
                (Node::Natural(n), Node::Next { prev: b, .. }) => {
                    bound = *b;
                    level = self.predecessor(n.clone())?;
                }
                (_, Node::Next { prev: b, .. }) => bound = *b,
                _ => return Ok(false),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maxima_compare_by_their_components() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let u = k.put(Node::Var)?;
        let v = k.put(Node::Var)?;
        let w = k.put(Node::Var)?;
        let uv = k.max(u, v)?;
        let first = k.max(uv, w)?;
        let wu = k.max(w, u)?;
        let second = k.max(v, wu)?;
        assert!(k.equal(first, second, 0)?);
        assert!(k.equal(second, first, 0)?);
        assert_eq!(k.max(first, uv)?, first);
        assert!(!k.equal(first, uv, 0)?);
        let sv = k.next(v)?;
        let last = k.max(wu, sv)?;
        assert!(k.fits(first, last, 0)?);
        assert!(!k.equal(first, last, 0)?);
        let dominated = k.max(uv, last)?;
        assert!(k.equal(dominated, last, 0)?);
        Ok(())
    }

    #[test]
    fn successor_inside_a_natural_bound_differs_from_successor_outside() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let n = k.put(Node::Var)?;
        let m = k.put(Node::Var)?;
        let omega = k.bound(n, NAT, n)?;
        let mut raised = m;
        for _ in 0..256 {
            raised = k.next(raised)?;
        }
        let inside = k.bound(m, NAT, raised)?;
        assert!(k.equal(inside, omega, 0)?);
        let outside = k.next(omega)?;
        assert!(!k.equal(outside, omega, 0)?);
        assert!(!k.fits(outside, omega, 0)?);
        assert!(k.fits(omega, outside, 0)?);
        assert!(k.finite_level(raised)?);
        assert!(!k.finite_level(omega)?);
        let f = k.put(Node::Var)?;
        let open = k.apply(f, n, 0)?;
        let bound = k.bound(n, NAT, open)?;
        assert!(!k.equal(bound, omega, 0)?);
        assert_eq!(k.max(bound, omega)?, omega);
        assert_eq!(k.max(omega, raised)?, omega);
        let ignore = k.put(Node::Lam { var: m, body: ZERO })?;
        let constant = k.replace(bound, f, ignore, 0)?;
        assert_eq!(constant, ZERO);
        let identity = k.put(Node::Lam { var: m, body: m })?;
        let all = k.replace(bound, f, identity, 0)?;
        assert!(k.equal(all, omega, 0)?);
        Ok(())
    }

    #[test]
    fn a_function_binder_keeps_a_bounded_level_and_rejects_a_higher_one() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let f = k.put(Node::Var)?;
        let n = k.put(Node::Var)?;
        let domain = k.put(Node::Pi {
            var: x,
            domain: NAT,
            result: NAT,
        })?;
        let at_n = k.apply(f, n, 0)?;
        let finite = k.next(at_n)?;
        let inner = k.bound(n, NAT, finite)?;
        let bounded = k.bound(f, domain, inner)?;
        let omega = k.bound(n, NAT, n)?;
        assert!(k.fits(bounded, omega, 0)?);
        let higher = k.next(inner)?;
        let error = k.bound(f, domain, higher).unwrap_err();
        assert_eq!(error.kind, crate::ErrorKind::Unsupported);
        Ok(())
    }

    #[test]
    fn joint_bounds_preserve_outer_parameters_domains_and_multiplicity() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let g = k.put(Node::Var)?;
        let i = k.put(Node::Var)?;
        let j = k.put(Node::Var)?;
        let make = |k: &mut Kernel, head, args: &[Id], domain| -> Result<Id> {
            let body = k.specialize(head, args, 0)?;
            let inner = k.bound(j, domain, body)?;
            k.bound(i, NAT, inner)
        };
        let a = make(&mut k, f, &[i, i, j], NAT)?;
        let b = make(&mut k, f, &[j, j, i], NAT)?;
        let c = make(&mut k, f, &[i, j, j], NAT)?;
        let d = make(&mut k, f, &[i, i, i], NAT)?;
        let other = make(&mut k, g, &[i, i, j], NAT)?;
        let domain = make(&mut k, f, &[i, i, j], BOOL)?;
        assert!(k.equal(a, b, 0)?);
        for distinct in [c, d, other, domain] {
            assert!(!k.equal(a, distinct, 0)?);
            assert!(!k.equal(distinct, a, 0)?);
        }
        // Neither successor tells us which selector to pair up front.
        // The first pairing fails and the exchanged pairing succeeds.
        let si = k.next(i)?;
        let sj = k.next(j)?;
        let left = make(&mut k, f, &[si, sj, si], NAT)?;
        let right = make(&mut k, f, &[sj, si, sj], NAT)?;
        let wrong = make(&mut k, f, &[sj, si, si], NAT)?;
        assert!(k.equal(left, right, 0)?);
        assert!(!k.equal(left, wrong, 0)?);
        k.remaining = 8;
        assert_eq!(
            k.equal(left, right, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        Ok(())
    }

    #[test]
    fn a_permutation_can_hide_under_successors() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let mut vars = Vec::new();
        let mut args = Vec::new();
        for _ in 0..10 {
            let var = k.put(Node::Var)?;
            vars.push(var);
            args.push(k.next(var)?);
        }
        let bound = |k: &mut Kernel, args: &[Id]| -> Result<Id> {
            let mut level = k.specialize(f, args, 0)?;
            for &var in vars.iter().rev() {
                level = k.bound(var, NAT, level)?;
            }
            Ok(level)
        };
        // The last argument forces the first slot on the right. No earlier
        // selector may take it, even before we try a complete permutation.
        let mut rotated = args.clone();
        rotated.rotate_left(1);
        rotated.extend([vars[9], vars[0]]);
        args.extend([vars[8], vars[9]]);
        let original = bound(&mut k, &args)?;
        let shifted = bound(&mut k, &rotated)?;
        assert!(k.equal(original, shifted, 0)?);
        *rotated.last_mut().unwrap() = vars[9];
        let clash = bound(&mut k, &rotated)?;
        assert!(!k.equal(original, clash, 0)?);

        args.truncate(vars.len());
        args.push(args[0]);
        let a = bound(&mut k, &args)?;
        args[..vars.len()].reverse();
        args[vars.len()] = args[0];
        let b = bound(&mut k, &args)?;
        // All three applications agree when every selector is the same.
        // Only the first two repeat their first argument at the end.
        args[vars.len()] = args[1];
        let c = bound(&mut k, &args)?;
        assert!(k.equal(a, b, 0)?);
        assert!(!k.equal(a, c, 0)?);
        Ok(())
    }

    #[test]
    fn a_bound_keeps_dependencies_from_the_selector_type() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let n = k.put(Node::Var)?;
        let i = k.put(Node::Var)?;
        let f = k.put(Node::Var)?;
        let family = k.put(Node::Var)?;
        let domain = k.apply(family, n, 0)?;
        let body = k.apply(f, i, 0)?;
        let sort = k.put(Node::Sort(body))?;
        let fields = [
            Field {
                name: "n".into(),
                var: n,
                ty: NAT,
            },
            Field {
                name: "i".into(),
                var: i,
                ty: domain,
            },
            Field {
                name: "A".into(),
                var: k.put(Node::Var)?,
                ty: sort,
            },
        ];
        let raised = k.next(body)?;
        let all = k.record_level(&fields, &[ZERO, ZERO, raised])?;
        let inner = k.bound(i, domain, raised)?;
        assert!(k.mentions(inner, n)?);
        assert!(!k.mentions(all, n)? && !k.mentions(all, i)?);
        assert!(k.mentions(all, f)? && k.mentions(all, family)?);
        let expected = k.bound(n, NAT, inner)?;
        assert!(k.equal(all, expected, 0)?);
        Ok(())
    }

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
