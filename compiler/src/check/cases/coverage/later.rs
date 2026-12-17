// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Exclude an index equal to a positive number of its own successors.
use super::*;

pub(super) struct Later {
    low: Id,
    high: Id,
    pub distance: usize,
    at_constructor: bool,
}

impl Later {
    // The common prefix is gone. Only a positive chain of actual
    // successors on one endpoint can now expose the other endpoint.
    pub fn find(pair: &Comparison, k: &mut Kernel, at_constructor: bool) -> Result<Option<Self>> {
        // For a direct comparison the second endpoint is the constructor
        // index itself. A repeated index uses two paths through the pack.
        let right = if pair.from == pair.to {
            pair.b
        } else {
            pair.to
        };
        let (base, mut tail, low, high) = if matches!(k.get(pair.a), Node::Next(_)) {
            (pair.b, pair.a, right, pair.from)
        } else {
            (pair.a, pair.b, pair.from, right)
        };
        let mut distance = 0;
        while let Node::Next(prev) = *k.get(tail) {
            k.step(0)?;
            tail = prev;
            distance += 1;
        }
        Ok((distance > 0 && k.equal(base, tail, 0)?).then_some(Self {
            low,
            high,
            distance,
            at_constructor,
        }))
    }

    // One end of the equality has identical observations. At the other
    // end induction proves they differ. Transport from the requested
    // indices to the constructor in both cases.
    pub fn prove(
        &self,
        k: &mut Kernel,
        evidence: &Evidence<'_>,
        proof: Item,
        eq_nat: Id,
        refl_nat: Id,
        empty: Id,
    ) -> Result<Id> {
        let Self { low, high, .. } = *self;
        let y = evidence.indices.y;
        let (different, same) = if self.at_constructor {
            (evidence.b, evidence.indices.target.value)
        } else {
            (evidence.indices.target.value, evidence.b)
        };
        let eq = k.specialize(eq_nat, &[low, high], 0)?;
        let target = k.arrows(&[eq], empty)?;
        let expected = k.replace(target, y, different, 0)?;
        let n = k.replace(low, y, different, 0)?;
        let Node::Pi {
            var,
            domain: NAT,
            result,
        } = *k.get(proof.ty)
        else {
            return Err(Diagnostic::new(0..0, "invalid natural-number induction"));
        };
        let ty = k.replace(result, var, n, 0)?;
        let left = k.replace(low, y, same, 0)?;
        let right = k.replace(high, y, same, 0)?;
        if !k.equal(expected, ty, 0)? || !k.equal(left, right, 0)? {
            return Err(Diagnostic::new(0..0, "successor clash could not be proved"));
        }
        let base = k.apply(proof.value, n, 0)?;
        let refl = k.apply(refl_nat, left, 0)?;
        if self.at_constructor {
            let equal = transport(k, evidence.equality, evidence.e, y, eq, refl)?;
            k.apply(base, equal, 0)
        } else {
            let consume = transport(k, evidence.equality, evidence.e, y, target, base)?;
            k.apply(consume, refl, 0)
        }
    }
}

impl Checker<'_> {
    // Check the induction at this distance. With d - 1 successors in
    // advance, advance (S n) and S (advance n) agree by conversion.
    pub(super) fn no_later(&mut self, lib: Item, distance: usize) -> Result<Item> {
        let mut env = Env::default();
        for name in ["Eq", "Empty", "pred"] {
            env.names
                .insert(name.into(), self.field(lib, &name.into())?);
        }
        env.names.insert(
            "Nat".into(),
            Item {
                value: NAT,
                ty: TYPE,
            },
        );
        let k = &mut self.kernel;
        let var = k.put(Node::Var)?;
        let mut body = var;
        for _ in 1..distance {
            k.step(0)?;
            body = k.next(body)?;
        }
        env.names.insert(
            "advance".into(),
            Item {
                value: k.put(Node::Lam { var, body })?,
                ty: k.arrows(&[NAT], NAT)?,
            },
        );
        let source = parser::parse(include_str!("later.sigmal"))?;
        self.term(&source, &mut env, None, 0)
            .map_err(numeral::profile_error)
    }
}
