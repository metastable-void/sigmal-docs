// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Closed forms of the checked bit operations. A compact position is a
//! standard First followed by index applications of Next.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) struct BitProfile {
    pub(super) value: Id,
    pub(super) residue: Id,
    negative: usize,
}

impl Kernel {
    pub(crate) fn register_bits(
        &mut self,
        twice: Id,
        value: Id,
        residue: Id,
        int: Id,
        fin: Id,
    ) -> Result<()> {
        let invalid = || Diagnostic::new(0..0, "invalid bit operations profile");
        let (int_head, _) = self.spine(int)?;
        let negative = self.family(int_head)?.index(&"NegativeStep".into())?;
        let (head, _) = self.spine(fin)?;
        let first = self.family(head)?.index(&"First".into())?;
        let next = self.family(head)?.index(&"Next".into())?;
        let step = |f, family, base, step, fields, increment| -> Result<()> {
            let Node::Lam { var, body } = *self.get(f) else {
                return Err(invalid());
            };
            let Node::Cases { subject, ref elim } = *self.get(body) else {
                return Err(invalid());
            };
            let mut carrier = elim.family;
            while let Node::App(h, _) = *self.get(carrier) {
                carrier = h;
            }
            let arm = elim.arm(step)?;
            if !elim.recursive
                || subject != var
                || carrier != family
                || !self.terms[arm].free.is_empty()
            {
                return Err(invalid());
            }
            // Both recursors start at zero and apply a fixed number of
            // successors to the preceding answer, ignoring all field values.
            let mut zero = elim.arm(base)?;
            while let Node::Lam { body, .. } = *self.get(zero) {
                zero = body;
            }
            if zero != ZERO || self.fixed_stride(arm, fields) != Some(increment) {
                return Err(invalid());
            }
            Ok(())
        };
        // The width computation still depends on the definition of twice.
        // Evaluation uses the same rule as any other fixed increment.
        step(twice, NAT, NAT_ZERO, NAT_SUCCESSOR, 1, 2)?;
        let Node::Lam { body, .. } = *self.get(value) else {
            return Err(invalid());
        };
        step(body, head, first, next, 2, 1)?;
        self.bits = Some(BitProfile {
            value,
            residue,
            negative,
        });
        Ok(())
    }

    // A fresh projection of Fin.Next can have a different term number.
    // The declaration, constructor slot and hidden brand must all agree.
    fn branded_constructor(&self, term: Id) -> Option<(Id, usize, Id)> {
        let Node::App(head, brand) = *self.get(term) else {
            return None;
        };
        let Node::Constructor(owner, slot) = *self.get(head) else {
            return None;
        };
        Some((owner, slot, brand))
    }

    // Read a fixed number of arguments after the hidden brand.
    pub(super) fn branded_args<const N: usize>(
        &self,
        mut term: Id,
        expected: Id,
    ) -> Option<[Id; N]> {
        let mut args = [0; N];
        for slot in args.iter_mut().rev() {
            let Node::App(f, arg) = *self.get(term) else {
                return None;
            };
            *slot = arg;
            term = f;
        }
        (self.branded_constructor(term)? == self.branded_constructor(expected)?).then_some(args)
    }

    // position b 0 = First b
    // position b (S k) = Next (S (plus b k)) (position b k)
    // Check the bound too. The special case last k uses k for plus 0 k.
    fn position_base(&self, zero: Id, step: Id) -> Option<(Id, Id)> {
        let profile = self.sequences.as_ref()?;
        let [base] = self.branded_args(zero, profile.first)?;
        let (k, body) = self.lambda(step)?;
        let (answer, body) = self.lambda(body)?;
        let Node::App(prefix, tail) = *self.get(body) else {
            return None;
        };
        let [bound] = self.branded_args(prefix, profile.next)?;
        let (sum, 1) = self.open_successors(bound) else {
            return None;
        };
        if tail != answer {
            return None;
        }
        if sum == k {
            return Some((base, ZERO));
        }
        let Node::Cases { subject, ref elim } = *self.get(sum) else {
            return None;
        };
        if subject != k
            || elim.family != NAT
            || !elim.recursive
            || self.fixed_stride(*elim.arms.get(NAT_SUCCESSOR)?, 1) != Some(1)
        {
            return None;
        }
        Some((base, *elim.arms.get(NAT_ZERO)?))
    }

    pub(super) fn position_fold(&mut self, zero: Id, step: Id, index: Id) -> Result<Option<Id>> {
        let Some((base, initial)) = self.position_base(zero, step) else {
            return Ok(None);
        };
        let (Node::Natural(start), Node::Natural(_), Node::Natural(n)) =
            (self.get(base), self.get(initial), self.get(index))
        else {
            return Ok(None);
        };
        let (start, n) = (start.clone(), n.clone());
        if !self.equal(base, initial, 0)? {
            return Ok(None);
        }
        // Each step raises both the bound and the index by one.
        let size = n.advance(self, 1, &start)?.successor(self)?;
        let bound = self.natural(size)?;
        self.put(Node::Position { bound, index }).map(Some)
    }

    // At First the answer must be a constant, independent of the bound.
    // Each Next contributes exactly the same number of successors.
    pub(super) fn position_value(&mut self, elim: &Eliminator, subject: Id) -> Result<Option<Id>> {
        let Node::Position { index, .. } = *self.get(subject) else {
            return Ok(None);
        };
        let p = self.sequence_profile()?;
        let arm = |ctor| {
            let (_, slot, _) = self.branded_constructor(ctor)?;
            elim.arms.get(slot).copied()
        };
        if let Some((_, start)) = arm(p.first).and_then(|f| self.lambda(f))
            && let Node::Natural(base) = self.get(start)
            && let Some(step) = arm(p.next)
            && let Some(len) = self.fixed_stride(step, 2)
            && let Ok(stride) = u32::try_from(len)
            && let Node::Natural(n) = self.get(index)
        {
            if start == ZERO && stride == 1 {
                return Ok(Some(index));
            }
            let result = n.clone().advance(self, stride, &base.clone())?;
            return self.natural(result).map(Some);
        }
        Ok(None)
    }

    pub(super) fn bit_residue(
        &mut self,
        partial: Id,
        width: Id,
        x: Id,
        depth: usize,
    ) -> Result<Id> {
        let Some((tag, fields)) = self.select_arm(x, depth)? else {
            return self.put(Node::App(partial, x));
        };
        let [n] = fields.as_slice() else {
            return Err(Diagnostic::new(0..0, "invalid Int constructor"));
        };
        if let (Node::Natural(w), Node::Natural(n)) = (self.get(width), self.get(*n)) {
            let negative = tag == self.bits.unwrap().negative;
            let (bound, index) = n.clone().residue(self, &w.clone(), negative)?;
            let bound = self.natural(bound)?;
            let index = self.natural(index)?;
            return self.put(Node::Position { bound, index });
        }
        // An open width or payload can still become a large constant. Keep
        // the call until substitution or a demand for its constructor.
        self.put(Node::App(partial, x))
    }

    pub(super) fn is_bit_call(&self, subject: Id) -> bool {
        matches!(*self.get(subject), Node::App(partial, _)
            if matches!(*self.get(partial), Node::App(f, _)
                if self.bits.is_some_and(|p| f == p.residue || f == p.value)))
    }

    pub(crate) fn position_type(&mut self, bound: Id) -> Result<Id> {
        self.apply(self.sequence_profile()?.fin.value, bound, 0)
    }

    pub(crate) fn expand_position(&mut self, term: Id) -> Result<Id> {
        let Node::Position { bound, index } = *self.get(term) else {
            return Ok(term);
        };
        let (first, next) = {
            let p = self.sequence_profile()?;
            (p.first, p.next)
        };
        let Node::Natural(n) = self.get(bound) else {
            unreachable!()
        };
        let smaller = self.predecessor(n.clone())?;
        if index == ZERO {
            return self.apply(first, smaller, 0);
        }
        let Node::Natural(i) = self.get(index) else {
            unreachable!()
        };
        let index = self.predecessor(i.clone())?;
        let prev = self.put(Node::Position {
            bound: smaller,
            index,
        })?;
        self.specialize(next, &[smaller, prev], 0)
    }
}
