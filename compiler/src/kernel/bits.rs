// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Closed forms of the checked bit operations. A compact position is a
//! standard First followed by index applications of Next.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) struct BitProfile {
    twice: Id,
    value_step: Id,
    pub(super) value: Id,
    pub(super) residue: Id,
    negative: usize,
    fin: Id,
    next: usize,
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
        let step = |f, family, base, step, fields, increment| -> Result<Id> {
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
            let mut answer = arm;
            for _ in 0..fields {
                let Node::Lam { body, .. } = *self.get(answer) else {
                    return Err(invalid());
                };
                answer = body;
            }
            let Node::Lam { var, body } = *self.get(answer) else {
                return Err(invalid());
            };
            if zero != ZERO || self.open_successors(body) != (var, increment) {
                return Err(invalid());
            }
            Ok(arm)
        };
        let twice = step(twice, NAT, NAT_ZERO, NAT_SUCCESSOR, 1, 2)?;
        let Node::Lam { body, .. } = *self.get(value) else {
            return Err(invalid());
        };
        let value_step = step(body, head, first, next, 2, 1)?;
        self.bits = Some(BitProfile {
            twice,
            value_step,
            value,
            residue,
            negative,
            fin,
            next,
        });
        Ok(())
    }

    pub(super) fn bit_fold(&mut self, elim: &Eliminator, subject: Id) -> Result<Option<Id>> {
        let Some(profile) = self.bits else {
            return Ok(None);
        };
        match *self.get(subject) {
            Node::Natural(ref n)
                if elim.family == NAT
                    && elim.arm(NAT_SUCCESSOR)? == profile.twice
                    && elim.arm(NAT_ZERO)? == ZERO =>
            {
                let n = n.clone().twice(self)?;
                self.natural(n).map(Some)
            }
            Node::Position { index, .. } if elim.arm(profile.next)? == profile.value_step => {
                Ok(Some(index))
            }
            _ => Ok(None),
        }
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
        self.apply(self.bits.unwrap().fin, bound, 0)
    }

    pub(super) fn expand_position(&mut self, term: Id) -> Result<Id> {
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
