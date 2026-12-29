// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// These constructors belong to the checked standard definitions in this
// arena. The three literal carriers have distinct standard brands.
#[derive(Clone, Debug)]
pub struct SequenceProfile {
    pub types: Item,
    pub fin: Item,
    pub list: Item,
    pub scalar: Item,
    pub holds: Item,
    pub text: Id,
    pub text_wrap: Id,
    pub text_nil: Id,
    pub text_cons: Id,
    pub make: Id,
    pub yes: Id,
    pub byte_string: Id,
    pub c_string: Id,
    pub end: Id,
    pub more: Id,
    pub wrap: Id,
    pub byte_words: Option<Id>,
    pub nil: Id,
    pub cons: Id,
    pub first: Id,
    pub next: Id,
    pub cache: SequenceCache,
}

impl SequenceProfile {
    pub fn literal_type(&self, literal: &Literal) -> Id {
        match literal {
            Literal::Text(_) => self.text,
            Literal::Bytes(_) | Literal::StoredBytes(_) => self.byte_string,
            Literal::CString(_) => self.c_string,
        }
    }
}

// Only the checked lookup and checkIndex definitions can take these shortcuts.
#[derive(Clone, Copy, Debug)]
pub(crate) struct IndexProfile {
    pub vector: Item,
    pub cons: Id,
    pub lookup: Item,
    pub option: Item,
    pub result: Item,
    pub error: Item,
    pub check: Item,
    pub hit: Id,
    pub miss: Id,
    pub advance: Id,
}

impl IndexProfile {
    pub(super) fn lookup_args<const N: usize>(self, k: &Kernel, term: Id) -> Option<[Id; N]> {
        let (head, args) = k.split_args(term)?;
        (head == self.lookup.value).then_some(args)
    }

    // Consume Next and Cons together. An unknown suffix needs only the
    // remaining reader, even after thousands of known steps.
    pub(super) fn vector_element(
        self,
        k: &mut Kernel,
        a: Id,
        mut xs: Id,
        mut i: Id,
        depth: usize,
    ) -> Result<Option<Id>> {
        let profile = k.sequence_profile()?;
        let (first, next) = (profile.first, profile.next);
        let mut remaining = None;
        while let Some([_, previous]) = k.branded_args(i, next) {
            k.step(depth)?;
            let Some([_, n, _, tail]) = k.branded_args(xs, self.cons) else {
                break;
            };
            remaining = Some(n);
            xs = tail;
            i = previous;
        }
        let mut offset = if let Node::Position { index, .. } = *k.get(i) {
            let Node::Natural(Nat::Small(n)) = *k.get(index) else {
                return Ok(None);
            };
            n
        } else if k.branded_args::<1>(i, first).is_some()
            && k.branded_args::<4>(xs, self.cons).is_some()
        {
            0
        } else if let Some(n) = remaining {
            // First still needs the head of a caller-supplied tail.
            return k
                .specialize(self.lookup.value, &[a, n, xs, i], depth + 1)
                .map(Some);
        } else {
            return Ok(None);
        };
        loop {
            k.step(depth)?;
            let Some([_, _, x, tail]) = k.branded_args(xs, self.cons) else {
                return Ok(None);
            };
            if offset == 0 {
                return Ok(Some(x));
            }
            xs = tail;
            offset -= 1;
        }
    }

    pub(crate) fn arguments(self, k: &Kernel, term: Id) -> Option<(Id, Option<Id>)> {
        match *k.get(term) {
            Node::App(f, n) if f == self.check.value => Some((n, None)),
            Node::App(g, i) => match *k.get(g) {
                Node::App(f, n) if f == self.check.value => Some((n, Some(i))),
                _ => None,
            },
            _ => None,
        }
    }

    // A suspended call is a function, a match, or an application of a
    // stuck match. It cannot be a variable or a Result constructor.
    // Equal inputs suffice, but different inputs still need reduction.
    pub(super) fn compare(self, k: &mut Kernel, a: Id, b: Id) -> Result<Option<bool>> {
        // Comparing readers opens both at the same fresh position. Stop
        // when they reach the same tail rather than traversing it twice.
        if let Some(args) = self.lookup_args::<4>(k, a)
            && self.lookup_args(k, b) == Some(args)
        {
            return Ok(Some(true));
        }
        match (self.arguments(k, a), self.arguments(k, b)) {
            (Some(_), None) | (None, Some(_)) => {
                let other = if self.arguments(k, a).is_some() { b } else { a };
                let (head, _) = k.spine(other)?;
                Ok(matches!(k.get(head), Node::Var | Node::Constructor(..)).then_some(false))
            }
            (Some((n, i)), Some((m, j))) if i == j => {
                let same = n == m
                    || (matches!((k.get(n), k.get(m)), (Node::Natural(_), Node::Natural(_)))
                        && k.equal(n, m, 0)?);
                Ok(same.then_some(true))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn evaluate(
        self,
        k: &mut Kernel,
        partial: Id,
        bound: Id,
        index: Id,
        d: usize,
    ) -> Result<Id> {
        if let (Node::Natural(n), Node::Natural(i)) = (k.get(bound), k.get(index)) {
            let cost = match (n, i) {
                (Nat::Large(n), Nat::Large(i)) => n.bytes().len().min(i.bytes().len()),
                _ => 0,
            };
            let (i, n) = (i.clone(), n.clone());
            k.spend(cost)?;
            if i >= n {
                return k.apply(self.miss, bound, d);
            }
            let position = k.put(Node::Position { bound, index })?;
            return k.specialize(self.hit, &[bound, position], d);
        }
        // Peel a known prefix of successors together. Rebuild each step
        // with the checked advance equation, without nesting Rust calls.
        let (base, count) = k.open_successors(index);
        if count != 0
            && let Node::Natural(n) = k.get(bound)
        {
            if *n <= Nat::Small(count as u128) {
                return k.apply(self.miss, bound, d);
            }
            let smaller = n.clone().remove(k, count)?;
            let mut size = k.natural(smaller)?;
            let mut result = k.specialize(self.check.value, &[size, base], d + 1)?;
            for _ in 0..count {
                result = k.apply_fields(self.advance, &[size, result], d + 1)?;
                size = k.next(size)?;
            }
            return Ok(result);
        }
        // A bare variable can acquire a large value after specialization.
        // A zero bound needs no request. Expose successors and run-time
        // choices through the ordinary definition so matches can reduce.
        if matches!(k.get(bound), Node::Var)
            || (bound != ZERO
                && matches!(k.get(bound), Node::Natural(_))
                && matches!(k.get(index), Node::Var))
        {
            return k.put(Node::App(partial, index));
        }
        let function = k.unfold_profile(partial, d + 1)?;
        k.apply(function, index, d + 1)
    }
}

// For every nonzero byte, the last Next 255 takes the very position
// that CString.More needs. Zero has no such position.
#[derive(Clone, Copy, Debug)]
struct Digit {
    octet: Id,
    nonzero: Option<Id>,
}

#[derive(Clone, Debug, Default)]
pub struct SequenceCache {
    digits: BTreeMap<u8, Digit>,
    // The same partial application Next k occurs in many different octets.
    steps: BTreeMap<u8, Id>,
    expanded: BTreeMap<Id, Id>,
}

impl Kernel {
    pub fn byte_at(&self, value: Id, i: usize) -> Result<u8> {
        match self.get(value) {
            Node::Literal(Literal::Bytes(bytes) | Literal::CString(bytes)) => Ok(bytes[i]),
            Node::Literal(Literal::StoredBytes(bytes)) => bytes.byte_at(i),
            _ => unreachable!(),
        }
    }

    pub fn sequence_profile(&self) -> Result<&SequenceProfile> {
        self.sequences
            .as_ref()
            .ok_or_else(|| Diagnostic::new(0..0, "missing string profile"))
    }

    // Every Next raises both the bound and the value by one. Starting
    // with First (255 - b) leaves exactly b steps to reach Fin 256.
    fn digit(&mut self, b: u8) -> Result<Digit> {
        let profile = self.sequences.as_ref().unwrap();
        if let Some(&value) = profile.cache.digits.get(&b) {
            return Ok(value);
        }
        let (first, next) = (profile.first, profile.next);
        let start = 255 - b;
        let n = self.natural(Nat::Small(start.into()))?;
        let mut value = self.apply(first, n, 0)?;
        let mut nonzero = None;
        for k in start..255 {
            let step = if let Some(&step) = self.sequences.as_ref().unwrap().cache.steps.get(&k) {
                step
            } else {
                let n = self.natural(Nat::Small((k + 1).into()))?;
                let step = self.apply(next, n, 0)?;
                self.sequences.as_mut().unwrap().cache.steps.insert(k, step);
                step
            };
            nonzero = Some(value);
            value = self.apply(step, value, 0)?;
        }
        let value = Digit {
            octet: value,
            nonzero,
        };
        self.sequences
            .as_mut()
            .unwrap()
            .cache
            .digits
            .insert(b, value);
        Ok(value)
    }

    // Inference can also encounter More i tail with an unknown tail.
    // Expose the same constructors there as in conversion.
    pub fn constructor_forms(&mut self, a: Id, b: Id) -> Result<(Id, Id)> {
        match (self.get(a), self.get(b)) {
            (Node::Position { .. }, Node::App(..)) => Ok((self.expand_position(a)?, b)),
            (Node::App(..), Node::Position { .. }) => Ok((a, self.expand_position(b)?)),
            (Node::Literal(_), Node::App(..) | Node::Constructor(..)) => {
                Ok((self.expand_string(a)?, b))
            }
            (Node::App(..) | Node::Constructor(..), Node::Literal(_)) => {
                Ok((a, self.expand_string(b)?))
            }
            _ => Ok((a, b)),
        }
    }

    // Only a match, projection or comparison with a constructor needs
    // the expanded string. Keep ordinary literal keys compact.
    pub(super) fn expand_string(&mut self, term: Id) -> Result<Id> {
        if !matches!(self.get(term), Node::Literal(_)) {
            return Ok(term);
        }
        if let Some(&value) = self.sequence_profile()?.cache.expanded.get(&term) {
            return Ok(value);
        }
        let value = if let Node::Literal(Literal::Text(s)) = self.get(term) {
            self.expand_text(term, s.len())?
        } else {
            self.expand_bytes(term)?
        };
        self.sequences
            .as_mut()
            .unwrap()
            .cache
            .expanded
            .insert(term, value);
        Ok(value)
    }

    fn expand_text(&mut self, term: Id, len: usize) -> Result<Id> {
        self.spend(len)?;
        let Node::Literal(Literal::Text(s)) = self.get(term) else {
            unreachable!()
        };
        let s = s.clone();
        let p = self.sequence_profile()?;
        let (mut xs, cons, wrap, make, yes) = (p.text_nil, p.text_cons, p.text_wrap, p.make, p.yes);
        // Rust strings already exclude surrogates. Each char supplies
        // exactly one accepted number, even for four-byte UTF-8.
        for ch in s.chars().rev() {
            let n = self.natural(Nat::Small(ch as u128))?;
            let head = self.specialize(make, &[n, yes], 0)?;
            xs = self.specialize(cons, &[head, xs], 0)?;
        }
        let row = self.put(Node::Record(alloc::vec![("scalars".into(), xs)]))?;
        self.apply(wrap, row, 0)
    }

    fn expand_bytes(&mut self, term: Id) -> Result<Id> {
        if let Node::Literal(Literal::StoredBytes(bytes)) = self.get(term) {
            if bytes.len() > self.remaining {
                return Err(Diagnostic::limit("checking step limit exceeded"));
            }
            let resident = bytes.materialize(self.remaining.min(self.available_nodes()))?;
            let term = self.put(Node::Literal(Literal::Bytes(resident.into())))?;
            return self.expand_bytes(term);
        }
        let (len, terminated) = match self.get(term) {
            Node::Literal(Literal::Bytes(xs)) => (xs.len(), false),
            Node::Literal(Literal::CString(xs)) => {
                let Some((&0, payload)) = xs.split_last() else {
                    return Err(Diagnostic::new(0..0, "missing C string terminator"));
                };
                (payload.len(), true)
            }
            _ => return Ok(term),
        };
        let profile = self.sequence_profile()?;
        let (mut xs, cons, wrap) = if terminated {
            (profile.end, profile.more, None)
        } else {
            (profile.nil, profile.cons, Some(profile.wrap))
        };
        self.spend(len)?;
        for i in (0..len).rev() {
            let digit = self.digit(self.byte_at(term, i)?)?;
            let head = if terminated {
                digit
                    .nonzero
                    .ok_or_else(|| Diagnostic::new(0..0, "interior NUL in C string"))?
            } else {
                digit.octet
            };
            xs = self.specialize(cons, &[head, xs], 0)?;
        }
        if let Some(wrap) = wrap {
            let row = self.put(Node::Record(alloc::vec![("octets".into(), xs)]))?;
            xs = self.apply(wrap, row, 0)?;
        }
        Ok(xs)
    }
}
