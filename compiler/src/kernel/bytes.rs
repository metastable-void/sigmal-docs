// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// These constructors belong to the checked standard definitions in this
// arena. A user-defined copy of any of the families has a different brand.
#[derive(Clone, Debug)]
pub struct ByteProfile {
    pub byte_string: Id,
    pub c_string: Id,
    pub end: Id,
    pub more: Id,
    pub wrap: Id,
    pub nil: Id,
    pub cons: Id,
    pub first: Id,
    pub next: Id,
    pub cache: ByteCache,
}

// For every nonzero byte, the last Next 255 takes the very position
// that CString.More needs. Zero has no such position.
#[derive(Clone, Copy, Debug)]
struct Digit {
    octet: Id,
    nonzero: Option<Id>,
}

#[derive(Clone, Debug, Default)]
pub struct ByteCache {
    digits: BTreeMap<u8, Digit>,
    // The same partial application Next k occurs in many different octets.
    steps: BTreeMap<u8, Id>,
    expanded: BTreeMap<Id, Id>,
}

impl Kernel {
    pub fn byte_at(&self, value: Id, i: usize) -> u8 {
        let Node::Literal(Literal::Bytes(bytes) | Literal::CString(bytes)) = self.get(value) else {
            unreachable!()
        };
        bytes[i]
    }

    pub fn byte_profile(&self) -> Result<&ByteProfile> {
        self.bytes
            .as_ref()
            .ok_or_else(|| Diagnostic::new(0..0, "missing byte string profile"))
    }

    // Every Next raises both the bound and the value by one. Starting
    // with First (255 - b) leaves exactly b steps to reach Fin 256.
    fn digit(&mut self, b: u8) -> Result<Digit> {
        let profile = self.bytes.as_ref().unwrap();
        if let Some(&value) = profile.cache.digits.get(&b) {
            return Ok(value);
        }
        let (first, next) = (profile.first, profile.next);
        let start = 255 - b;
        let n = self.natural(Nat::Small(start.into()))?;
        let mut value = self.apply(first, n, 0)?;
        let mut nonzero = None;
        for k in start..255 {
            let step = if let Some(&step) = self.bytes.as_ref().unwrap().cache.steps.get(&k) {
                step
            } else {
                let n = self.natural(Nat::Small((k + 1).into()))?;
                let step = self.apply(next, n, 0)?;
                self.bytes.as_mut().unwrap().cache.steps.insert(k, step);
                step
            };
            nonzero = Some(value);
            value = self.apply(step, value, 0)?;
        }
        let value = Digit {
            octet: value,
            nonzero,
        };
        self.bytes.as_mut().unwrap().cache.digits.insert(b, value);
        Ok(value)
    }

    // Inference can also encounter More i tail with an unknown tail.
    // Expose the same constructors there as in conversion.
    pub fn constructor_forms(&mut self, a: Id, b: Id) -> Result<(Id, Id)> {
        match (self.get(a), self.get(b)) {
            (Node::Literal(_), Node::App(..) | Node::Constructor(..)) => {
                Ok((self.expand_bytes(a)?, b))
            }
            (Node::App(..) | Node::Constructor(..), Node::Literal(_)) => {
                Ok((a, self.expand_bytes(b)?))
            }
            _ => Ok((a, b)),
        }
    }

    // Only a match, projection or comparison with a constructor needs
    // the expanded string. Keep ordinary literal keys compact.
    pub(super) fn expand_bytes(&mut self, term: Id) -> Result<Id> {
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
        let profile = self.byte_profile()?;
        if let Some(&value) = profile.cache.expanded.get(&term) {
            return Ok(value);
        }
        let (mut xs, cons, wrap) = if terminated {
            (profile.end, profile.more, None)
        } else {
            (profile.nil, profile.cons, Some(profile.wrap))
        };
        self.spend(len)?;
        for i in (0..len).rev() {
            let digit = self.digit(self.byte_at(term, i))?;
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
        self.bytes.as_mut().unwrap().cache.expanded.insert(term, xs);
        Ok(xs)
    }

    // The argument already checks at ByteString. Each constructor has
    // a distinct field count within its family. Stop at a neutral tail
    // or digit rather than treating an unknown suffix as empty.
    pub(super) fn byte_key(&mut self, arg: Id) -> Result<Option<Vec<u8>>> {
        if let Node::Literal(Literal::Bytes(bytes)) = self.get(arg) {
            self.spend(bytes.len())?;
            let Node::Literal(Literal::Bytes(bytes)) = self.get(arg) else {
                unreachable!()
            };
            return Ok(Some(bytes.clone()));
        }
        let Some((_, wrapper)) = self.select_arm(arg)? else {
            return Ok(None);
        };
        let &[row] = wrapper.as_slice() else {
            return Ok(None);
        };
        let mut list = self.project(row, &"octets".into())?;
        let mut result = Vec::new();
        while let Some((_, cell)) = self.select_arm(list)? {
            let &[mut digit, tail] = cell.as_slice() else {
                return Ok(Some(result));
            };
            let mut value = 0u8;
            loop {
                let Some((_, position)) = self.select_arm(digit)? else {
                    return Ok(None);
                };
                let &[_, smaller] = position.as_slice() else {
                    break;
                };
                // An open context can supply i : Fin 0. Then 256 Next
                // constructors around i still leave the digit unknown.
                let Some(incremented) = value.checked_add(1) else {
                    return Ok(None);
                };
                value = incremented;
                digit = smaller;
            }
            result.push(value);
            list = tail;
        }
        Ok(None)
    }
}
