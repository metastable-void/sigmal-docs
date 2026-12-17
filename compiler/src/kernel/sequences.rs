// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// These constructors belong to the checked standard definitions in this
// arena. The three literal carriers have distinct standard brands.
#[derive(Clone, Debug)]
pub struct SequenceProfile {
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
            Literal::Bytes(_) => self.byte_string,
            Literal::CString(_) => self.c_string,
        }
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
    pub fn byte_at(&self, value: Id, i: usize) -> u8 {
        let Node::Literal(Literal::Bytes(bytes) | Literal::CString(bytes)) = self.get(value) else {
            unreachable!()
        };
        bytes[i]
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
        Ok(xs)
    }

    // The encoder observes only the number of each checked scalar.
    // Preserve the application if any number or list tail is still open.
    pub(super) fn text_symbol(&mut self, arg: Id) -> Result<Id> {
        if matches!(self.get(arg), Node::Literal(Literal::Text(_))) {
            return self.put(Node::App(TEXT_SYM, arg));
        }
        let mut s = String::new();
        let known = self.read_list(arg, "scalars", |k, scalar| {
            let Some((_, fields)) = k.select_arm(scalar)? else {
                return Ok(false);
            };
            let &[n, _] = fields.as_slice() else {
                return Ok(false);
            };
            let Node::Natural(n) = k.get(n) else {
                return Ok(false);
            };
            let Some(ch) = n
                .as_u128()
                .and_then(|v| u32::try_from(v).ok())
                .and_then(char::from_u32)
            else {
                return Ok(false);
            };
            s.push(ch);
            Ok(true)
        })?;
        let payload = if known {
            self.put(Node::Literal(Literal::Text(s)))?
        } else {
            arg
        };
        self.put(Node::App(TEXT_SYM, payload))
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
        let mut result = Vec::new();
        let known = self.read_list(arg, "octets", |k, mut digit| {
            let mut value = 0u8;
            loop {
                let Some((_, position)) = k.select_arm(digit)? else {
                    return Ok(false);
                };
                let &[_, smaller] = position.as_slice() else {
                    break;
                };
                // An open context can supply i : Fin 0. Then 256 Next
                // constructors around i still leave the digit unknown.
                let Some(incremented) = value.checked_add(1) else {
                    return Ok(false);
                };
                value = incremented;
                digit = smaller;
            }
            result.push(value);
            Ok(true)
        })?;
        Ok(known.then_some(result))
    }

    fn read_list(
        &mut self,
        arg: Id,
        key: &str,
        mut push: impl FnMut(&mut Self, Id) -> Result<bool>,
    ) -> Result<bool> {
        let Some((_, wrapper)) = self.select_arm(arg)? else {
            return Ok(false);
        };
        let &[row] = wrapper.as_slice() else {
            return Ok(false);
        };
        let mut list = self.project(row, &key.into())?;
        while let Some((_, cell)) = self.select_arm(list)? {
            let &[head, tail] = cell.as_slice() else {
                return Ok(cell.is_empty());
            };
            if !push(self, head)? {
                return Ok(false);
            }
            list = tail;
        }
        Ok(false)
    }
}
