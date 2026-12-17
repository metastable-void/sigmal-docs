// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// These constructors belong to the checked standard definitions in this
// arena. A user-defined copy of any of the families has a different brand.
#[derive(Clone, Debug)]
pub struct ByteProfile {
    pub ty: Id,
    wrap: Id,
    nil: Id,
    cons: Id,
    first: Id,
    next: Id,
    digits: BTreeMap<u8, Id>,
    // The same partial application Next k occurs in many different octets.
    steps: BTreeMap<u8, Id>,
    expanded: BTreeMap<Id, Id>,
}

impl ByteProfile {
    pub fn new(ty: Id, wrap: Id, nil: Id, cons: Id, first: Id, next: Id) -> Self {
        Self {
            ty,
            wrap,
            nil,
            cons,
            first,
            next,
            digits: BTreeMap::new(),
            steps: BTreeMap::new(),
            expanded: BTreeMap::new(),
        }
    }
}

impl Kernel {
    pub fn byte_at(&self, value: Id, i: usize) -> u8 {
        let Node::Literal(Literal::Bytes(bytes)) = self.get(value) else {
            unreachable!()
        };
        bytes[i]
    }

    pub fn byte_string_type(&self) -> Result<Id> {
        self.bytes
            .as_ref()
            .map(|b| b.ty)
            .ok_or_else(|| Diagnostic::new(0..0, "missing byte string profile"))
    }

    // Every Next raises both the bound and the value by one. Starting
    // with First (255 - b) leaves exactly b steps to reach Fin 256.
    fn octet(&mut self, b: u8) -> Result<Id> {
        let profile = self.bytes.as_ref().unwrap();
        if let Some(&value) = profile.digits.get(&b) {
            return Ok(value);
        }
        let (first, next) = (profile.first, profile.next);
        let start = 255 - b;
        let n = self.natural(Nat::Small(start.into()))?;
        let mut value = self.apply(first, n, 0)?;
        for k in start..255 {
            let step = if let Some(&step) = self.bytes.as_ref().unwrap().steps.get(&k) {
                step
            } else {
                let n = self.natural(Nat::Small((k + 1).into()))?;
                let step = self.apply(next, n, 0)?;
                self.bytes.as_mut().unwrap().steps.insert(k, step);
                step
            };
            value = self.apply(step, value, 0)?;
        }
        self.bytes.as_mut().unwrap().digits.insert(b, value);
        Ok(value)
    }

    // Only a match, projection or comparison with a constructor needs
    // the expanded string. Keep ordinary literal keys compact.
    pub(super) fn expand_bytes(&mut self, term: Id) -> Result<Id> {
        let Node::Literal(Literal::Bytes(bytes)) = self.get(term) else {
            return Ok(term);
        };
        let profile = self.bytes.as_ref().unwrap();
        if let Some(&value) = profile.expanded.get(&term) {
            return Ok(value);
        }
        let (mut xs, cons, wrap) = (profile.nil, profile.cons, profile.wrap);
        let len = bytes.len();
        self.spend(len)?;
        for i in (0..len).rev() {
            let digit = self.octet(self.byte_at(term, i))?;
            xs = self.specialize(cons, &[digit, xs], 0)?;
        }
        let row = self.put(Node::Record(alloc::vec![("octets".into(), xs)]))?;
        let value = self.apply(wrap, row, 0)?;
        self.bytes.as_mut().unwrap().expanded.insert(term, value);
        Ok(value)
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
