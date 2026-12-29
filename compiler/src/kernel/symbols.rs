// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! The key family does not depend on any public literal carrier.
use super::*;

#[derive(Clone, Debug)]
pub struct SymbolProfile {
    pub site: Id,
    pub sym: Id,
    pub text: Item,
    pub number: Item,
    pub bytes: Item,
    pub local: Id,
    pub codes: Id,
    pub empty: Id,
    pub cons: Id,
    pub count: Id,
    pub zero: Id,
    pub successor: usize,
    pub adapters: Option<KeyAdapters>,
}

#[derive(Clone, Copy, Debug)]
pub struct KeyAdapters {
    pub text: Item,
    pub number: Item,
    pub bytes: Item,
    pub lower_step: Id,
    pub raise_step: Id,
    pub raise: Id,
}

impl Kernel {
    pub fn key_profile(&self) -> Result<&SymbolProfile> {
        self.symbols
            .as_deref()
            .ok_or_else(|| Diagnostic::new(0..0, "missing symbol profile"))
    }

    pub fn is_symbol_type(&self, ty: Id) -> bool {
        self.symbols.as_ref().is_some_and(|p| p.sym == ty)
    }

    pub fn counter_step(&self, f: Id, family: Id) -> Result<Id> {
        if let Node::Lam { var, body } = *self.get(f)
            && let Node::Cases { subject, ref elim } = *self.get(body)
            && subject == var
            && elim.family == family
            && elim.recursive
        {
            return elim.arm(self.family(family)?.index(&"S".into())?);
        }
        Err(Diagnostic::new(0..0, "invalid symbol counter"))
    }

    pub(super) fn convert_count(&mut self, elim: &Eliminator, input: Id) -> Result<Option<Id>> {
        let Some(p) = self.symbols.as_ref() else {
            return Ok(None);
        };
        let Some(adapters) = p.adapters else {
            return Ok(None);
        };
        match self.get(input) {
            Node::Natural(n)
                if elim.family == NAT && elim.arm(NAT_SUCCESSOR)? == adapters.lower_step =>
            {
                self.count(n.clone()).map(Some)
            }
            Node::Count(n)
                if elim.family == p.count && elim.arm(p.successor)? == adapters.raise_step =>
            {
                self.natural(n.clone()).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub fn count(&mut self, n: Nat) -> Result<Id> {
        if n == Nat::Small(0) {
            Ok(self.key_profile()?.zero)
        } else {
            self.put(Node::Count(n))
        }
    }

    pub fn count_value(&self, value: Id) -> Option<Nat> {
        let profile = self.symbols.as_ref()?;
        match self.get(value) {
            Node::Count(n) => Some(n.clone()),
            Node::Constructor(head, i) if *head == profile.count && *i != profile.successor => {
                Some(Nat::Small(0))
            }
            _ => None,
        }
    }

    // The bootstrap spelling and both adapters build the same sequence
    // constructors. Reverse traversal prepends the last element first.
    fn codes(&mut self, input: impl DoubleEndedIterator<Item = u32>) -> Result<Id> {
        let p = self.key_profile()?;
        let (mut xs, cons) = (p.empty, p.cons);
        for n in input.rev() {
            let count = self.count(Nat::Small(n.into()))?;
            xs = self.specialize(cons, &[count, xs], 0)?;
        }
        Ok(xs)
    }

    pub fn text_key(&mut self, name: &str) -> Result<Id> {
        let xs = self.codes(name.chars().map(u32::from))?;
        self.apply(self.key_profile()?.text.value, xs, 0)
    }

    pub(super) fn literal_symbol(&mut self, f: Id, arg: Id) -> Result<Option<Id>> {
        let Some(adapters) = self.symbols.as_ref().and_then(|p| p.adapters) else {
            return Ok(None);
        };
        let size = match self.get(arg) {
            Node::Literal(Literal::Text(s)) if f == adapters.text.value => s.len(),
            Node::Literal(Literal::Bytes(b)) if f == adapters.bytes.value => b.len(),
            Node::Literal(Literal::StoredBytes(b)) if f == adapters.bytes.value => b.len(),
            _ => return Ok(None),
        };
        self.spend(size)?;
        match self.get(arg) {
            Node::Literal(Literal::Text(s)) => {
                let owned = s.clone();
                self.text_key(&owned).map(Some)
            }
            Node::Literal(Literal::Bytes(b)) => {
                let owned = b.clone();
                let xs = self.codes(owned.iter().copied().map(u32::from))?;
                self.apply(self.key_profile()?.bytes.value, xs, 0).map(Some)
            }
            Node::Literal(Literal::StoredBytes(b)) => {
                let owned = b.clone().materialize(size.min(self.available_nodes()))?;
                let xs = self.codes(owned.iter().copied().map(u32::from))?;
                self.apply(self.key_profile()?.bytes.value, xs, 0).map(Some)
            }
            _ => Ok(None),
        }
    }

    // The caller has checked the term. Index refinement can also ask
    // about unrelated values, so require the designated constructor head.
    pub fn symbol(&mut self, value: Id) -> Result<Option<Symbol>> {
        let Some(p) = self.symbols.as_deref() else {
            return Ok(None);
        };
        let Node::App(head, arg) = *self.get(value) else {
            return Ok(None);
        };
        if head == p.number.value {
            return Ok(self.count_value(arg).map(Symbol::Nat));
        }
        if head == p.local {
            return Ok(
                matches!(self.get(arg), Node::Parameter(ty) if *ty == p.site)
                    .then_some(Symbol::Local(arg)),
            );
        }
        if head != p.text.value && head != p.bytes.value {
            return Ok(None);
        }
        let (text, codes) = (head == p.text.value, p.codes);
        let mut s = String::new();
        let mut bytes = Vec::new();
        let mut xs = arg;
        loop {
            self.step(0)?;
            match *self.get(xs) {
                Node::Constructor(owner, _) if owner == codes => {
                    return Ok(Some(if text {
                        Symbol::Text(s)
                    } else {
                        Symbol::Bytes(bytes)
                    }));
                }
                Node::App(part, tail) => {
                    let Node::App(cons, count) = *self.get(part) else {
                        return Ok(None);
                    };
                    if !matches!(self.get(cons), Node::Constructor(owner, _) if *owner == codes) {
                        return Ok(None);
                    }
                    let Some(Nat::Small(v)) = self.count_value(count) else {
                        return Ok(None);
                    };
                    // An open assumption may give evidence even for an
                    // invalid payload. Never truncate it into a valid key.
                    if text {
                        let Some(ch) = u32::try_from(v).ok().and_then(char::from_u32) else {
                            return Ok(None);
                        };
                        s.push(ch);
                    } else {
                        let Ok(byte) = u8::try_from(v) else {
                            return Ok(None);
                        };
                        bytes.push(byte);
                    }
                    xs = tail;
                }
                _ => return Ok(None),
            }
        }
    }
}
