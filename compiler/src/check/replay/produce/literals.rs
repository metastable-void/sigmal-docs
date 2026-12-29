// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Express values with form 19 or an ordinary checked application.
use super::*;

// shortcut: cap lists inside family declarations at 47 cells; use iterative inline export to raise it.
const FAMILY_LIST_LIMIT: usize = 48;

fn literal(tag: u64, payload: Term) -> Term {
    Array(vec![Uint(19), Array(vec![Uint(tag)]), payload])
}

impl Writer<'_> {
    // DECISION(2026-12-28): Split long closed word lists across existing transparent definitions. Why: each definition restarts replay depth without adding a trusted wire form. Rejected: a new compact literal carrier (it changes the package profile).
    fn list_chunks(&mut self, value: Id, d: usize) -> Result<Option<Term>> {
        // shortcut: only closed standard List U8 with word heads is split; extend this if other long values need shallow replay.
        let inline_only = self.self_var.is_some();
        let list = self.k.apply(self.k.sequence_profile()?.list.value, U8, d)?;
        let (family, parameters) = self.k.spine(list)?;
        let (cons_index, nil_index) = {
            let definition = self.k.family(family)?;
            (
                definition.index(&"Cons".into())?,
                definition.index(&"Nil".into())?,
            )
        };
        let mut words = Vec::new();
        let mut bytes = Vec::new();
        let mut count = 0;
        let mut tail = value;
        loop {
            self.k.step(d)?;
            let (head, args) = self.k.spine(tail)?;
            match self.k.get(head) {
                Node::Constructor(owner, index) if *owner == family && *index == cons_index => {
                    if !args.starts_with(&parameters) || args.len() != parameters.len() + 2 {
                        return Ok(None);
                    }
                    if inline_only {
                        count += 1;
                        if count >= FAMILY_LIST_LIMIT {
                            return Err(Diagnostic::limit(
                                "long byte list inside family exceeds writer depth",
                            ));
                        }
                        tail = args[parameters.len() + 1];
                        continue;
                    }
                    let word = args[parameters.len()];
                    let Node::Word(U8, byte) = *self.k.get(word) else {
                        return Ok(None);
                    };
                    let Ok(byte) = u8::try_from(byte) else {
                        return Ok(None);
                    };
                    words.push(word);
                    bytes.push(byte);
                    tail = args[parameters.len() + 1];
                }
                Node::Constructor(owner, index) if *owner == family && *index == nil_index => {
                    if args != parameters || inline_only || words.len() < 32 {
                        return Ok(None);
                    }
                    break;
                }
                _ => return Ok(None),
            }
        }
        if let Some(&slot) = self.list_slots.get(&bytes) {
            return Ok(Some(Array(vec![Uint(1), Uint(slot)])));
        }
        let list_type = self.term(list, None, d)?;
        let mut part = self.term(tail, Some(list), d)?;
        let cons = self.k.constructor(family, cons_index, &parameters)?;
        let cons_type = self.term(cons.ty, None, d)?;
        let cons_value = self.term(cons.value, Some(cons.ty), d)?;
        let cons_slot = self.definitions.len() as u64;
        self.definitions.push(Array(vec![cons_type, cons_value]));
        let cons_ref = Array(vec![Uint(1), Uint(cons_slot)]);
        let mut count = 0;
        for word in words.into_iter().rev() {
            let word = self.term(word, Some(U8), d)?;
            part = Array(vec![
                Uint(5),
                Array(vec![Uint(5), cons_ref.clone(), word]),
                part,
            ]);
            count += 1;
            if count == 32 {
                let slot = self.definitions.len() as u64;
                self.definitions.push(Array(vec![list_type.clone(), part]));
                part = Array(vec![Uint(1), Uint(slot)]);
                count = 0;
            }
        }
        if count != 0 {
            let slot = self.definitions.len() as u64;
            self.definitions.push(Array(vec![list_type, part]));
            part = Array(vec![Uint(1), Uint(slot)]);
        }
        self.list_slots
            .insert(bytes, (self.definitions.len() - 1) as u64);
        Ok(Some(part))
    }

    pub(super) fn string(&mut self, value: Literal) -> Result<Term> {
        let size = match &value {
            Literal::Text(s) => s.len(),
            Literal::Bytes(b) | Literal::CString(b) => b.len(),
            Literal::StoredBytes(b) => b.len(),
        };
        self.k.spend(size)?;
        let (tag, payload) = match value {
            Literal::Text(s) => (4, Text(s)),
            Literal::Bytes(b) => (5, Bytes(crate::kernel::Shared::unwrap_or_clone(b))),
            Literal::StoredBytes(b) => (5, Bytes(b.materialize(size)?)),
            Literal::CString(b) => (6, Bytes(crate::kernel::Shared::unwrap_or_clone(b))),
        };
        Ok(literal(tag, payload))
    }

    // Emit a public application. The Count and Codes families stay private.
    pub(super) fn symbol(&mut self, id: Id, f: Id, payload: Id, d: usize) -> Result<Term> {
        let (name, arg) = match self.k.symbol(id)? {
            None => self.open_symbol(f, payload, d)?,
            Some(Symbol::Text(s)) => ("TextSym", self.string(Literal::Text(s))?),
            Some(Symbol::Nat(n)) => ("NatSym", literal(0, magnitude(self.k, n)?)),
            Some(Symbol::Bytes(b)) => ("BytesSym", self.string(Literal::Bytes(b.into()))?),
            Some(Symbol::Local(site)) => return Ok(Array(vec![Uint(13), self.site(site)?])),
            Some(Symbol::Open(_)) => return Err(unavailable()),
        };
        Ok(Array(vec![Uint(5), self.profile_function(name), arg]))
    }

    // Invert the stuck maps in symbol-adapters.sigmal. Replay checks the
    // reconstructed application against the original normalized value.
    fn open_symbol(&mut self, f: Id, mut payload: Id, d: usize) -> Result<(&'static str, Term)> {
        let p = self.k.key_profile()?;
        if f == p.number.value {
            let (mut subject, family, steps) = self.open_count(payload, d)?;
            if family != NAT {
                return Err(unavailable());
            }
            for _ in 0..steps {
                subject = self.k.next(subject)?;
            }
            return Ok(("NatSym", self.term(subject, Some(NAT), d)?));
        }

        let text = f == p.text.value;
        let seq = self.k.sequence_profile()?;
        let (name, domain, wrap, field) = if text {
            ("TextSym", seq.text, seq.text_wrap, "scalars")
        } else if f == p.bytes.value {
            ("BytesSym", seq.byte_string, seq.wrap, "octets")
        } else {
            return Err(unavailable());
        };
        let (cons, nil) = if text {
            (seq.text_cons, seq.text_nil)
        } else {
            (seq.cons, seq.nil)
        };
        let mut prefix = Vec::new();
        let mut xs = loop {
            self.k.step(d)?;
            if let Node::Cases { subject, .. } = *self.k.get(payload) {
                break subject;
            }
            let (_, fields) = self.k.select_arm(payload, d)?.ok_or_else(unavailable)?;
            match *fields.as_slice() {
                [] => break nil,
                [code, tail] => {
                    prefix.push(self.symbol_element(text, code, d)?);
                    payload = tail;
                }
                _ => return Err(unavailable()),
            }
        };
        for head in prefix.into_iter().rev() {
            xs = self.k.specialize(cons, &[head, xs], d)?;
        }
        let row = self.k.put(Node::Record(vec![(field.into(), xs)]))?;
        let arg = self.k.apply(wrap, row, d)?;
        Ok((name, self.term(arg, Some(domain), d)?))
    }

    // Both lower and octet map one successor to one Count.S.
    fn open_count(&mut self, mut code: Id, d: usize) -> Result<(Id, Id, u128)> {
        let p = self.k.key_profile()?;
        let (count, successor) = (p.count, p.successor);
        let mut steps = 0;
        while let Node::App(step, prev) = *self.k.get(code)
            && matches!(*self.k.get(step), Node::Constructor(h, i) if h == count && i == successor)
        {
            self.k.step(d)?;
            steps += 1;
            code = prev;
        }
        let Node::Cases { subject, ref elim } = *self.k.get(code) else {
            return Err(unavailable());
        };
        Ok((subject, elim.family, steps))
    }

    fn symbol_element(&mut self, text: bool, code: Id, d: usize) -> Result<Id> {
        let Some(Nat::Small(n)) = self.k.count_value(code) else {
            let (mut subject, family, steps) = self.open_count(code, d)?;
            if text {
                let scalar = self.k.sequence_profile()?.scalar.value;
                return if steps == 0 && self.k.equal(family, scalar, d)? {
                    Ok(subject)
                } else {
                    Err(unavailable())
                };
            }
            let start = 256u128.checked_sub(steps).ok_or_else(unavailable)?;
            let bound = self.k.natural(Nat::Small(start))?;
            let expected = self.k.position_type(bound)?;
            if !self.k.equal(family, expected, d)? {
                return Err(unavailable());
            }
            let next = self.k.sequence_profile()?.next;
            for n in start..256 {
                let k = self.k.natural(Nat::Small(n))?;
                subject = self.k.specialize(next, &[k, subject], d)?;
            }
            return Ok(subject);
        };
        let index = self.k.natural(Nat::Small(n))?;
        if text && u32::try_from(n).ok().and_then(char::from_u32).is_some() {
            let seq = self.k.sequence_profile()?;
            self.k.specialize(seq.make, &[index, seq.yes], d)
        } else if !text && n < 256 {
            let bound = self.k.natural(Nat::Small(256))?;
            self.k.put(Node::Position { bound, index })
        } else {
            Err(unavailable())
        }
    }

    fn integer(&mut self, value: Id) -> Result<Option<Term>> {
        let (head, args) = self.k.spine(value)?;
        let (Node::Constructor(owner, index), &[brand, n]) = (self.k.get(head), args.as_slice())
        else {
            return Ok(None);
        };
        let Some(int) = self.k.int else {
            return Ok(None);
        };
        if self.profile_instance(*owner, &[brand]) != Some(int) {
            return Ok(None);
        }
        let sign = match &self.k.family(*owner)?.constructors[*index].0 {
            Symbol::Text(key) if key == "Nonnegative" => 0,
            Symbol::Text(key) if key == "NegativeStep" => 1,
            _ => return Ok(None),
        };
        let Node::Natural(n) = self.k.get(n) else {
            return Ok(None);
        };
        Ok(Some(Array(vec![Uint(sign), magnitude(self.k, n.clone())?])))
    }

    // Only called after resolving the declaration and its hidden arguments.
    // Partial applications, variables and open witnesses keep their terms.
    pub(super) fn compact(
        &mut self,
        value: Id,
        ty: Id,
        key: &Symbol,
        fields: &[Id],
        d: usize,
    ) -> Result<Option<Term>> {
        use wire::ProfileFamily::*;
        let Symbol::Text(name) = key else {
            return Ok(None);
        };
        let term = match (self.profile(ty), name.as_str(), fields) {
            (Some(Fin), "Next", &[_, previous]) => self.position(previous, d)?,
            (Some(List), "Cons", &[a, _, _]) if a == crate::kernel::U8 => {
                self.list_chunks(value, d)?
            }
            (Some(Int), _, [_]) => self.integer(value)?.map(|p| literal(1, p)),
            (Some(Rat), "Make", &[p, q, h]) => {
                let Node::Natural(q) = self.k.get(q) else {
                    return Ok(None);
                };
                let Some(denominator) = q.as_u128().and_then(|n| u64::try_from(n).ok()) else {
                    // A larger denominator fits the ordinary Make application.
                    return Ok(None);
                };
                let (_, proof) = self.k.rat.ok_or_else(unavailable)?;
                if !self.k.equal(h, proof.value, d)? {
                    return Ok(None);
                }
                self.integer(p)?
                    .map(|p| literal(2, Array(vec![p, Uint(denominator)])))
            }
            (Some(role @ (Text | ByteString)), "Wrap", &[row]) => {
                let Node::Record(row) = self.k.get(row) else {
                    return Ok(None);
                };
                let [(_, xs)] = row.as_slice() else {
                    return Ok(None);
                };
                self.sequence(*xs, role, d)?
            }
            (Some(CString), "End", []) | (Some(CString), "More", [_, _]) => {
                self.sequence(value, CString, d)?
            }
            _ => None,
        };
        Ok(term)
    }

    // A long chain of Next applications can exceed the reader's nesting
    // budget. Write the same function call for explicit and computed positions.
    fn position(&mut self, mut tail: Id, d: usize) -> Result<Option<Term>> {
        let mut prefix = 1u128;
        let (base, index) = loop {
            self.k.step(d)?;
            if let Node::Position { bound, index } = *self.k.get(tail) {
                let (Node::Natural(n), Node::Natural(i)) = (self.k.get(bound), self.k.get(index))
                else {
                    return Err(unavailable());
                };
                // Adding a prefix increments both bound and index, so
                // the argument of First stays the same even at wide bounds.
                let (n, i) = (n.clone(), i.clone());
                let base = n.distance(self.k, &i)?.remove(self.k, 1)?;
                break (base, i.advance(self.k, 1, &Nat::Small(prefix))?);
            }
            let Some((_, fields)) = self.k.select_arm(tail, d)? else {
                return Ok(None);
            };
            match *fields.as_slice() {
                [n] => match self.k.get(n) {
                    Node::Natural(n) => break (n.clone(), Nat::Small(prefix)),
                    _ => return Ok(None),
                },
                [_, prev] => {
                    prefix += 1;
                    tail = prev;
                }
                _ => return Ok(None),
            }
        };
        // Short positions need fewer bytes as ordinary constructors.
        if index < Nat::Small(16) {
            return Ok(None);
        }
        let fin = self.k.sequence_profile()?.fin;
        let mut env = Env::default();
        env.names.insert(
            "Nat".into(),
            Item {
                value: NAT,
                ty: TYPE,
            },
        );
        env.names.insert("Fin".into(), fin);
        let source = parser::parse(include_str!(
            "../../../../../book/src/examples/fin-position.sigmal"
        ))?;
        let private = Compiler::new();
        let builder = Checker::new(&private, self.k).term(&source, &mut env, None, 0)?;
        let mut term = self.term(builder.value, Some(builder.ty), d)?;
        for n in [base, index] {
            term = Array(vec![Uint(5), term, literal(0, magnitude(self.k, n)?)]);
        }
        Ok(Some(term))
    }

    fn scalar(&mut self, value: Id, d: usize) -> Result<Option<char>> {
        let Some((_, fields)) = self.k.select_arm(value, d)? else {
            return Ok(None);
        };
        let &[n, proof] = fields.as_slice() else {
            return Ok(None);
        };
        let yes = self.k.sequence_profile()?.yes;
        if !self.k.equal(proof, yes, d)? {
            return Ok(None);
        }
        let Node::Natural(Nat::Small(n)) = *self.k.get(n) else {
            return Ok(None);
        };
        Ok(u32::try_from(n).ok().and_then(char::from_u32))
    }

    // Fin.First has one field, Fin.Next also supplies the preceding
    // position. In a C string the first position denotes byte one.
    fn octet(&mut self, mut pos: Id, first: u8, d: usize) -> Result<Option<u8>> {
        for byte in first..=u8::MAX {
            self.k.step(d)?;
            let Some((_, fields)) = self.k.select_arm(pos, d)? else {
                return Ok(None);
            };
            match fields.as_slice() {
                [_] => return Ok(Some(byte)),
                &[_, previous] => pos = previous,
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    // List.Cons and CString.More each supply one element and a tail.
    fn sequence(
        &mut self,
        mut xs: Id,
        role: wire::ProfileFamily,
        d: usize,
    ) -> Result<Option<Term>> {
        use wire::ProfileFamily::{CString, Text};
        let mut string = String::new();
        let mut bytes = Vec::new();
        loop {
            self.k.step(d)?;
            let Some((_, fields)) = self.k.select_arm(xs, d)? else {
                return Ok(None);
            };
            if fields.is_empty() {
                break;
            }
            let &[head, tail] = fields.as_slice() else {
                return Ok(None);
            };
            if matches!(role, Text) {
                let Some(ch) = self.scalar(head, d)? else {
                    return Ok(None);
                };
                string.push(ch);
            } else {
                let first = u8::from(matches!(role, CString));
                let Some(b) = self.octet(head, first, d)? else {
                    return Ok(None);
                };
                bytes.push(b);
            }
            xs = tail;
        }
        self.string(match role {
            Text => Literal::Text(string),
            CString => {
                bytes.push(0);
                Literal::CString(bytes.into())
            }
            _ => Literal::Bytes(bytes.into()),
        })
        .map(Some)
    }
}
