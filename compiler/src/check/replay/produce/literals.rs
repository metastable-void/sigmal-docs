// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Express closed values with form 19 or an ordinary checked application.
use super::*;

fn literal(tag: u64, payload: Term) -> Term {
    Array(vec![Uint(19), Array(vec![Uint(tag)]), payload])
}

impl Writer<'_> {
    pub(super) fn string(&mut self, value: Literal) -> Result<Term> {
        let (tag, size, payload) = match value {
            Literal::Text(s) => (4, s.len(), Text(s)),
            Literal::Bytes(b) => (5, b.len(), Bytes(b)),
            Literal::CString(b) => (6, b.len(), Bytes(b)),
        };
        self.k.spend(size)?;
        Ok(literal(tag, payload))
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
        let mut count = 1;
        let base = loop {
            self.k.step(d)?;
            if let Node::Position { bound, index } = *self.k.get(tail) {
                let (Node::Natural(n), Node::Natural(i)) = (self.k.get(bound), self.k.get(index))
                else {
                    return Err(unavailable());
                };
                let n = n.clone();
                let steps = i
                    .as_u128()
                    .and_then(|i| usize::try_from(i).ok())
                    .ok_or_else(|| Diagnostic::limit("checking step limit exceeded"))?;
                // Replay needs at least one step for every Next.
                self.k.spend(steps)?;
                count += steps;
                break n.remove(self.k, steps + 1)?;
            }
            let Some((_, fields)) = self.k.select_arm(tail, d)? else {
                return Ok(None);
            };
            match *fields.as_slice() {
                [n] => match self.k.get(n) {
                    Node::Natural(n) => break n.clone(),
                    _ => return Ok(None),
                },
                [_, prev] => {
                    count += 1;
                    tail = prev;
                }
                _ => return Ok(None),
            }
        };
        // Short positions need fewer bytes as ordinary constructors.
        if count < 16 {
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
        for n in [base, Nat::Small(count as u128)] {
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
                Literal::CString(bytes)
            }
            _ => Literal::Bytes(bytes),
        })
        .map(Some)
    }
}
