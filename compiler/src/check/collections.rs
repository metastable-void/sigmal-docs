// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

fn standard_scope() -> Env {
    let mut scope = Env::default();
    scope.names.insert(
        "Nat".into(),
        Item {
            value: NAT,
            ty: TYPE,
        },
    );
    scope
}

impl Checker<'_> {
    // Both string types use the same Fin as the collection algorithms.
    pub(super) fn byte_profile(&mut self) -> Result<&ByteProfile> {
        if self.sequences.is_none() {
            self.sequences = Some(self.check_sequences().map_err(numeral::profile_error)?);
        }
        self.kernel.byte_profile()
    }

    fn check_sequences(&mut self) -> Result<Item> {
        let source = parser::parse(include_str!(
            "../../../book/src/examples/sequence-types.sigmal"
        ))?;
        let types = self.term(&source, &mut standard_scope(), None, 0)?;
        let string = self.field(types, &"ByteString".into())?;
        let wrap = self.field(string, &"Wrap".into())?;
        let fin = self.field(types, &"Fin".into())?;
        let first = self.field(fin, &"First".into())?;
        let next = self.field(fin, &"Next".into())?;
        let list = self.field(types, &"List".into())?;
        let c = self.field(types, &"CString".into())?;
        let end = self.field(c, &"End".into())?;
        let more = self.field(c, &"More".into())?;
        // Checking End alone cannot detect a wrong bound on More.
        let bound = self.kernel.natural(Nat::Small(255))?;
        let index = self.kernel.apply(fin.value, bound, 0)?;
        let signature = self.kernel.arrows(&[index, c.value], c.value)?;
        if !self.kernel.equal(end.ty, c.value, 0)? || !self.kernel.equal(more.ty, signature, 0)? {
            return Err(Diagnostic::new(0..0, "invalid CString constructors"));
        }
        let n = self.kernel.natural(Nat::Small(256))?;
        let octet = self.kernel.apply(fin.value, n, 0)?;
        let cells = Item {
            value: self.kernel.apply(list.value, octet, 0)?,
            ty: TYPE,
        };
        let nil = self.field(cells, &"Nil".into())?;
        let cons = self.field(cells, &"Cons".into())?;
        self.kernel.bytes = Some(ByteProfile {
            byte_string: string.value,
            c_string: c.value,
            end: end.value,
            more: more.value,
            wrap: wrap.value,
            nil: nil.value,
            cons: cons.value,
            first: first.value,
            next: next.value,
            cache: Default::default(),
        });
        Ok(types)
    }

    pub(super) fn collections(&mut self, fields: &mut Vec<(Symbol, Item)>) -> Result<()> {
        let types = self.sequences.expect("prelude loaded");
        let mut exports = standard_scope();
        for key in ["Fin", "List", "ByteString"].map(Symbol::from) {
            bind_field(&mut exports, &key, self.field(types, &key)?);
        }
        for source in [
            include_str!("../../../book/src/examples/vector-lookup.sigmal"),
            include_str!("../../../book/src/examples/list.sigmal"),
            include_str!("../../../book/src/examples/byte-string.sigmal"),
        ] {
            let source = parser::parse(source)?;
            let collection = self.term(&source, &mut exports, None, 0)?;
            let Node::Row(row) = self.kernel.get(collection.ty).clone() else {
                return Err(Diagnostic::new(0..0, "expected collection exports"));
            };
            for field in row {
                let item = self.field(collection, &field.name)?;
                bind_field(&mut exports, &field.name, item);
                fields.push((field.name, item));
            }
        }
        let vector = exports.names[&Symbol::from("Vec")];
        let bytes = exports.names[&Symbol::from("bytes")];
        let length = self.field(bytes, &"length".into())?;
        let convert = self.field(bytes, &"toVec".into())?;
        let nil = self.field(vector, &"Nil".into())?;
        let cons = self.field(vector, &"Cons".into())?;
        let nil = self.kernel.apply(nil.value, U8, 0)?;
        let cons = self.kernel.apply(cons.value, U8, 0)?;
        let family = self.kernel.apply(vector.value, U8, 0)?;
        let string = self.kernel.byte_profile()?.byte_string;
        if !matches!(self.kernel.get(length.ty),
            Node::Pi { domain, result: NAT, .. } if *domain == string)
        {
            return Err(Diagnostic::new(0..0, "invalid bytes.length signature"));
        }
        let Node::Pi {
            var,
            domain,
            result,
        } = *self.kernel.get(convert.ty)
        else {
            return Err(Diagnostic::new(0..0, "expected bytes.toVec function"));
        };
        let n = self.kernel.apply(length.value, var, 0)?;
        let expected = self.kernel.apply(family, n, 0)?;
        if !self.kernel.equal(domain, string, 0)? || !self.kernel.equal(result, expected, 0)? {
            return Err(Diagnostic::new(0..0, "invalid bytes.toVec signature"));
        }
        self.byte_vector = Some(ByteVector {
            family,
            length: length.value,
            convert: convert.value,
            nil,
            cons,
        });
        Ok(())
    }
}

// Recognize the two checked closures by identity. Compute the type and value
// together so checking the vector index does not expand the literal again.
#[derive(Clone, Copy)]
pub(super) struct ByteVector {
    family: Id,
    length: Id,
    convert: Id,
    nil: Id,
    cons: Id,
}

impl ByteVector {
    pub(super) fn evaluate(
        self,
        k: &mut Kernel,
        f: Id,
        arg: Id,
        len: usize,
    ) -> Result<Option<Item>> {
        if f != self.length && f != self.convert {
            return Ok(None);
        }
        k.step(0)?;
        let n = k.natural(Nat::Small(len as u128))?;
        if f == self.length {
            return Ok(Some(Item { value: n, ty: NAT }));
        }
        k.spend(len)?;
        let mut value = self.nil;
        for i in 0..len {
            let tail_len = k.natural(Nat::Small(i as u128))?;
            let byte = k.byte_at(arg, len - 1 - i);
            let word = k.put(Node::Word(U8, byte.into()))?;
            value = k.specialize(self.cons, &[tail_len, word, value], 0)?;
        }
        Ok(Some(Item {
            value,
            ty: k.apply(self.family, n, 0)?,
        }))
    }
}
