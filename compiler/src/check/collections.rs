// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

fn standard_scope() -> Env {
    let mut scope = Env::default();
    for (name, value) in [("Nat", NAT), ("Bool", BOOL)] {
        scope.names.insert(name.into(), Item { value, ty: TYPE });
    }
    scope
}

impl Checker<'_> {
    pub(super) fn bit_operations(&mut self, core: Item) -> Result<Item> {
        let mut scope = standard_scope();
        for key in ["Fin", "Int", "Result", "Unit", "unit"].map(Symbol::from) {
            bind_field(&mut scope, &key, self.field(core, &key)?);
        }
        let source = parser::parse(include_str!("../../../book/src/examples/low-bits.sigmal"))?;
        let ops = self.term(&source, &mut scope, None, 0)?;
        let twice = self.field(ops, &"twice".into())?;
        let value = self.field(ops, &"value".into())?;
        let residue = self.field(ops, &"residue".into())?;
        let int = self.field(core, &"Int".into())?;
        let fin = self.field(core, &"Fin".into())?;
        self.kernel.register_bits(
            twice.value,
            value.value,
            residue.value,
            int.value,
            fin.value,
        )?;
        let to_byte = self
            .byte_vector
            .expect("standard collections loaded")
            .to_byte;
        scope.names.insert("toU8".into(), to_byte);
        scope.names.insert("implementation".into(), ops);
        let source = parser::parse(include_str!(
            "../../../book/src/examples/bit-operations.sigmal"
        ))?;
        self.term(&source, &mut scope, None, 0)
    }

    // Text and byte strings use the same List as the collection algorithms.
    pub(super) fn sequence_profile(&mut self) -> Result<&SequenceProfile> {
        if self.kernel.sequences.is_none() {
            self.check_sequences().map_err(numeral::profile_error)?;
        }
        self.kernel.sequence_profile()
    }

    fn check_sequences(&mut self) -> Result<()> {
        let source = parser::parse(include_str!(
            "../../../book/src/examples/sequence-types.sigmal"
        ))?;
        let mut scope = standard_scope();
        let lib = self.coverage_library()?;
        scope
            .names
            .insert("distance".into(), self.field(lib, &"distance".into())?);
        let types = self.term(&source, &mut scope, None, 0)?;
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
        let text = self.field(types, &"Text".into())?;
        let text_wrap = self.field(text, &"Wrap".into())?;
        let scalar = self.field(types, &"Scalar".into())?;
        let make = self.field(scalar, &"Make".into())?;
        let holds = self.field(types, &"Holds".into())?;
        let yes = self.field(holds, &"Yes".into())?;
        let scalars = Item {
            value: self.kernel.apply(list.value, scalar.value, 0)?,
            ty: TYPE,
        };
        let text_nil = self.field(scalars, &"Nil".into())?;
        let text_cons = self.field(scalars, &"Cons".into())?;
        self.kernel.sequences = Some(SequenceProfile {
            types,
            fin,
            list,
            scalar,
            holds,
            text: text.value,
            text_wrap: text_wrap.value,
            text_nil: text_nil.value,
            text_cons: text_cons.value,
            make: make.value,
            yes: yes.value,
            byte_string: string.value,
            c_string: c.value,
            end: end.value,
            more: more.value,
            wrap: wrap.value,
            byte_words: None,
            nil: nil.value,
            cons: cons.value,
            first: first.value,
            next: next.value,
            cache: Default::default(),
        });
        Ok(())
    }

    pub(super) fn collections(&mut self, fields: &mut Vec<(Symbol, Item)>) -> Result<()> {
        let types = self.kernel.sequence_profile()?.types;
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
                // Only the bit operations publish the single-octet adapter.
                if field.name != Symbol::from("toU8") {
                    fields.push((field.name, item));
                }
            }
        }
        for key in ["Scalar", "Holds", "validScalar"].map(Symbol::from) {
            fields.push((key.clone(), self.field(types, &key)?));
        }
        // Neither accelerated operation may discharge its own equations.
        if self.kernel.indices.is_some() {
            return Err(Diagnostic::new(0..0, "index operations already registered"));
        }
        let equations = parser::parse(include_str!("index.sigmal"))?;
        let index = self.term(&equations, &mut exports, None, 0)?;
        let vector = exports.names[&Symbol::from("Vec")];
        let cons = self.field(vector, &"Cons".into())?;
        self.kernel.indices = Some(IndexProfile {
            vector,
            cons: cons.value,
            lookup: exports.names[&Symbol::from("lookup")],
            option: exports.names[&Symbol::from("Option")],
            result: exports.names[&Symbol::from("Result")],
            error: exports.names[&Symbol::from("BoundsError")],
            check: exports.names[&Symbol::from("checkIndex")],
            hit: self.field(index, &"hit".into())?.value,
            miss: self.field(index, &"miss".into())?.value,
            advance: self.field(index, &"advance".into())?.value,
        });
        let bytes = exports.names[&Symbol::from("bytes")];
        let length = self.field(bytes, &"length".into())?;
        let convert = self.field(bytes, &"toVec".into())?;
        let to_list = self.field(bytes, &"toList".into())?;
        let nil = self.field(vector, &"Nil".into())?;
        let nil = self.kernel.apply(nil.value, U8, 0)?;
        let cons = self.kernel.apply(cons.value, U8, 0)?;
        let family = self.kernel.apply(vector.value, U8, 0)?;
        let string = self.kernel.sequence_profile()?.byte_string;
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
        let list = self.kernel.sequence_profile()?.list.value;
        let list_u8 = self.kernel.apply(list, U8, 0)?;
        let list = exports.names[&Symbol::from("List")];
        let list_nil = self.field(list, &"Nil".into())?;
        let list_cons = self.field(list, &"Cons".into())?;
        let list_nil = self.kernel.apply(list_nil.value, U8, 0)?;
        let list_cons = self.kernel.apply(list_cons.value, U8, 0)?;
        let Node::Pi { domain, result, .. } = *self.kernel.get(to_list.ty) else {
            return Err(Diagnostic::new(0..0, "invalid bytes.toList signature"));
        };
        if !self.kernel.equal(domain, string, 0)? || !self.kernel.equal(result, list_u8, 0)? {
            return Err(Diagnostic::new(0..0, "invalid bytes.toList signature"));
        }
        self.kernel
            .sequences
            .as_mut()
            .expect("loaded sequences")
            .byte_words = Some(to_list.value);
        self.byte_vector = Some(ByteVector {
            family,
            to_byte: exports.names[&Symbol::from("toU8")],
            length: length.value,
            convert: convert.value,
            nil,
            cons,
            to_list: to_list.value,
            list_u8,
            list_nil,
            list_cons,
        });
        Ok(())
    }
}

// Recognize the two checked closures by identity. Compute the type and value
// together so checking the vector index does not expand the literal again.
#[derive(Clone, Copy)]
pub(super) struct ByteVector {
    family: Id,
    to_byte: Item,
    length: Id,
    convert: Id,
    nil: Id,
    cons: Id,
    to_list: Id,
    list_u8: Id,
    list_nil: Id,
    list_cons: Id,
}

impl ByteVector {
    pub(super) fn evaluate(
        self,
        k: &mut Kernel,
        f: Id,
        arg: Id,
        len: usize,
    ) -> Result<Option<Item>> {
        if f != self.length && f != self.convert && f != self.to_list {
            return Ok(None);
        }
        k.step(0)?;
        let n = k.natural(Nat::Small(len as u128))?;
        if f == self.length {
            return Ok(Some(Item { value: n, ty: NAT }));
        }
        k.spend(len)?;
        let stored = match k.get(arg) {
            Node::Literal(Literal::StoredBytes(bytes)) => Some(bytes.clone()),
            _ => None,
        };
        let arg = if let Some(bytes) = stored {
            let resident = bytes.materialize(k.available_nodes())?;
            k.put(Node::Literal(Literal::Bytes(resident.into())))?
        } else {
            arg
        };
        if f == self.to_list {
            // DECISION(2026-12-28): Build the checked literal conversion with ordinary word constructors. Why: repeating its Fin fold for each byte exceeds the checking budget. Rejected: a new kernel value (it would change conversion behavior).
            let mut value = self.list_nil;
            for i in (0..len).rev() {
                let byte = k.byte_at(arg, i)?;
                let word = k.put(Node::Word(U8, byte.into()))?;
                value = k.specialize(self.list_cons, &[word, value], 0)?;
            }
            return Ok(Some(Item {
                value,
                ty: self.list_u8,
            }));
        }
        let mut value = self.nil;
        for i in 0..len {
            let tail_len = k.natural(Nat::Small(i as u128))?;
            let byte = k.byte_at(arg, len - 1 - i)?;
            let word = k.put(Node::Word(U8, byte.into()))?;
            value = k.specialize(self.cons, &[tail_len, word, value], 0)?;
        }
        Ok(Some(Item {
            value,
            ty: k.apply(self.family, n, 0)?,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_distance_agrees_with_ordinary_recursion() -> Result<()> {
        let compiler = Compiler::new();
        let mut k = Kernel::new(compiler.limits)?;
        let mut checker = Checker::new(&compiler, &mut k);
        let types = checker.coverage_library()?;
        let distance = checker.field(types, &"distance".into())?.value;
        for limit in [0, 1, 7, 0xd800, 0xe000, 0x110000] {
            let start = k.natural(Nat::Small(limit))?;
            let f = k.apply(distance, start, 0)?;
            for n in 0..=10 {
                let count = k.natural(Nat::Small(n))?;
                let fast = k.apply(f, count, 0)?;
                let step = k.distance_step.take();
                let ordinary = k.apply(f, count, 0)?;
                k.distance_step = step;
                assert!(k.equal(fast, ordinary, 0)?, "limit {limit}, count {n}");
            }
        }
        Ok(())
    }
}
