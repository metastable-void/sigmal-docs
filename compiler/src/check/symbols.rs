// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use alloc::boxed::Box;

impl KeyAdapters {
    pub(super) fn functions(self) -> [(&'static str, Item); 3] {
        [
            ("TextSym", self.text),
            ("NatSym", self.number),
            ("BytesSym", self.bytes),
        ]
    }
}

impl Checker<'_> {
    pub(super) fn load_symbols(&mut self) -> Result<()> {
        let profile = self.check_symbols().map_err(numeral::profile_error)?;
        self.kernel.symbols = Some(Box::new(profile));
        Ok(())
    }

    // An abstract type and one parameter per site let later units
    // introduce sites without changing an earlier constructor table.
    fn check_symbols(&mut self) -> Result<SymbolProfile> {
        let site = self.kernel.put(Node::Parameter(TYPE))?;
        let mut scope = Env::default();
        scope.names.insert(
            "Site".into(),
            Item {
                value: site,
                ty: TYPE,
            },
        );
        let source = parser::parse(include_str!(
            "../../../book/src/examples/symbol-profile.sigmal"
        ))?;
        let declarations = self.term(&source, &mut scope, None, 0)?;
        let count = self.field(declarations, &"Count".into())?.value;
        let codes = self.field(declarations, &"Codes".into())?.value;
        let sym = self.field(declarations, &"Sym".into())?.value;
        let k = &mut self.kernel;
        for (family, size) in [(count, 2), (codes, 2), (sym, 4)] {
            let def = k.family(family)?;
            if def.constructors.len() != size || !k.equal(def.head_type, TYPE, 0)? {
                return Err(Diagnostic::new(0..0, "invalid symbol family"));
            }
        }
        // The literal encoder applies these constructors directly. Check
        // each domain before caching a constructor for that use.
        let mut constructor = |family, key: &str, args: &[Id]| -> Result<Item> {
            let i = k.family(family)?.index(&key.into())?;
            let item = k.constructor(family, i, &[])?;
            let expected = k.arrows(args, family)?;
            if !k.equal(item.ty, expected, 0)? {
                return Err(Diagnostic::new(0..0, "invalid symbol constructor"));
            }
            Ok(item)
        };
        constructor(count, "S", &[count])?;
        Ok(SymbolProfile {
            site,
            sym,
            count,
            codes,
            text: constructor(sym, "T", &[codes])?,
            number: constructor(sym, "N", &[count])?,
            bytes: constructor(sym, "B", &[codes])?,
            local: constructor(sym, "L", &[site])?.value,
            empty: constructor(codes, "E", &[])?.value,
            cons: constructor(codes, "C", &[count, codes])?.value,
            zero: constructor(count, "Z", &[])?.value,
            successor: k.family(count)?.index(&"S".into())?,
            adapters: None,
        })
    }

    // A replay can request a symbol constructor before any unit opens the prelude.
    pub(super) fn symbol_adapters(&mut self) -> Result<KeyAdapters> {
        if let Some(functions) = self.kernel.key_profile()?.adapters {
            return Ok(functions);
        }
        self.check_adapters().map_err(numeral::profile_error)
    }

    fn check_adapters(&mut self) -> Result<KeyAdapters> {
        let sequences = self.sequence_profile()?.types;
        let mut scope = Env::default();
        let p = self.kernel.key_profile()?;
        for (key, value) in [
            ("Nat", NAT),
            ("Sym", p.sym),
            ("Count", p.count),
            ("Codes", p.codes),
        ] {
            scope.names.insert(key.into(), Item { value, ty: TYPE });
        }
        for (key, item) in [("number", p.number), ("text", p.text), ("bytes", p.bytes)] {
            scope.names.insert(key.into(), item);
        }
        for key in ["List", "Scalar", "Fin", "Text", "ByteString"].map(Symbol::from) {
            bind_field(&mut scope, &key, self.field(sequences, &key)?);
        }
        let source = parser::parse(include_str!(
            "../../../book/src/examples/symbol-adapters.sigmal"
        ))?;
        let adapters = self.term(&source, &mut scope, None, 0)?;
        let text = self.field(adapters, &"TextSym".into())?;
        let number = self.field(adapters, &"NatSym".into())?;
        let bytes = self.field(adapters, &"BytesSym".into())?;
        let lower = self.field(adapters, &"lower".into())?;
        let raise = self.field(adapters, &"raise".into())?;
        let p = self.kernel.key_profile()?;
        let functions = KeyAdapters {
            text,
            number,
            bytes,
            lower_step: self.kernel.counter_step(lower.value, NAT)?,
            raise_step: self.kernel.counter_step(raise.value, p.count)?,
            raise: raise.value,
        };
        self.kernel.symbols.as_mut().unwrap().adapters = Some(functions);
        Ok(functions)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compare(k: &mut Kernel, f: Item, input: Id, expected: Symbol) -> Result<()> {
        let fast = k.apply(f.value, input, 0)?;
        let adapters = k.symbols.as_mut().unwrap().adapters.take();
        let ordinary = k.apply(f.value, input, 0)?;
        k.symbols.as_mut().unwrap().adapters = adapters;
        assert!(k.equal(fast, ordinary, 0)?, "{expected:?}");
        assert_eq!(k.symbol(ordinary)?, Some(expected));
        Ok(())
    }

    #[test]
    fn replay_and_source_share_the_same_symbol_functions() -> Result<()> {
        let compiler = Compiler::new();
        let mut k = Kernel::new(compiler.limits)?;
        let ops = Checker::new(&compiler, &mut k).symbol_adapters()?;
        assert!(k.int.is_none() && k.rat.is_none());
        let mut checker = Checker::new(&compiler, &mut k);
        let fields = checker.foundation()?;
        for (name, expected) in ops.functions() {
            let item = fields
                .iter()
                .find(|(key, _)| *key == name.into())
                .unwrap()
                .1;
            assert_eq!(expected.value, item.value);
        }
        Ok(())
    }

    #[test]
    fn encoders_agree_with_the_checked_recursions() -> Result<()> {
        let compiler = Compiler::new();
        let mut k = Kernel::new(compiler.limits)?;
        Checker::new(&compiler, &mut k).foundation()?;
        let ops = k.key_profile()?.adapters.unwrap();
        for n in [0, 1, 2, 41, 255] {
            let input = k.natural(Nat::Small(n))?;
            compare(&mut k, ops.number, input, Symbol::Nat(Nat::Small(n)))?;
            let count = k.count(Nat::Small(n))?;
            let fast = k.apply(ops.raise, count, 0)?;
            k.symbols.as_mut().unwrap().adapters = None;
            let ordinary = k.apply(ops.raise, count, 0)?;
            k.symbols.as_mut().unwrap().adapters = Some(ops);
            assert!(k.equal(fast, ordinary, 0)? && k.equal(input, ordinary, 0)?);
        }
        for s in ["", "A\0B", "é", "e\u{301}"] {
            let input = k.put(Node::Literal(Literal::Text(s.into())))?;
            compare(&mut k, ops.text, input, Symbol::Text(s.into()))?;
            let key = k.text_key(s)?;
            let adapted = k.apply(ops.text.value, input, 0)?;
            assert!(k.equal(key, adapted, 0)?);
        }
        for s in [&[][..], &[0], &[0xff, 0, 0x80, 1]] {
            let input = k.put(Node::Literal(Literal::Bytes(s.to_vec().into())))?;
            compare(&mut k, ops.bytes, input, Symbol::Bytes(s.into()))?;
        }
        Ok(())
    }
}
