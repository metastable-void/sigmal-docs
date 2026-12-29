// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Replay the compact machine representation against ordinary declarations.
use super::*;
use alloc::{boxed::Box, vec};

const SOURCE: &str = include_str!("../../../../book/src/examples/machine-carriers.sigmal");
type Carriers = BTreeMap<Id, Item>;

// Share the private checked definitions across evidence units in one request.
#[derive(Default)]
pub(in crate::check) struct ScalarProfile {
    carriers: Option<Carriers>,
    conversions: Option<BTreeMap<&'static str, Item>>,
    words: Option<Item>,
}

fn width(id: Id) -> Option<u32> {
    match id {
        FLOAT32 => Some(32),
        FLOAT64 => Some(64),
        _ => word_type(id).map(|word| word.bits),
    }
}

fn environment() -> Env {
    let mut env = Env::default();
    env.names.insert(
        "Bool".into(),
        Item {
            value: BOOL,
            ty: TYPE,
        },
    );
    env
}

fn check_carriers(kernel: &mut Kernel, source: &str) -> Result<Carriers> {
    let private = Compiler::new();
    let mut checker = Checker::new(&private, kernel);
    let source = parser::parse(source)?;
    let exports = checker.term(&source, &mut environment(), None, 0)?;
    let mut carriers = Carriers::new();
    let mut bits = BOOL;
    for n in [2, 4, 8, 16, 32, 64] {
        let k = &mut *checker.kernel;
        let lo = Field {
            name: "lo".into(),
            var: k.put(Node::Var)?,
            ty: bits,
        };
        let hi = Field {
            name: "hi".into(),
            var: k.put(Node::Var)?,
            ty: bits,
        };
        bits = k.put(Node::Row(vec![lo, hi]))?;
        if n < 8 {
            continue;
        }
        let self_var = k.put(Node::Var)?;
        let pack = k.arrows(&[bits], self_var)?;
        let expected = k.put(Node::Family(Box::new(FamilyDef {
            expansion: None,
            head_type: TYPE,
            self_var,
            parameters: 0,
            constructors: vec![("Pack".into(), pack)],
            local_order: Box::default(),
        })))?;
        for role in wire::ProfileFamily::ALL {
            let Some(Item { value: id, .. }) = role.loaded(checker.kernel) else {
                continue;
            };
            if width(id) == Some(n) {
                let item = checker.field(exports, &role.name().into())?;
                checker.check_base_family(expected, &source, role.name(), item)?;
                carriers.insert(id, item);
            }
        }
    }
    Ok(carriers)
}

fn check_functions(checker: &mut Checker<'_>, carriers: &Carriers, source: &str) -> Result<Item> {
    let source = parser::parse(source)?;
    let mut env = environment();
    // Reuse the checked brands, including when a proof has no scalar family slots.
    for role in wire::ProfileFamily::ALL {
        if let Some(item) = role
            .loaded(checker.kernel)
            .and_then(|i| carriers.get(&i.value))
        {
            env.names.insert(role.name().into(), *item);
        }
    }
    env.names.insert(
        "Nat".into(),
        Item {
            value: NAT,
            ty: TYPE,
        },
    );
    checker.term(&source, &mut env, None, 0)
}

fn check_conversions(
    kernel: &mut Kernel,
    carriers: &Carriers,
) -> Result<BTreeMap<&'static str, Item>> {
    let private = Compiler::new();
    let mut checker = Checker::new(&private, kernel);
    let exports = check_functions(
        &mut checker,
        carriers,
        include_str!("../../../../book/src/examples/machine-casts.sigmal"),
    )?;
    let mut functions = BTreeMap::new();
    for (name, from, to) in casts(checker.kernel) {
        let f = checker.field(exports, &name.into())?;
        let ty = checker
            .kernel
            .arrows(&[carriers[&from].value], carriers[&to].value)?;
        if !checker.kernel.equal(f.ty, ty, 0)? {
            return Err(Diagnostic::new(
                0..0,
                format!("invalid standard {name} conversion"),
            ));
        }
        functions.insert(name, f);
    }
    Ok(functions)
}

// The first leaf is bit zero. Recursion depth is at most six.
fn unpack(checker: &mut Checker<'_>, width: u32, bits: u64) -> Result<Item> {
    if width == 1 {
        return checker
            .kernel
            .constructor(BOOL, bool_index(bits & 1 != 0), &[]);
    }
    let half = width / 2;
    let lo = unpack(checker, half, bits)?;
    let hi = unpack(checker, half, bits >> half)?;
    checker.record(vec![("lo".into(), lo), ("hi".into(), hi)])
}

fn packed(checker: &mut Checker<'_>, carrier: Item, id: Id, bits: u64) -> Result<Item> {
    let pack = checker.field(carrier, &"Pack".into())?;
    let payload = unpack(checker, width(id).ok_or_else(invalid)?, bits)?;
    checker.apply_checked(pack, payload)
}

impl Replay<'_, '_> {
    pub(super) fn scalar_type(&mut self, id: Id) -> Result<Item> {
        self.uses_scalars = true;
        let cache = &mut self.checker.scalars;
        if cache.carriers.is_none() {
            cache.carriers =
                Some(check_carriers(self.checker.kernel, SOURCE).map_err(numeral::profile_error)?);
        }
        let expanded = cache
            .carriers
            .as_ref()
            .and_then(|c| c.get(&id))
            .ok_or_else(invalid)?;
        Ok(if self.expand {
            *expanded
        } else {
            Item {
                value: id,
                ty: TYPE,
            }
        })
    }

    pub(super) fn profile_function(&mut self, name: &str) -> Result<Item> {
        if let Some((kind, role)) = wire::word_operation(name) {
            let input = role.loaded(self.checker.kernel).ok_or_else(invalid)?.value;
            let op = WordOp { kind, input };
            let word = self.scalar_type(input)?.value;
            let result = if op.result() == BOOL { BOOL } else { word };
            let ty = self.checker.kernel.arrows(&[word, word], result)?;
            if !self.expand {
                let value = self.checker.kernel.put(Node::Builtin(op))?;
                return Ok(Item { value, ty });
            }
            let cache = &mut self.checker.scalars;
            let exports = match cache.words {
                Some(exports) => exports,
                None => {
                    let private = Compiler::new();
                    let mut checker = Checker::new(&private, self.checker.kernel);
                    let exports = check_functions(
                        &mut checker,
                        cache.carriers.as_ref().ok_or_else(invalid)?,
                        include_str!("../../../../book/src/examples/machine-words.sigmal"),
                    )
                    .map_err(numeral::profile_error)?;
                    cache.words = Some(exports);
                    exports
                }
            };
            let ops = self
                .checker
                .field(exports, &Symbol::Text(format!("{}Ops", role.name())))?;
            let f = self.checker.field(ops, &kind.field().into())?;
            if !self.checker.kernel.equal(f.ty, ty, 0)? {
                return Err(Diagnostic::new(
                    0..0,
                    format!("invalid standard {name} operation"),
                ));
            }
            return Ok(f);
        }
        if !self.expand {
            let (_, from, to) = casts(self.checker.kernel)
                .into_iter()
                .find(|&(n, _, _)| n == name)
                .ok_or_else(invalid)?;
            self.scalar_type(from)?;
            return cast(self.checker.kernel, from, to);
        }
        let cache = &mut self.checker.scalars;
        if cache.conversions.is_none() {
            let carriers = cache.carriers.as_ref().ok_or_else(invalid)?;
            cache.conversions = Some(
                check_conversions(self.checker.kernel, carriers).map_err(numeral::profile_error)?,
            );
        }
        cache
            .conversions
            .as_ref()
            .and_then(|c| c.get(name))
            .copied()
            .ok_or_else(invalid)
    }

    // The scope checker has already checked the payload, including its
    // sign, canonical magnitude and byte length, even in dead definitions.
    pub(super) fn scalar_literal(&mut self, carrier: &[Term], payload: &Term) -> Result<Item> {
        let (node, id, bits) = match (carrier, payload) {
            ([Uint(3), Uint(n), Uint(signed)], payload) => {
                let word = wire::ProfileFamily::ALL
                    .into_iter()
                    .filter_map(|r| word_type(r.loaded(self.checker.kernel)?.value))
                    .find(|w| u64::from(w.bits) == *n && u64::from(w.signed) == *signed)
                    .ok_or_else(invalid)?;
                let bits = if word.signed {
                    match list(payload)? {
                        [Uint(0), Uint(x)] if *x <= word.literal_max() => *x,
                        [Uint(1), Uint(x)] if *x <= word.literal_max() => word.mask() ^ x,
                        _ => return Err(invalid()),
                    }
                } else if let Uint(x) = payload
                    && *x <= word.mask()
                {
                    *x
                } else {
                    return Err(invalid());
                };
                (Node::Word(word.id, bits), word.id, bits)
            }
            ([Uint(7), Uint(32)], Bytes(b)) => {
                let bits = u32::from_be_bytes(b.as_slice().try_into().map_err(|_| invalid())?);
                (Node::Float32(bits), FLOAT32, bits.into())
            }
            ([Uint(7), Uint(64)], Bytes(b)) => {
                let bits = u64::from_be_bytes(b.as_slice().try_into().map_err(|_| invalid())?);
                (Node::Float64(bits), FLOAT64, bits)
            }
            _ => return Err(invalid()),
        };
        let carrier = self.scalar_type(id)?;
        if self.expand {
            packed(self.checker, carrier, id, bits)
        } else {
            Ok(Item {
                value: self.checker.kernel.put(node)?,
                ty: id,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_site_width_and_constructor_are_part_of_each_role() -> Result<()> {
        for changed in [
            SOURCE.replace("Float32 = Float32;", "Float32 = U32;"),
            SOURCE.replace("bits : Bits8", "bits : Bits16"),
            SOURCE.replace("Pack(bits", "Make(bits"),
            SOURCE.replace("U8 = #@{}", "U8 = #"),
        ] {
            let mut k = Kernel::new(crate::Limits::default())?;
            let e = check_carriers(&mut k, &changed).unwrap_err();
            assert!(e.message.contains("invalid standard"), "{e}");
        }
        Ok(())
    }

    #[test]
    fn compact_conversions_agree_with_the_checked_definitions() -> Result<()> {
        let c = Compiler::new();
        let mut kernel = Kernel::new(c.limits)?;
        let carriers = check_carriers(&mut kernel, SOURCE)?;
        let functions = check_conversions(&mut kernel, &carriers)?;
        let mut pairs = alloc::collections::BTreeSet::new();
        for (name, from, to) in casts(&kernel) {
            assert!(pairs.insert((from, to)), "ambiguous conversion {name}");
            let sign = 1u64 << (width(from).unwrap() - 1);
            let mask = sign | (sign - 1);
            let mut k = kernel.clone();
            let f = cast(&mut k, from, to)?;
            let mut checker = Checker::new(&c, &mut k);
            for bits in [0, 1, sign - 1, sign, mask, 0xfff8_0042_7fa0_0001 & mask] {
                let arg = match from {
                    FLOAT32 => Node::Float32(bits as u32),
                    FLOAT64 => Node::Float64(bits),
                    _ => Node::Word(from, bits),
                };
                let k = &mut *checker.kernel;
                let x = k.put(arg)?;
                let y = k.apply(f.value, x, 0)?;
                let expected = match *k.get(y) {
                    Node::Float32(n) => u64::from(n),
                    Node::Float64(n) | Node::Word(_, n) => n,
                    _ => panic!("unreduced {name}"),
                };
                let input = packed(&mut checker, carriers[&from], from, bits)?;
                let actual = checker.apply_checked(functions[name], input)?;
                let output = packed(&mut checker, carriers[&to], to, expected)?;
                assert!(
                    checker.kernel.equal(actual.value, output.value, 0)?,
                    "{name} {bits:x}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn a_compact_match_cannot_hide_a_bad_checked_signature() -> Result<()> {
        let c = Compiler::new();
        let bytes = c.check(b".machine.wrapAdd")?.into_proof_package()?;
        let mut k = Kernel::new(c.limits)?;
        let mut checker = Checker::new(&c, &mut k);
        let wanted = checker.kernel.arrows(&[U32, U32], U32)?;
        Replay::new(&mut checker).package(&bytes, Some(wanted), None)?;

        // A cached implementation of the right name with a different type.
        checker.scalars.words = Some(checker.entry(
            super::super::Entry::Bytes(b"&{ U32Ops = &{ wrapAdd = 0; }; }".as_slice().into()),
            None,
        )?);
        let error = Replay::new(&mut checker)
            .package(&bytes, Some(wanted), None)
            .unwrap_err();
        assert_eq!(error.message, "invalid standard wrapAdd operation");
        Ok(())
    }

    #[test]
    fn word_operations_agree_with_the_checked_definitions() -> Result<()> {
        let c = Compiler::new();
        let mut kernel = Kernel::new(c.limits)?;
        let mut checker = Checker::new(&c, &mut kernel);
        let mut reader = Replay::new(&mut checker);
        reader.expand = true;
        let mut names: alloc::collections::BTreeSet<_> = casts(reader.checker.kernel)
            .map(|(name, _, _)| String::from(name))
            .into_iter()
            .collect();
        for input in [U8, U16, U32, U64, I8, I16, I32, I64] {
            let w = word_type(input).unwrap();
            let sign = 1u64 << (w.bits - 1);
            let mask = w.mask();
            let carrier = reader.scalar_type(input)?;
            for kind in Op::ALL {
                let (prefix, suffix) = kind.spelling(w.name);
                let name = format!("{prefix}{suffix}");
                assert!(names.insert(name.clone()), "{name}");
                let f = reader.profile_function(&name)?;
                let op = WordOp { kind, input };
                for (a, b) in [
                    (mask, mask),
                    (sign, sign - 1),
                    (0, sign),
                    (1, 2),
                    (sign | 1, sign | 2),
                    (sign, 1),
                    (0x0123_4567_89ab_cdef & mask, w.bits.into()),
                    (0xaaaa_5555_aaaa_5555 & mask, u64::from(w.bits) + 1),
                ] {
                    let mut k = reader.checker.kernel.clone();
                    let builtin = k.put(Node::Builtin(op))?;
                    let x = k.put(Node::Word(input, a))?;
                    let y = k.put(Node::Word(input, b))?;
                    let expected = k.apply_arguments(builtin, &[x, y], 0)?;
                    let mut check = Checker::new(&c, &mut k);
                    let x = packed(&mut check, carrier, input, a)?;
                    let y = packed(&mut check, carrier, input, b)?;
                    let partial = check.apply_checked(f, x)?;
                    let actual = check
                        .apply_checked(partial, y)
                        .unwrap_or_else(|e| panic!("{name} {a:x} {b:x}: {e}"));
                    let expected = match *check.kernel.get(expected) {
                        Node::Word(id, bits) if id == input => {
                            packed(&mut check, carrier, input, bits)?.value
                        }
                        Node::Constructor(BOOL, _) => expected,
                        _ => panic!("unreduced {name}"),
                    };
                    assert!(
                        check.kernel.equal(actual.value, expected, 0)?,
                        "{name} {a:x} {b:x}"
                    );
                }
            }
        }
        assert_eq!(names.len(), 101);
        Ok(())
    }

    #[test]
    fn each_path_in_the_ordinary_value_picks_one_bit() -> Result<()> {
        let c = Compiler::new();
        let mut k = Kernel::new(c.limits)?;
        let mut checker = Checker::new(&c, &mut k);
        let mut reader = Replay::new(&mut checker);
        reader.expand = true;
        let bits = 0xfff8_0123_4567_89ab_u64;
        let item =
            reader.scalar_literal(&[Uint(7), Uint(64)], &Bytes(bits.to_be_bytes().to_vec()))?;
        let expected = reader.scalar_type(FLOAT64)?;
        assert!(k.equal(item.ty, expected.value, 0)?);
        let Node::App(_, payload) = *k.get(item.value) else {
            panic!("expected Pack")
        };
        for i in 0..64 {
            let mut bit = payload;
            for j in (0..6).rev() {
                let field = if i & (1 << j) == 0 { "lo" } else { "hi" };
                bit = k.project(bit, &field.into())?;
            }
            let key = if bits & (1 << i) == 0 {
                "False"
            } else {
                "True"
            };
            assert!(matches!(*k.get(bit), Node::Constructor(BOOL, index)
                if k.family(BOOL)?.constructors[index].0 == key.into()));
        }
        Ok(())
    }
}
