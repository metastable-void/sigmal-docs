// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Replay the compact machine representation against ordinary declarations.
use super::*;
use alloc::{boxed::Box, vec};

const SOURCE: &str = include_str!("../../../../book/src/examples/machine-carriers.sigmal");
pub(super) type Carriers = BTreeMap<Id, Item>;

fn width(id: Id) -> Option<u32> {
    match id {
        FLOAT32 => Some(32),
        FLOAT64 => Some(64),
        _ => word_type(id).map(|word| word.bits),
    }
}

fn check_carriers(kernel: &mut Kernel, source: &str) -> Result<Carriers> {
    let private = Compiler::new();
    let mut checker = Checker::new(&private, kernel);
    let source = parser::parse(source)?;
    let mut env = Env::default();
    env.names.insert(
        "Bool".into(),
        Item {
            value: BOOL,
            ty: TYPE,
        },
    );
    let exports = checker.term(&source, &mut env, None, 0)?;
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

impl Replay<'_, '_> {
    pub(super) fn scalar_type(&mut self, id: Id) -> Result<Item> {
        if self.carriers.is_none() {
            self.carriers =
                Some(check_carriers(self.checker.kernel, SOURCE).map_err(numeral::profile_error)?);
        }
        let expanded = self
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
            let pack = self.checker.field(carrier, &"Pack".into())?;
            let payload = unpack(self.checker, width(id).ok_or_else(invalid)?, bits)?;
            self.checker.apply_checked(pack, payload)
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
