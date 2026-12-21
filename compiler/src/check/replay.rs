// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Replay scoped proof terms directly in the source checker's arena.
mod elimination;
mod produce;
mod scalar;
mod wire;

pub(crate) use produce::produce;
pub(super) use scalar::ScalarProfile;

use super::*;
use family::Header;
use wire::Item::{self as Term, Array, Bytes, Text, Uint};

// A package can only select a role. The checker owns its declaration.
impl wire::ProfileFamily {
    // A nominal type already carries its original brand.
    fn loaded(self, k: &Kernel) -> Option<Item> {
        let value = match self {
            Self::Fin => return Some(k.sequences.as_ref()?.fin),
            Self::List => return Some(k.sequences.as_ref()?.list),
            Self::Scalar => return Some(k.sequences.as_ref()?.scalar),
            Self::Holds => return Some(k.sequences.as_ref()?.holds),
            Self::Vec => return Some(k.indices?.vector),
            Self::Option => return Some(k.indices?.option),
            Self::Result => return Some(k.indices?.result),
            Self::BoundsError => return Some(k.indices?.error),
            Self::Int => k.int?,
            Self::Rat => k.rat?.0,
            Self::Text => k.sequences.as_ref()?.text,
            Self::ByteString => k.sequences.as_ref()?.byte_string,
            Self::CString => k.sequences.as_ref()?.c_string,
            Self::Nat => NAT,
            Self::Bool => BOOL,
            Self::Unit => UNIT_TYPE,
            Self::Sym => k.symbols.as_ref()?.sym,
            Self::U8 => U8,
            Self::U16 => U16,
            Self::U32 => U32,
            Self::U64 => U64,
            Self::I8 => I8,
            Self::I16 => I16,
            Self::I32 => I32,
            Self::I64 => I64,
            Self::Float32 => FLOAT32,
            Self::Float64 => FLOAT64,
        };
        Some(Item { value, ty: TYPE })
    }
}

pub(super) fn casts(k: &Kernel) -> [(&'static str, Id, Id); wire::CASTS.len()] {
    wire::CASTS.map(|(name, from, to)| {
        (
            name,
            from.loaded(k).unwrap().value,
            to.loaded(k).unwrap().value,
        )
    })
}

pub(super) fn cast(k: &mut Kernel, from: Id, to: Id) -> Result<Item> {
    Ok(Item {
        value: k.put(Node::Cast(from, to))?,
        ty: k.arrows(&[from], to)?,
    })
}

pub(super) enum Role<'a> {
    Request(Option<&'a str>),
    Unit(&'a str),
}

impl Role<'_> {
    fn requested_type(&self, kernel: &Kernel, claim: Item, len: usize) -> Result<Id> {
        if matches!(kernel.get(claim.ty), Node::Sort(_)) {
            return Ok(claim.value);
        }
        let id = match *self {
            Role::Request(id) => id,
            Role::Unit(id) => Some(id),
        };
        Err(Diagnostic {
            unit: id.map(Into::into),
            ..Diagnostic::new(0..len, "the requested claim must be a type")
        })
    }

    fn error(&self, len: usize, error: Diagnostic) -> Diagnostic {
        Diagnostic {
            unit: Some(match self {
                Role::Unit(id) => format!("{id} (evidence)"),
                Role::Request(_) => "<proof>".into(),
            }),
            span: 0..len,
            ..error
        }
    }
}

impl Checker<'_> {
    pub(super) fn verify_package(
        &mut self,
        claim: Item,
        len: usize,
        role: Role<'_>,
        bytes: &[u8],
    ) -> Result<Item> {
        let wanted = role.requested_type(self.kernel, claim, len)?;
        let mut verify = || {
            if let Role::Unit(_) = role {
                if bytes.len() > self.compiler.limits.source_bytes {
                    return Err(Diagnostic::limit("package byte limit exceeded"));
                }
                self.inputs.remaining = self
                    .inputs
                    .remaining
                    .checked_sub(bytes.len())
                    .ok_or_else(|| Diagnostic::limit("resolver input byte limit exceeded"))?;
            }
            // A package can only name its dependencies by digest.
            let source = self.inputs.provider.take();
            let result = Replay::new(self).package(bytes, wanted);
            self.inputs.provider = source;
            let proof = result?;
            // A replayed function has fresh slots. Recover the shortcut only
            // after checking the complete package and comparing both judgments.
            if let Role::Unit(_) = role
                && let Some(p) = self.kernel.indices
                && matches!(self.kernel.get(proof.value), Node::Lam { .. })
                && self.kernel.equal(proof.ty, p.lookup.ty, 0)?
                && self.kernel.equal(proof.value, p.lookup.value, 0)?
            {
                return Ok(Item {
                    value: p.lookup.value,
                    ..proof
                });
            }
            Ok(proof)
        };
        verify().map_err(|e| role.error(bytes.len(), e))
    }
}

pub(crate) fn reference(unit: Checked, library: &[u8]) -> Result<Vec<u8>> {
    let Checked {
        mut kernel,
        result,
        limits,
    } = unit;
    let role = Role::Request(None);
    let wanted = role.requested_type(&kernel, result, 0)?;
    let at_library = |e| role.error(library.len(), e);
    if library.len() > limits.source_bytes {
        return Err(at_library(Diagnostic::limit("package byte limit exceeded")));
    }
    let bytes = wire::reference(library, &mut kernel).map_err(at_library)?;
    if bytes.len() > limits.source_bytes {
        return Err(at_library(Diagnostic::limit("package byte limit exceeded")));
    }
    let compiler = Compiler {
        limits,
        ..Compiler::new()
    };
    let mut supply = |_: &[u8; 32], offer: &mut dyn FnMut(&[u8]) -> ProviderResult| offer(library);
    let mut checker = Checker::new(&compiler, &mut kernel);
    checker.inputs.remaining = limits.resolver_bytes;
    checker.inputs.imports = Some(&mut supply);
    Replay::new(&mut checker)
        .package(&bytes, wanted)
        .map_err(at_library)?;
    Ok(bytes)
}

struct Replay<'a, 'b> {
    checker: &'a mut Checker<'b>,
    families: Vec<Item>,
    definitions: Vec<Item>,
    uses_scalars: bool,
    expand: bool,
    // Removing indices must leave all other de Bruijn offsets intact.
    locals: Vec<Option<Item>>,
}

fn invalid() -> Diagnostic {
    Diagnostic::new(0..0, "malformed proof term")
}

fn list(t: &Term) -> Result<&[Term]> {
    if let Array(xs) = t {
        Ok(xs)
    } else {
        Err(invalid())
    }
}

fn magnitude(t: &Term) -> Result<Nat> {
    match t {
        Uint(n) => Ok(Nat::Small((*n).into())),
        Bytes(b) if b.len() > 8 && b[0] != 0 => {
            Ok(Nat::from_bytes(b.iter().rev().copied().collect()))
        }
        _ => Err(invalid()),
    }
}

fn key(t: &Term) -> Result<Symbol> {
    match list(t)? {
        [Uint(0), Text(s)] => Ok(Symbol::Text(s.clone())),
        [Uint(1), n] => Ok(Symbol::Nat(magnitude(n)?)),
        [Uint(2), Bytes(b)] => Ok(Symbol::Bytes(b.clone())),
        [Uint(3), _] => Err(Diagnostic::unsupported(
            "local keys need a verified site table",
        )),
        _ => Err(invalid()),
    }
}

impl<'a, 'b> Replay<'a, 'b> {
    fn new(checker: &'a mut Checker<'b>) -> Self {
        Self {
            checker,
            families: Vec::new(),
            definitions: Vec::new(),
            uses_scalars: false,
            expand: false,
            locals: Vec::new(),
        }
    }

    fn package(&mut self, bytes: &[u8], wanted: Id) -> Result<Item> {
        let data = wire::parse(
            bytes,
            self.checker
                .inputs
                .imports
                .as_deref_mut()
                .unwrap_or(&mut |_, _| Err(ProviderError::Missing)),
            self.checker.kernel,
            self.checker.compiler.limits.source_bytes,
            &mut self.checker.inputs.remaining,
        )?;
        let package = data.scoped().map_err(|e| Diagnostic::new(0..0, e))?;
        let proof = self.judgment(&package)?;
        if !self.checker.kernel.equal(proof.ty, wanted, 0)? {
            return Err(Diagnostic::new(
                0..0,
                "proof claim differs from the requested type",
            ));
        }
        // Check the very same terms with the ordinary branded types and
        // constructors. Reuse the scoped bytes, resolver results and budget.
        if self.uses_scalars {
            self.expand = true;
            self.families.clear();
            self.definitions.clear();
            self.judgment(&package)?;
        }
        // Clients use the compact representation that matched the requested type.
        Ok(proof)
    }

    fn judgment(&mut self, package: &wire::Contents<'_>) -> Result<Item> {
        for family in package.families {
            if let Some(role) = package.profile_family(family).map_err(|_| invalid())? {
                use wire::ProfileFamily::*;
                match role {
                    Int | Rat => {
                        self.checker.ensure_numbers()?;
                    }
                    Text | ByteString | CString | Fin | List | Scalar | Holds => {
                        self.checker.sequence_profile()?;
                    }
                    Result | BoundsError | Vec | Option
                        if self.checker.kernel.indices.is_none() =>
                    {
                        self.checker.standard_core()?;
                    }
                    _ => {}
                }
                let mut item = role.loaded(self.checker.kernel).ok_or_else(invalid)?;
                if word_type(item.value).is_some() || matches!(item.value, FLOAT32 | FLOAT64) {
                    item = self.scalar_type(item.value)?;
                }
                self.families.push(item);
            } else {
                self.declare(family)?;
            }
        }
        for definition in package.definitions {
            let [ty, body] = list(definition)? else {
                return Err(Diagnostic::unsupported(
                    "a closed proof needs every definition body",
                ));
            };
            let ty = self.ty(ty, 0)?.0;
            let item = self.at(body, ty, 0)?;
            self.definitions.push(item);
        }
        let claim = self.ty(package.claim, 0)?.0;
        self.at(package.evidence, claim, 0)
    }

    fn ty(&mut self, t: &Term, d: usize) -> Result<(Id, Id)> {
        let item = self.term(t, d)?;
        let Node::Sort(level) = *self.checker.kernel.get(item.ty) else {
            return Err(Diagnostic::new(0..0, "expected a type in the proof"));
        };
        Ok((item.value, level))
    }

    fn at(&mut self, t: &Term, ty: Id, d: usize) -> Result<Item> {
        let item = self.term(t, d)?;
        if !self.checker.kernel.equal(item.ty, ty, 0)? {
            return Err(Diagnostic::new(0..0, "proof term has the wrong type"));
        }
        Ok(Item { ty, ..item })
    }

    fn bind(&mut self, ty: Id) -> Result<Id> {
        let value = self.checker.kernel.put(Node::Var)?;
        self.locals.push(Some(Item { value, ty }));
        Ok(value)
    }

    fn telescope(&mut self, types: &Term, bound: Option<Id>) -> Result<Vec<(Id, Id)>> {
        let mut vars = Vec::new();
        for t in list(types)? {
            let (ty, level) = self.ty(t, 0)?;
            if let Some(bound) = bound
                && !self.checker.kernel.fits(level, bound, 0)?
            {
                return Err(Diagnostic::new(
                    0..0,
                    "stored field exceeds the family universe",
                ));
            }
            vars.push((self.bind(ty)?, ty));
        }
        Ok(vars)
    }

    fn declare(&mut self, t: &Term) -> Result<()> {
        let [domains, sort, constructors] = list(t)? else {
            return Err(invalid());
        };
        let binders = self.telescope(domains, None)?;
        let (sort, _) = self.ty(sort, 0)?;
        let k = &mut *self.checker.kernel;
        let Node::Sort(level) = *k.get(sort) else {
            return Err(Diagnostic::new(0..0, "family result must be a universe"));
        };
        let ty = k.products(&binders, sort)?;
        let self_var = k.put(Node::Var)?;
        let mut prefix = binders.len();
        let header = Header {
            binders,
            self_var,
            level,
        };
        self.families.push(Item {
            value: self_var,
            ty,
        });
        let constructors = list(constructors)?;
        let mut signatures = Vec::new();
        for t in constructors {
            let (label, sig) = self.signature(&header, t, &mut prefix)?;
            signatures.push((label, sig));
        }
        if prefix < header.binders.len() {
            for (var, _) in &header.binders[prefix..] {
                if self.checker.kernel.mentions(level, *var)? {
                    return Err(Diagnostic::new(0..0, "family level depends on an index"));
                }
            }
            self.locals[prefix..].fill(None);
            for (t, (_, signature)) in constructors.iter().zip(&mut signatures) {
                let mut checked = prefix;
                let (_, sig) = self.signature(&header, t, &mut checked)?;
                if checked != prefix || !self.checker.kernel.equal(*signature, sig, 0)? {
                    return Err(Diagnostic::new(
                        0..0,
                        "constructor changes after removing indices",
                    ));
                }
                *signature = sig;
            }
        }
        self.locals.clear();
        self.families.pop();
        let value = header.finish(self.checker.kernel, ty, prefix, signatures)?;
        self.families.push(Item { value, ty });
        Ok(())
    }

    fn signature(&mut self, h: &Header, t: &Term, prefix: &mut usize) -> Result<(Symbol, Id)> {
        let [name, fields, result] = list(t)? else {
            return Err(invalid());
        };
        let fields = self.telescope(fields, Some(h.level))?;
        let (ty, level) = self.ty(result, 0)?;
        self.locals.truncate(h.binders.len());
        let k = &mut *self.checker.kernel;
        if matches!(k.get(ty), Node::Pi { .. }) || !k.fits(level, h.level, 0)? {
            return Err(Diagnostic::new(0..0, "invalid constructor result"));
        }
        let sig = k.products(&fields, ty)?;
        h.inspect(k, sig, prefix)?;
        Ok((key(name)?, sig))
    }

    fn sort(&mut self, n: Id) -> Result<Item> {
        let k = &mut *self.checker.kernel;
        let next = k.next(n)?;
        Ok(Item {
            value: k.put(Node::Sort(n))?,
            ty: k.put(Node::Sort(next))?,
        })
    }

    fn term(&mut self, t: &Term, depth: usize) -> Result<Item> {
        self.checker.kernel.step(depth)?;
        let d = depth + 1;
        match list(t)? {
            [Uint(0), Uint(i)] => self
                .locals
                .iter()
                .rev()
                .nth(*i as usize)
                .copied()
                .flatten()
                .ok_or_else(|| Diagnostic::new(0..0, "constructor uses a removed index")),
            [Uint(1), Uint(n)] => self
                .definitions
                .get(*n as usize)
                .copied()
                .ok_or_else(invalid),
            [Uint(2), Uint(n)] => {
                let level = self.checker.kernel.natural(Nat::Small((*n).into()))?;
                self.sort(level)
            }
            [Uint(tag @ (3 | 4)), domain, body] => {
                let (domain, a) = self.ty(domain, d)?;
                let var = self.bind(domain)?;
                let item = if *tag == 3 {
                    let (result, b) = self.ty(body, d)?;
                    let k = &mut *self.checker.kernel;
                    let bound = k.bound(var, domain, b)?;
                    let level = k.max(a, bound)?;
                    Item {
                        value: k.put(Node::Pi {
                            var,
                            domain,
                            result,
                        })?,
                        ty: k.put(Node::Sort(level))?,
                    }
                } else {
                    // Infer the product from the encoded domain even when
                    // the enclosing definition already declares a type.
                    let body = self.term(body, d)?;
                    let k = &mut *self.checker.kernel;
                    Item {
                        value: k.put(Node::Lam {
                            var,
                            body: body.value,
                        })?,
                        ty: k.put(Node::Pi {
                            var,
                            domain,
                            result: body.ty,
                        })?,
                    }
                };
                self.locals.pop();
                Ok(item)
            }
            [Uint(5), f, arg] => {
                let mut f = self.term(f, d)?;
                let arg = self.term(arg, d)?;
                // Share the delayed call only after checking the complete
                // function and comparing both its type and its body.
                let k = &mut *self.checker.kernel;
                if let Some(p) = k.indices
                    && matches!(k.get(arg.value), Node::Natural(_))
                    && let Node::Lam { var, body } = *k.get(f.value)
                    && matches!(k.get(body), Node::Cases { subject, .. } if *subject == var)
                    && k.equal(f.ty, p.check.ty, d)?
                    && k.equal(f.value, p.check.value, d)?
                {
                    f = p.check;
                }
                self.checker.apply_checked(f, arg)
            }
            [Uint(6), ty, value, body] => {
                let ty = self.ty(ty, d)?.0;
                let item = self.at(value, ty, d)?;
                self.locals.push(Some(item));
                let result = self.term(body, d)?;
                self.locals.pop();
                Ok(result)
            }
            [Uint(7), fields] => self.row(list(fields)?, d),
            [Uint(8), ty, fields] => self.record(ty, list(fields)?, d),
            [Uint(9), record, name] => {
                let item = self.term(record, d)?;
                let name = key(name)?;
                let k = &mut *self.checker.kernel;
                let Node::Row(row) = k.get(item.ty).clone() else {
                    return Err(Diagnostic::new(0..0, "projection requires a record"));
                };
                Ok(Item {
                    ty: k.field_type(&row, item.value, &name, 0)?,
                    value: k.project(item.value, &name)?,
                })
            }
            [Uint(10), Uint(n)] => self.families.get(*n as usize).copied().ok_or_else(invalid),
            [Uint(11), Uint(n), name] => {
                let family = self.families.get(*n as usize).ok_or_else(invalid)?.value;
                let k = &mut *self.checker.kernel;
                let (head, hidden) = k.spine(family)?;
                let index = k.family(head)?.index(&key(name)?)?;
                k.constructor(head, index, &hidden)
            }
            [Uint(12), args @ ..] => self.eliminate(args, d),
            [Uint(13), _] => Err(Diagnostic::unsupported(
                "local symbols need a verified site table",
            )),
            [Uint(18), z, s, Uint(n)] => {
                let mut value = self.term(z, d)?;
                let step = self.term(s, d)?;
                self.checker.kernel.spend(
                    usize::try_from(*n)
                        .map_err(|_| Diagnostic::limit("numeral expansion limit"))?,
                )?;
                for _ in 0..*n {
                    value = self.checker.apply_checked(step, value)?;
                }
                Ok(value)
            }
            [Uint(19), carrier, payload] => self.literal(list(carrier)?, payload),
            [Uint(21), Text(name)] if wire::SYMBOL_FUNCTIONS.contains(&name.as_str()) => self
                .checker
                .symbol_adapters()?
                .functions()
                .into_iter()
                .find_map(|(key, item)| (key == name).then_some(item))
                .ok_or_else(invalid),
            [Uint(21), Text(name)] => self.profile_function(name),
            [Uint(20), level] => {
                let n = self.at(level, NAT, d)?;
                self.sort(n.value)
            }
            [Uint(tag @ (22 | 23)), brand, payload] => {
                let sym = self.checker.kernel.key_profile()?.sym;
                let brand = self.at(brand, sym, d)?;
                let row = self.term(payload, d)?;
                let k = &mut *self.checker.kernel;
                if !matches!(k.get(row.value), Node::Row(_))
                    || !matches!(k.get(row.ty), Node::Sort(_))
                {
                    return Err(Diagnostic::new(0..0, "expected a record type for Wrap"));
                }
                let head = k.record_wrapper(row.ty)?;
                let args = [brand.value, row.value];
                if *tag == 23 {
                    return k.constructor(head, 0, &args);
                }
                Ok(Item {
                    value: k.specialize(head, &args, d)?,
                    ty: row.ty,
                })
            }
            [Uint(24), subject, motive, arm] => self.unwrap_record(subject, motive, arm, d),
            _ => Err(invalid()),
        }
    }

    fn row(&mut self, entries: &[Term], d: usize) -> Result<Item> {
        let start = self.locals.len();
        let mut fields = Vec::new();
        let mut levels = Vec::new();
        for entry in entries {
            let [k, t] = list(entry)? else {
                return Err(invalid());
            };
            let (ty, level) = self.ty(t, d)?;
            let var = self.bind(ty)?;
            fields.push(Field {
                name: key(k)?,
                var,
                ty,
            });
            levels.push(level);
        }
        self.locals.truncate(start);
        let k = &mut *self.checker.kernel;
        let level = k.record_level(&fields, &levels)?;
        Ok(Item {
            value: k.put(Node::Row(fields))?,
            ty: k.put(Node::Sort(level))?,
        })
    }

    fn record(&mut self, ty: &Term, entries: &[Term], d: usize) -> Result<Item> {
        let ty = self.ty(ty, d)?.0;
        let Node::Row(row) = self.checker.kernel.get(ty).clone() else {
            return Err(Diagnostic::new(0..0, "expected a record type"));
        };
        let mut by_key = BTreeMap::new();
        for entry in entries {
            let [k, t] = list(entry)? else {
                return Err(invalid());
            };
            by_key.insert(key(k)?, t);
        }
        let mismatch = || Diagnostic::new(0..0, "record has the wrong field set");
        if by_key.len() != row.len() {
            return Err(mismatch());
        }
        let mut known = BTreeMap::new();
        let mut values = Vec::new();
        for field in row {
            let term = by_key.remove(&field.name).ok_or_else(mismatch)?;
            let expected = self.checker.kernel.rewrite(field.ty, &known, 0)?;
            let item = self.at(term, expected, d)?;
            known.insert(field.var, item.value);
            values.push((field.name, item.value));
        }
        Ok(Item {
            ty,
            value: self.checker.kernel.put(Node::Record(values))?,
        })
    }

    fn literal(&mut self, carrier: &[Term], payload: &Term) -> Result<Item> {
        let literal = match (carrier, payload) {
            ([Uint(0)], n) => {
                return Ok(Item {
                    value: self.checker.kernel.natural(magnitude(n)?)?,
                    ty: NAT,
                });
            }
            ([Uint(tag @ (1 | 2))], p) => {
                self.checker.ensure_numbers()?;
                let (integer, rational) = if *tag == 1 {
                    (p, None)
                } else {
                    let [i, Uint(q)] = list(p)? else {
                        return Err(invalid());
                    };
                    let (rat, proof) = self.checker.kernel.rat.ok_or_else(invalid)?;
                    (i, Some((rat, proof, Nat::Small((*q).into()))))
                };
                let [Uint(sign), n] = list(integer)? else {
                    return Err(invalid());
                };
                let natural = Item {
                    value: self.checker.kernel.natural(magnitude(n)?)?,
                    ty: NAT,
                };
                return self.checker.signed(natural, *sign == 1, rational);
            }
            ([Uint(4)], Text(s)) => Literal::Text(s.clone()),
            ([Uint(5)], Bytes(b)) => Literal::Bytes(b.clone()),
            ([Uint(6)], Bytes(b)) => Literal::CString(b.clone()),
            ([Uint(3 | 7), ..], _) => return self.scalar_literal(carrier, payload),
            _ => return Err(invalid()),
        };
        let ty = self.checker.sequence_profile()?.literal_type(&literal);
        Ok(Item {
            value: self.checker.kernel.put(Node::Literal(literal))?,
            ty,
        })
    }
}

#[test]
fn compact_payloads_convert_to_source_values() -> Result<()> {
    use alloc::vec;
    let compiler = Compiler::new();
    let mut kernel = Kernel::new(compiler.limits)?;
    let mut checker = Checker::new(&compiler, &mut kernel);
    let mut wide = vec![0; 17];
    wide[0] = 1;
    wide[16] = 7;
    for (tag, payload, source) in [
        (0, Bytes(wide), "340282366920938463463374607431768211463"),
        (
            1,
            Array(vec![Uint(1), Uint(2)]),
            ".std.core.Int.NegativeStep 2",
        ),
        (
            2,
            Array(vec![Array(vec![Uint(0), Uint(1)]), Uint(2)]),
            "0.5",
        ),
        (4, Text("e\u{301}".into()), r#""e\u{301}""#),
        (5, Bytes(vec![255, 0]), r#"b"\xff\0""#),
        (6, Bytes(vec![255, 0]), r#"c"\xff""#),
    ] {
        let expected = checker.entry(source.as_bytes(), None)?;
        let mut reader = Replay::new(&mut checker);
        let actual = reader.literal(&[Uint(tag)], &payload)?;
        assert!(checker.kernel.equal(expected.ty, actual.ty, 0)?, "{source}");
        assert!(
            checker.kernel.equal(expected.value, actual.value, 0)?,
            "{source}"
        );
    }
    Ok(())
}
