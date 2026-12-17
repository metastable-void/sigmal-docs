// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use core::ops::Range;

#[derive(Clone)]
pub(super) struct Registration {
    // Index of the first registration in this block, after any outer ones.
    base: usize,
    pub(super) item: Item,
    span: Range<usize>,
}

impl Checker<'_> {
    // Only a checked branch binder can supply a value at a refined type.
    pub(super) fn local_at(&mut self, env: &Env, item: Item, expected: Option<Id>) -> Result<Item> {
        if let Some(ty) = expected
            && let Some(&bound) = env.transported.get(&item.value)
            && !self.kernel.equal(ty, item.ty, 0)?
            && self.kernel.equal(ty, bound.ty, 0)?
        {
            return Ok(bound);
        }
        Ok(item)
    }

    // An arm can bring two registrations into competition. Index
    // substitutions affect lookup only. The selected value must still
    // check in the original context without any implicit coercion.
    fn lookup_type(&mut self, env: &Env, mut ty: Id) -> Result<Id> {
        for &(var, value) in &env.lookup_indices {
            ty = self.kernel.replace(ty, var, value, 0)?;
        }
        Ok(ty)
    }

    pub(super) fn register(
        &mut self,
        env: &mut Env,
        base: usize,
        item: Item,
        span: &Range<usize>,
    ) -> Result<()> {
        let new = self.lookup_type(env, item.ty)?;
        for old in &env.defaults[base..] {
            let prior = self.lookup_type(env, old.item.ty)?;
            if self.kernel.equal(new, prior, 0)? {
                return Err(Diagnostic::new(
                    span.clone(),
                    format!(
                        "duplicate default, first registered at bytes {:?}",
                        old.span
                    ),
                ));
            }
        }
        env.defaults.push(Registration {
            base,
            item,
            span: span.clone(),
        });
        Ok(())
    }

    pub(super) fn lookup_default(
        &mut self,
        env: &Env,
        ty: Id,
        at: &Range<usize>,
    ) -> Result<Option<Item>> {
        let want = self.lookup_type(env, ty)?;
        let mut entries = &env.defaults[..];
        while let Some(last) = entries.last() {
            let (outer, scope) = entries.split_at(last.base);
            let mut matches = Vec::new();
            for entry in scope {
                let candidate = self.lookup_type(env, entry.item.ty)?;
                if self.kernel.equal(want, candidate, 0)? {
                    matches.push(entry);
                }
            }
            match matches.as_slice() {
                [] => entries = outer,
                [entry] => {
                    let item = self.local_at(env, entry.item, Some(ty))?;
                    if !self.kernel.equal(ty, item.ty, 0)? {
                        return Err(Diagnostic::unsupported(
                            "a default at a refined index needs explicit transport",
                        )
                        .at(at));
                    }
                    return Ok(Some(item));
                }
                _ => {
                    let locations: Vec<_> = matches.iter().map(|entry| &entry.span).collect();
                    return Err(Diagnostic::new(
                        at.clone(),
                        format!("ambiguous default, matching registrations at bytes {locations:?}"),
                    ));
                }
            }
        }
        Ok(None)
    }

    pub(super) fn missing_argument(&self, env: &Env, ty: Id, at: &Range<usize>) -> Diagnostic {
        let name = match ty {
            NAT => "Nat",
            FLOAT32 => "Float32",
            FLOAT64 => "Float64",
            BOOL => "Bool",
            UNIT_TYPE => "Unit",
            _ if self.kernel.is_symbol_type(ty) => "Sym",
            _ if Some(ty) == self.kernel.sequences.as_ref().map(|b| b.text) => "Text",
            BYTES => "Bytes",
            _ if Some(ty) == self.kernel.sequences.as_ref().map(|b| b.byte_string) => "ByteString",
            _ if Some(ty) == self.kernel.sequences.as_ref().map(|b| b.c_string) => "CString",
            _ if Some(ty) == self.int => "Int",
            _ if Some(ty) == self.rat.map(|r| r.0) => "Rat",
            _ => {
                if let Some(word) = word_type(ty) {
                    word.name
                } else if let Node::Sort(n) = *self.kernel.get(ty)
                    && let Node::Natural(level) = self.kernel.get(n)
                {
                    return Diagnostic::new(
                        at.clone(),
                        format!("missing argument of type $ {{ {level} }}"),
                    );
                } else {
                    env.names
                        .iter()
                        .find_map(|(key, item)| match key {
                            Symbol::Text(name) if item.value == ty => Some(name.as_str()),
                            _ => None,
                        })
                        .unwrap_or("the required type")
                }
            }
        };
        Diagnostic::new(at.clone(), format!("missing argument of type {name}"))
    }

    pub(super) fn argument(
        &mut self,
        arg: &Expr,
        env: &mut Env,
        ty: Id,
        depth: usize,
    ) -> Result<Item> {
        if matches!(arg.kind, Form::Hole) {
            self.kernel.step(depth)?;
            return self
                .lookup_default(env, ty, &arg.span)?
                .ok_or_else(|| self.missing_argument(env, ty, &arg.span));
        }
        self.term(arg, env, Some(ty), depth)
    }
}
