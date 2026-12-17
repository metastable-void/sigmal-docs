// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Constructor observations are ordinary total case expressions. Only a
//! verified discriminator or a transport can justify changing a source arm.
use super::*;

pub(super) fn constructor_head(k: &mut Kernel, value: Id) -> Result<bool> {
    if matches!(
        k.get(value),
        Node::Natural(_)
            | Node::Position { .. }
            | Node::Next { .. }
            | Node::Count(_)
            | Node::Literal(_)
    ) {
        return Ok(true);
    }
    let (head, _) = k.spine(value)?;
    Ok(matches!(k.get(head), Node::Constructor(..)))
}

// The coverage equality lives at level zero. Instantiate the header,
// including a nominal family's hidden key, before deciding if it fits.
pub(super) fn small_family(k: &mut Kernel, carrier: Id) -> Result<bool> {
    let (head, args) = k.spine(carrier)?;
    let Node::Family(def) = k.get(head) else {
        return Ok(false);
    };
    let mut ty = def.head_type;
    for arg in args {
        let Node::Pi { var, result, .. } = *k.get(ty) else {
            return Ok(false);
        };
        ty = k.replace(result, var, arg, 0)?;
    }
    k.equal(ty, TYPE, 0)
}

// Use the same field telescope to construct a source pattern or an
// observer arm. Only stored fields become binders.
pub(super) fn instantiate_constructor(
    k: &mut Kernel,
    head: Id,
    params: &[Id],
    index: usize,
) -> Result<Branch> {
    let mut constructor = k.constructor(head, index, params)?;
    let mut fields = Vec::new();
    while let Node::Pi {
        var,
        domain,
        result,
    } = *k.get(constructor.ty)
    {
        let slot = k.put(Node::Var)?;
        fields.push((slot, domain));
        constructor.value = k.apply(constructor.value, slot, 0)?;
        constructor.ty = k.replace(result, var, slot, 0)?;
    }
    Ok(Branch {
        constructor,
        fields,
        rule: Rule::Plain,
    })
}

struct View {
    family: Id,
    indices: usize,
    fields: Vec<Vec<(Id, Id)>>,
}

impl View {
    fn new(k: &mut Kernel, family: Id) -> Result<Self> {
        let (head, args) = k.spine(family)?;
        let parameters = k.family(head)?.parameters;
        let mut fields = Vec::new();
        for index in 0..k.family(head)?.constructors.len() {
            fields.push(instantiate_constructor(k, head, &args[..parameters], index)?.fields);
        }
        Ok(Self {
            family,
            indices: args.len() - parameters,
            fields,
        })
    }

    // The motive ignores the family's indices and the value. The chosen
    // branch can return a field in scope there, or just a tag test.
    fn observer(
        &self,
        k: &mut Kernel,
        key: usize,
        result: Id,
        selected: Id,
        fallback: Id,
    ) -> Result<Id> {
        let mut motive = result;
        for _ in 0..=self.indices {
            let var = k.put(Node::Var)?;
            motive = k.put(Node::Lam { var, body: motive })?;
        }
        let mut arms = Vec::new();
        for (index, fields) in self.fields.iter().enumerate() {
            arms.push(k.lambdas(fields, if index == key { selected } else { fallback })?);
        }
        let var = k.put(Node::Var)?;
        let body = k.cases(
            var,
            Box::new(Eliminator {
                family: self.family,
                motive,
                arms,
                recursive: false,
            }),
            0,
        )?;
        k.put(Node::Lam { var, body })
    }
}

impl Comparison {
    // The two paths coincide for a direct comparison. For a repeated
    // endpoint, apply exactly the same observer to both projections.
    pub(super) fn observe(&self, k: &mut Kernel, observer: Id) -> Result<(Id, Id)> {
        let from = k.apply(observer, self.from, 0)?;
        let to = if self.from == self.to {
            from
        } else {
            k.apply(observer, self.to, 0)?
        };
        Ok((from, to))
    }

    // Project the same key on both generic paths. In a dependent row
    // the second path may give the field a different type.
    pub(super) fn project(
        &self,
        k: &mut Kernel,
        row: &[Field],
        key: &Symbol,
        a: Id,
        b: Id,
    ) -> Result<Self> {
        let ty = k.field_type(row, self.from, key, 0)?;
        let from = k.project(self.from, key)?;
        let (to, other_ty) = if self.from == self.to {
            (from, None)
        } else {
            let other = k.field_type(row, self.to, key, 0)?;
            (
                k.project(self.to, key)?,
                (!k.equal(ty, other, 0)?).then_some(other),
            )
        };
        Ok(Self {
            ty,
            other_ty,
            a,
            b,
            from,
            to,
            nested: true,
        })
    }

    pub(super) fn descend(
        &self,
        k: &mut Kernel,
        y: Id,
        work: &mut Vec<Self>,
    ) -> Result<Option<Heads>> {
        if !small_family(k, self.ty)? {
            return Ok(None);
        }
        let Some((key, left)) = k.select_arm(self.a, 0)? else {
            return Ok(None);
        };
        let Some((other, right)) = k.select_arm(self.b, 0)? else {
            return Ok(None);
        };
        if key == other && left.is_empty() {
            return Ok(None);
        }
        let view = View::new(k, self.ty)?;
        if key != other {
            let yes = k.put(Node::Constructor(BOOL, bool_index(true)))?;
            let no = k.put(Node::Constructor(BOOL, bool_index(false)))?;
            let test = view.observer(k, key, BOOL, yes, no)?;
            let (from, to) = self.observe(k, test)?;
            return Ok(Some(Heads {
                from,
                to,
                carrier: BOOL,
                high: false,
            }));
        }

        let fields = &view.fields[key];
        if left.len() != fields.len() || right.len() != fields.len() {
            return Err(Diagnostic::new(
                0..0,
                "wrong number of index constructor fields",
            ));
        }
        // A later field may depend on earlier ones. Return the whole
        // telescope as a record before projecting, so each field retains
        // its type. Other arms return the caller's tuple at this same type.
        let mut row = Vec::new();
        let mut selected = Vec::new();
        let mut fallback = Vec::new();
        // A field whose type changes with the generic index may lack a
        // fallback. Keep independent fields and skip dependants transitively.
        let mut skipped = vec![y];
        'field: for (i, &(var, ty)) in fields.iter().enumerate() {
            for &missing in &skipped {
                if k.mentions(ty, missing)? {
                    skipped.push(var);
                    continue 'field;
                }
            }
            let name = Symbol::Nat(Nat::Small(i as u128));
            row.push(Field {
                name: name.clone(),
                var,
                ty,
            });
            selected.push((name.clone(), var));
            fallback.push((name, left[i]));
        }
        if row.is_empty() {
            return Ok(None);
        }
        let ty = k.put(Node::Row(row.clone()))?;
        let selected = k.put(Node::Record(selected))?;
        let fallback = k.put(Node::Record(fallback))?;
        let observer = view.observer(k, key, ty, selected, fallback)?;
        let (from, to) = self.observe(k, observer)?;
        for field in row.iter().rev() {
            let Symbol::Nat(Nat::Small(i)) = field.name else {
                unreachable!()
            };
            let i = i as usize;
            if left[i] == right[i] {
                continue;
            }
            let paths = Self { from, to, ..*self };
            work.push(paths.project(k, &row, &field.name, left[i], right[i])?);
        }
        Ok(None)
    }
}
