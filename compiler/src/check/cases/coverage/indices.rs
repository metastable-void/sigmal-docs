// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! One equality covers every index used by the match. Its carrier is a
//! dependent record, or the index type itself for a single field.
use super::*;

pub(super) struct Indices {
    pub binders: Vec<(Id, Id)>,
    pub generic: Id,
    pub target: Item,
    pub y: Id,
    pub columns: Vec<Column>,
}

pub(super) struct Column {
    pub raw: Item,
    pub observation: Item,
}

impl Indices {
    pub fn new(k: &mut Kernel, family: &Instance) -> Result<Option<Self>> {
        let (parameters, actual) = family.args.split_at(family.parameters);
        if !actual.iter().any(|&arg| exposed(k, arg).is_some()) {
            return Ok(None);
        }

        // Keep all the motive binders. Only small types whose dependencies
        // we can also keep may enter the level-zero equality.
        let mut header = k.family(family.head)?.head_type;
        let mut binders = Vec::new();
        let mut row = Vec::new();
        let mut skipped = Vec::new();
        let mut values = Vec::new();
        for (i, &arg) in family.args.iter().enumerate() {
            let Node::Pi {
                var,
                domain,
                result,
            } = *k.get(header)
            else {
                return Err(Diagnostic::new(0..0, "expected a family argument"));
            };
            if i < parameters.len() {
                header = k.replace(result, var, arg, 0)?;
                continue;
            }
            let slot = k.put(Node::Var)?;
            binders.push((slot, domain));
            header = k.replace(result, var, slot, 0)?;
            let mut keep = matches!(domain, NAT | BOOL) || small_choice(k, domain)?.is_some();
            for &missing in &skipped {
                if k.mentions(domain, missing)? {
                    keep = false;
                    break;
                }
            }
            if keep {
                let name = Symbol::Nat((i - parameters.len()) as u128);
                values.push((name.clone(), slot));
                row.push(Field {
                    name,
                    var: slot,
                    ty: domain,
                });
            } else {
                skipped.push(slot);
            }
        }

        let y = k.put(Node::Var)?;
        let mut columns = Vec::new();
        let mut projections = BTreeMap::new();
        for field in &row {
            let Symbol::Nat(i) = field.name else {
                unreachable!()
            };
            let value = if row.len() == 1 {
                y
            } else {
                k.project(y, &field.name)?
            };
            let ty = k.rewrite(field.ty, &projections, 0)?;
            projections.insert(field.var, value);
            if let Some((carrier, _)) = exposed(k, actual[i as usize]) {
                let raw = Item { value, ty };
                let observation = observe(k, raw, carrier)?;
                columns.push(Column { raw, observation });
            }
        }
        if columns.is_empty() {
            return Ok(None);
        }
        let (generic, ty) = if let [field] = row.as_slice() {
            (field.var, field.ty)
        } else {
            (k.put(Node::Record(values))?, k.put(Node::Row(row))?)
        };
        let value = instantiate(k, generic, &binders, actual)?;
        Ok(Some(Self {
            binders,
            generic,
            target: Item { value, ty },
            y,
            columns,
        }))
    }

    pub fn branch(&self, k: &mut Kernel, constructor: Item) -> Result<Id> {
        let (head, args) = k.spine(constructor.ty)?;
        let parameters = k.family(head)?.parameters;
        instantiate(k, self.generic, &self.binders, &args[parameters..])
    }
}

fn instantiate(k: &mut Kernel, pack: Id, binders: &[(Id, Id)], args: &[Id]) -> Result<Id> {
    if args.len() != binders.len() {
        return Err(Diagnostic::new(0..0, "wrong number of constructor indices"));
    }
    let map = binders
        .iter()
        .zip(args)
        .map(|(&(var, _), &value)| (var, value))
        .collect();
    k.rewrite(pack, &map, 0)
}

// A match can select a function that computes the index type. Preserve
// its whole argument telescope because the domains can depend on the tag.
struct Choice {
    head: Id,
    args: Vec<Id>,
    tag: Id,
    params: Vec<(Id, Id)>,
}

fn small_choice(k: &mut Kernel, domain: Id) -> Result<Option<Choice>> {
    let (head, args) = k.spine(domain)?;
    let motive = match k.get(head) {
        Node::Cases { elim, .. } if elim.family == BOOL && !elim.recursive => elim.motive,
        _ => return Ok(None),
    };
    let tag = k.put(Node::Var)?;
    let mut ty = k.apply(motive, tag, 0)?;
    let mut params = Vec::new();
    for _ in &args {
        let Node::Pi {
            var,
            domain,
            result,
        } = *k.get(ty)
        else {
            return Ok(None);
        };
        let slot = k.put(Node::Var)?;
        params.push((slot, domain));
        ty = k.replace(result, var, slot, 0)?;
    }
    Ok(k.equal(ty, TYPE, 0)?.then_some(Choice {
        head,
        args,
        tag,
        params,
    }))
}

// An index of type Pick b need not have the same carrier for both tags.
// Observe it by Bool elimination at the motive λ b. Pick b -> carrier.
// Keep a value of the right type and use a constant in the other branch.
fn observe(k: &mut Kernel, raw: Item, carrier: Id) -> Result<Item> {
    if raw.ty == carrier {
        return Ok(raw);
    }
    let observer = observe_choice(k, raw.ty, carrier, 0)?;
    Ok(Item {
        value: k.apply(observer, raw.value, 0)?,
        ty: carrier,
    })
}

// A branch of the type-valued match can itself inspect a second tag.
fn observe_choice(k: &mut Kernel, domain: Id, carrier: Id, depth: usize) -> Result<Id> {
    k.step(depth)?;
    let Some(Choice {
        head,
        args,
        tag,
        params,
    }) = small_choice(k, domain)?
    else {
        let var = k.put(Node::Var)?;
        let body = if k.equal(domain, carrier, 0)? {
            var
        } else if carrier == NAT {
            ZERO
        } else {
            k.put(Node::Constructor(BOOL, bool_index(false)))?
        };
        return k.put(Node::Lam { var, body });
    };
    let Node::Cases { subject, elim } = k.get(head).clone() else {
        unreachable!()
    };
    // Build each arm at fresh arguments of its own selected types.
    // The caller's arguments can be applied only after eliminating the tag.
    let mut arms = Vec::new();
    for &arm in &elim.arms {
        let mut ty = arm;
        let mut vars = Vec::new();
        for _ in &params {
            let var = k.put(Node::Var)?;
            vars.push(var);
            ty = k.apply(ty, var, 0)?;
        }
        let mut body = observe_choice(k, ty, carrier, depth + 1)?;
        for var in vars.into_iter().rev() {
            body = k.put(Node::Lam { var, body })?;
        }
        arms.push(body);
    }
    let mut pick = k.cases(tag, elim, 0)?;
    for &(var, _) in &params {
        pick = k.apply(pick, var, 0)?;
    }
    let body = k.arrows(&[pick], carrier)?;
    let body = k.products(&params, body)?;
    let motive = k.put(Node::Lam { var: tag, body })?;
    let observer = k.cases(
        subject,
        Box::new(Eliminator {
            family: BOOL,
            motive,
            arms,
            recursive: false,
        }),
        0,
    )?;
    k.specialize(observer, &args, 0)
}
