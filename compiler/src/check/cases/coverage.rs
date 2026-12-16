// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Coverage at one exposed Nat or Bool index. The kernel still receives
//! every arm. Only ordinary equality and empty elimination justify a gap.
use super::*;
use alloc::{boxed::Box, vec};

pub(in crate::check) enum Patterns<'a> {
    Binding(usize),
    Match {
        arms: &'a [Option<&'a Arm>],
        explicit_motive: bool,
    },
}

pub(in crate::check) struct Coverage {
    arms: Vec<Branch>,
    pub(super) index: Option<(Id, Id)>,
}

struct Branch {
    constructor: Item,
    fields: Vec<(Id, Id)>,
    rule: Rule,
}

enum Rule {
    Plain,
    // After removing this many successors, the two constructor keys differ.
    Clash {
        depth: usize,
        right: bool,
    },
    // The constructor index ends in a field after this many successors.
    Refine {
        depth: usize,
        field: usize,
        value: Id,
    },
}

impl Checker<'_> {
    pub(in crate::check) fn coverage(
        &mut self,
        family: &Instance,
        at: &Expr,
        patterns: Patterns<'_>,
    ) -> Result<Coverage> {
        let binding = matches!(patterns, Patterns::Binding(_));
        let refine = !matches!(
            patterns,
            Patterns::Match {
                explicit_motive: true,
                ..
            }
        );
        let k = &mut self.kernel;
        let index = match family.args[family.parameters..] {
            [a] => match *k.get(a) {
                Node::Natural(_) | Node::Next(_) => Some((NAT, a)),
                Node::Constructor(BOOL, _) => Some((BOOL, a)),
                _ => None,
            },
            _ => None,
        };
        let mut arms = Vec::new();
        let mut needs_proof = false;
        for i in 0..k.family(family.head)?.constructors.len() {
            let mut constructor =
                k.constructor(family.head, i, &family.args[..family.parameters])?;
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
            let supplied = match patterns {
                Patterns::Binding(key) => key == i,
                Patterns::Match { arms, .. } => arms[i].is_some(),
            };
            let mut rule = Rule::Plain;
            if let Some((carrier, a)) = index
                && (!supplied || binding || refine)
            {
                let b = result_index(k, constructor)?;
                // A supplied arm with a closed result index cannot refine
                // any fields. Avoid walking large numerals in complete matches.
                if !supplied || binding || matches!(k.get(b), Node::Next(_) | Node::Var) {
                    rule = compare(k, carrier, a, b, &fields)?;
                }
            }
            match (&rule, supplied) {
                (Rule::Clash { .. }, false) => needs_proof = true,
                (_, false) => {
                    let key = &k.family(family.head)?.constructors[i].0;
                    let message = if binding {
                        format!(
                            "binding requires a single possible constructor, but {key} is also possible"
                        )
                    } else {
                        format!("missing match arm for {key}")
                    };
                    return Err(Diagnostic::new(at.span.clone(), message));
                }
                (Rule::Clash { .. }, true) if binding => {
                    return Err(Diagnostic::new(
                        at.span.clone(),
                        "constructor is impossible at this index",
                    ));
                }
                (Rule::Refine { .. }, true) if refine => needs_proof = true,
                // An explicitly supplied arm still has to check.
                _ => rule = Rule::Plain,
            }
            arms.push(Branch {
                constructor,
                fields,
                rule,
            });
        }
        Ok(Coverage {
            arms,
            index: index.filter(|_| needs_proof),
        })
    }
}

fn result_index(k: &Kernel, constructor: Item) -> Result<Id> {
    match *k.get(constructor.ty) {
        Node::App(_, index) => Ok(index),
        _ => Err(Diagnostic::new(
            0..0,
            "expected an indexed constructor result",
        )),
    }
}

// Only compare constructors of the actual standard carrier. In particular,
// f 0 and f 1 could coincide after the caller supplies f.
fn compare(k: &mut Kernel, carrier: Id, mut a: Id, mut b: Id, fields: &[(Id, Id)]) -> Result<Rule> {
    let mut depth = 0;
    loop {
        k.step(depth)?;
        if let Some(field) = fields.iter().position(|&(v, t)| v == b && t == carrier) {
            return Ok(Rule::Refine {
                depth,
                field,
                value: a,
            });
        }
        let head = |id| match *k.get(id) {
            Node::Constructor(BOOL, i) => Some(i == bool_index(true)),
            Node::Natural(n) => Some(n != 0),
            Node::Next(_) => Some(true),
            _ => None,
        };
        match (head(a), head(b)) {
            (Some(left), Some(right)) if left != right => return Ok(Rule::Clash { depth, right }),
            (Some(true), Some(true)) if carrier == NAT => {
                if let (Node::Natural(x), Node::Natural(y)) = (k.get(a), k.get(b))
                    && x == y
                {
                    return Ok(Rule::Plain);
                }
                let mut pred = |id| match *k.get(id) {
                    Node::Next(p) => Ok(p),
                    Node::Natural(n) => k.natural(n - 1),
                    _ => unreachable!(),
                };
                a = pred(a)?;
                b = pred(b)?;
                depth += 1;
            }
            _ => return Ok(Rule::Plain),
        }
    }
}

impl Coverage {
    pub(in crate::check) fn bind(
        &self,
        k: &mut Kernel,
        index: usize,
        names: &[Option<String>],
        scope: &mut Env,
        defined: &mut BTreeSet<String>,
        at: &Expr,
    ) -> Result<Pattern> {
        let branch = &self.arms[index];
        if names.len() != branch.fields.len() {
            return Err(Diagnostic::new(
                at.span.clone(),
                if names.len() < branch.fields.len() {
                    "missing constructor field binder"
                } else {
                    "too many constructor field binders"
                },
            ));
        }
        let mut vars = Vec::new();
        let mut map = BTreeMap::new();
        for (i, (name, &(var, ty))) in names.iter().zip(&branch.fields).enumerate() {
            let item = if let Rule::Refine { field, value, .. } = branch.rule
                && i == field
            {
                map.insert(var, value);
                Item { value, ty }
            } else {
                let item = if map.is_empty() {
                    Item { value: var, ty }
                } else {
                    let ty = k.rewrite(ty, &map, 0)?;
                    let value = k.put(Node::Var)?;
                    map.insert(var, value);
                    Item { value, ty }
                };
                scope.binders.push(item);
                vars.push(item.value);
                item
            };
            if let Some(key) = name {
                define(scope, defined, key, item, &at.span)?;
            }
        }
        Ok(Pattern {
            vars,
            constructor: branch.constructor,
        })
    }
}

// These private definitions are checked once per request in a fresh scope.
// Neither the spelling of a user's constructors nor a local default picks
// the equality or the discriminators used by coverage.
impl Checker<'_> {
    fn coverage_library(&mut self) -> Result<Item> {
        if let Some(lib) = self.coverage_library {
            return Ok(lib);
        }
        let mut env = Env::default();
        for (name, value) in [("Nat", NAT), ("Bool", BOOL)] {
            env.names.insert(name.into(), Item { value, ty: TYPE });
        }
        let source = parser::parse(include_str!("coverage.sigmal"))?;
        let lib = self.term(&source, &mut env, None, 0)?;
        self.coverage_library = Some(lib);
        Ok(lib)
    }

    // At the requested index a, apply the complete match to reflexivity.
    // Each branch at b gets an extra argument of type Eq I a b.
    pub(in crate::check) fn covered_result(
        &mut self,
        family: &Instance,
        coverage: &Coverage,
        ty: Id,
        motive: Option<Id>,
        bodies: Vec<(Pattern, Id)>,
    ) -> Result<Item> {
        let Some((carrier, a)) = coverage.index else {
            return self.transport_result(family, ty, bodies, motive, false, Vec::new());
        };
        let lib = self.coverage_library()?;
        let eq = self.field(lib, &"Eq".into())?.value;
        let refl = self.field(lib, &"Refl".into())?.value;
        let empty = self.field(lib, &"Empty".into())?.value;
        let pred = self.field(lib, &"pred".into())?.value;
        let choose = if carrier == NAT { "atNat" } else { "atBool" };
        let choose = self.field(lib, &choose.into())?.value;
        let k = &mut self.kernel;
        let eq = k.specialize(eq, &[carrier, a], 0)?;
        let refl = k.specialize(refl, &[carrier, a], 0)?;
        let result = |k: &mut Kernel, i, x| match motive {
            Some(m) => k.specialize(m, &[i, x], 0),
            None => Ok(ty),
        };
        let i = k.put(Node::Var)?;
        let x = k.put(Node::Var)?;
        let evidence = k.apply(eq, i, 0)?;
        let at_i = result(k, i, x)?;
        let target = k.arrows(&[evidence], at_i)?;
        let family_motive = abstract_two(k, i, x, target)?;
        let mut arms = Vec::new();
        let mut bodies = bodies.into_iter();
        for branch in &coverage.arms {
            let b = result_index(k, branch.constructor)?;
            let equality = k.apply(eq, b, 0)?;
            let e = k.put(Node::Var)?;
            let mut body = match branch.rule {
                Rule::Plain => bodies.next().unwrap().1,
                Rule::Clash { depth, right } => {
                    // D a reduces to Unit and D b to Empty. Check both
                    // endpoints before transporting unit along e.
                    let y = k.put(Node::Var)?;
                    let test = predecessor(k, pred, y, depth)?;
                    let (left, right) = if right {
                        (UNIT_TYPE, empty)
                    } else {
                        (empty, UNIT_TYPE)
                    };
                    let d = k.specialize(choose, &[left, right, test], 0)?;
                    let start = k.replace(d, y, a, 0)?;
                    let end = k.replace(d, y, b, 0)?;
                    if !k.equal(start, UNIT_TYPE, 0)? || !k.equal(end, empty, 0)? {
                        return Err(Diagnostic::new(0..0, "index mismatch could not be proved"));
                    }
                    let absurd = transport(k, equality, e, y, d, UNIT)?;
                    let target = result(k, b, branch.constructor.value)?;
                    let var = k.put(Node::Var)?;
                    let motive = k.put(Node::Lam { var, body: target })?;
                    k.cases(
                        absurd,
                        Box::new(Eliminator {
                            family: empty,
                            motive,
                            arms: vec![],
                            recursive: false,
                        }),
                        0,
                    )?
                }
                Rule::Refine {
                    field,
                    depth,
                    value,
                } => {
                    let (pattern, mut base) = bodies.next().unwrap();
                    // At S n the source sees the remaining fields at n.
                    // Transport the whole function of those fields to k,
                    // then apply it to the constructor's actual fields.
                    let later = &branch.fields[field + 1..];
                    for &var in pattern.vars[field..].iter().rev() {
                        base = k.put(Node::Lam { var, body: base })?;
                    }
                    if !later.is_empty() {
                        let y = k.put(Node::Var)?;
                        let at_y = predecessor(k, pred, y, depth)?;
                        let start = k.replace(at_y, y, a, 0)?;
                        let end = k.replace(at_y, y, b, 0)?;
                        if !k.equal(start, value, 0)? || !k.equal(end, branch.fields[field].0, 0)? {
                            return Err(Diagnostic::new(
                                0..0,
                                "index refinement could not be proved",
                            ));
                        }
                        // Replacing the index also freshens the product's
                        // binders, keeping them separate from the arm's fields.
                        let function = k.products(later, ty)?;
                        let target = k.replace(function, branch.fields[field].0, at_y, 0)?;
                        base = transport(k, equality, e, y, target, base)?;
                        for &(arg, _) in later {
                            base = k.apply(base, arg, 0)?;
                        }
                    }
                    base
                }
            };
            body = k.put(Node::Lam { var: e, body })?;
            arms.push(k.lambdas(&branch.fields, body)?);
        }
        let function_type = k.apply_motive(family_motive, family.input, 0)?;
        let function =
            self.finish_match(family, Some(family_motive), function_type, arms, false)?;
        let value = self.kernel.apply(function.value, refl, 0)?;
        Ok(Item { value, ty })
    }
}

fn predecessor(k: &mut Kernel, pred: Id, mut x: Id, depth: usize) -> Result<Id> {
    for _ in 0..depth {
        x = k.apply(pred, x, 0)?;
    }
    Ok(x)
}

fn abstract_two(k: &mut Kernel, first: Id, second: Id, body: Id) -> Result<Id> {
    let body = k.put(Node::Lam { var: second, body })?;
    k.put(Node::Lam { var: first, body })
}

fn transport(k: &mut Kernel, equality: Id, e: Id, y: Id, target: Id, base: Id) -> Result<Id> {
    let proof = k.put(Node::Var)?;
    let motive = abstract_two(k, y, proof, target)?;
    k.cases(
        e,
        Box::new(Eliminator {
            family: equality,
            motive,
            arms: vec![base],
            recursive: false,
        }),
        0,
    )
}
