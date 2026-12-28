// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Coverage at exposed constructor indices. The kernel still receives
//! every arm. Only ordinary equality and empty elimination justify a gap.
mod indices;
mod later;
mod subterm;
mod views;
use super::*;
use alloc::{boxed::Box, vec};
use indices::Indices;
use later::Later;
use views::{constructor_head, small_family};

pub(in crate::check) enum Patterns<'a> {
    Binding(usize),
    Match {
        arms: &'a [Option<&'a Arm>],
        explicit_motive: bool,
    },
}

pub(in crate::check) struct Coverage {
    arms: Vec<Branch>,
    indices: Option<Indices>,
}

#[derive(Clone, Copy)]
pub(in crate::check) struct CoveredFold {
    pub motive: Id,
    pub reflexive: Item,
    at_pack: Id,
}

struct Branch {
    constructor: Item,
    fields: Vec<(Id, Id)>,
    rule: Rule,
}

#[derive(Clone, Copy)]
struct Observers {
    pred: Id,
    distance: Id,
}

struct Solution {
    // A projection (possibly followed by predecessors) at the generic pack y.
    projection: Id,
    value: Id,
}

struct Heads {
    from: Id,
    to: Id,
    carrier: Id,
    high: bool,
}

enum Clash {
    Heads(Heads),
    Later(Later),
}

enum Rule {
    Plain,
    Clash(Clash),
    Refine(BTreeMap<usize, Solution>),
}

impl Checker<'_> {
    pub(in crate::check) fn coverage(
        &mut self,
        family: &Instance,
        at: &Expr,
        patterns: Patterns<'_>,
    ) -> Result<Coverage> {
        self.coverage_selected(family, at, patterns, None)
    }

    pub(in crate::check) fn coverage_selected(
        &mut self,
        family: &Instance,
        at: &Expr,
        patterns: Patterns<'_>,
        selected: Option<&[bool]>,
    ) -> Result<Coverage> {
        let binding = matches!(patterns, Patterns::Binding(_));
        let refine = !matches!(
            patterns,
            Patterns::Match {
                explicit_motive: true,
                ..
            }
        );
        let missing = match patterns {
            Patterns::Binding(_) => true,
            Patterns::Match { arms, .. } => arms.iter().any(Option::is_none),
        };
        let indices = Indices::new(self.kernel, family, missing, selected)?;
        let observers = if indices.is_some() {
            let lib = self.coverage_library()?;
            Some(Observers {
                pred: self.field(lib, &"pred".into())?.value,
                distance: self.field(lib, &"distance".into())?.value,
            })
        } else {
            None
        };
        let k = &mut self.kernel;
        let mut arms = Vec::new();
        let mut needs_proof = false;
        for i in 0..k.family(family.head)?.constructors.len() {
            let mut branch = views::instantiate_constructor(
                k,
                family.head,
                &family.args[..family.parameters],
                i,
            )?;
            let supplied = match patterns {
                Patterns::Binding(key) => key == i,
                Patterns::Match { arms, .. } => arms[i].is_some(),
            };
            let mut rule = Rule::Plain;
            if let (Some(indices), Some(observers)) = (&indices, observers)
                && (!supplied || binding || refine)
            {
                let pack = indices.branch(k, branch.constructor)?;
                rule = indices.compare(k, pack, &branch.fields, !supplied || binding, observers)?;
            }
            match (&rule, supplied) {
                (Rule::Clash(_), false) => needs_proof = true,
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
                (Rule::Clash(_), true) if binding => {
                    return Err(Diagnostic::new(
                        at.span.clone(),
                        "constructor is impossible at this index",
                    ));
                }
                (Rule::Refine(_), true) if refine => needs_proof = true,
                // An explicitly supplied arm still has to check.
                _ => rule = Rule::Plain,
            }
            branch.rule = rule;
            arms.push(branch);
        }
        Ok(Coverage {
            arms,
            indices: indices.filter(|_| needs_proof),
        })
    }
}

// Only constructor heads of the actual standard carrier count. In
// particular, f 0 and f 1 could coincide after the caller supplies f.
fn exposed(k: &Kernel, id: Id) -> Option<(Id, bool)> {
    match *k.get(id) {
        Node::Constructor(BOOL, i) => Some((BOOL, i == bool_index(true))),
        Node::Natural(ref n) => Some((NAT, !matches!(n, Nat::Small(0)))),
        Node::Next { .. } => Some((NAT, true)),
        _ => None,
    }
}

fn mismatch(k: &Kernel, a: Id, b: Id) -> Option<bool> {
    let (i, left) = exposed(k, a)?;
    let (j, right) = exposed(k, b)?;
    (i == j && left != right).then_some(right)
}

// A direct comparison follows one projection on both endpoints of the
// index equality. A repeated endpoint compares two projections of the
// requested pack, which must agree on the constructor's pack.
#[derive(Clone, Copy)]
struct Comparison {
    ty: Id,
    // Two paths can select a payload type using different tag projections.
    other_ty: Option<Id>,
    a: Id,
    b: Id,
    from: Id,
    to: Id,
    nested: bool,
}

impl Comparison {
    fn peel(&mut self, k: &mut Kernel, observers: Observers) -> Result<()> {
        // Recover public naturals before comparing two private counts.
        // This keeps even a large numeric key out of the unary walk.
        if let Some(keys) = &k.symbols
            && self.ty == keys.count
            && let Some(adapters) = keys.adapters
            && k.count_value(self.a).is_some()
            && k.count_value(self.b).is_some()
        {
            (self.from, self.to) = self.observe(k, adapters.raise)?;
            self.a = k.apply(adapters.raise, self.a, 0)?;
            self.b = k.apply(adapters.raise, self.b, 0)?;
            self.ty = NAT;
        }
        while self.ty == NAT
            && exposed(k, self.a) == Some((NAT, true))
            && exposed(k, self.b) == Some((NAT, true))
        {
            // Both paths must use the same observation. At the larger
            // endpoint the distance is zero, and at the smaller it is positive.
            let observe =
                if let (Node::Natural(x), Node::Natural(y)) = (k.get(self.a), k.get(self.b)) {
                    if x == y {
                        break;
                    }
                    let limit = if x > y { self.a } else { self.b };
                    k.apply(observers.distance, limit, 0)?
                } else {
                    observers.pred
                };
            self.a = k.apply(observe, self.a, 0)?;
            self.b = k.apply(observe, self.b, 0)?;
            let direct = self.from == self.to;
            self.from = k.apply(observe, self.from, 0)?;
            self.to = if direct {
                self.from
            } else {
                k.apply(observe, self.to, 0)?
            };
        }
        Ok(())
    }
}

impl Indices {
    fn compare(
        &self,
        k: &mut Kernel,
        pack: Id,
        fields: &[(Id, Id)],
        required: bool,
        observers: Observers,
    ) -> Result<Rule> {
        let mut candidates = Vec::new();
        let mut fallbacks = Vec::new();
        let mut neutral: Vec<Comparison> = Vec::new();
        let mut known = Vec::new();
        let mut work = Vec::new();
        for &Item { value, ty } in self.columns.iter().rev() {
            let a = k.replace(value, self.y, self.target.value, 0)?;
            // Neutral indices can rule out a constructor, but must not
            // change which fields bind at a refined type in supplied arms.
            if !required && !constructor_head(k, a)? {
                continue;
            }
            let b = k.replace(value, self.y, pack, 0)?;
            work.push(Comparison {
                ty,
                other_ty: None,
                a,
                b,
                from: value,
                to: value,
                nested: false,
            });
        }
        while let Some(mut pair) = work.pop() {
            // A projection adds work to the queue without growing the call stack.
            k.spend(1)?;
            // A supplied arm with a closed literal index cannot refine a
            // field here. Avoid walking large numerals in complete matches.
            if !required
                && matches!(
                    k.get(pair.b),
                    Node::Natural(_) | Node::Constructor(BOOL, _) | Node::Literal(_)
                )
            {
                continue;
            }
            // Save the dependent projection before a Boolean observation
            // replaces its carrier with one particular branch.
            if pair.from == pair.to
                && matches!(k.get(pair.b), Node::Var)
                && (pair.nested || constructor_head(k, pair.a)?)
            {
                candidates.push(pair);
            }
            let original = pair.from;
            if !pair.select_type(k, self, pack, &mut fallbacks)? {
                continue;
            }
            pair.peel(k, observers)?;
            if pair.from != original && pair.from == pair.to && matches!(k.get(pair.b), Node::Var) {
                candidates.push(pair);
            }
            let Comparison {
                ty, a, b, from, to, ..
            } = pair;
            if matches!(ty, NAT | BOOL)
                && let Some(high) = mismatch(k, a, b)
            {
                return Ok(Rule::Clash(Clash::Heads(Heads {
                    from,
                    to,
                    carrier: ty,
                    high,
                })));
            }
            if required && let Some(later) = pair.later(k, self, pack, false)? {
                return Ok(Rule::Clash(Clash::Later(later)));
            }
            if required
                && let Node::Row(row) = k.get(ty)
                && matches!(k.get(a), Node::Record(_))
                && matches!(k.get(b), Node::Record(_))
            {
                let row = row.clone();
                for field in row.iter().rev() {
                    let x = k.project(a, &field.name)?;
                    let y = k.project(b, &field.name)?;
                    if x != y {
                        work.push(pair.project(k, &row, &field.name, x, y)?);
                    }
                }
                continue;
            }
            let fixed = constructor_head(k, b)?;
            if fixed
                && !matches!(ty, NAT | BOOL)
                && let Some(clash) = pair.descend(k, self.y, &mut work)?
            {
                return Ok(Rule::Clash(Clash::Heads(clash)));
            }
            // A repetition at either end links two paths. At the other
            // end a constructor may contain the very term it must equal.
            if required && from == to {
                // Two known heads are compared through their fields. Never
                // cross-compare every pair of nodes in a closed index.
                // Peeling a common successor can still expose a variable.
                let known_head = fixed && !matches!(k.get(b), Node::Next { .. });
                let extra = if known_head { &[][..] } else { &known[..] };
                for other in neutral.iter().chain(extra) {
                    if !k.equal(other.ty, ty, 0)? {
                        continue;
                    }
                    let linked = Comparison {
                        ty,
                        other_ty: None,
                        a: other.a,
                        b: a,
                        from: other.from,
                        to: from,
                        nested: true,
                    };
                    if !fixed && k.equal(other.b, b, 0)? {
                        work.push(linked);
                    } else if (fixed || constructor_head(k, other.b)?) && k.equal(other.a, a, 0)? {
                        let mut reverse = Comparison {
                            a: other.b,
                            b,
                            ..linked
                        };
                        reverse.peel(k, observers)?;
                        if let Some(later) = reverse.later(k, self, pack, true)? {
                            return Ok(Rule::Clash(Clash::Later(later)));
                        }
                    }
                }
                if known_head {
                    known.push(pair);
                } else {
                    neutral.push(pair);
                }
            }
        }
        // Check solutions in field order. A later domain can refer to
        // earlier solutions, and must agree for every generic index pack.
        let mut solved = BTreeMap::new();
        let mut map = BTreeMap::new();
        for (i, &(var, domain)) in fields.iter().enumerate() {
            for pair in candidates.iter().filter(|pair| pair.b == var) {
                let ty = k.rewrite(domain, &map, 0)?;
                if k.equal(ty, pair.ty, 0)? {
                    solved.insert(
                        i,
                        Solution {
                            projection: pair.from,
                            value: pair.a,
                        },
                    );
                    map.insert(var, pair.from);
                    break;
                }
            }
        }
        Ok(if solved.is_empty() {
            Rule::Plain
        } else {
            Rule::Refine(solved)
        })
    }
}

impl Coverage {
    pub(super) fn specialized(&self) -> bool {
        self.indices.is_some()
    }

    pub(super) fn index_binders(&self) -> Option<&[(Id, Id)]> {
        self.indices
            .as_ref()
            .map(|indices| indices.binders.as_slice())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "pattern checking needs the caller's resolved names and source scope"
    )]
    pub(in crate::check) fn bind(
        &self,
        checker: &mut Checker<'_>,
        index: usize,
        binders: &[PatternBinder],
        names: &[Option<Symbol>],
        scope: &mut Env,
        defined: &mut BTreeSet<Symbol>,
        at: &Expr,
        depth: usize,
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
        let mut fields = Vec::with_capacity(branch.fields.len());
        let mut map = BTreeMap::new();
        for (i, (name, &(var, ty))) in names.iter().zip(&branch.fields).enumerate() {
            let ty = if map.is_empty() {
                ty
            } else {
                checker.kernel.rewrite(ty, &map, 0)?
            };
            if let Some(annotation) = &binders[i].annotation {
                let written = checker.type_of(annotation, scope, depth)?.0;
                if !checker.kernel.equal(written, ty, 0)? {
                    return Err(Diagnostic::new(
                        annotation.span.clone(),
                        "pattern binder annotation does not match constructor field",
                    ));
                }
            }
            let item = if let Rule::Refine(ref solved) = branch.rule
                && let Some(&Solution { value, .. }) = solved.get(&i)
            {
                map.insert(var, value);
                Item { value, ty }
            } else {
                let value = if map.is_empty() {
                    var
                } else {
                    let value = checker.kernel.put(Node::Var)?;
                    map.insert(var, value);
                    value
                };
                let item = Item { value, ty };
                scope.binders.push(Binder::Checked(item, None));
                vars.push(item.value);
                item
            };
            if let Some(key) = name {
                define(scope, defined, key, item, &at.span)?;
            }
            fields.push(item.value);
        }
        let mut constructor = branch.constructor;
        if !map.is_empty() {
            constructor.ty = checker.kernel.rewrite(constructor.ty, &map, 0)?;
            constructor.value = checker.kernel.rewrite(constructor.value, &map, 0)?;
        }
        Ok(Pattern {
            vars,
            fields,
            constructor,
        })
    }
}

// These private definitions are checked once per request in a fresh scope.
// Neither the spelling of a user's constructors nor a local default picks
// the equality or the discriminators used by coverage.
impl Checker<'_> {
    pub(in crate::check) fn coverage_library(&mut self) -> Result<Item> {
        if let Some(lib) = self.coverage_library {
            return Ok(lib);
        }
        let mut env = Env::default();
        for (name, value) in [("Nat", NAT), ("Bool", BOOL)] {
            env.names.insert(name.into(), Item { value, ty: TYPE });
        }
        let source = parser::parse(include_str!("coverage.sigmal"))?;
        let lib = self.term(&source, &mut env, None, 0)?;
        let distance = self.field(lib, &"distance".into())?;
        self.kernel.distance_step = Some(self.kernel.checked_distance_step(distance.value)?);
        self.coverage_library = Some(lib);
        Ok(lib)
    }

    fn packed_motive(
        &mut self,
        indices: &Indices,
        ty: Id,
        motive: Option<Id>,
        eq: Id,
        refl: Id,
    ) -> Result<CoveredFold> {
        let k = &mut self.kernel;
        let Item {
            value: a,
            ty: carrier,
        } = indices.target;
        let at_pack = k.specialize(eq, &[carrier, a], 0)?;
        let reflexive = Item {
            value: k.specialize(refl, &[carrier, a], 0)?,
            ty: k.apply(at_pack, a, 0)?,
        };
        let x = k.put(Node::Var)?;
        let evidence = k.apply(at_pack, indices.generic, 0)?;
        let at_indices = match motive {
            Some(m) => {
                let mut f = m;
                for &(var, _) in &indices.binders {
                    f = k.apply(f, var, 0)?;
                }
                k.apply(f, x, 0)?
            }
            None => ty,
        };
        let target = k.arrows(&[evidence], at_indices)?;
        let body = k.put(Node::Lam {
            var: x,
            body: target,
        })?;
        Ok(CoveredFold {
            motive: k.lambdas(&indices.binders, body)?,
            reflexive,
            at_pack,
        })
    }

    pub(in crate::check) fn covered_fold(
        &mut self,
        coverage: &Coverage,
        ty: Id,
        motive: Option<Id>,
    ) -> Result<CoveredFold> {
        let indices = coverage.indices.as_ref().expect("covered match");
        let lib = self.coverage_library()?;
        let eq = self.field(lib, &"Eq".into())?.value;
        let refl = self.field(lib, &"Refl".into())?.value;
        self.packed_motive(indices, ty, motive, eq, refl)
    }

    // At the requested index a, apply the complete match to reflexivity.
    // Each branch at b gets an extra argument of type Eq I a b.
    pub(in crate::check) fn covered_result(
        &mut self,
        family: &Instance,
        coverage: &Coverage,
        ty: Id,
        motive: Option<Id>,
        recursive: bool,
        bodies: Vec<(Pattern, Id)>,
    ) -> Result<Item> {
        let Some(indices) = &coverage.indices else {
            return self.transport_result(family, ty, bodies, motive, recursive, Vec::new());
        };
        let lib = self.coverage_library()?;
        let eq = self.field(lib, &"Eq".into())?.value;
        let refl = self.field(lib, &"Refl".into())?.value;
        let empty = self.field(lib, &"Empty".into())?.value;
        let at_nat = self.field(lib, &"atNat".into())?.value;
        let at_bool = self.field(lib, &"atBool".into())?.value;
        let mut proofs = BTreeMap::new();
        for branch in &coverage.arms {
            if let Rule::Clash(Clash::Later(Later { distance, .. })) = branch.rule
                && let alloc::collections::btree_map::Entry::Vacant(slot) = proofs.entry(distance)
            {
                slot.insert(self.no_later(lib, distance)?);
            }
        }
        let packed = self.packed_motive(indices, ty, motive, eq, refl)?;
        let k = &mut self.kernel;
        let at_pack = packed.at_pack;
        let family_motive = packed.motive;
        let mut arms = Vec::new();
        let mut bodies = bodies.into_iter();
        for (index, branch) in coverage.arms.iter().enumerate() {
            let b = indices.branch(k, branch.constructor)?;
            let equality = k.apply(at_pack, b, 0)?;
            let e = k.put(Node::Var)?;
            let proof = Evidence {
                indices,
                b,
                equality,
                e,
            };
            let mut slots = Vec::new();
            let mut body = match &branch.rule {
                Rule::Plain => {
                    let (pattern, body) = bodies.next().unwrap();
                    if recursive {
                        slots.extend_from_slice(&pattern.vars[branch.fields.len()..]);
                    }
                    body
                }
                Rule::Clash(clash) => {
                    if recursive {
                        let fields = branch
                            .fields
                            .iter()
                            .map(|&(var, _)| var)
                            .collect::<Vec<_>>();
                        for _ in k.children(family.input.ty, index, &fields, 0)? {
                            slots.push(k.put(Node::Var)?);
                        }
                    }
                    let absurd = match clash {
                        Clash::Heads(heads) => {
                            let choose = if heads.carrier == NAT {
                                at_nat
                            } else {
                                at_bool
                            };
                            proof.contradict(k, heads, choose, empty)?
                        }
                        Clash::Later(later) => {
                            let eq_nat = k.apply(eq, NAT, 0)?;
                            let refl_nat = k.apply(refl, NAT, 0)?;
                            later.prove(
                                k,
                                &proof,
                                proofs[&later.distance],
                                eq_nat,
                                refl_nat,
                                empty,
                            )?
                        }
                    };
                    let target = match motive {
                        Some(m) => k.apply_motive(m, branch.constructor, 0)?,
                        None => ty,
                    };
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
                Rule::Refine(solved) => {
                    let mut fields = branch.fields.clone();
                    if recursive {
                        // DECISION(2026-12-23): Transport hypotheses with refined fields. Why: their types depend on the same index. Rejected: transporting fields alone (it leaves hypotheses at the old index).
                        let values = fields.iter().map(|&(var, _)| var).collect::<Vec<_>>();
                        for (_, child) in k.children(family.input.ty, index, &values, 0)? {
                            let ty = child.hypothesis(
                                k,
                                &|k, item, depth| k.apply_motive(family_motive, item, depth),
                                0,
                            )?;
                            let slot = k.put(Node::Var)?;
                            fields.push((slot, ty));
                            slots.push(slot);
                        }
                    }
                    // DECISION(2026-12-28): Use the constructor's motive result in a refined arm. Why: the varying index can change there. Rejected: using the caller's result (it exports an ill-typed proof).
                    let target = match motive {
                        Some(m) => k.apply_motive(m, branch.constructor, 0)?,
                        None => ty,
                    };
                    proof.refine(k, &fields, solved, target, bodies.next().unwrap())?
                }
            };
            body = k.put(Node::Lam { var: e, body })?;
            for slot in slots.into_iter().rev() {
                body = k.put(Node::Lam { var: slot, body })?;
            }
            arms.push(k.lambdas(&branch.fields, body)?);
        }
        let function_type = k.apply_motive(family_motive, family.input, 0)?;
        let function =
            self.finish_match(family, Some(family_motive), function_type, arms, recursive)?;
        let value = self
            .kernel
            .apply(function.value, packed.reflexive.value, 0)?;
        Ok(Item { value, ty })
    }
}

// In a branch, e witnesses Eq I a b. All projections used for transport
// must reduce to the intended values at both a and b.
struct Evidence<'a> {
    indices: &'a Indices,
    b: Id,
    equality: Id,
    e: Id,
}

impl Evidence<'_> {
    fn contradict(&self, k: &mut Kernel, clash: &Heads, choose: Id, empty: Id) -> Result<Id> {
        let &Heads { from, to, high, .. } = clash;
        let types = if high {
            [UNIT_TYPE, empty]
        } else {
            [empty, UNIT_TYPE]
        };
        let a = self.indices.target.value;
        let y = self.indices.y;
        let left = k.specialize(choose, &[types[0], types[1], from], 0)?;
        let start = k.replace(left, y, a, 0)?;
        let end = k.replace(left, y, self.b, 0)?;
        let invalid = || Diagnostic::new(0..0, "index mismatch could not be proved");
        if !k.equal(start, UNIT_TYPE, 0)? {
            return Err(invalid());
        }
        let value = transport(k, self.equality, self.e, y, left, UNIT)?;
        if from == to {
            if !k.equal(end, empty, 0)? {
                return Err(invalid());
            }
            return Ok(value);
        }

        // Two paths reach the same constructor field. Transport the
        // identity on Empty along the second path. It now consumes the
        // value obtained by transporting unit along the first path.
        let right = k.specialize(choose, &[types[0], types[1], to], 0)?;
        let start = k.replace(right, y, a, 0)?;
        let other = k.replace(right, y, self.b, 0)?;
        if !k.equal(start, empty, 0)? || !k.equal(end, other, 0)? {
            return Err(invalid());
        }
        let target = k.arrows(&[right], empty)?;
        let var = k.put(Node::Var)?;
        let identity = k.put(Node::Lam { var, body: var })?;
        let consume = transport(k, self.equality, self.e, y, target, identity)?;
        k.apply(consume, value, 0)
    }

    fn refine(
        &self,
        k: &mut Kernel,
        fields: &[(Id, Id)],
        solved: &BTreeMap<usize, Solution>,
        ty: Id,
        arm: (Pattern, Id),
    ) -> Result<Id> {
        let (pattern, mut base) = arm;
        let first = *solved.first_key_value().unwrap().0;
        // Leave the original prefix in scope. Abstract all remaining
        // unsolved fields together, preserving dependencies among them.
        let mut later = Vec::new();
        let mut map = BTreeMap::new();
        let y = self.indices.y;
        for (i, &(var, domain)) in fields.iter().enumerate().skip(first) {
            if let Some(solution) = solved.get(&i) {
                let at_y = solution.projection;
                let start = k.replace(at_y, y, self.indices.target.value, 0)?;
                let end = k.replace(at_y, y, self.b, 0)?;
                if !k.equal(start, solution.value, 0)? || !k.equal(end, var, 0)? {
                    return Err(Diagnostic::new(
                        0..0,
                        "index refinement could not be proved",
                    ));
                }
                map.insert(var, at_y);
            } else {
                later.push((var, domain));
            }
        }
        // DECISION(2026-12-28): Transport a result that still mentions a solved field. Why: it can depend on that field even when no later field remains. Rejected: returning base unconditionally (proof replay fails).
        if later.is_empty() {
            let mut depends = false;
            for &var in map.keys() {
                depends |= k.mentions(ty, var)?;
            }
            if !depends {
                return Ok(base);
            }
        }
        for &var in pattern.vars[first..].iter().rev() {
            base = k.put(Node::Lam { var, body: base })?;
        }
        let function = k.products(&later, ty)?;
        let target = k.rewrite(function, &map, 0)?;
        base = transport(k, self.equality, self.e, y, target, base)?;
        for (arg, _) in later {
            base = k.apply(base, arg, 0)?;
        }
        Ok(base)
    }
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
