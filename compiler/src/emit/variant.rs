// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Lower a checked family fold over caller-owned, child-before-parent nodes.
// DECISION(2026-12-27): Use one node stream for flat and directly recursive variants. Why: a checked fold can use caller-owned storage without an allocator. Rejected: a separate flat variant ABI (it duplicates the boundary).
use super::*;
use crate::{
    VariantField,
    kernel::{Children, Symbol},
};
use alloc::boxed::Box;

fn field_scalar(ty: Id) -> Option<(Scalar, u32)> {
    Some(match ty {
        BOOL => (Scalar::Bool, 1),
        U8 => (Scalar::U8, 8),
        I8 => (Scalar::I8, 8),
        U16 => (Scalar::U16, 16),
        I16 => (Scalar::I16, 16),
        U32 => (Scalar::U32, 32),
        I32 => (Scalar::I32, 32),
        FLOAT32 => (Scalar::Float32, 32),
        U64 => (Scalar::U64, 64),
        I64 => (Scalar::I64, 64),
        FLOAT64 => (Scalar::Float64, 64),
        _ => return None,
    })
}

enum ArmField {
    Scalar { slot: Id, scalar: Scalar, bits: u32 },
    Child { answer: Option<Id> },
}

struct Arm {
    fields: Vec<ArmField>,
    value: Id,
}

type CheckedArms = (Id, Vec<Id>, Id, Vec<Arm>, Option<(Id, Id)>, Option<Id>);

enum TailAction {
    Done(Id),
    Next { child: usize, state: Id },
    If(Id, Box<Self>, Box<Self>),
}

enum OutputField {
    Scalar { value: Id, ty: Id },
    Child(Box<OutputPlan>),
}

struct OutputArm {
    fields: Vec<(Id, VariantField)>,
    plan: Box<OutputPlan>,
}

enum OutputPlan {
    Answer(Id),
    // DECISION(2026-12-27): Select a committed output ordinal before one constructor match. Why: two bound answers can share the same result plan. Rejected: splitting the whole result plan (it duplicates constructor branches).
    SelectAnswer {
        test: Id,
        yes: Id,
        no: Id,
        bind: Id,
        plan: Box<Self>,
    },
    // DECISION(2026-12-27): Plan a nested answer choice before its consumer. Why: one selected ordinal keeps the result match shared. Rejected: splitting the result match (it duplicates constructor branches).
    // shortcut: shared nested choices may duplicate selector code; use a choice DAG if they exhaust the output budget.
    SelectPlan {
        selection: Box<Self>,
        bind: Id,
        plan: Box<Self>,
    },
    Match {
        answer: Id,
        arms: Vec<OutputArm>,
    },
    Constructor {
        tag: usize,
        fields: Vec<OutputField>,
    },
    If(Id, Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ResultMode {
    Scalar(Scalar),
    Same,
    Other,
}

#[derive(Clone)]
enum OutputRef {
    Scratch(String),
    Emitted(String),
}

fn selects_answers(k: &mut Kernel, value: Id, is_answer: impl Fn(Id) -> bool) -> Result<bool> {
    let mut seen = BTreeSet::new();
    let mut work = vec![value];
    while let Some(id) = work.pop() {
        k.step(0)?;
        if is_answer(id) || !seen.insert(id) {
            continue;
        }
        if !matches!(k.get(id), Node::Cases { elim, .. } if elim.family == BOOL) {
            return Ok(false);
        }
        let choice = Choice::find(k, id)?;
        work.extend([choice.yes, choice.no]);
    }
    Ok(true)
}

// DECISION(2026-12-27): Join each strict scalar match before its consumer. Why: independent matches then share their surrounding expression. Rejected: splitting the whole constructor or scalar field (it expands exponentially).
fn scalar_branch(
    k: &mut Kernel,
    value: Id,
    ty: Id,
    inputs: &Inputs,
    answers: &BTreeMap<Id, OutputRef>,
) -> Result<Option<(Id, Id, Id, bool)>> {
    let mut seen = BTreeSet::new();
    let mut work = vec![(value, value, ty, false)];
    while let Some((id, operand, operand_ty, ready)) = work.pop() {
        k.step(0)?;
        if ready {
            return Ok(Some((id, operand, operand_ty, false)));
        }
        if !seen.insert(id) || inputs.contains_key(&id) {
            continue;
        }
        match *k.get(id) {
            Node::Binary(op, left, right) => {
                work.extend([
                    (right, right, op.input, false),
                    (left, left, op.input, false),
                ]);
            }
            Node::App(function, arg) if matches!(k.get(function), Node::Cast(..)) => {
                let Node::Cast(source, _) = *k.get(function) else {
                    unreachable!()
                };
                work.push((arg, arg, source, false));
            }
            Node::App(function, _) | Node::Projection(function, _) => {
                work.push((function, operand, operand_ty, false));
            }
            Node::Cases { subject, .. } if answers.contains_key(&subject) => {
                return Ok(Some((id, operand, operand_ty, true)));
            }
            Node::Cases { subject, ref elim } if elim.family == BOOL => {
                let choice = Choice::find(k, id)?;
                work.push((id, operand, operand_ty, true));
                if choice.yes != choice.no {
                    work.push((subject, subject, BOOL, false));
                }
            }
            // DECISION(2026-12-27): Follow a Boolean selection only when every leaf is a bound answer. Why: unrelated matches need their existing scalar path. Rejected: walking every non-Nat match subject (it regresses existing programs).
            Node::Cases { subject, ref elim } if elim.family != NAT => {
                let subject_is_bool =
                    matches!(k.get(subject), Node::Cases { elim, .. } if elim.family == BOOL);
                if subject_is_bool && selects_answers(k, subject, |id| answers.contains_key(&id))? {
                    work.push((subject, operand, operand_ty, false));
                }
            }
            _ => {}
        }
    }
    Ok(None)
}

fn output_plan(
    k: &mut Kernel,
    value: Id,
    family: Id,
    params: &[Id],
    cases: &[(&str, &[VariantField])],
    answers: &BTreeSet<Id>,
    depth: usize,
) -> Result<OutputPlan> {
    if depth > 64 {
        return Err(Diagnostic::limit("variant result tree is too deep"));
    }
    k.step(0)?;
    if answers.contains(&value) {
        return Ok(OutputPlan::Answer(value));
    }
    if let Node::Cases { subject, .. } = *k.get(value)
        && matches!(k.get(subject), Node::Cases { elim, .. } if elim.family == BOOL)
    {
        let choice = Choice::find(k, subject)?;
        if answers.contains(&choice.yes) && answers.contains(&choice.no) {
            if choice.yes == choice.no {
                let selected = k.replace(value, subject, choice.yes, 0)?;
                return output_plan(k, selected, family, params, cases, answers, depth);
            }
            let bind = k.put(Node::Var)?;
            let selected = k.replace(value, subject, bind, 0)?;
            let mut inner_answers = answers.clone();
            inner_answers.insert(bind);
            return Ok(OutputPlan::SelectAnswer {
                test: choice.subject,
                yes: choice.yes,
                no: choice.no,
                bind,
                plan: Box::new(output_plan(
                    k,
                    selected,
                    family,
                    params,
                    cases,
                    &inner_answers,
                    depth,
                )?),
            });
        }
        if selects_answers(k, subject, |id| answers.contains(&id))? {
            let bind = k.put(Node::Var)?;
            let selected = k.replace(value, subject, bind, 0)?;
            let selection = output_plan(k, subject, family, params, cases, answers, depth + 1)?;
            let mut inner_answers = answers.clone();
            inner_answers.insert(bind);
            let plan = output_plan(
                k,
                selected,
                family,
                params,
                cases,
                &inner_answers,
                depth + 1,
            )?;
            return Ok(OutputPlan::SelectPlan {
                selection: Box::new(selection),
                bind,
                plan: Box::new(plan),
            });
        }
    }
    if let Node::Cases { subject, elim } = k.get(value).clone()
        && answers.contains(&subject)
    {
        if elim.recursive {
            return Err(Diagnostic::unsupported(
                "variant result cannot recursively match a transformed child",
            ));
        }
        let (head, actual_params) = k.spine(elim.family)?;
        if !k.equal(head, family, 0)? || actual_params.len() != params.len() {
            return Err(Diagnostic::unsupported(
                "variant result match uses another family",
            ));
        }
        for (&actual, &required) in actual_params.iter().zip(params) {
            if !k.equal(actual, required, 0)? {
                return Err(Diagnostic::unsupported(
                    "variant result match changes a family parameter",
                ));
            }
        }
        let mut arms = Vec::new();
        for &(key, shapes) in cases {
            let index = k.family(family)?.index(&Symbol::Text(key.into()))?;
            let (_, fields) = k.open_constructor(family, params, index)?;
            if fields.len() != shapes.len() {
                return Err(Diagnostic::unsupported(
                    "variant result match field count differs from export",
                ));
            }
            let slots: Vec<_> = fields.iter().map(|&(slot, _)| slot).collect();
            let mut inner_answers = answers.clone();
            for (&slot, &shape) in slots.iter().zip(shapes) {
                if shape == VariantField::Child {
                    inner_answers.insert(slot);
                }
            }
            let arm = k.force_arm(elim.arms[index], 0)?;
            let branch = k.apply_arguments(arm, &slots, 0)?;
            arms.push(OutputArm {
                fields: slots.into_iter().zip(shapes.iter().copied()).collect(),
                plan: Box::new(output_plan(
                    k,
                    branch,
                    family,
                    params,
                    cases,
                    &inner_answers,
                    depth + 1,
                )?),
            });
        }
        return Ok(OutputPlan::Match {
            answer: subject,
            arms,
        });
    }
    let mut head = value;
    while let Node::App(function, _) | Node::Projection(function, _) = *k.get(head) {
        head = function;
    }
    if matches!(k.get(head), Node::Cases { elim, .. } if elim.family == BOOL) {
        let choice = Choice::find(k, value)?;
        if choice.yes == choice.no {
            let selected = choice.reduce(k, value, true)?;
            return output_plan(k, selected, family, params, cases, answers, depth + 1);
        }
        let yes = choice.reduce(k, value, true)?;
        let no = choice.reduce(k, value, false)?;
        return Ok(OutputPlan::If(
            choice.subject,
            Box::new(output_plan(
                k,
                yes,
                family,
                params,
                cases,
                answers,
                depth + 1,
            )?),
            Box::new(output_plan(
                k,
                no,
                family,
                params,
                cases,
                answers,
                depth + 1,
            )?),
        ));
    }
    // DECISION(2026-12-27): Reify only a bound scalar or a machine Boolean test. Why: these immediate forms have scalar lowering, which still checks their operands. Rejected: a fallback for every non-constructor Bool (it admits unrelated unsupported forms).
    if family == BOOL
        && match *k.get(value) {
            Node::Var => true,
            Node::Binary(op, ..) => op.result() == BOOL,
            _ => false,
        }
    {
        let tag = |key| {
            cases
                .iter()
                .position(|(name, _)| *name == key)
                .ok_or_else(|| {
                    Diagnostic::unsupported("standard Bool constructor has no output tag")
                })
        };
        return Ok(OutputPlan::If(
            value,
            Box::new(OutputPlan::Constructor {
                tag: tag("True")?,
                fields: Vec::new(),
            }),
            Box::new(OutputPlan::Constructor {
                tag: tag("False")?,
                fields: Vec::new(),
            }),
        ));
    }
    let (index, args) = if family == NAT {
        k.select_arm(value, 0)?.ok_or_else(|| {
            Diagnostic::unsupported(
                "variant result must construct its family or return a recursive answer",
            )
        })?
    } else {
        let (head, args) = k.spine(value)?;
        let Node::Constructor(owner, index) = *k.get(head) else {
            return Err(Diagnostic::unsupported(
                "variant result must construct its family or return a recursive answer",
            ));
        };
        if !k.equal(owner, family, 0)? || args.len() < params.len() {
            return Err(Diagnostic::unsupported(
                "variant result uses another family",
            ));
        }
        for (&actual, &required) in args[..params.len()].iter().zip(params) {
            if !k.equal(actual, required, 0)? {
                return Err(Diagnostic::unsupported(
                    "variant result changes a family parameter",
                ));
            }
        }
        (index, args[params.len()..].to_vec())
    };
    let constructor_key = &k.family(family)?.constructors[index].0;
    let tag = cases
        .iter()
        .position(|(key, _)| *constructor_key == Symbol::Text((*key).into()))
        .ok_or_else(|| Diagnostic::unsupported("variant result constructor has no tag"))?;
    let shapes = cases[tag].1;
    if args.len() != shapes.len() {
        return Err(Diagnostic::unsupported(
            "variant result constructor field count differs from export",
        ));
    }
    let mut fields = Vec::new();
    for (&arg, &shape) in args.iter().zip(shapes) {
        fields.push(match shape {
            VariantField::Scalar(scalar) => OutputField::Scalar {
                value: arg,
                ty: scalar.ty(),
            },
            VariantField::Child => OutputField::Child(Box::new(output_plan(
                k,
                arg,
                family,
                params,
                cases,
                answers,
                depth + 1,
            )?)),
        });
    }
    Ok(OutputPlan::Constructor { tag, fields })
}

fn arms(
    k: &mut Kernel,
    unit: &Checked,
    cases: &[(&str, &[VariantField])],
    mode: ResultMode,
    arity: usize,
) -> Result<CheckedArms> {
    let Node::Pi {
        var,
        domain,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "variant export needs one family parameter",
        ));
    };
    let input = k.put(Node::Var)?;
    let mut result_type = k.replace(result, var, input, 0)?;
    let mut action = k.apply(unit.result.value, input, 0)?;
    let seed_input = if arity == 1 {
        let Node::Pi {
            var,
            domain: U32,
            result,
        } = *k.get(result_type)
        else {
            return Err(Diagnostic::unsupported(
                "variant export's extra parameter must be U32",
            ));
        };
        let key = k.put(Node::Var)?;
        result_type = k.replace(result, var, key, 0)?;
        action = k.apply(action, key, 0)?;
        Some(key)
    } else {
        None
    };
    if match mode {
        ResultMode::Scalar(scalar) => !k.equal(result_type, scalar.ty(), 0)?,
        ResultMode::Same => !k.equal(result_type, domain, 0)?,
        ResultMode::Other => k.mentions(result_type, input)?,
    } {
        return Err(Diagnostic::unsupported(match mode {
            ResultMode::Scalar(_) => "variant export result differs from its scalar descriptor",
            ResultMode::Same => "variant result export must return its input family",
            ResultMode::Other => "variant map result must not depend on its input value",
        }));
    }
    let (action, seed) = match *k.get(action) {
        Node::App(fold, seed)
            if matches!(mode, ResultMode::Scalar(_))
                && matches!(k.get(fold), Node::Cases { .. }) =>
        {
            (fold, Some(seed))
        }
        _ => (action, None),
    };
    let (subject, elim) = match k.get(action) {
        Node::Cases { subject, elim } => (*subject, elim.clone()),
        _ => {
            return Err(Diagnostic::unsupported(
                "variant export needs one direct match on its input",
            ));
        }
    };
    let (head, params) = k.spine(domain)?;
    let (parameters, constructor_count) = match k.get(head) {
        Node::Family(def) => (def.parameters, def.constructors.len()),
        _ => {
            return Err(Diagnostic::unsupported(
                "variant parameter must be a family",
            ));
        }
    };
    if subject != input
        || !k.equal(elim.family, domain, 0)?
        || parameters != params.len()
        || constructor_count == 0
        || constructor_count != cases.len()
    {
        return Err(Diagnostic::unsupported(
            "variant tags must cover one closed, unindexed family",
        ));
    }
    let state_motive = if let Some(seed) = seed {
        let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
            return Err(Diagnostic::unsupported(
                "variant accumulator needs a result motive",
            ));
        };
        let Node::Pi {
            domain: state,
            result,
            ..
        } = *k.get(motive)
        else {
            return Err(Diagnostic::unsupported(
                "variant accumulator needs one state",
            ));
        };
        if field_scalar(state).is_none()
            || !k.equal(result, result_type, 0)?
            || !k
                .free_variables(seed)?
                .iter()
                .all(|var| Some(*var) == seed_input)
        {
            return Err(Diagnostic::unsupported(
                "variant accumulator seed needs only its U32 parameter",
            ));
        }
        Some((motive, state))
    } else {
        None
    };

    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for &(tag, expected) in cases {
        if expected.len() > 64 {
            return Err(Diagnostic::unsupported(
                "variant constructor has more than 64 fields",
            ));
        }
        let index = k
            .family(head)?
            .index(&Symbol::Text(tag.into()))
            .map_err(|_| Diagnostic::unsupported(format!("unknown variant constructor {tag}")))?;
        if !seen.insert(index) {
            return Err(Diagnostic::unsupported("duplicate variant constructor tag"));
        }
        let (constructor, fields) = k.open_constructor(head, &params, index)?;
        if !k.equal(constructor.ty, domain, 0)? {
            return Err(Diagnostic::unsupported(
                "variant constructor does not return the input family",
            ));
        }
        if fields.len() != expected.len() {
            return Err(Diagnostic::unsupported(format!(
                "variant constructor {tag} field count differs from export"
            )));
        }
        let field_ids: Vec<_> = fields.iter().map(|&(slot, _)| slot).collect();
        let mut child_ids = Vec::new();
        for (slot, shape) in k.children(domain, index, &field_ids, 0)? {
            match shape {
                Children::Leaf(child) if child.value == slot && k.equal(child.ty, domain, 0)? => {
                    child_ids.push(slot);
                }
                _ => {
                    return Err(Diagnostic::unsupported(
                        "variant export needs direct recursive fields",
                    ));
                }
            }
        }
        let mut arm_fields = Vec::new();
        for ((slot, ty), &required) in fields.into_iter().zip(expected) {
            if child_ids.contains(&slot) {
                if required != VariantField::Child {
                    return Err(Diagnostic::unsupported(format!(
                        "variant constructor {tag} field type differs from export"
                    )));
                }
                arm_fields.push(ArmField::Child { answer: None });
            } else {
                let (scalar, bits) = field_scalar(ty).ok_or_else(|| {
                    Diagnostic::unsupported(format!(
                        "variant constructor {tag} has a non-scalar field"
                    ))
                })?;
                if required != VariantField::Scalar(scalar) {
                    return Err(Diagnostic::unsupported(format!(
                        "variant constructor {tag} field type differs from export"
                    )));
                }
                arm_fields.push(ArmField::Scalar { slot, scalar, bits });
            }
        }
        let mut args = field_ids.clone();
        if elim.recursive {
            for child in child_ids {
                let child_ty = k.apply_motive(
                    elim.motive,
                    Item {
                        value: child,
                        ty: domain,
                    },
                    0,
                )?;
                if !k.equal(
                    child_ty,
                    state_motive.map_or(result_type, |(motive, _)| motive),
                    0,
                )? {
                    return Err(Diagnostic::unsupported(
                        "variant recursive answer has a different result type",
                    ));
                }
                let answer = k.put(Node::Var)?;
                args.push(answer);
                let position = field_ids
                    .iter()
                    .position(|&id| id == child)
                    .expect("checked child field");
                let ArmField::Child {
                    answer: field_answer,
                } = &mut arm_fields[position]
                else {
                    unreachable!()
                };
                *field_answer = Some(answer);
            }
        }
        let arm = k.force_arm(elim.arms[index], 0)?;
        let value = k.apply_arguments(arm, &args, 0)?;
        // FAILED(2026-12-27): Replacing a captured root with each earlier child in a recursive arm -> wrong answers. Now: reject the surviving capture before lowering.
        if elim.recursive && k.mentions(value, input)? {
            return Err(Diagnostic::unsupported(
                "recursive variant arm cannot inspect the original input",
            ));
        }
        let value = k.replace(value, input, constructor.value, 0)?;
        result.push(Arm {
            fields: arm_fields,
            value,
        });
    }
    Ok((
        head,
        params,
        result_type,
        result,
        seed.zip(state_motive.map(|(_, state)| state)),
        seed_input,
    ))
}

fn tail_action(
    k: &mut Kernel,
    arm: &Arm,
    value: Id,
    allowed: &[Id],
    depth: usize,
) -> Result<TailAction> {
    if depth > 64 {
        return Err(Diagnostic::limit("variant accumulator choice is too deep"));
    }
    k.step(0)?;
    let uses_only_fields = |k: &mut Kernel, value| {
        Ok::<_, Diagnostic>(
            k.free_variables(value)?
                .iter()
                .all(|var| allowed.contains(var)),
        )
    };
    if uses_only_fields(k, value)? {
        return Ok(TailAction::Done(value));
    }
    if let Node::App(function, state) = *k.get(value)
        && let Some(child) = arm.fields.iter().position(|field| {
            matches!(field, ArmField::Child { answer: Some(answer) } if *answer == function)
        })
        && uses_only_fields(k, state)?
    {
        return Ok(TailAction::Next { child, state });
    }
    let mut head = value;
    while let Node::App(function, _) | Node::Projection(function, _) = *k.get(head) {
        head = function;
    }
    if matches!(k.get(head), Node::Cases { elim, .. } if elim.family == BOOL) {
        let choice = Choice::find(k, value)?;
        if uses_only_fields(k, choice.subject)? {
            let yes = choice.reduce(k, value, true)?;
            let no = choice.reduce(k, value, false)?;
            if yes == no {
                return tail_action(k, arm, yes, allowed, depth + 1);
            }
            return Ok(TailAction::If(
                choice.subject,
                Box::new(tail_action(k, arm, yes, allowed, depth + 1)?),
                Box::new(tail_action(k, arm, no, allowed, depth + 1)?),
            ));
        }
    }
    Err(Diagnostic::unsupported(
        "variant accumulator needs a terminal scalar or one direct child call",
    ))
}

fn tail_actions(
    k: &mut Kernel,
    arms: &[Arm],
    state_var: Id,
    seed_input: Option<Id>,
) -> Result<Vec<TailAction>> {
    arms.iter()
        .map(|arm| {
            let mut allowed = alloc::vec![state_var];
            allowed.extend(seed_input);
            for field in &arm.fields {
                if let ArmField::Scalar { slot, .. } = field {
                    allowed.push(*slot);
                }
            }
            let value = k.apply(arm.value, state_var, 0)?;
            tail_action(k, arm, value, &allowed, 0)
        })
        .collect()
}

fn emit_tail_action(
    body: &mut Body<'_>,
    k: &mut Kernel,
    action: &TailAction,
    arm: usize,
    size: &str,
    state_type: Id,
    result: Scalar,
) -> Result<()> {
    match action {
        TailAction::Done(value) => {
            let value = body.scalar_bits_with_folds(k, *value, result.ty(), 0)?;
            if result == Scalar::Bool {
                let n = body.calls;
                body.calls += 1;
                writeln!(body.ir, "  %variant_walk_bool{n} = zext i1 {value} to i8\n  store i8 %variant_walk_bool{n}, ptr %out, align 1\n  ret i32 0").unwrap();
            } else {
                writeln!(
                    body.ir,
                    "  store {} {value}, ptr %out, align 1\n  ret i32 0",
                    scalar_width(result.ty())
                )
                .unwrap();
            }
        }
        TailAction::Next { child, state } => {
            let value = body.scalar_bits_with_folds(k, *state, state_type, 0)?;
            let raw = format!("%variant_walk_raw{arm}_{child}");
            let ordinal = if size == "i32" {
                let n = body.calls;
                body.calls += 1;
                let ordinal = format!("%variant_walk_next{n}");
                writeln!(body.ir, "  {ordinal} = trunc i64 {raw} to i32").unwrap();
                ordinal
            } else {
                raw
            };
            writeln!(
                body.ir,
                "  store {} {value}, ptr %variant_state_slot\n  store {size} {ordinal}, ptr %variant_ordinal_slot\n  br label %variant_walk",
                scalar_width(state_type)
            )
            .unwrap();
        }
        TailAction::If(test, yes, no) => {
            body.charge_output(k)?;
            let condition = body.scalar_bits_with_folds(k, *test, BOOL, 0)?;
            let n = body.calls;
            body.calls += 1;
            writeln!(
                body.ir,
                "  br i1 {condition}, label %variant_walk_yes{n}, label %variant_walk_no{n}"
            )
            .unwrap();
            let inputs = body.inputs.clone();
            body.label(format!("variant_walk_yes{n}"));
            emit_tail_action(body, k, yes, arm, size, state_type, result)?;
            body.inputs = inputs.clone();
            body.label(format!("variant_walk_no{n}"));
            emit_tail_action(body, k, no, arm, size, state_type, result)?;
            body.inputs = inputs;
        }
    }
    Ok(())
}

// DECISION(2026-12-27): Check every output constructor before emission. Why: even unused cases determine tag widths during output scans. Rejected: checking only constructed cases (a later scan could decode the wrong shape).
fn output_family(
    k: &mut Kernel,
    ty: Id,
    cases: &[(&str, &[VariantField])],
) -> Result<(Id, Vec<Id>)> {
    let (head, params) = k.spine(ty)?;
    let Node::Family(def) = k.get(head) else {
        return Err(Diagnostic::unsupported(
            "variant map result must be a family",
        ));
    };
    if def.parameters != params.len()
        || def.constructors.is_empty()
        || def.constructors.len() != cases.len()
    {
        return Err(Diagnostic::unsupported(
            "variant output tags must cover one closed, unindexed family",
        ));
    }
    let mut seen = BTreeSet::new();
    for &(key, shapes) in cases {
        if shapes.len() > 64 {
            return Err(Diagnostic::unsupported(
                "variant output constructor has more than 64 fields",
            ));
        }
        let index = k
            .family(head)?
            .index(&Symbol::Text(key.into()))
            .map_err(|_| {
                Diagnostic::unsupported(format!("unknown variant output constructor {key}"))
            })?;
        if !seen.insert(index) {
            return Err(Diagnostic::unsupported(
                "duplicate variant output constructor tag",
            ));
        }
        let (constructor, fields) = k.open_constructor(head, &params, index)?;
        if !k.equal(constructor.ty, ty, 0)? || fields.len() != shapes.len() {
            return Err(Diagnostic::unsupported(format!(
                "variant output constructor {key} differs from export"
            )));
        }
        let field_ids: Vec<_> = fields.iter().map(|&(slot, _)| slot).collect();
        let children = k.children(ty, index, &field_ids, 0)?;
        let mut child_ids = Vec::new();
        for (slot, shape) in children {
            match shape {
                Children::Leaf(child) if child.value == slot && k.equal(child.ty, ty, 0)? => {
                    child_ids.push(slot)
                }
                _ => {
                    return Err(Diagnostic::unsupported(
                        "variant output needs direct recursive fields",
                    ));
                }
            }
        }
        for ((slot, field_ty), &shape) in fields.iter().zip(shapes) {
            let required = if child_ids.contains(slot) {
                VariantField::Child
            } else {
                VariantField::Scalar(
                    field_scalar(*field_ty)
                        .ok_or_else(|| {
                            Diagnostic::unsupported(format!(
                                "variant output constructor {key} has a non-scalar field"
                            ))
                        })?
                        .0,
                )
            };
            if shape != required {
                return Err(Diagnostic::unsupported(format!(
                    "variant output constructor {key} field type differs from export"
                )));
            }
        }
    }
    Ok((head, params))
}

impl Body<'_> {
    fn variant_scalar_bits(
        &mut self,
        k: &mut Kernel,
        value: Id,
        ty: Id,
        answers: &BTreeMap<Id, OutputRef>,
        cases: &[(&str, &[VariantField])],
        depth: usize,
    ) -> Result<String> {
        let size = count_type(self.target);
        if depth > 64 {
            return Err(Diagnostic::limit("variant scalar branch is too deep"));
        }
        // DECISION(2026-12-27): Read a bound Bool answer from its output tag. Why: a recursive answer is a checked output node, not a machine scalar input.
        if ty == BOOL
            && let Some(source) = answers.get(&value)
        {
            let true_tag = cases
                .iter()
                .position(|(key, _)| *key == "True")
                .ok_or_else(|| Diagnostic::unsupported("standard Bool has no True output tag"))?;
            let (ordinal, _) = self.variant_root(source, size);
            let (offset, _) = self.variant_output_node(k, &ordinal, cases, size)?;
            let n = self.calls;
            self.calls += 1;
            writeln!(
                self.ir,
                "  %variant_answer_bool_ptr{n} = getelementptr i64, ptr %output, {size} {offset}\n  %variant_answer_bool_tag{n} = load i64, ptr %variant_answer_bool_ptr{n}, align 1\n  %variant_answer_bool{n} = icmp eq i64 %variant_answer_bool_tag{n}, {true_tag}"
            )
            .unwrap();
            self.charge_output(k)?;
            return Ok(format!("%variant_answer_bool{n}"));
        }
        let mut mentioned = false;
        for &answer in answers.keys() {
            if k.mentions(value, answer)? {
                mentioned = true;
                break;
            }
        }
        if !mentioned {
            return self.scalar_bits_with_folds(k, value, ty, depth);
        }
        let Some((branch, operand, operand_ty, is_answer)) =
            scalar_branch(k, value, ty, &self.inputs, answers)?
        else {
            return self.scalar_bits_with_folds(k, value, ty, depth);
        };
        // shortcut: nested selected-answer choices can duplicate branch bodies; join ordinals first if they exhaust the output budget.
        if !is_answer {
            let choice = Choice::find(k, branch)?;
            if choice.yes == choice.no {
                let selected = choice.reduce(k, value, true)?;
                return self.variant_scalar_bits(k, selected, ty, answers, cases, depth + 1);
            }
            let condition =
                self.variant_scalar_bits(k, choice.subject, BOOL, answers, cases, depth + 1)?;
            let n = self.calls;
            self.calls += 1;
            writeln!(
                self.ir,
                "  br i1 {condition}, label %variant_scalar_yes{n}, label %variant_scalar_no{n}"
            )
            .unwrap();
            self.label(format!("variant_scalar_yes{n}"));
            let yes = choice.reduce(k, operand, true)?;
            let yes = self.variant_scalar_bits(k, yes, operand_ty, answers, cases, depth + 1)?;
            let yes_exit = self.block.clone();
            writeln!(self.ir, "  br label %variant_scalar_join{n}").unwrap();
            self.label(format!("variant_scalar_no{n}"));
            let no = choice.reduce(k, operand, false)?;
            let no = self.variant_scalar_bits(k, no, operand_ty, answers, cases, depth + 1)?;
            let no_exit = self.block.clone();
            writeln!(self.ir, "  br label %variant_scalar_join{n}").unwrap();
            self.label(format!("variant_scalar_join{n}"));
            let result = format!("%variant_scalar_value{n}");
            writeln!(
                self.ir,
                "  {result} = phi {} [ {yes}, %{yes_exit} ], [ {no}, %{no_exit} ]",
                scalar_width(operand_ty)
            )
            .unwrap();
            self.charge_output(k)?;
            if operand == value {
                return Ok(result);
            }
            let var = k.put(Node::Var)?;
            self.inputs.insert(var, (operand_ty, result));
            let rest = k.replace(value, operand, var, 0)?;
            let result = self.variant_scalar_bits(k, rest, ty, answers, cases, depth + 1);
            self.inputs.remove(&var);
            return result;
        }

        let Node::Cases { subject, elim } = k.get(branch).clone() else {
            unreachable!()
        };
        if elim.recursive || elim.arms.len() != cases.len() {
            return Err(Diagnostic::unsupported(
                "variant scalar field needs a direct match on a transformed child",
            ));
        }
        let source = answers.get(&subject).expect("found recursive answer");
        let (ordinal, _) = self.variant_root(source, size);
        let (offset, _) = self.variant_output_node(k, &ordinal, cases, size)?;
        let n = self.calls;
        self.calls += 1;
        writeln!(
            self.ir,
            "  %variant_scalar_tag_ptr{n} = getelementptr i64, ptr %output, {size} {offset}\n  %variant_scalar_tag{n} = load i64, ptr %variant_scalar_tag_ptr{n}, align 1\n  switch i64 %variant_scalar_tag{n}, label %variant_invalid ["
        )
        .unwrap();
        for i in 0..cases.len() {
            writeln!(self.ir, "    i64 {i}, label %variant_scalar_arm{n}_{i}").unwrap();
        }
        self.ir.push_str("  ]\n");
        let saved_inputs = self.inputs.clone();
        let mut exits = Vec::new();
        for (i, &(key, shapes)) in cases.iter().enumerate() {
            self.label(format!("variant_scalar_arm{n}_{i}"));
            self.inputs = saved_inputs.clone();
            let mut branch_answers = answers.clone();
            let (head, params) = k.spine(elim.family)?;
            let index = k.family(head)?.index(&Symbol::Text(key.into()))?;
            let (_, fields) = k.open_constructor(head, &params, index)?;
            if fields.len() != shapes.len() {
                return Err(Diagnostic::unsupported(
                    "variant scalar match field count differs from export",
                ));
            }
            let slots: Vec<_> = fields.iter().map(|&(slot, _)| slot).collect();
            for (j, (&slot, &shape)) in slots.iter().zip(shapes).enumerate() {
                writeln!(
                    self.ir,
                    "  %variant_scalar_field_ptr{n}_{i}_{j} = getelementptr i64, ptr %variant_scalar_tag_ptr{n}, i32 {}\n  %variant_scalar_raw{n}_{i}_{j} = load i64, ptr %variant_scalar_field_ptr{n}_{i}_{j}, align 1",
                    j + 1
                )
                .unwrap();
                let raw = format!("%variant_scalar_raw{n}_{i}_{j}");
                match shape {
                    VariantField::Scalar(scalar) => {
                        let field_ty = scalar.ty();
                        let bits = if scalar_width(field_ty) == "i64" {
                            raw
                        } else {
                            let narrowed = format!("%variant_scalar_field{n}_{i}_{j}");
                            writeln!(
                                self.ir,
                                "  {narrowed} = trunc i64 {raw} to {}",
                                scalar_width(field_ty)
                            )
                            .unwrap();
                            narrowed
                        };
                        self.inputs.insert(slot, (field_ty, bits));
                    }
                    VariantField::Child => {
                        let child = if size == "i32" {
                            let narrowed = format!("%variant_scalar_child{n}_{i}_{j}");
                            writeln!(self.ir, "  {narrowed} = trunc i64 {raw} to i32").unwrap();
                            narrowed
                        } else {
                            raw
                        };
                        branch_answers.insert(slot, OutputRef::Emitted(child));
                    }
                }
            }
            let arm = k.force_arm(elim.arms[index], 0)?;
            let selected = k.apply_arguments(arm, &slots, 0)?;
            let selected = k.replace(operand, branch, selected, 0)?;
            let bits = self.variant_scalar_bits(
                k,
                selected,
                operand_ty,
                &branch_answers,
                cases,
                depth + 1,
            )?;
            let exit = self.block.clone();
            writeln!(self.ir, "  br label %variant_scalar_join{n}").unwrap();
            exits.push((bits, exit));
        }
        self.inputs = saved_inputs;
        self.label(format!("variant_scalar_join{n}"));
        write!(
            self.ir,
            "  %variant_scalar_value{n} = phi {} ",
            scalar_width(operand_ty)
        )
        .unwrap();
        for (i, (bits, exit)) in exits.iter().enumerate() {
            if i != 0 {
                self.ir.push_str(", ");
            }
            write!(self.ir, "[ {bits}, %{exit} ]").unwrap();
        }
        self.ir.push('\n');
        self.charge_output(k)?;
        let result = format!("%variant_scalar_value{n}");
        if operand == value {
            return Ok(result);
        }
        let var = k.put(Node::Var)?;
        self.inputs.insert(var, (operand_ty, result));
        let rest = k.replace(value, operand, var, 0)?;
        let result = self.variant_scalar_bits(k, rest, ty, answers, cases, depth + 1);
        self.inputs.remove(&var);
        result
    }

    fn variant_root(&mut self, source: &OutputRef, size: &str) -> (String, Option<String>) {
        let index = match source {
            OutputRef::Scratch(index) => index,
            OutputRef::Emitted(ordinal) => return (ordinal.clone(), None),
        };
        let n = self.calls;
        self.calls += 1;
        writeln!(
            self.ir,
            "  %variant_pair_index_{n} = shl {size} {index}, 1\n  %variant_answer_ptr_{n} = getelementptr i64, ptr %scratch, {size} %variant_pair_index_{n}\n  %variant_answer_ordinal64_{n} = load i64, ptr %variant_answer_ptr_{n}, align 1\n  %variant_answer_end_ptr_{n} = getelementptr i64, ptr %variant_answer_ptr_{n}, i32 1\n  %variant_answer_end64_{n} = load i64, ptr %variant_answer_end_ptr_{n}, align 1"
        )
        .unwrap();
        if size == "i32" {
            writeln!(
                self.ir,
                "  %variant_answer_ordinal_{n} = trunc i64 %variant_answer_ordinal64_{n} to i32\n  %variant_answer_end_{n} = trunc i64 %variant_answer_end64_{n} to i32"
            )
            .unwrap();
            (
                format!("%variant_answer_ordinal_{n}"),
                Some(format!("%variant_answer_end_{n}")),
            )
        } else {
            (
                format!("%variant_answer_ordinal64_{n}"),
                Some(format!("%variant_answer_end64_{n}")),
            )
        }
    }

    // DECISION(2026-12-27): Scan committed output nodes for a matched ordinal. Why: direct matches can keep the two-word caller scratch ABI. Rejected: packed transient headers (they require output finalization).
    // shortcut: scan from the first output node for each match, add a caller scratch index if large trees need faster lookup.
    fn variant_output_node(
        &mut self,
        k: &mut Kernel,
        ordinal: &str,
        cases: &[(&str, &[VariantField])],
        size: &str,
    ) -> Result<(String, String)> {
        self.charge_output(k)?;
        let n = self.calls;
        self.calls += 1;
        let entry = self.block.clone();
        writeln!(
            self.ir,
            "  %variant_scan_limit{n} = load {size}, ptr %variant_out_cursor_slot\n  %variant_scan_count{n} = load {size}, ptr %variant_out_ordinal_slot\n  %variant_scan_target_ok{n} = icmp ult {size} {ordinal}, %variant_scan_count{n}\n  br i1 %variant_scan_target_ok{n}, label %variant_scan_loop{n}, label %variant_invalid"
        )
        .unwrap();
        self.label(format!("variant_scan_loop{n}"));
        writeln!(
            self.ir,
            "  %variant_scan_offset{n} = phi {size} [ 0, %{entry} ], [ %variant_scan_next{n}, %variant_scan_advance{n} ]\n  %variant_scan_ordinal{n} = phi {size} [ 0, %{entry} ], [ %variant_scan_ordinal_next{n}, %variant_scan_advance{n} ]\n  %variant_scan_in_bounds{n} = icmp ult {size} %variant_scan_offset{n}, %variant_scan_limit{n}\n  br i1 %variant_scan_in_bounds{n}, label %variant_scan_read{n}, label %variant_invalid"
        )
        .unwrap();
        self.label(format!("variant_scan_read{n}"));
        writeln!(
            self.ir,
            "  %variant_scan_ptr{n} = getelementptr i64, ptr %output, {size} %variant_scan_offset{n}\n  %variant_scan_tag{n} = load i64, ptr %variant_scan_ptr{n}, align 1\n  switch i64 %variant_scan_tag{n}, label %variant_invalid ["
        )
        .unwrap();
        for i in 0..cases.len() {
            writeln!(self.ir, "    i64 {i}, label %variant_scan_tag{n}_{i}").unwrap();
        }
        self.ir.push_str("  ]\n");
        for i in 0..cases.len() {
            self.label(format!("variant_scan_tag{n}_{i}"));
            writeln!(self.ir, "  br label %variant_scan_size{n}").unwrap();
        }
        self.label(format!("variant_scan_size{n}"));
        write!(self.ir, "  %variant_scan_width{n} = phi {size} ").unwrap();
        for (i, (_, fields)) in cases.iter().enumerate() {
            if i != 0 {
                self.ir.push_str(", ");
            }
            write!(
                self.ir,
                "[ {}, %variant_scan_tag{n}_{i} ]",
                fields.len() + 1
            )
            .unwrap();
        }
        writeln!(
            self.ir,
            "\n  %variant_scan_remaining{n} = sub {size} %variant_scan_limit{n}, %variant_scan_offset{n}\n  %variant_scan_complete{n} = icmp uge {size} %variant_scan_remaining{n}, %variant_scan_width{n}\n  br i1 %variant_scan_complete{n}, label %variant_scan_valid{n}, label %variant_invalid"
        )
        .unwrap();
        self.label(format!("variant_scan_valid{n}"));
        writeln!(
            self.ir,
            "  %variant_scan_next{n} = add {size} %variant_scan_offset{n}, %variant_scan_width{n}\n  %variant_scan_is_target{n} = icmp eq {size} %variant_scan_ordinal{n}, {ordinal}\n  br i1 %variant_scan_is_target{n}, label %variant_scan_found{n}, label %variant_scan_advance{n}"
        )
        .unwrap();
        self.label(format!("variant_scan_advance{n}"));
        writeln!(
            self.ir,
            "  %variant_scan_ordinal_next{n} = add {size} %variant_scan_ordinal{n}, 1\n  br label %variant_scan_loop{n}"
        )
        .unwrap();
        self.label(format!("variant_scan_found{n}"));
        Ok((
            format!("%variant_scan_offset{n}"),
            format!("%variant_scan_next{n}"),
        ))
    }

    fn variant_output(
        &mut self,
        k: &mut Kernel,
        plan: &OutputPlan,
        answers: &BTreeMap<Id, OutputRef>,
        cases: &[(&str, &[VariantField])],
        size: &str,
    ) -> Result<(String, String)> {
        self.charge_output(k)?;
        let n = self.calls;
        self.calls += 1;
        match plan {
            OutputPlan::Answer(answer) => {
                let source = answers.get(answer).ok_or_else(|| {
                    Diagnostic::unsupported("variant result uses an unbound recursive answer")
                })?;
                let (ordinal, end) = self.variant_root(source, size);
                let end = match end {
                    Some(end) => end,
                    None => self.variant_output_node(k, &ordinal, cases, size)?.1,
                };
                Ok((ordinal, end))
            }
            OutputPlan::SelectAnswer {
                test,
                yes,
                no,
                bind,
                plan,
            } => {
                let condition = self.variant_scalar_bits(k, *test, BOOL, answers, cases, 0)?;
                let yes_source = answers.get(yes).ok_or_else(|| {
                    Diagnostic::unsupported("variant selection uses an unbound recursive answer")
                })?;
                let no_source = answers.get(no).ok_or_else(|| {
                    Diagnostic::unsupported("variant selection uses an unbound recursive answer")
                })?;
                let (yes_ordinal, _) = self.variant_root(yes_source, size);
                let (no_ordinal, _) = self.variant_root(no_source, size);
                let selected = format!("%variant_selected_ordinal{n}");
                writeln!(
                    self.ir,
                    "  {selected} = select i1 {condition}, {size} {yes_ordinal}, {size} {no_ordinal}"
                )
                .unwrap();
                let mut selected_answers = answers.clone();
                selected_answers.insert(*bind, OutputRef::Emitted(selected));
                self.variant_output(k, plan, &selected_answers, cases, size)
            }
            OutputPlan::SelectPlan {
                selection,
                bind,
                plan,
            } => {
                let (ordinal, _) = self.variant_output(k, selection, answers, cases, size)?;
                let mut selected_answers = answers.clone();
                selected_answers.insert(*bind, OutputRef::Emitted(ordinal));
                self.variant_output(k, plan, &selected_answers, cases, size)
            }
            OutputPlan::Match { answer, arms } => {
                let source = answers.get(answer).ok_or_else(|| {
                    Diagnostic::unsupported("variant result matches an unbound answer")
                })?;
                let (ordinal, _) = self.variant_root(source, size);
                let (offset, _) = self.variant_output_node(k, &ordinal, cases, size)?;
                writeln!(
                    self.ir,
                    "  %variant_match_tag_ptr{n} = getelementptr i64, ptr %output, {size} {offset}\n  %variant_match_tag{n} = load i64, ptr %variant_match_tag_ptr{n}, align 1\n  switch i64 %variant_match_tag{n}, label %variant_invalid ["
                )
                .unwrap();
                for i in 0..arms.len() {
                    writeln!(self.ir, "    i64 {i}, label %variant_match_arm{n}_{i}").unwrap();
                }
                self.ir.push_str("  ]\n");
                let saved_inputs = self.inputs.clone();
                let mut exits = Vec::new();
                for (i, arm) in arms.iter().enumerate() {
                    self.label(format!("variant_match_arm{n}_{i}"));
                    self.inputs = saved_inputs.clone();
                    let mut branch_answers = answers.clone();
                    for (j, &(slot, shape)) in arm.fields.iter().enumerate() {
                        writeln!(
                            self.ir,
                            "  %variant_match_field_ptr{n}_{i}_{j} = getelementptr i64, ptr %variant_match_tag_ptr{n}, i32 {}\n  %variant_match_raw{n}_{i}_{j} = load i64, ptr %variant_match_field_ptr{n}_{i}_{j}, align 1",
                            j + 1
                        )
                        .unwrap();
                        match shape {
                            VariantField::Scalar(scalar) => {
                                let ty = scalar.ty();
                                let raw = format!("%variant_match_raw{n}_{i}_{j}");
                                let value = if scalar_width(ty) == "i64" {
                                    raw
                                } else {
                                    let narrowed = format!("%variant_match_value{n}_{i}_{j}");
                                    writeln!(
                                        self.ir,
                                        "  {narrowed} = trunc i64 {raw} to {}",
                                        scalar_width(ty)
                                    )
                                    .unwrap();
                                    narrowed
                                };
                                self.inputs.insert(slot, (ty, value));
                            }
                            VariantField::Child => {
                                let raw = format!("%variant_match_raw{n}_{i}_{j}");
                                let ordinal = if size == "i32" {
                                    let narrowed = format!("%variant_match_child{n}_{i}_{j}");
                                    writeln!(self.ir, "  {narrowed} = trunc i64 {raw} to i32")
                                        .unwrap();
                                    narrowed
                                } else {
                                    raw
                                };
                                branch_answers.insert(slot, OutputRef::Emitted(ordinal));
                            }
                        }
                    }
                    let (result, end) =
                        self.variant_output(k, &arm.plan, &branch_answers, cases, size)?;
                    let exit = self.block.clone();
                    writeln!(self.ir, "  br label %variant_match_join{n}").unwrap();
                    exits.push((result, end, exit));
                }
                self.inputs = saved_inputs;
                self.label(format!("variant_match_join{n}"));
                write!(self.ir, "  %variant_match_ordinal{n} = phi {size} ").unwrap();
                for (i, (ordinal, _, exit)) in exits.iter().enumerate() {
                    if i != 0 {
                        self.ir.push_str(", ");
                    }
                    write!(self.ir, "[ {ordinal}, %{exit} ]").unwrap();
                }
                write!(self.ir, "\n  %variant_match_end{n} = phi {size} ").unwrap();
                for (i, (_, end, exit)) in exits.iter().enumerate() {
                    if i != 0 {
                        self.ir.push_str(", ");
                    }
                    write!(self.ir, "[ {end}, %{exit} ]").unwrap();
                }
                self.ir.push('\n');
                Ok((
                    format!("%variant_match_ordinal{n}"),
                    format!("%variant_match_end{n}"),
                ))
            }
            OutputPlan::If(test, yes, no) => {
                let condition = self.variant_scalar_bits(k, *test, BOOL, answers, cases, 0)?;
                writeln!(
                    self.ir,
                    "  br i1 {condition}, label %variant_yes{n}, label %variant_no{n}"
                )
                .unwrap();
                self.label(format!("variant_yes{n}"));
                let (yes_ordinal, yes_end) = self.variant_output(k, yes, answers, cases, size)?;
                let yes_exit = self.block.clone();
                writeln!(self.ir, "  br label %variant_join{n}").unwrap();
                self.label(format!("variant_no{n}"));
                let (no_ordinal, no_end) = self.variant_output(k, no, answers, cases, size)?;
                let no_exit = self.block.clone();
                writeln!(self.ir, "  br label %variant_join{n}").unwrap();
                self.label(format!("variant_join{n}"));
                writeln!(
                    self.ir,
                    "  %variant_join_ordinal{n} = phi {size} [ {yes_ordinal}, %{yes_exit} ], [ {no_ordinal}, %{no_exit} ]\n  %variant_join_end{n} = phi {size} [ {yes_end}, %{yes_exit} ], [ {no_end}, %{no_exit} ]"
                )
                .unwrap();
                Ok((
                    format!("%variant_join_ordinal{n}"),
                    format!("%variant_join_end{n}"),
                ))
            }
            OutputPlan::Constructor { tag, fields } => {
                let mut children = Vec::new();
                for field in fields {
                    children.push(match field {
                        OutputField::Child(child) => {
                            Some(if let OutputPlan::Answer(answer) = child.as_ref() {
                                let source = answers.get(answer).ok_or_else(|| {
                                    Diagnostic::unsupported(
                                        "variant result uses an unbound recursive answer",
                                    )
                                })?;
                                self.variant_root(source, size).0
                            } else {
                                self.variant_output(k, child, answers, cases, size)?.0
                            })
                        }
                        OutputField::Scalar { .. } => None,
                    });
                }
                writeln!(
                    self.ir,
                    "  %variant_out_cursor{n} = load {size}, ptr %variant_out_cursor_slot\n  %variant_out_ordinal{n} = load {size}, ptr %variant_out_ordinal_slot\n  %variant_out_remaining{n} = sub {size} %output_cap, %variant_out_cursor{n}\n  %variant_out_room{n} = icmp uge {size} %variant_out_remaining{n}, {}\n  br i1 %variant_out_room{n}, label %variant_out_write{n}, label %variant_output_exhausted",
                    fields.len() + 1
                )
                .unwrap();
                self.label(format!("variant_out_write{n}"));
                writeln!(
                    self.ir,
                    "  %variant_out_tag_ptr{n} = getelementptr i64, ptr %output, {size} %variant_out_cursor{n}\n  store i64 {tag}, ptr %variant_out_tag_ptr{n}, align 1"
                )
                .unwrap();
                for (j, field) in fields.iter().enumerate() {
                    let word = match field {
                        OutputField::Child(_) => {
                            let ordinal = children[j].as_ref().expect("planned child");
                            if size == "i32" {
                                let widened = format!("%variant_out_child{n}_{j}");
                                writeln!(self.ir, "  {widened} = zext i32 {ordinal} to i64")
                                    .unwrap();
                                widened
                            } else {
                                ordinal.clone()
                            }
                        }
                        OutputField::Scalar { value, ty } => {
                            let bits =
                                self.variant_scalar_bits(k, *value, *ty, answers, cases, 0)?;
                            if scalar_width(*ty) == "i64" {
                                bits
                            } else {
                                let widened = format!("%variant_out_scalar{n}_{j}");
                                writeln!(
                                    self.ir,
                                    "  {widened} = zext {} {bits} to i64",
                                    scalar_width(*ty)
                                )
                                .unwrap();
                                widened
                            }
                        }
                    };
                    writeln!(
                        self.ir,
                        "  %variant_out_field_ptr{n}_{j} = getelementptr i64, ptr %variant_out_tag_ptr{n}, i32 {}\n  store i64 {word}, ptr %variant_out_field_ptr{n}_{j}, align 1",
                        j + 1
                    )
                    .unwrap();
                }
                writeln!(
                    self.ir,
                    "  %variant_out_cursor_next{n} = add {size} %variant_out_cursor{n}, {}\n  %variant_out_ordinal_next{n} = add {size} %variant_out_ordinal{n}, 1\n  store {size} %variant_out_cursor_next{n}, ptr %variant_out_cursor_slot\n  store {size} %variant_out_ordinal_next{n}, ptr %variant_out_ordinal_slot",
                    fields.len() + 1
                )
                .unwrap();
                Ok((
                    format!("%variant_out_ordinal{n}"),
                    format!("%variant_out_cursor_next{n}"),
                ))
            }
        }
    }
}

pub(crate) fn variant_scalar_ir(
    unit: &Checked,
    name: &str,
    cases: &[(&str, &[VariantField])],
    result: Scalar,
    arity: usize,
    target: Target,
) -> Result<String> {
    if result == Scalar::Unit {
        return Err(Diagnostic::unsupported(
            "variant scalar result cannot be Unit",
        ));
    }
    variant_ir_mode(
        unit,
        name,
        cases,
        None,
        target,
        ResultMode::Scalar(result),
        arity,
    )
}

pub(crate) fn variant_result_ir(
    unit: &Checked,
    name: &str,
    cases: &[(&str, &[VariantField])],
    target: Target,
) -> Result<String> {
    variant_ir_mode(unit, name, cases, Some(cases), target, ResultMode::Same, 0)
}

pub(crate) fn variant_map_ir(
    unit: &Checked,
    name: &str,
    input_cases: &[(&str, &[VariantField])],
    output_cases: &[(&str, &[VariantField])],
    target: Target,
) -> Result<String> {
    variant_ir_mode(
        unit,
        name,
        input_cases,
        Some(output_cases),
        target,
        ResultMode::Other,
        0,
    )
}

fn variant_ir_mode(
    unit: &Checked,
    name: &str,
    cases: &[(&str, &[VariantField])],
    output_cases: Option<&[(&str, &[VariantField])]>,
    target: Target,
    mode: ResultMode,
    arity: usize,
) -> Result<String> {
    // DECISION(2026-12-27): Keep an output ordinal and prefix end for each input node. Why: returning an earlier child must exclude later writes from the returned stream. Rejected: cursor alone (it can leave another node after the root).
    let mut k = unit.kernel.clone();
    let (input_family, input_params, result_type, arms, seed, seed_input) =
        arms(&mut k, unit, cases, mode, arity)?;
    // DECISION(2026-12-27): Validate every node before walking one tail path. Why: a checked accumulator needs its own state at each visit, while the existing scratch word can hold the node offset.
    let tail = seed
        .map(|(seed, state_type)| {
            let state_var = k.put(Node::Var)?;
            Ok::<_, Diagnostic>((
                seed,
                state_type,
                state_var,
                tail_actions(&mut k, &arms, state_var, seed_input)?,
            ))
        })
        .transpose()?;
    let result_family = output_cases.is_some();
    let scalar_result = match mode {
        ResultMode::Scalar(scalar) => Some(scalar),
        _ => None,
    };
    let (family, params) = if let Some(output_cases) = output_cases {
        output_family(&mut k, result_type, output_cases)?
    } else {
        (input_family, input_params)
    };
    let plans = if result_family {
        let mut plans = Vec::new();
        for arm in &arms {
            let answers: BTreeSet<_> = arm
                .fields
                .iter()
                .filter_map(|field| match field {
                    ArmField::Child { answer } => *answer,
                    ArmField::Scalar { .. } => None,
                })
                .collect();
            plans.push(output_plan(
                &mut k,
                arm.value,
                family,
                &params,
                output_cases.expect("output cases"),
                &answers,
                0,
            )?);
        }
        Some(plans)
    } else {
        None
    };
    let size = count_type(target);
    let mut ir = if result_family {
        format!(
            "define i32 @{name}(ptr %nodes, {size} %word_count, ptr %scratch, {size} %scratch_cap, ptr %output, {size} %output_cap, ptr %output_len) {{\n"
        )
    } else if arity == 1 {
        format!(
            "define i32 @{name}(ptr %nodes, {size} %word_count, i32 %arg0, ptr %scratch, {size} %scratch_cap, ptr %out) {{\n"
        )
    } else {
        format!(
            "define i32 @{name}(ptr %nodes, {size} %word_count, ptr %scratch, {size} %scratch_cap, ptr %out) {{\n"
        )
    };
    let mut entry_inputs = BTreeMap::new();
    if let Some(key) = seed_input {
        entry_inputs.insert(key, (U32, "%arg0".into()));
    }
    let mut body = Body::new(&mut ir, entry_inputs.clone(), target);
    writeln!(
        body.ir,
        "  %variant_cursor_slot = alloca {size}
  %variant_ordinal_slot = alloca {size}
  store {size} 0, ptr %variant_cursor_slot
  store {size} 0, ptr %variant_ordinal_slot"
    )
    .unwrap();
    if let Some((_, state_type, _, _)) = &tail {
        writeln!(
            body.ir,
            "  %variant_state_slot = alloca {}",
            scalar_width(*state_type)
        )
        .unwrap();
    }
    if result_family {
        writeln!(
            body.ir,
            "  %variant_out_cursor_slot = alloca {size}\n  %variant_out_ordinal_slot = alloca {size}\n  store {size} 0, ptr %variant_out_cursor_slot\n  store {size} 0, ptr %variant_out_ordinal_slot"
        )
        .unwrap();
    }
    body.ir.push_str("  br label %variant_loop\n");
    body.label("variant_loop".into());
    writeln!(
        body.ir,
        "  %variant_cursor = load {size}, ptr %variant_cursor_slot
  %variant_ordinal = load {size}, ptr %variant_ordinal_slot
  %variant_done = icmp eq {size} %variant_cursor, %word_count
  br i1 %variant_done, label %variant_finish, label %variant_read"
    )
    .unwrap();
    body.label("variant_finish".into());
    writeln!(
        body.ir,
        "  %variant_has_root = icmp ne {size} %variant_ordinal, 0
  br i1 %variant_has_root, label %variant_result, label %variant_invalid"
    )
    .unwrap();
    body.label("variant_result".into());
    if let Some((seed, state_type, _, _)) = &tail {
        let value = body.scalar_bits_with_folds(&mut k, *seed, *state_type, 0)?;
        writeln!(
            body.ir,
            "  %variant_tail_root = sub {size} %variant_ordinal, 1\n  store {size} %variant_tail_root, ptr %variant_ordinal_slot\n  store {} {value}, ptr %variant_state_slot\n  br label %variant_walk",
            scalar_width(*state_type)
        )
        .unwrap();
    } else if result_family {
        writeln!(
            body.ir,
            "  %variant_last = sub {size} %variant_ordinal, 1
  %variant_last_pair = shl {size} %variant_last, 1
  %variant_last_end_index = add {size} %variant_last_pair, 1
  %variant_last_end_ptr = getelementptr i64, ptr %scratch, {size} %variant_last_end_index
  %variant_last_end64 = load i64, ptr %variant_last_end_ptr, align 1"
        )
        .unwrap();
        if size == "i32" {
            body.ir
                .push_str("  %variant_last_end = trunc i64 %variant_last_end64 to i32\n");
        }
        writeln!(
            body.ir,
            "  store {size} {}, ptr %output_len, align 1\n  ret i32 0",
            if size == "i32" {
                "%variant_last_end"
            } else {
                "%variant_last_end64"
            }
        )
        .unwrap();
    } else {
        let scalar = scalar_result.expect("scalar variant result");
        // DECISION(2026-12-27): Store Bool as a full byte. Why: a C _Bool output needs a defined zero or one byte, not an i1 store with unspecified padding.
        let width = if scalar == Scalar::Bool {
            "i8"
        } else {
            scalar_width(scalar.ty())
        };
        writeln!(
            body.ir,
            "  %variant_last = sub {size} %variant_ordinal, 1
  %variant_last_ptr = getelementptr i64, ptr %scratch, {size} %variant_last
  %variant_last_word = load i64, ptr %variant_last_ptr, align 1"
        )
        .unwrap();
        if width == "i64" {
            body.ir
                .push_str("  store i64 %variant_last_word, ptr %out, align 1\n");
        } else {
            writeln!(
                body.ir,
                "  %variant_last_value = trunc i64 %variant_last_word to {width}\n  store {width} %variant_last_value, ptr %out, align 1"
            )
            .unwrap();
        }
        body.ir.push_str("  ret i32 0\n");
    }
    body.label("variant_read".into());
    writeln!(
        body.ir,
        "  %variant_tag_ptr = getelementptr i64, ptr %nodes, {size} %variant_cursor
  %variant_tag = load i64, ptr %variant_tag_ptr, align 1
  switch i64 %variant_tag, label %variant_invalid ["
    )
    .unwrap();
    for i in 0..arms.len() {
        writeln!(body.ir, "    i64 {i}, label %variant_arm{i}").unwrap();
    }
    body.ir.push_str("  ]\n");
    body.label("variant_invalid".into());
    body.ir.push_str("  ret i32 1\n");
    body.label("variant_exhausted".into());
    body.ir.push_str("  ret i32 2\n");
    if result_family {
        body.label("variant_output_exhausted".into());
        body.ir.push_str("  ret i32 3\n");
    }

    for (i, arm) in arms.iter().enumerate() {
        body.label(format!("variant_arm{i}"));
        writeln!(
            body.ir,
            "  %variant_remaining{i} = sub {size} %word_count, %variant_cursor
  %variant_enough{i} = icmp uge {size} %variant_remaining{i}, {}
  br i1 %variant_enough{i}, label %variant_fields{i}, label %variant_invalid",
            arm.fields.len() + 1
        )
        .unwrap();
        body.label(format!("variant_fields{i}"));
        let mut answers = BTreeMap::new();
        for (j, field) in arm.fields.iter().enumerate() {
            writeln!(
                body.ir,
                "  %variant_field_ptr{i}_{j} = getelementptr i64, ptr %variant_tag_ptr, i32 {}
  %variant_raw{i}_{j} = load i64, ptr %variant_field_ptr{i}_{j}, align 1",
                j + 1
            )
            .unwrap();
            match field {
                ArmField::Scalar { slot, scalar, bits } => {
                    if *bits < 64 {
                        writeln!(
                            body.ir,
                            "  %variant_field_ok{i}_{j} = icmp ule i64 %variant_raw{i}_{j}, {}
  br i1 %variant_field_ok{i}_{j}, label %variant_field{i}_{j}, label %variant_invalid",
                            (1u64 << bits) - 1
                        )
                        .unwrap();
                        body.label(format!("variant_field{i}_{j}"));
                    }
                    let value = if *bits == 64 {
                        format!("%variant_raw{i}_{j}")
                    } else {
                        let register = format!("%variant_value{i}_{j}");
                        writeln!(
                            body.ir,
                            "  {register} = trunc i64 %variant_raw{i}_{j} to {}",
                            scalar_width(scalar.ty())
                        )
                        .unwrap();
                        register
                    };
                    body.inputs.insert(*slot, (scalar.ty(), value));
                }
                ArmField::Child { answer } => {
                    let ordinal = if size == "i32" {
                        let widened = format!("%variant_ordinal64{i}_{j}");
                        writeln!(body.ir, "  {widened} = zext i32 %variant_ordinal to i64")
                            .unwrap();
                        widened
                    } else {
                        "%variant_ordinal".into()
                    };
                    writeln!(
                        body.ir,
                        "  %variant_child_ok{i}_{j} = icmp ult i64 %variant_raw{i}_{j}, {ordinal}
  br i1 %variant_child_ok{i}_{j}, label %variant_child{i}_{j}, label %variant_invalid"
                    )
                    .unwrap();
                    body.label(format!("variant_child{i}_{j}"));
                    if let Some(answer) = answer
                        && tail.is_none()
                    {
                        let index = if size == "i32" {
                            let narrowed = format!("%variant_child_index{i}_{j}");
                            writeln!(
                                body.ir,
                                "  {narrowed} = trunc i64 %variant_raw{i}_{j} to i32"
                            )
                            .unwrap();
                            narrowed
                        } else {
                            format!("%variant_raw{i}_{j}")
                        };
                        if result_family {
                            answers.insert(*answer, OutputRef::Scratch(index));
                        } else {
                            let scalar = scalar_result.expect("scalar variant result");
                            let width = scalar_width(scalar.ty());
                            writeln!(
                                body.ir,
                                "  %variant_child_ptr{i}_{j} = getelementptr i64, ptr %scratch, {size} {index}\n  %variant_child_word{i}_{j} = load i64, ptr %variant_child_ptr{i}_{j}, align 1"
                            )
                            .unwrap();
                            let value = if width == "i64" {
                                format!("%variant_child_word{i}_{j}")
                            } else {
                                writeln!(
                                    body.ir,
                                    "  %variant_child_value{i}_{j} = trunc i64 %variant_child_word{i}_{j} to {width}"
                                )
                                .unwrap();
                                format!("%variant_child_value{i}_{j}")
                            };
                            body.inputs.insert(*answer, (scalar.ty(), value));
                        }
                    }
                }
            }
        }
        if result_family {
            writeln!(
                body.ir,
                "  %variant_pair_cap{i} = lshr {size} %scratch_cap, 1
  %variant_room{i} = icmp ult {size} %variant_ordinal, %variant_pair_cap{i}
  br i1 %variant_room{i}, label %variant_compute{i}, label %variant_exhausted"
            )
            .unwrap();
        } else {
            writeln!(
                body.ir,
                "  %variant_room{i} = icmp ult {size} %variant_ordinal, %scratch_cap
  br i1 %variant_room{i}, label %variant_compute{i}, label %variant_exhausted"
            )
            .unwrap();
        }
        body.label(format!("variant_compute{i}"));
        if result_family {
            let (ordinal, end) = body.variant_output(
                &mut k,
                &plans.as_ref().expect("result plans")[i],
                &answers,
                output_cases.expect("output cases"),
                size,
            )?;
            let ordinal64 = if size == "i32" {
                writeln!(
                    body.ir,
                    "  %variant_result_ordinal64{i} = zext i32 {ordinal} to i64"
                )
                .unwrap();
                format!("%variant_result_ordinal64{i}")
            } else {
                ordinal
            };
            let end64 = if size == "i32" {
                writeln!(
                    body.ir,
                    "  %variant_result_end64{i} = zext i32 {end} to i64"
                )
                .unwrap();
                format!("%variant_result_end64{i}")
            } else {
                end
            };
            writeln!(
                body.ir,
                "  %variant_scratch_index{i} = shl {size} %variant_ordinal, 1
  %variant_scratch_ptr{i} = getelementptr i64, ptr %scratch, {size} %variant_scratch_index{i}
  store i64 {ordinal64}, ptr %variant_scratch_ptr{i}, align 1
  %variant_scratch_end_ptr{i} = getelementptr i64, ptr %variant_scratch_ptr{i}, i32 1
  store i64 {end64}, ptr %variant_scratch_end_ptr{i}, align 1"
            )
            .unwrap();
        } else if tail.is_some() {
            let cursor = if size == "i32" {
                writeln!(
                    body.ir,
                    "  %variant_cursor64{i} = zext i32 %variant_cursor to i64"
                )
                .unwrap();
                format!("%variant_cursor64{i}")
            } else {
                "%variant_cursor".into()
            };
            writeln!(
                body.ir,
                "  %variant_offset_ptr{i} = getelementptr i64, ptr %scratch, {size} %variant_ordinal\n  store i64 {cursor}, ptr %variant_offset_ptr{i}, align 1"
            )
            .unwrap();
        } else {
            let scalar = scalar_result.expect("scalar variant result");
            let value = body.scalar_bits_with_folds(&mut k, arm.value, scalar.ty(), 0)?;
            let width = scalar_width(scalar.ty());
            let answer = if width == "i64" {
                value
            } else {
                writeln!(
                    body.ir,
                    "  %variant_answer{i} = zext {width} {value} to i64"
                )
                .unwrap();
                format!("%variant_answer{i}")
            };
            writeln!(
                body.ir,
                "  %variant_answer_ptr{i} = getelementptr i64, ptr %scratch, {size} %variant_ordinal\n  store i64 {answer}, ptr %variant_answer_ptr{i}, align 1"
            )
            .unwrap();
        }
        body.inputs = entry_inputs.clone();
        writeln!(
            body.ir,
            "  %variant_cursor_next{i} = add {size} %variant_cursor, {}
  %variant_ordinal_next{i} = add {size} %variant_ordinal, 1
  store {size} %variant_cursor_next{i}, ptr %variant_cursor_slot
  store {size} %variant_ordinal_next{i}, ptr %variant_ordinal_slot
  br label %variant_loop",
            arm.fields.len() + 1
        )
        .unwrap();
    }
    if let Some((_, state_type, state_var, actions)) = &tail {
        let state_width = scalar_width(*state_type);
        body.label("variant_walk".into());
        writeln!(
            body.ir,
            "  %variant_walk_ordinal = load {size}, ptr %variant_ordinal_slot\n  %variant_walk_state = load {state_width}, ptr %variant_state_slot\n  %variant_walk_offset_ptr = getelementptr i64, ptr %scratch, {size} %variant_walk_ordinal\n  %variant_walk_offset64 = load i64, ptr %variant_walk_offset_ptr, align 1"
        )
        .unwrap();
        let offset = if size == "i32" {
            body.ir
                .push_str("  %variant_walk_offset = trunc i64 %variant_walk_offset64 to i32\n");
            "%variant_walk_offset"
        } else {
            "%variant_walk_offset64"
        };
        writeln!(
            body.ir,
            "  %variant_walk_tag_ptr = getelementptr i64, ptr %nodes, {size} {offset}\n  %variant_walk_tag = load i64, ptr %variant_walk_tag_ptr, align 1\n  switch i64 %variant_walk_tag, label %variant_invalid ["
        )
        .unwrap();
        for i in 0..arms.len() {
            writeln!(body.ir, "    i64 {i}, label %variant_walk_arm{i}").unwrap();
        }
        body.ir.push_str("  ]\n");
        for (i, (arm, action)) in arms.iter().zip(actions).enumerate() {
            body.label(format!("variant_walk_arm{i}"));
            body.inputs
                .insert(*state_var, (*state_type, "%variant_walk_state".into()));
            for (j, field) in arm.fields.iter().enumerate() {
                writeln!(
                    body.ir,
                    "  %variant_walk_field_ptr{i}_{j} = getelementptr i64, ptr %variant_walk_tag_ptr, i32 {}\n  %variant_walk_raw{i}_{j} = load i64, ptr %variant_walk_field_ptr{i}_{j}, align 1",
                    j + 1
                )
                .unwrap();
                if let ArmField::Scalar { slot, scalar, bits } = field {
                    let value = if *bits == 64 {
                        format!("%variant_walk_raw{i}_{j}")
                    } else {
                        let value = format!("%variant_walk_value{i}_{j}");
                        writeln!(
                            body.ir,
                            "  {value} = trunc i64 %variant_walk_raw{i}_{j} to {}",
                            scalar_width(scalar.ty())
                        )
                        .unwrap();
                        value
                    };
                    body.inputs.insert(*slot, (scalar.ty(), value));
                }
            }
            emit_tail_action(
                &mut body,
                &mut k,
                action,
                i,
                size,
                *state_type,
                scalar_result.expect("scalar accumulator result"),
            )?;
            body.inputs = entry_inputs.clone();
        }
    }
    body.finish();
    ir.push_str("}\n");
    Ok(ir)
}
