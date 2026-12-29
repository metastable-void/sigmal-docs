// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A requested ABI determines how many curried arguments to expose.
use crate::{
    Checked, Diagnostic, Result, Scalar, Target,
    kernel::{
        BOOL, BYTES, FLOAT32, FLOAT64, FOLD_BYTES, Field, I8, I16, I32, I64, Id, Item, Kernel,
        MEMORY, NAT, Node, Op, U8, U16, U32, U64, WordOp, bool_index,
    },
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt::Write;

/// Check the export request independently of the source and the function's type.
pub fn validate_export(name: &str, arity: usize) -> Result<()> {
    if name.is_empty()
        || name.len() > 255
        || !name.as_bytes()[0].is_ascii_alphabetic()
        || matches!(name, "main" | "memory")
        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err(Diagnostic::unsupported(
            "use a letter-led ASCII identifier of at most 255 bytes other than main or memory",
        ));
    }
    if arity > 64 {
        return Err(Diagnostic::unsupported("export arity exceeds 64"));
    }
    Ok(())
}

mod calls;
pub use calls::llvm_ir;
pub(crate) use calls::llvm_ir_for;
pub(crate) use calls::record_ir;
mod c_abi;
pub(crate) use c_abi::c_abi_ir;
mod nat;
pub(crate) use nat::nat_ir;
mod program;
pub use program::RetainedSession;
pub(crate) use program::{
    SessionKind, eval_program_with_words, int_program_ir, nat_program_ir, program_ir,
    retained_program_ir, session_kind, validate_pure_program_with_words, validate_session_program,
};
mod list;
pub(crate) use list::list_ir;
mod variant;
pub(crate) use variant::{variant_map_ir, variant_result_ir, variant_scalar_ir};

type Inputs = BTreeMap<Id, (Id, String)>;

fn record_type<S: AsRef<str>>(fields: &[(S, Scalar)]) -> String {
    let mut ty = String::from("{ ");
    for (i, (_, scalar)) in fields.iter().enumerate() {
        if i != 0 {
            ty.push_str(", ");
        }
        ty.push_str(scalar.abi());
    }
    ty.push_str(" }");
    ty
}

fn record_row<S: AsRef<str>>(k: &mut Kernel, fields: &[(S, Scalar)]) -> Result<Id> {
    let mut row = Vec::new();
    for (name, scalar) in fields {
        row.push(Field {
            name: name.as_ref().into(),
            var: k.put(Node::Var)?,
            ty: scalar.ty(),
        });
    }
    k.put(Node::Row(row))
}

impl Scalar {
    fn ty(self) -> Id {
        match self {
            Self::Unit => crate::kernel::UNIT_TYPE,
            Self::Bool => BOOL,
            Self::I8 => I8,
            Self::I16 => I16,
            Self::I32 => I32,
            Self::I64 => I64,
            Self::U8 => U8,
            Self::U16 => U16,
            Self::U32 => U32,
            Self::U64 => U64,
            Self::Float32 => FLOAT32,
            Self::Float64 => FLOAT64,
        }
    }

    fn abi(self) -> &'static str {
        match self {
            Self::Unit => "void",
            Self::Bool => "i1",
            Self::U8 | Self::I8 => "i8",
            Self::U16 | Self::I16 => "i16",
            Self::U32 | Self::I32 => "i32",
            Self::U64 | Self::I64 => "i64",
            Self::Float32 => "float",
            Self::Float64 => "double",
        }
    }

    fn extension(self, target: Target) -> Option<&'static str> {
        if target == Target::AArch64 {
            return None;
        }
        match self {
            Self::Bool | Self::U8 | Self::U16 => Some("zeroext"),
            Self::I8 | Self::I16 => Some("signext"),
            _ => None,
        }
    }

    fn bit_width(self) -> Option<&'static str> {
        match self {
            Self::Float32 => Some("i32"),
            Self::Float64 => Some("i64"),
            _ => None,
        }
    }
}

// Internal control flow carries floating-point payloads in integer registers.
fn scalar_width(ty: Id) -> &'static str {
    match ty {
        BOOL => "i1",
        U8 | I8 => "i8",
        U16 | I16 => "i16",
        U32 | I32 | FLOAT32 => "i32",
        U64 | I64 | FLOAT64 => "i64",
        _ => unreachable!(),
    }
}

// DECISION(2026-12-28): Share the fixed-register scalar set across folds. Why: Unit has no loop register, while each listed type has one LLVM bit width.
fn machine_scalar(ty: Id) -> bool {
    matches!(
        ty,
        BOOL | U8 | U16 | U32 | U64 | I8 | I16 | I32 | I64 | FLOAT32 | FLOAT64
    )
}

fn scalar_inputs(
    k: &mut Kernel,
    parameters: impl Iterator<Item = Scalar>,
) -> Result<(Inputs, Vec<Id>)> {
    let mut inputs = BTreeMap::new();
    let mut args = Vec::new();
    for (i, param) in parameters.enumerate() {
        let id = k.put(Node::Var)?;
        let prefix = if param.bit_width().is_some() {
            "bits"
        } else {
            "arg"
        };
        inputs.insert(id, (param.ty(), format!("%{prefix}{i}")));
        args.push(id);
    }
    Ok((inputs, args))
}

fn apply_scalars(
    k: &mut Kernel,
    mut item: Item,
    args: impl Iterator<Item = (Id, Scalar)>,
) -> Result<Item> {
    for (i, (x, param)) in args.enumerate() {
        let Node::Pi {
            var,
            domain,
            result,
        } = *k.get(item.ty)
        else {
            return Err(Diagnostic::unsupported(
                "export expects more parameters than the source provides",
            ));
        };
        if domain != param.ty() {
            return Err(Diagnostic::unsupported(format!(
                "export parameter {} must have type {param:?}",
                i + 1
            )));
        }
        item.ty = k.replace(result, var, x, 0)?;
        item.value = k.apply(item.value, x, 0)?;
    }
    Ok(item)
}

// A scalar term can have different values under different choices.
// Inputs stay fixed across every branch.
type Scope = Option<usize>;
type Slot = (Scope, Id);

struct Operand {
    ty: Id,
    name: String,
    facts: BTreeSet<usize>,
}

struct Assumption {
    parent: Scope,
    subject: Id,
    arm: bool,
}

impl Assumption {
    fn lookup(
        k: &mut Kernel,
        path: &[Self],
        mut scope: Scope,
        test: Id,
    ) -> Result<Option<(bool, Scope)>> {
        while let Some(i) = scope {
            let fact = &path[i];
            if k.equal(fact.subject, test, 0)? {
                return Ok(Some((fact.arm, scope)));
            }
            scope = fact.parent;
        }
        Ok(None)
    }
}

fn emit_value(
    k: &mut Kernel,
    value: Id,
    result_ty: Id,
    inputs: &Inputs,
    next: &mut usize,
    ir: &mut String,
) -> Result<String> {
    enum Task {
        Visit,
        Alias(Id, Scope),
        Cast(&'static str, Id, &'static str),
        Binary(WordOp, Id, Id),
        Select(Id, Slot, Slot),
    }
    use Task::*;
    let mut path = Vec::<Assumption>::new();
    let mut names: BTreeMap<Slot, Operand> = BTreeMap::new();
    let mut stack = vec![((None, value), result_ty, Visit)];
    let mut register = || {
        let reg = format!("%v{next}");
        *next += 1;
        reg
    };
    while let Some((slot @ (scope, id), ty, task)) = stack.pop() {
        let mut lookup = |(mut scope, id): Slot| -> Result<Option<&Operand>> {
            loop {
                k.step(0)?;
                if let Some(value) = names.get(&(scope, id)) {
                    return Ok(Some(value));
                }
                let Some(i) = scope else { return Ok(None) };
                scope = path[i].parent;
            }
        };
        if let Some(actual) = lookup(slot)? {
            if actual.ty != ty {
                return Err(Diagnostic::unsupported(
                    "inconsistent runtime operand width",
                ));
            }
            continue;
        }
        let mut facts = BTreeSet::new();
        let mut read = |key| -> Result<&str> {
            let operand = lookup(key)?.unwrap();
            facts.extend(&operand.facts);
            Ok(&operand.name)
        };
        let name = match task {
            Visit => match *k.get(id) {
                Node::Var => {
                    let Some((_, name)) = inputs.get(&id).filter(|(t, _)| *t == ty) else {
                        return Err(Diagnostic::unsupported("expected a matching scalar input"));
                    };
                    name.clone()
                }
                Node::Word(t, n) if t == ty => n.to_string(),
                // The body keeps floats in integer registers. Only the
                // ABI boundary needs an LLVM bitcast.
                Node::Float32(n) if ty == FLOAT32 => n.to_string(),
                Node::Float64(n) if ty == FLOAT64 => n.to_string(),
                Node::App(f, x) if matches!(k.get(f), Node::Cast(_, dest) if *dest == ty) => {
                    let Node::Cast(source, _) = *k.get(f) else {
                        unreachable!()
                    };
                    let task = match (source, ty) {
                        (U8, U32) => Cast("zext i8", x, "i32"),
                        (U32, U8) => Cast("trunc i32", x, "i8"),
                        (U16, U32) => Cast("zext i16", x, "i32"),
                        (U32, U16) => Cast("trunc i32", x, "i16"),
                        (U32, U64) => Cast("zext i32", x, "i64"),
                        (U64, U32) => Cast("trunc i64", x, "i32"),
                        (I8, I32) => Cast("sext i8", x, "i32"),
                        (I16, I32) => Cast("sext i16", x, "i32"),
                        (I32, I64) => Cast("sext i32", x, "i64"),
                        // Same-width bit views already share an integer register.
                        _ => Alias(x, None),
                    };
                    stack.extend([(slot, ty, task), ((scope, x), source, Visit)]);
                    continue;
                }
                Node::Constructor(BOOL, i) if ty == BOOL && i == bool_index(false) => {
                    "false".into()
                }
                Node::Constructor(BOOL, i) if ty == BOOL && i == bool_index(true) => "true".into(),
                Node::Cases { .. } | Node::App(..) | Node::Projection(..)
                    if inputs.contains_key(&id) =>
                {
                    let (input_ty, name) = &inputs[&id];
                    if *input_ty != ty {
                        return Err(Diagnostic::unsupported(
                            "inconsistent runtime operand width",
                        ));
                    }
                    name.clone()
                }
                Node::Binary(op, a, b) if ty == op.result() => {
                    stack.extend([
                        (slot, ty, Binary(op, a, b)),
                        ((scope, b), op.input, Visit),
                        ((scope, a), op.input, Visit),
                    ]);
                    continue;
                }
                _ => {
                    let mut choice = Choice::find(k, id)?;
                    if scope.is_none()
                        && let Some(direct) = choice.projected(k, id, inputs)?
                    {
                        choice = direct;
                    }
                    if choice.yes != choice.no && (choice.id != id || scope.is_some()) {
                        choice = choice.innermost(k, inputs)?;
                    }
                    let test = choice.subject;
                    // Identical arms need no assumption. Splitting here
                    // would duplicate the rest of a shared computation.
                    let known = if choice.yes == choice.no {
                        Some((true, None))
                    } else {
                        Assumption::lookup(k, &path, scope, test)?
                    };
                    if let Some((arm, fact)) = known {
                        let selected = choice.reduce(k, id, arm)?;
                        stack.extend([
                            (slot, ty, Alias(selected, fact)),
                            ((scope, selected), ty, Visit),
                        ]);
                        continue;
                    }
                    let mut branch = |arm| -> Result<Slot> {
                        let value = choice.reduce(k, id, arm)?;
                        if choice.id == id {
                            // A direct scalar select can share both arms'
                            // computations with the surrounding expression.
                            return Ok((scope, value));
                        }
                        path.push(Assumption {
                            parent: scope,
                            subject: test,
                            arm,
                        });
                        Ok((Some(path.len() - 1), value))
                    };
                    let yes = branch(true)?;
                    let no = branch(false)?;
                    stack.extend([
                        (slot, ty, Select(test, yes, no)),
                        (no, ty, Visit),
                        (yes, ty, Visit),
                        ((scope, test), BOOL, Visit),
                    ]);
                    continue;
                }
            },
            Alias(other, fact) => {
                let name = read((scope, other))?.to_string();
                facts.extend(fact);
                name
            }
            Cast(op, arg, ty) => {
                let reg = register();
                writeln!(ir, "  {reg} = {op} {} to {ty}", read((scope, arg))?).unwrap();
                reg
            }
            Binary(op, a, b) => {
                let left = read((scope, a))?;
                let mut right = read((scope, b))?;
                let masked;
                let bits = op.operands().bits;
                if matches!(op.kind, Op::Shl | Op::Shr) {
                    // LLVM shifts by the word width or more produce poison.
                    masked = register();
                    writeln!(ir, "  {masked} = and i{bits} {right}, {}", bits - 1).unwrap();
                    right = &masked;
                }
                let reg = register();
                writeln!(ir, "  {reg} = {} i{bits} {left}, {right}", instruction(op)).unwrap();
                reg
            }
            Select(subject, yes, no) => {
                // All supported instructions are pure and defined for every input.
                let ty = scalar_width(ty);
                let reg = register();
                writeln!(
                    ir,
                    "  {reg} = select i1 {}, {ty} {}, {ty} {}",
                    read((scope, subject))?,
                    read(yes)?,
                    read(no)?
                )
                .unwrap();
                reg
            }
        };
        // A select discharges the facts introduced by its branches. All
        // remaining facts are ancestors, numbered from oldest to newest.
        // Share the result below the last decision it actually used.
        facts.retain(|&i| Some(i) <= scope);
        for _ in &facts {
            k.step(0)?;
        }
        let key = (facts.last().copied(), id);
        names.insert(key, Operand { ty, name, facts });
    }
    Ok(names.remove(&(None, value)).unwrap().name)
}

// Follow the receiver of a stuck application, projection or match to
// the Bool that picks its value. Only the emission arena sees the split.
struct Choice {
    id: Id,
    subject: Id,
    yes: Id,
    no: Id,
}

impl Choice {
    // A projection can share the operands of a comparison directly
    // when both fields only compute with those words, inputs and literals.
    // A further choice may depend on the branch. Keep its assumption.
    fn projected(&self, k: &mut Kernel, id: Id, inputs: &Inputs) -> Result<Option<Self>> {
        let Node::Projection(obj, key) = k.get(id) else {
            return Ok(None);
        };
        if *obj != self.id {
            return Ok(None);
        }
        let field = |arm| {
            let Node::Record(fields) = k.get(arm) else {
                return None;
            };
            fields.iter().find(|(name, _)| name == key).map(|(_, v)| *v)
        };
        let (Some(yes), Some(no)) = (field(self.yes), field(self.no)) else {
            return Ok(None);
        };
        // The test runs before either field. Share everything it must
        // compute, stopping at choices. A bare match in the test must
        // still split here so its arms retain the decision that chose them.
        let mut seen = BTreeSet::new();
        let mut work = vec![self.subject];
        while let Some(leaf) = Self::first_choice(k, inputs, &mut seen, &mut work)? {
            if matches!(k.get(leaf), Node::Cases { .. }) {
                return Ok(None);
            }
        }
        work.extend([no, yes]);
        if Self::first_choice(k, inputs, &mut seen, &mut work)?.is_some() {
            return Ok(None);
        }
        Ok(Some(Self {
            id,
            subject: self.subject,
            yes,
            no,
        }))
    }

    fn find(k: &mut Kernel, mut id: Id) -> Result<Self> {
        loop {
            k.step(0)?;
            id = match *k.get(id) {
                Node::Cases { subject, ref elim } if elim.family == BOOL => {
                    let yes = elim.arms[bool_index(true)];
                    let no = elim.arms[bool_index(false)];
                    let yes_value = k.force_arm(yes, 0)?;
                    return Ok(Self {
                        id,
                        subject,
                        yes: yes_value,
                        no: if yes == no {
                            yes_value
                        } else {
                            k.force_arm(no, 0)?
                        },
                    });
                }
                Node::App(f, _) => f,
                Node::Projection(obj, _) => obj,
                Node::Cases { subject, .. } => subject,
                _ => {
                    return Err(Diagnostic::unsupported(
                        "export did not reduce to machine arithmetic",
                    ));
                }
            };
        }
    }

    // Follow scalar operands, never an unapplied function body.
    fn first_choice(
        k: &mut Kernel,
        inputs: &Inputs,
        seen: &mut BTreeSet<Id>,
        work: &mut Vec<Id>,
    ) -> Result<Option<Id>> {
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            k.step(0)?;
            if inputs.contains_key(&id) {
                continue;
            }
            match *k.get(id) {
                Node::Var | Node::Word(..) | Node::Float32(_) | Node::Float64(_) => {}
                Node::Binary(_, a, b) => work.extend([b, a]),
                Node::App(f, x) if matches!(k.get(f), Node::Cast(..)) => work.push(x),
                _ => return Ok(Some(id)),
            }
        }
        Ok(None)
    }

    // Keep every assumption free of choices. A comparison on a selected
    // word may equal a previous test only after selecting that word.
    fn innermost(mut self, k: &mut Kernel, inputs: &Inputs) -> Result<Self> {
        let mut seen = BTreeSet::new();
        let mut work = vec![self.subject];
        while let Some(id) = Self::first_choice(k, inputs, &mut seen, &mut work)? {
            self = Self::find(k, id)?;
            work.clear();
            work.push(self.subject);
        }
        Ok(self)
    }

    fn reduce(&self, k: &mut Kernel, root: Id, arm: bool) -> Result<Id> {
        let value = if arm { self.yes } else { self.no };
        // Apply a selected function directly so both arms keep the
        // original argument DAG. A rewrite could rebuild all of it.
        if self.id == root {
            return Ok(value);
        }
        if let Node::App(f, x) = *k.get(root)
            && f == self.id
        {
            return k.apply(value, x, 0);
        }
        k.replace(root, self.id, value, 0)
    }
}

// Find the word tested by the checked fromWord conversion. Equality with
// that conversion, below, decides whether this candidate is its input.
// shortcut: inspect 16 wrappers, extend the walk if deeper checked conversions need this lowering.
fn word_nat_candidate(k: &Kernel, mut id: Id) -> Option<Id> {
    for _ in 0..16 {
        id = match k.get(id) {
            Node::Projection(base, _) => *base,
            Node::Cases { subject, .. } => *subject,
            Node::Binary(
                WordOp {
                    kind: Op::Eq,
                    input: U64,
                },
                word,
                zero,
            ) if matches!(k.get(*zero), Node::Word(U64, 0)) => return Some(*word),
            _ => return None,
        };
    }
    None
}

struct WordFold {
    word: Id,
    zero: Id,
    next: Id,
    acc: Id,
    pred: Id,
    reverse: bool,
}

fn word_backed_nat(k: &mut Kernel, subject: Id) -> Result<Option<Id>> {
    let Some(word) = word_nat_candidate(k, subject) else {
        return Ok(None);
    };
    let from_word = crate::check::word_nat_u64(k)?;
    let expected = k.apply(from_word, word, 0)?;
    Ok(k.equal(subject, expected, 0)?.then_some(word))
}

fn word_fold(k: &mut Kernel, result: Id, output_ty: Id) -> Result<Option<WordFold>> {
    let (fold, trailing) = k.spine(result)?;
    let Node::Cases { subject, elim } = k.get(fold).clone() else {
        return Ok(None);
    };
    if elim.family != NAT {
        return Ok(None);
    }
    let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
        return Ok(None);
    };
    let mut result_ty = motive;
    for &arg in &trailing {
        let Node::Pi { var, result, .. } = *k.get(result_ty) else {
            return Ok(None);
        };
        result_ty = k.replace(result, var, arg, 0)?;
    }
    let output_matches = if trailing.is_empty() {
        result_ty == output_ty
    } else {
        k.equal(result_ty, output_ty, 0)?
    };
    if !output_matches {
        return Ok(None);
    }
    let family = k.family(NAT)?;
    let mut zero = elim.arms[family.index(&"Zero".into())?];
    let step = elim.arms[family.index(&"S".into())?];
    if trailing.len() > 1 && tail_word_fold(k, result, output_ty)?.is_some() {
        return Ok(None);
    }
    let Some(word) = word_backed_nat(k, subject)? else {
        return Ok(None);
    };
    let pred = k.put(Node::Var)?;
    let acc = k.put(Node::Var)?;
    let mut reverse = false;
    let next = if !trailing.is_empty() {
        let zero_branch = zero;
        zero = k.specialize(zero_branch, &trailing, 0)?;
        if elim.recursive {
            let ih = k.put(Node::Var)?;
            let mut args = vec![pred, ih];
            args.extend_from_slice(&trailing);
            let open = k.specialize(step, &args, 0)?;
            let mut constant = acc;
            for _ in &trailing {
                let ignored = k.put(Node::Var)?;
                constant = k.put(Node::Lam {
                    var: ignored,
                    body: constant,
                })?;
            }
            args[1] = constant;
            let next = k.specialize(step, &args, 0)?;
            let applied = k.specialize(ih, &trailing, 0)?;
            let restored = k.replace(next, acc, applied, 0)?;
            // DECISION(2026-12-28): Check fixed trailing arguments by conversion before using a scalar accumulator. Why: the step may use its induction hypothesis at other arguments. Rejected: distributing application through the match (unsound).
            if k.equal(open, restored, 0)? {
                next
            } else {
                if trailing.len() != 1 {
                    return Ok(None);
                }
                let arg = trailing[0];
                // DECISION(2026-12-28): Keep the identity-zero case in the scalar loop when its step passes one independent state to the hypothesis. Why: other zero arms need the final-state path below.
                let Node::Pi {
                    var,
                    domain,
                    result,
                } = *k.get(motive)
                else {
                    return Ok(None);
                };
                let at_acc = k.replace(result, var, acc, 0)?;
                let at_zero = k.apply(zero_branch, acc, 0)?;
                let body = k.specialize(step, &[pred, ih, acc], 0)?;
                let Node::App(callee, next) = *k.get(body) else {
                    return Ok(None);
                };
                if !k.equal(domain, output_ty, 0)?
                    || !k.equal(at_acc, output_ty, 0)?
                    || !k.equal(at_zero, acc, 0)?
                    || callee != ih
                    || k.mentions(next, ih)?
                {
                    return Ok(None);
                }
                zero = arg;
                reverse = true;
                next
            }
        } else {
            let mut args = vec![pred];
            args.extend_from_slice(&trailing);
            k.specialize(step, &args, 0)?
        }
    } else if elim.recursive {
        k.specialize(step, &[pred, acc], 0)?
    } else {
        k.specialize(step, &[pred], 0)?
    };
    Ok(Some(WordFold {
        word,
        zero,
        next,
        acc,
        pred,
        reverse,
    }))
}

struct RecordWordFold {
    fold: Id,
    word: Id,
    zero: Id,
    next: Id,
    acc: Id,
    pred: Id,
    reverse: bool,
    fields: Vec<Field>,
    selected: usize,
    finish: Option<Id>,
}

fn record_fold_result(
    k: &mut Kernel,
    fold: &RecordWordFold,
    state: Id,
    depth: usize,
) -> Result<Id> {
    if let Some(zero) = fold.finish {
        let mut args = Vec::new();
        for field in &fold.fields {
            args.push(k.project(state, &field.name)?);
        }
        k.specialize(zero, &args, depth)
    } else {
        k.project(state, &fold.fields[fold.selected].name)
    }
}

// DECISION(2026-12-28): Lower a curried Nat tail call through one synthetic scalar record. Why: its arguments advance together, and the zero arm observes their final values. Rejected: one loop per argument (sequential updates change the result).
fn tail_word_fold(k: &mut Kernel, result: Id, ty: Id) -> Result<Option<RecordWordFold>> {
    let (head, args) = k.spine(result)?;
    if args.is_empty() {
        return Ok(None);
    }
    let Node::Cases { subject, elim } = k.get(head).clone() else {
        return Ok(None);
    };
    if elim.family != NAT || !elim.recursive {
        return Ok(None);
    }
    let Some(word) = word_backed_nat(k, subject)? else {
        return Ok(None);
    };
    let Node::Lam {
        body: mut motive, ..
    } = *k.get(elim.motive)
    else {
        return Ok(None);
    };
    let acc = k.put(Node::Var)?;
    let mut fields = Vec::new();
    let mut state = Vec::new();
    for i in 0..args.len() {
        let Node::Pi {
            var,
            domain,
            result,
        } = *k.get(motive)
        else {
            return Ok(None);
        };
        if !machine_scalar(domain) {
            return Ok(None);
        }
        let field = Field {
            name: crate::kernel::Symbol::Text(format!("state{i}")),
            var: k.put(Node::Var)?,
            ty: domain,
        };
        // DECISION(2026-12-28): Check each domain against an open updated state. Why: a type fixed only by the initial arguments can change during the loop.
        let current = k.project(acc, &field.name)?;
        motive = k.replace(result, var, current, 0)?;
        fields.push(field);
        state.push(current);
    }
    if !k.equal(motive, ty, 0)? {
        return Ok(None);
    }
    let family = k.family(NAT)?;
    let zero = elim.arms[family.index(&"Zero".into())?];
    let step = elim.arms[family.index(&"S".into())?];
    let pred = k.put(Node::Var)?;
    let ih = k.put(Node::Var)?;
    let body = k.specialize(step, &[pred, ih], 0)?;
    let body = k.specialize(body, &state, 0)?;
    let (callee, next_args) = k.spine(body)?;
    if callee != ih || next_args.len() != fields.len() {
        return Ok(None);
    }
    for &arg in &next_args {
        if k.mentions(arg, ih)? {
            return Ok(None);
        }
    }
    let observed = k.specialize(zero, &state, 0)?;
    let mut unchanged = true;
    for (&next, &current) in next_args.iter().zip(&state) {
        if !k.equal(next, current, 0)? {
            unchanged = false;
            break;
        }
    }
    let zero_state = k.put(Node::Record(
        fields
            .iter()
            .zip(args)
            .map(|(field, arg)| (field.name.clone(), arg))
            .collect(),
    ))?;
    let next = if unchanged || !k.mentions(observed, acc)? {
        acc
    } else {
        k.put(Node::Record(
            fields
                .iter()
                .zip(next_args)
                .map(|(field, arg)| (field.name.clone(), arg))
                .collect(),
        ))?
    };
    Ok(Some(RecordWordFold {
        fold: result,
        word,
        zero: zero_state,
        next,
        acc,
        pred,
        reverse: true,
        fields,
        selected: 0,
        finish: Some(zero),
    }))
}

fn record_word_fold(k: &mut Kernel, result: Id, ty: Id) -> Result<Option<RecordWordFold>> {
    if let Some(fold) = tail_word_fold(k, result, ty)? {
        return Ok(Some(fold));
    }
    let Node::Projection(fold, key) = k.get(result).clone() else {
        return Ok(None);
    };
    let (head, trailing) = match *k.get(fold) {
        Node::Cases { .. } => (fold, None),
        Node::App(head, arg) if matches!(k.get(head), Node::Cases { .. }) => (head, Some(arg)),
        _ => return Ok(None),
    };
    let Node::Cases { elim, .. } = k.get(head) else {
        return Ok(None);
    };
    if elim.family != NAT {
        return Ok(None);
    }
    let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
        return Ok(None);
    };
    let row = if let Some(arg) = trailing {
        let Node::Pi { var, result, .. } = *k.get(motive) else {
            return Ok(None);
        };
        k.replace(result, var, arg, 0)?
    } else {
        motive
    };
    let Node::Row(fields) = k.get(row).clone() else {
        return Ok(None);
    };
    let Some(selected) = fields
        .iter()
        .position(|field| field.name == key && field.ty == ty)
    else {
        return Ok(None);
    };
    if fields.iter().any(|field| !machine_scalar(field.ty)) {
        return Ok(None);
    }
    let Some(WordFold {
        word,
        zero,
        next,
        acc,
        pred,
        reverse,
    }) = word_fold(k, fold, row)?
    else {
        return Ok(None);
    };
    Ok(Some(RecordWordFold {
        fold,
        word,
        zero,
        next,
        acc,
        pred,
        reverse,
        fields,
        selected,
        finish: None,
    }))
}

enum RecordFoldValue {
    Field(String),
    Record(Id, Vec<(crate::kernel::Symbol, Id, String)>, Option<Id>),
}

// DECISION(2026-12-26): Hoist only strict fold operands. Why: a scalar select evaluates both arms, so hoisting an arm could run an unselected long loop. Rejected: hoisting every fold (it changes branch work).
enum StrictOperand {
    Fold(Id, Id),
    RecordFold(Id, Id),
    Choice(Id, Id, bool),
}

fn strict_operands(
    k: &mut Kernel,
    value: Id,
    output_ty: Id,
    seen: &mut BTreeSet<(Id, Id)>,
) -> Result<Vec<StrictOperand>> {
    enum Pending {
        Visit(Id, Id),
        Fold(Id, Id),
        RecordFold(Id, Id),
        Choice(Id, Id, bool),
    }
    let mut work = vec![Pending::Visit(value, output_ty)];
    let mut operands = Vec::new();
    while let Some(task) = work.pop() {
        k.step(0)?;
        match task {
            Pending::Fold(id, scalar) => operands.push(StrictOperand::Fold(id, scalar)),
            Pending::RecordFold(id, ty) => operands.push(StrictOperand::RecordFold(id, ty)),
            Pending::Choice(id, ty, direct_enum) => {
                operands.push(StrictOperand::Choice(id, ty, direct_enum));
            }
            Pending::Visit(id, ty) if seen.insert((id, ty)) => {
                if machine_scalar(ty)
                    && let Some(WordFold {
                        word: count,
                        zero,
                        next,
                        acc,
                        ..
                    }) = word_fold(k, id, ty)?
                {
                    work.push(Pending::Fold(id, ty));
                    if next == acc || k.mentions(next, acc)? {
                        work.push(Pending::Visit(zero, ty));
                    }
                    if next != acc {
                        work.push(Pending::Visit(count, U64));
                    }
                    continue;
                }
                if let Some(fold) = record_word_fold(k, id, ty)? {
                    work.push(Pending::RecordFold(id, ty));
                    // shortcut: identity tails may repeat a shared seed fold; hoist original seed IDs if nested identities exhaust the output budget.
                    if fold.next != fold.acc {
                        if k.mentions(fold.next, fold.acc)? {
                            for field in fold.fields.iter().rev() {
                                let seed = k.project(fold.zero, &field.name)?;
                                work.push(Pending::Visit(seed, field.ty));
                            }
                        }
                        work.push(Pending::Visit(fold.word, U64));
                    }
                    continue;
                }
                match *k.get(id) {
                    Node::Binary(op, a, b) if ty == op.result() => {
                        work.push(Pending::Visit(b, op.input));
                        work.push(Pending::Visit(a, op.input));
                    }
                    Node::App(f, x) if matches!(k.get(f), Node::Cast(_, dest) if *dest == ty) => {
                        let Node::Cast(source, _) = *k.get(f) else {
                            unreachable!()
                        };
                        work.push(Pending::Visit(x, source));
                    }
                    // DECISION(2026-12-28): Split an enum match only when a Boolean directly selects its constructor. Why: deeper choices can expand the fold search exponentially.
                    Node::App(..) | Node::Projection(..) | Node::Cases { .. } => {
                        let mut head = id;
                        let mut selected_family = None;
                        loop {
                            k.step(0)?;
                            head = match k.get(head) {
                                Node::App(next, _) | Node::Projection(next, _) => *next,
                                Node::Cases { subject, elim }
                                    if elim.family != BOOL
                                        && elim.family != NAT
                                        && !elim.recursive
                                        && selected_family.is_none() =>
                                {
                                    selected_family = Some(elim.family);
                                    *subject
                                }
                                _ => break,
                            };
                        }
                        if let Node::Cases { subject, elim } = k.get(head)
                            && elim.family == BOOL
                        {
                            let subject = *subject;
                            let arms = [elim.arms[bool_index(false)], elim.arms[bool_index(true)]];
                            if let Some(family) = selected_family {
                                // shortcut: direct constructors only; track path assumptions before admitting chains.
                                let mut direct = true;
                                for arm in arms {
                                    let value = k.force_arm(arm, 0)?;
                                    if !matches!(k.get(value), Node::Constructor(owner, _) if *owner == family)
                                    {
                                        direct = false;
                                        break;
                                    }
                                }
                                if !direct {
                                    continue;
                                }
                            }
                            work.push(Pending::Choice(id, ty, selected_family.is_some()));
                            work.push(Pending::Visit(subject, BOOL));
                        }
                    }
                    _ => {}
                }
            }
            Pending::Visit(..) => {}
        }
    }
    // DECISION(2026-12-28): Hoist strict folds before splitting a direct enum choice. Why: a shared fold must not run again inside its selected arm.
    operands.sort_by_key(|operand| matches!(operand, StrictOperand::Choice(.., true)));
    Ok(operands)
}

fn choice_arms_need_fold(
    k: &mut Kernel,
    candidate: Id,
    ty: Id,
    direct_enum: bool,
    strict_seen: &BTreeSet<(Id, Id)>,
) -> Result<bool> {
    k.spend(strict_seen.len())?;
    let mut seen = strict_seen.clone();
    let mut visited = BTreeSet::new();
    let mut work = vec![(candidate, ty, direct_enum)];
    while let Some((id, ty, direct_enum)) = work.pop() {
        k.step(0)?;
        if !visited.insert((id, ty, direct_enum)) {
            continue;
        }
        // DECISION(2026-12-26): Skip choices without a reachable Nat family. Why: reducing applied arms can duplicate their argument DAGs.
        if !k.mentions(id, NAT)? {
            continue;
        }
        let choice = Choice::find(k, id)?;
        for arm in [true, false] {
            if !arm && choice.yes == choice.no {
                continue;
            }
            let arm = choice.reduce(k, id, arm)?;
            for operand in strict_operands(k, arm, ty, &mut seen)? {
                match operand {
                    StrictOperand::Fold(..) | StrictOperand::RecordFold(..) => return Ok(true),
                    // DECISION(2026-12-28): Stop after one directly selected enum arm. Why: nested correlated choices can otherwise exhaust the fold search.
                    StrictOperand::Choice(id, ty, next_enum) if !direct_enum => {
                        work.push((id, ty, next_enum));
                    }
                    StrictOperand::Choice(..) => {}
                }
            }
        }
    }
    Ok(false)
}

fn branches_to_fold(k: &mut Kernel, result: Id, output_ty: Id) -> Result<Option<Id>> {
    let mut strict_seen = BTreeSet::new();
    let operands = strict_operands(k, result, output_ty, &mut strict_seen)?;
    let folds: Vec<_> = operands
        .iter()
        .filter_map(|operand| match operand {
            StrictOperand::Fold(id, _) | StrictOperand::RecordFold(id, _) => Some(*id),
            StrictOperand::Choice(..) => None,
        })
        .collect();
    for operand in operands {
        if let StrictOperand::Choice(id, ty, direct_enum) = operand {
            let mut shared = false;
            if direct_enum {
                // shortcut: choices whose selector uses a strict fold can repeat another fold across later choices; add path-aware sharing if that cost matters.
                // DECISION(2026-12-28): Keep a shared strict fold outside an enum split. Why: splitting first would emit its loop in each output branch.
                for fold in &folds {
                    if k.mentions(id, *fold)? {
                        shared = true;
                        break;
                    }
                }
            }
            if !shared && choice_arms_need_fold(k, id, ty, direct_enum, &strict_seen)? {
                return Ok(Some(id));
            }
        }
    }
    Ok(None)
}

fn instruction(op: WordOp) -> &'static str {
    match op.kind {
        Op::Add => "add",
        Op::Sub => "sub",
        Op::Mul => "mul",
        Op::And => "and",
        Op::Or => "or",
        Op::Xor => "xor",
        Op::Shl => "shl",
        Op::Shr if op.operands().signed => "ashr",
        Op::Shr => "lshr",
        Op::Eq => "icmp eq",
        Op::Lt if op.operands().signed => "icmp slt",
        Op::Lt => "icmp ult",
    }
}

// Each path runs one borrowed read action. The checker never dereferences a pointer.
pub fn byte_fold_ir(unit: &Checked, name: &str, arity: usize, target: Target) -> Result<String> {
    let mut ir = fold_function(&mut unit.kernel.clone(), unit.result, name, arity, target)?;
    if target == Target::Wasm32 {
        mark_exports(&mut ir, &[], &[name]);
    }
    Ok(ir)
}

// LLVM concatenates repeated custom sections. Keep one list per requirement,
// even if optimization removes every call through a callback pointer.
fn mark_exports(ir: &mut String, callbacks: &[&str], folds: &[&str]) {
    let lists = [("sigmal.callbacks", callbacks), ("sigmal.byte_fold", folds)];
    let mut sections = lists.into_iter().filter(|(_, names)| !names.is_empty());
    let Some(first) = sections.next() else { return };
    let second = sections.next();
    ir.push_str(if second.is_some() {
        "!wasm.custom_sections = !{!0, !1}\n"
    } else {
        "!wasm.custom_sections = !{!0}\n"
    });
    for (i, (key, names)) in core::iter::once(first).chain(second).enumerate() {
        writeln!(ir, "!{i} = !{{!\"{key}\", !\"{}\"}}", names.join(",")).unwrap();
    }
}

fn list_byte_fold(
    k: &mut Kernel,
    value: Id,
    input: Id,
    raw: Id,
    list: Id,
) -> Result<(Id, Id, Id, bool)> {
    let unsupported =
        || Diagnostic::unsupported("pure byte export needs a scalar fold over its input");
    let (fold, seed, reverse) = match *k.get(value) {
        Node::App(fold, seed) if matches!(k.get(fold), Node::Cases { .. }) => {
            (fold, Some(seed), false)
        }
        Node::Cases { .. } => (value, None, true),
        _ => return Err(unsupported()),
    };
    let Node::Cases { subject, elim } = k.get(fold).clone() else {
        return Err(unsupported());
    };
    if !k.equal(subject, input, 0)? || !elim.recursive || !k.equal(elim.family, list, 0)? {
        return Err(unsupported());
    }
    let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
        return Err(unsupported());
    };
    let state = if reverse {
        motive
    } else {
        let Node::Pi { domain, result, .. } = *k.get(motive) else {
            return Err(unsupported());
        };
        if !k.equal(domain, result, 0)? {
            return Err(unsupported());
        }
        domain
    };
    let (head, _) = k.spine(elim.family)?;
    let family = k.family(head)?;
    let nil = elim.arms[family.index(&"Nil".into())?];
    let cons = elim.arms[family.index(&"Cons".into())?];
    let acc = k.put(Node::Var)?;
    let seed = if let Some(seed) = seed {
        let nil_result = k.apply(nil, acc, 0)?;
        if k.mentions(seed, raw)? || !k.equal(nil_result, acc, 0)? {
            return Err(unsupported());
        }
        seed
    } else {
        if k.mentions(nil, raw)? {
            return Err(unsupported());
        }
        nil
    };
    let byte = k.put(Node::Var)?;
    let tail = k.put(Node::Var)?;
    let ih = k.put(Node::Var)?;
    let next = if reverse {
        k.specialize(cons, &[byte, tail, ih], 0)?
    } else {
        let body = k.specialize(cons, &[byte, tail, ih, acc], 0)?;
        let Node::App(previous, next) = *k.get(body) else {
            return Err(unsupported());
        };
        if previous != ih || k.mentions(next, ih)? {
            return Err(unsupported());
        }
        next
    };
    if k.mentions(next, tail)? || k.mentions(next, raw)? {
        return Err(unsupported());
    }
    let next = if reverse {
        k.replace(next, ih, acc, 0)?
    } else {
        next
    };
    let step = k.put(Node::Lam {
        var: byte,
        body: next,
    })?;
    let step = k.put(Node::Lam {
        var: acc,
        body: step,
    })?;
    Ok((step, seed, state, reverse))
}

fn list_record_candidate(k: &mut Kernel, action: Id, input: Id) -> Result<Option<Id>> {
    let mut seen = BTreeSet::new();
    let mut work = vec![action];
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        k.step(0)?;
        match *k.get(id) {
            Node::App(fold, _) if matches!(k.get(fold), Node::Cases { .. }) => {
                if let Node::Cases { subject, .. } = *k.get(fold)
                    && k.equal(subject, input, 0)?
                {
                    return Ok(Some(id));
                }
            }
            Node::Projection(base, _) => work.push(base),
            Node::Binary(_, left, right) => work.extend([right, left]),
            Node::App(f, x) if matches!(k.get(f), Node::Cast(..)) => work.push(x),
            Node::Cases { subject, ref elim } if elim.family == BOOL => work.push(subject),
            _ => {}
        }
    }
    Ok(None)
}

// DECISION(2026-12-27): Lower only the checked standard ByteString-to-List view. Why: its octet mapping permits reuse of the byte ABI. Rejected: local conversions (their mapping may differ).
fn byte_string_view(k: &mut Kernel) -> Result<(Id, Id, Id)> {
    let to_words = crate::check::byte_string_words(k)?;
    let profile = k.sequences.as_ref().ok_or_else(|| {
        Diagnostic::unsupported("ByteString export needs the checked standard sequence profile")
    })?;
    let wrap = profile.wrap;
    let raw = k.put(Node::Var)?;
    let row = k.put(Node::Record(vec![("octets".into(), raw)]))?;
    let input = k.apply(wrap, row, 0)?;
    let view = k.apply(to_words, input, 0)?;
    Ok((raw, input, view))
}

enum ListByteFold {
    Scalar {
        step: Id,
        seed: Id,
        reverse: bool,
    },
    Record {
        fold: Id,
        step: Id,
        seed: Id,
        fields: Vec<Field>,
    },
}

fn fold_function(
    k: &mut Kernel,
    item: Item,
    name: &str,
    arity: usize,
    target: Target,
) -> Result<String> {
    let Node::Pi {
        domain,
        var,
        result,
    } = *k.get(item.ty)
    else {
        return Err(Diagnostic::unsupported(
            "the first byte fold parameter must be Bytes, List U8, or ByteString",
        ));
    };
    let (list_input, raw, input, view) = if domain == BYTES {
        let input = k.put(Node::Var)?;
        (None, input, input, input)
    } else {
        let Some(list) = k.sequences.as_ref().map(|profile| profile.list.value) else {
            return Err(Diagnostic::unsupported(
                "the first byte fold parameter must be Bytes, List U8, or ByteString",
            ));
        };
        let bytes = k.apply(list, U8, 0)?;
        if k.equal(domain, bytes, 0)? {
            let input = k.put(Node::Var)?;
            (Some(bytes), input, input, input)
        } else if let Some(string) = k.sequences.as_ref().map(|profile| profile.byte_string)
            && k.equal(domain, string, 0)?
        {
            let (raw, input, view) = byte_string_view(k)?;
            (Some(bytes), raw, input, view)
        } else {
            return Err(Diagnostic::unsupported(
                "the first byte fold parameter must be Bytes, List U8, or ByteString",
            ));
        }
    };
    let applied = Item {
        ty: k.replace(result, var, input, 0)?,
        value: k.apply(item.value, input, 0)?,
    };
    let parameters = core::iter::repeat_n(Scalar::U32, arity);
    let (names, words) = scalar_inputs(k, parameters.clone())?;
    let Item { ty, value: action } = apply_scalars(k, applied, words.into_iter().zip(parameters))?;
    let list_fold = if let Some(list) = list_input {
        if !k.equal(ty, U32, 0)? {
            return Err(Diagnostic::unsupported("pure List U8 fold must return U32"));
        }
        let direct = match k.get(action).clone() {
            Node::Cases { subject, elim } => {
                k.equal(subject, view, 0)? && k.equal(elim.family, list, 0)?
            }
            _ => false,
        };
        let fold = if direct {
            action
        } else {
            list_record_candidate(k, action, view)?.ok_or_else(|| {
                Diagnostic::unsupported("pure List U8 export needs a scalar fold over its input")
            })?
        };
        let (step, seed, state, reverse) = list_byte_fold(k, fold, view, raw, list)?;
        if k.equal(state, U32, 0)? {
            if fold != action {
                return Err(Diagnostic::unsupported(
                    "pure List U8 scalar fold must be the whole result",
                ));
            }
            Some(ListByteFold::Scalar {
                step,
                seed,
                reverse,
            })
        } else if let Node::Row(fields) = k.get(state).clone()
            && !reverse
            && !fields.is_empty()
            && fields.iter().all(|field| machine_scalar(field.ty))
        {
            Some(ListByteFold::Record {
                fold,
                step,
                seed,
                fields,
            })
        } else {
            return Err(Diagnostic::unsupported(
                "pure List U8 fold needs U32 or a flat scalar record state",
            ));
        }
    } else {
        None
    };
    if list_fold.is_none() && !matches!(k.get(ty), Node::App(MEMORY, U32)) {
        return Err(Diagnostic::unsupported(
            "expected M U32 after the slice and requested words",
        ));
    }
    let size = count_type(target);
    let mut params = String::new();
    for i in 0..arity {
        write!(params, ", i32 %arg{i}").unwrap();
    }
    let mut ir = format!("define i32 @{name}(ptr %data, {size} %len{params}) {{\n");
    let mut body = Body::new(&mut ir, names, target);
    if let Some(fold) = list_fold {
        let result = match fold {
            ListByteFold::Scalar {
                step,
                seed,
                reverse,
            } => body.fold(k, step, seed, ByteRange::Slice(target), reverse)?,
            ListByteFold::Record {
                fold,
                step,
                seed,
                fields,
            } => {
                let values = body.fold_record(k, step, seed, &fields)?;
                let record = k.put(Node::Record(values))?;
                // shortcut: equivalent folds rebuilt at separate sites are rejected; match them if real clients need that sharing.
                let result = k.replace(action, fold, record, 0)?;
                if k.mentions(result, raw)? {
                    return Err(Diagnostic::unsupported(
                        "pure List U8 export must use one whole-input fold",
                    ));
                }
                body.scalar_bits_with_folds(k, result, U32, 0)?
            }
        };
        writeln!(body.ir, "  ret i32 {result}").unwrap();
    } else {
        body.emit(
            k,
            action,
            Exit::Slice { input, target },
            &BTreeMap::new(),
            false,
        )?;
    }
    body.finish();
    ir.push_str("}\n");
    Ok(ir)
}

// The result of a program with operations passes through its continuation.
// A slice export finishes by folding the original borrow.
#[derive(Clone, Copy)]
enum Exit<'a> {
    Scalar {
        done: Id,
        ty: Scalar,
        repeat: Option<(Id, &'a [Id])>,
    },
    Slice {
        input: Id,
        target: Target,
    },
}

// A slice comes with its target-sized length. An operation uses a base
// pointer plus two unsigned words supplied by the program.
enum ByteRange {
    Slice(Target),
    Ram {
        index: usize,
        pointer: usize,
        offset: Id,
        count: Id,
    },
}

struct Body<'a> {
    inputs: Inputs,
    target: Target,
    ir: &'a mut String,
    entry_allocas: String,
    record_slots: BTreeMap<(String, Option<usize>), String>,
    entry_at: usize,
    block: String,
    next: usize,
    calls: usize,
    charged: usize,
}

impl<'a> Body<'a> {
    fn new(ir: &'a mut String, inputs: Inputs, target: Target) -> Self {
        ir.push_str("entry:\n");
        let entry_at = ir.len();
        Self {
            inputs,
            target,
            ir,
            entry_allocas: String::new(),
            record_slots: BTreeMap::new(),
            entry_at,
            block: "entry".into(),
            next: 0,
            calls: 0,
            charged: 0,
        }
    }

    fn finish(self) {
        // DECISION(2026-12-25): Place C record slots in the entry block. Why: Call sites with the same layout and parameter position can share storage.
        self.ir.insert_str(self.entry_at, &self.entry_allocas);
    }

    fn record_slot(
        &mut self,
        k: &mut Kernel,
        ty: &str,
        call: usize,
        argument: Option<usize>,
    ) -> Result<String> {
        let key = (ty.to_string(), argument);
        if let Some(slot) = self.record_slots.get(&key) {
            return Ok(slot.clone());
        }
        let slot = match argument {
            Some(i) => format!("%record_arg{call}_{i}"),
            None => format!("%record_slot{call}"),
        };
        let alloca = format!("  {slot} = alloca {ty}, align 8\n");
        k.spend(alloca.len())?;
        self.entry_allocas.push_str(&alloca);
        self.record_slots.insert(key, slot.clone());
        Ok(slot)
    }

    fn label(&mut self, name: String) {
        writeln!(self.ir, "{name}:").unwrap();
        self.block = name;
    }

    fn scalar(&mut self, k: &mut Kernel, value: Id, ty: Id) -> Result<String> {
        emit_value(k, value, ty, &self.inputs, &mut self.next, self.ir)
    }

    fn fold(
        &mut self,
        k: &mut Kernel,
        step: Id,
        seed: Id,
        range: ByteRange,
        reverse: bool,
    ) -> Result<String> {
        let seed = self.scalar_bits_with_folds(k, seed, U32, 0)?;
        let (tag, size, base, address, index, length) = match range {
            ByteRange::Slice(target) => {
                // Each branch owns a loop, but all use the same ABI inputs.
                let tag = if self.block == "entry" {
                    String::new()
                } else {
                    format!(".{}", self.block)
                };
                let index = format!("%i{tag}");
                (
                    tag,
                    count_type(target),
                    "%data".into(),
                    String::new(),
                    index,
                    "%len".into(),
                )
            }
            ByteRange::Ram {
                index: n,
                pointer,
                offset,
                count,
            } => {
                let start = self.scalar_bits_with_folds(k, offset, U32, 0)?;
                let len = self.scalar_bits_with_folds(k, count, U32, 0)?;
                // Add only after widening. Wasm takes the low 32 bits of
                // a valid address and native offsets keep their high bit.
                writeln!(self.ir, "  %start{n} = zext i32 {start} to i64").unwrap();
                writeln!(self.ir, "  %len{n} = zext i32 {len} to i64").unwrap();
                (
                    n.to_string(),
                    "i64",
                    format!("%ptr{pointer}"),
                    format!("  %off{n} = add i64 %start{n}, %i{n}\n"),
                    format!("%off{n}"),
                    format!("%len{n}"),
                )
            }
        };
        let acc = k.put(Node::Var)?;
        let byte = k.put(Node::Var)?;
        let value = k.specialize(step, &[acc, byte], 0)?;
        let result = format!("%acc{tag}");
        let from = self.block.clone();
        let first = if reverse { length.as_str() } else { "0" };
        let condition = if reverse { "ugt" } else { "ult" };
        let bound = if reverse { "0" } else { length.as_str() };
        writeln!(self.ir, "  br label %test{tag}").unwrap();
        self.label(format!("test{tag}"));
        writeln!(
            self.ir,
            "  %i{tag} = phi {size} [ {first}, %{from} ], [ %next{tag}, %latch{tag} ]
  {result} = phi i32 [ {seed}, %{from} ], [ %fold_step{tag}, %latch{tag} ]
  %more{tag} = icmp {condition} {size} %i{tag}, {bound}
  br i1 %more{tag}, label %loop{tag}, label %done{tag}"
        )
        .unwrap();
        self.label(format!("loop{tag}"));
        if reverse {
            writeln!(self.ir, "  %reverse_i{tag} = sub {size} %i{tag}, 1").unwrap();
        }
        let index = if reverse {
            format!("%reverse_i{tag}")
        } else {
            index
        };
        self.ir.push_str(&address);
        writeln!(
            self.ir,
            "  %p{tag} = getelementptr i8, ptr {base}, {size} {index}
  %byte{tag} = load i8, ptr %p{tag}, align 1"
        )
        .unwrap();
        // Only the step can see the accumulator and loaded byte.
        self.inputs.insert(acc, (U32, result.clone()));
        self.inputs.insert(byte, (U8, format!("%byte{tag}")));
        let stepped = self.scalar_bits_with_folds(k, value, U32, 0);
        self.inputs.remove(&acc);
        self.inputs.remove(&byte);
        let stepped = stepped?;
        let step_exit = self.block.clone();
        writeln!(self.ir, "  br label %latch{tag}").unwrap();
        // DECISION(2026-12-26): Give every byte step one latch. Why: nested folds can end in different blocks, while the header needs one back edge.
        self.label(format!("latch{tag}"));
        writeln!(
            self.ir,
            "  %fold_step{tag} = phi i32 [ {stepped}, %{step_exit} ]
  %next{tag} = {} {size} %i{tag}, 1
  br label %test{tag}",
            if reverse { "sub" } else { "add" }
        )
        .unwrap();
        self.label(format!("done{tag}"));
        Ok(result)
    }

    fn fold_record(
        &mut self,
        k: &mut Kernel,
        step: Id,
        seed: Id,
        fields: &[Field],
    ) -> Result<Vec<(crate::kernel::Symbol, Id)>> {
        let mut seeds = Vec::new();
        for field in fields {
            let value = k.project(seed, &field.name)?;
            seeds.push(self.scalar_bits_with_folds(k, value, field.ty, 0)?);
        }
        let n = self.calls;
        self.calls += 1;
        let size = count_type(self.target);
        let from = self.block.clone();
        let mut values = Vec::new();
        writeln!(self.ir, "  br label %record_test{n}").unwrap();
        self.label(format!("record_test{n}"));
        writeln!(
            self.ir,
            "  %record_i{n} = phi {size} [ 0, %{from} ], [ %record_next{n}, %record_latch{n} ]"
        )
        .unwrap();
        for (i, field) in fields.iter().enumerate() {
            let register = format!("%record_acc{n}_{i}");
            writeln!(
                self.ir,
                "  {register} = phi {} [ {}, %{from} ], [ %record_step{n}_{i}, %record_latch{n} ]",
                scalar_width(field.ty),
                seeds[i]
            )
            .unwrap();
            let var = k.put(Node::Var)?;
            self.inputs.insert(var, (field.ty, register));
            values.push((field.name.clone(), var));
        }
        writeln!(
            self.ir,
            "  %record_more{n} = icmp ult {size} %record_i{n}, %len\n  br i1 %record_more{n}, label %record_loop{n}, label %record_done{n}"
        )
        .unwrap();
        self.label(format!("record_loop{n}"));
        writeln!(
            self.ir,
            "  %record_ptr{n} = getelementptr i8, ptr %data, {size} %record_i{n}\n  %record_byte{n} = load i8, ptr %record_ptr{n}, align 1"
        )
        .unwrap();
        let old = k.put(Node::Record(values.clone()))?;
        let byte = k.put(Node::Var)?;
        let next = k.specialize(step, &[old, byte], 0)?;
        self.inputs.insert(byte, (U8, format!("%record_byte{n}")));
        let stepped = (|| -> Result<Vec<String>> {
            let mut result = Vec::new();
            // shortcut: a shared nested fold can run once per field; share it if that work matters to clients.
            for field in fields {
                let value = k.project(next, &field.name)?;
                result.push(self.scalar_bits_with_folds(k, value, field.ty, 0)?);
            }
            Ok(result)
        })();
        self.inputs.remove(&byte);
        let stepped = stepped?;
        let step_exit = self.block.clone();
        writeln!(self.ir, "  br label %record_latch{n}").unwrap();
        self.label(format!("record_latch{n}"));
        for (i, (field, value)) in fields.iter().zip(stepped).enumerate() {
            writeln!(
                self.ir,
                "  %record_step{n}_{i} = phi {} [ {value}, %{step_exit} ]",
                scalar_width(field.ty)
            )
            .unwrap();
        }
        writeln!(
            self.ir,
            "  %record_next{n} = add {size} %record_i{n}, 1\n  br label %record_test{n}"
        )
        .unwrap();
        self.label(format!("record_done{n}"));
        Ok(values)
    }

    fn nat_predecessor(
        &mut self,
        k: &mut Kernel,
        step: Id,
        predecessor: (Id, bool),
        count: &str,
        position: (usize, Option<&str>),
        depth: usize,
    ) -> Result<(Id, Option<Id>)> {
        let (pred, reverse) = predecessor;
        let (n, loop_index) = position;
        if !k.mentions(step, pred)? {
            return Ok((step, None));
        }
        // DECISION(2026-12-28): Give a tail call the descending predecessor and a direct recursor the ascending predecessor. Why: the finite loop must preserve each checked successor arm's argument.
        let index = match (reverse, loop_index) {
            (false, Some(index)) => index.to_string(),
            (true, None) => "0".into(),
            (false, None) => {
                let index = format!("%nat_pred{n}");
                writeln!(self.ir, "  {index} = sub i64 {count}, 1").unwrap();
                index
            }
            (true, Some(index)) => {
                let remaining = format!("%nat_remaining{n}");
                let predecessor = format!("%nat_pred{n}");
                writeln!(
                    self.ir,
                    "  {remaining} = sub i64 {count}, {index}\n  {predecessor} = sub i64 {remaining}, 1"
                )
                .unwrap();
                predecessor
            }
        };
        let input = k.put(Node::Var)?;
        let conversion = crate::check::word_nat_u64(k)?;
        let natural = k.apply(conversion, input, 0)?;
        let step = k.replace(step, pred, natural, depth)?;
        self.inputs.insert(input, (U64, index));
        Ok((step, Some(input)))
    }

    fn nat_fold(
        &mut self,
        k: &mut Kernel,
        result: Id,
        output_ty: Id,
        depth: usize,
    ) -> Result<Option<String>> {
        let width = scalar_width(output_ty);
        let Some(WordFold {
            word,
            zero,
            next,
            acc,
            pred,
            reverse,
        }) = word_fold(k, result, output_ty)?
        else {
            return Ok(None);
        };
        if next == acc {
            return self
                .scalar_bits_with_folds(k, zero, output_ty, depth + 1)
                .map(Some);
        }
        let count = self.scalar_bits_with_folds(k, word, U64, depth + 1)?;
        let n = self.calls;
        self.calls += 1;
        let answer = format!("%nat_acc{n}");
        if !k.mentions(next, acc)? {
            writeln!(
                self.ir,
                "  %nat_nonzero{n} = icmp ne i64 {count}, 0\n  br i1 %nat_nonzero{n}, label %nat_step{n}, label %nat_zero{n}"
            )
            .unwrap();
            self.label(format!("nat_zero{n}"));
            let seed = self.scalar_bits_with_folds(k, zero, output_ty, depth + 1)?;
            let zero_exit = self.block.clone();
            writeln!(self.ir, "  br label %nat_done{n}").unwrap();
            self.label(format!("nat_step{n}"));
            let (next, pred_input) =
                self.nat_predecessor(k, next, (pred, reverse), &count, (n, None), depth)?;
            let stepped = self.scalar_bits_with_folds(k, next, output_ty, depth + 1);
            if let Some(input) = pred_input {
                self.inputs.remove(&input);
            }
            let stepped = stepped?;
            let step_exit = self.block.clone();
            writeln!(self.ir, "  br label %nat_done{n}").unwrap();
            self.label(format!("nat_done{n}"));
            writeln!(
                self.ir,
                "  {answer} = phi {width} [ {seed}, %{zero_exit} ], [ {stepped}, %{step_exit} ]"
            )
            .unwrap();
            return Ok(Some(answer));
        }
        let seed = self.scalar_bits_with_folds(k, zero, output_ty, depth + 1)?;
        let from = self.block.clone();
        writeln!(self.ir, "  br label %nat_test{n}").unwrap();
        self.label(format!("nat_test{n}"));
        writeln!(
            self.ir,
            "  %nat_i{n} = phi i64 [ 0, %{from} ], [ %nat_next{n}, %nat_latch{n} ]\n  {answer} = phi {width} [ {seed}, %{from} ], [ %nat_fold_step{n}, %nat_latch{n} ]\n  %nat_more{n} = icmp ult i64 %nat_i{n}, {count}\n  br i1 %nat_more{n}, label %nat_step{n}, label %nat_done{n}"
        )
        .unwrap();
        self.label(format!("nat_step{n}"));
        let (next, pred_input) = self.nat_predecessor(
            k,
            next,
            (pred, reverse),
            &count,
            (n, Some(&format!("%nat_i{n}"))),
            depth,
        )?;
        self.inputs.insert(acc, (output_ty, answer.clone()));
        // shortcut: invariant inner folds rerun here; hoist them only with their execution condition.
        let stepped = self.scalar_bits_with_folds(k, next, output_ty, depth + 1);
        self.inputs.remove(&acc);
        if let Some(input) = pred_input {
            self.inputs.remove(&input);
        }
        let stepped = stepped?;
        let step_exit = self.block.clone();
        writeln!(self.ir, "  br label %nat_latch{n}").unwrap();
        self.label(format!("nat_latch{n}"));
        writeln!(
            self.ir,
            "  %nat_fold_step{n} = phi {width} [ {stepped}, %{step_exit} ]\n  %nat_next{n} = add i64 %nat_i{n}, 1\n  br label %nat_test{n}"
        )
        .unwrap();
        self.label(format!("nat_done{n}"));
        Ok(Some(answer))
    }

    fn nat_fold_record(
        &mut self,
        k: &mut Kernel,
        result: Id,
        ty: Id,
        depth: usize,
    ) -> Result<Option<RecordFoldValue>> {
        let Some(fold) = record_word_fold(k, result, ty)? else {
            return Ok(None);
        };
        if fold.next == fold.acc {
            let seed = record_fold_result(k, &fold, fold.zero, depth)?;
            return self
                .scalar_bits_with_folds(k, seed, ty, depth + 1)
                .map(|value| Some(RecordFoldValue::Field(value)));
        }
        let count = self.scalar_bits_with_folds(k, fold.word, U64, depth + 1)?;
        let n = self.calls;
        self.calls += 1;
        if !k.mentions(fold.next, fold.acc)? {
            writeln!(
                self.ir,
                "  %nat_nonzero{n} = icmp ne i64 {count}, 0\n  br i1 %nat_nonzero{n}, label %nat_step{n}, label %nat_zero{n}"
            )
            .unwrap();
            self.label(format!("nat_zero{n}"));
            let seed = record_fold_result(k, &fold, fold.zero, depth)?;
            let seed = self.scalar_bits_with_folds(k, seed, ty, depth + 1)?;
            let zero_exit = self.block.clone();
            writeln!(self.ir, "  br label %nat_done{n}").unwrap();
            self.label(format!("nat_step{n}"));
            let (next, pred_input) = self.nat_predecessor(
                k,
                fold.next,
                (fold.pred, fold.reverse),
                &count,
                (n, None),
                depth,
            )?;
            let step = record_fold_result(k, &fold, next, depth)?;
            let step = self.scalar_bits_with_folds(k, step, ty, depth + 1);
            if let Some(input) = pred_input {
                self.inputs.remove(&input);
            }
            let step = step?;
            let step_exit = self.block.clone();
            writeln!(self.ir, "  br label %nat_done{n}").unwrap();
            self.label(format!("nat_done{n}"));
            let answer = format!("%nat_acc{n}");
            writeln!(
                self.ir,
                "  {answer} = phi {} [ {seed}, %{zero_exit} ], [ {step}, %{step_exit} ]",
                scalar_width(ty)
            )
            .unwrap();
            return Ok(Some(RecordFoldValue::Field(answer)));
        }

        let mut seeds = Vec::new();
        for field in &fold.fields {
            let seed = k.project(fold.zero, &field.name)?;
            seeds.push(self.scalar_bits_with_folds(k, seed, field.ty, depth + 1)?);
        }
        let from = self.block.clone();
        writeln!(self.ir, "  br label %nat_test{n}").unwrap();
        self.label(format!("nat_test{n}"));
        writeln!(
            self.ir,
            "  %nat_i{n} = phi i64 [ 0, %{from} ], [ %nat_next{n}, %nat_latch{n} ]"
        )
        .unwrap();
        let mut vars = Vec::new();
        for (i, field) in fold.fields.iter().enumerate() {
            let answer = format!("%nat_acc{n}_{i}");
            writeln!(
                self.ir,
                "  {answer} = phi {} [ {}, %{from} ], [ %nat_fold_step{n}_{i}, %nat_latch{n} ]",
                scalar_width(field.ty),
                seeds[i]
            )
            .unwrap();
            vars.push((field.name.clone(), k.put(Node::Var)?, field.ty, answer));
        }
        writeln!(
            self.ir,
            "  %nat_more{n} = icmp ult i64 %nat_i{n}, {count}\n  br i1 %nat_more{n}, label %nat_step{n}, label %nat_done{n}"
        )
        .unwrap();
        self.label(format!("nat_step{n}"));
        let previous = k.put(Node::Record(
            vars.iter()
                .map(|(name, var, _, _)| (name.clone(), *var))
                .collect(),
        ))?;
        let step = k.replace(fold.next, fold.acc, previous, depth)?;
        let (step, pred_input) = self.nat_predecessor(
            k,
            step,
            (fold.pred, fold.reverse),
            &count,
            (n, Some(&format!("%nat_i{n}"))),
            depth,
        )?;
        for (_, var, field_ty, answer) in &vars {
            self.inputs.insert(*var, (*field_ty, answer.clone()));
        }
        let stepped = (|| -> Result<Vec<String>> {
            let mut values = Vec::new();
            // shortcut: fields can repeat a shared inner fold; share it when that cost matters.
            for field in &fold.fields {
                let value = k.project(step, &field.name)?;
                values.push(self.scalar_bits_with_folds(k, value, field.ty, depth + 1)?);
            }
            Ok(values)
        })();
        for (_, var, _, _) in &vars {
            self.inputs.remove(var);
        }
        if let Some(input) = pred_input {
            self.inputs.remove(&input);
        }
        let stepped = stepped?;
        let step_exit = self.block.clone();
        writeln!(self.ir, "  br label %nat_latch{n}").unwrap();
        self.label(format!("nat_latch{n}"));
        for (i, (field, value)) in fold.fields.iter().zip(stepped).enumerate() {
            writeln!(
                self.ir,
                "  %nat_fold_step{n}_{i} = phi {} [ {value}, %{step_exit} ]",
                scalar_width(field.ty)
            )
            .unwrap();
        }
        writeln!(
            self.ir,
            "  %nat_next{n} = add i64 %nat_i{n}, 1\n  br label %nat_test{n}"
        )
        .unwrap();
        self.label(format!("nat_done{n}"));
        Ok(Some(RecordFoldValue::Record(
            fold.fold,
            fold.fields
                .iter()
                .enumerate()
                .map(|(i, field)| (field.name.clone(), field.ty, format!("%nat_acc{n}_{i}")))
                .collect(),
            fold.finish,
        )))
    }

    // DECISION(2026-12-26): Join a fold-bearing scalar choice before its consumer. Why: one foreign request must retain one call site and run only the selected arm's loop. Rejected: splitting the whole request (nested choices can bypass its issue path and duplicate calls).
    fn choice_value(&mut self, k: &mut Kernel, id: Id, ty: Id, depth: usize) -> Result<String> {
        let choice = Choice::find(k, id)?;
        if choice.yes == choice.no {
            let selected = choice.reduce(k, id, true)?;
            return self.scalar_bits_with_folds(k, selected, ty, depth);
        }
        let condition = self.scalar_bits_with_folds(k, choice.subject, BOOL, depth)?;
        let n = self.calls;
        self.calls += 1;
        writeln!(
            self.ir,
            "  br i1 {condition}, label %choice_yes{n}, label %choice_no{n}"
        )
        .unwrap();
        // shortcut: nested choices can double emitted work at each level; hoist shared work if ordinary programs exhaust the output budget.
        self.label(format!("choice_yes{n}"));
        let yes_arm = choice.reduce(k, id, true)?;
        let yes = self.scalar_bits_with_folds(k, yes_arm, ty, depth)?;
        let yes_exit = self.block.clone();
        writeln!(self.ir, "  br label %choice_join{n}").unwrap();
        self.label(format!("choice_no{n}"));
        let no_arm = choice.reduce(k, id, false)?;
        let no = self.scalar_bits_with_folds(k, no_arm, ty, depth)?;
        let no_exit = self.block.clone();
        writeln!(self.ir, "  br label %choice_join{n}").unwrap();
        self.label(format!("choice_join{n}"));
        let result = format!("%choice_value{n}");
        writeln!(
            self.ir,
            "  {result} = phi {} [ {yes}, %{yes_exit} ], [ {no}, %{no_exit} ]",
            scalar_width(ty)
        )
        .unwrap();
        self.charge_output(k)?;
        Ok(result)
    }

    fn scalar_bits_with_folds(
        &mut self,
        k: &mut Kernel,
        value: Id,
        ty: Id,
        depth: usize,
    ) -> Result<String> {
        let mut value = value;
        let mut installed = Vec::new();
        let result = (|| -> Result<String> {
            // shortcut: rescanning costs more for many independent folds; upgrade if large sums exhaust the budget.
            'scan: loop {
                k.step(depth)?;
                k.spend(self.inputs.len())?;
                let active: BTreeSet<_> =
                    self.inputs.iter().map(|(&id, (ty, _))| (id, *ty)).collect();
                k.spend(active.len())?;
                let mut seen = active.clone();
                let operands = strict_operands(k, value, ty, &mut seen)?;
                let mut next = None;
                for operand in operands {
                    next = match operand {
                        StrictOperand::Fold(id, fold_ty) => {
                            let result =
                                self.nat_fold(k, id, fold_ty, depth + 1)?.ok_or_else(|| {
                                    Diagnostic::unsupported(
                                        "word-backed natural fold changed during lowering",
                                    )
                                })?;
                            self.charge_output(k)?;
                            Some((id, fold_ty, result))
                        }
                        StrictOperand::RecordFold(id, field_ty) => {
                            let result = self
                                .nat_fold_record(k, id, field_ty, depth + 1)?
                                .ok_or_else(|| {
                                    Diagnostic::unsupported(
                                        "word-backed record fold changed during lowering",
                                    )
                                })?;
                            self.charge_output(k)?;
                            match result {
                                RecordFoldValue::Field(value) => Some((id, field_ty, value)),
                                RecordFoldValue::Record(fold, fields, finish) => {
                                    // DECISION(2026-12-26): Replace the record fold rather than one projection. Why: later projections must read the same loop state.
                                    let mut values = Vec::new();
                                    let mut args = Vec::new();
                                    for (name, ty, value) in fields {
                                        let var = k.put(Node::Var)?;
                                        self.inputs.insert(var, (ty, value));
                                        installed.push(var);
                                        args.push(var);
                                        values.push((name, var));
                                    }
                                    let record = k.put(Node::Record(values))?;
                                    let replacement = if let Some(zero) = finish {
                                        k.specialize(zero, &args, depth)?
                                    } else {
                                        record
                                    };
                                    value = k.replace(value, fold, replacement, depth)?;
                                    continue 'scan;
                                }
                            }
                        }
                        StrictOperand::Choice(id, choice_ty, direct_enum)
                            if choice_arms_need_fold(k, id, choice_ty, direct_enum, &active)? =>
                        {
                            let result = self.choice_value(k, id, choice_ty, depth + 1)?;
                            Some((id, choice_ty, result))
                        }
                        StrictOperand::Choice(..) => None,
                    };
                    if next.is_some() {
                        break;
                    }
                }
                let Some((id, next_ty, register)) = next else {
                    break;
                };
                // DECISION(2026-12-26): Freeze emitted operands as Vars. Why: later choice rewrites can rebuild a fold with a new ID.
                let var = k.put(Node::Var)?;
                value = k.replace(value, id, var, depth)?;
                self.inputs.insert(var, (next_ty, register));
                installed.push(var);
            }
            self.scalar(k, value, ty)
        })();
        for id in installed {
            self.inputs.remove(&id);
        }
        result
    }

    fn scalar_with_folds(&mut self, k: &mut Kernel, value: Id, output: Scalar) -> Result<String> {
        let value = self.scalar_bits_with_folds(k, value, output.ty(), 0)?;
        let Some(width) = output.bit_width() else {
            return Ok(value);
        };
        let cast = format!("%v{}", self.next);
        self.next += 1;
        writeln!(
            self.ir,
            "  {cast} = bitcast {width} {value} to {}",
            output.abi()
        )
        .unwrap();
        Ok(cast)
    }
}

fn count_type(target: Target) -> &'static str {
    match target {
        Target::Wasm32 => "i32",
        Target::X86_64 | Target::WindowsX86_64 | Target::AArch64 => "i64",
    }
}
