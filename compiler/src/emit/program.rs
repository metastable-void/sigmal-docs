// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Lower checked pure terms to a scratch-backed runtime program.
use super::*;
use crate::kernel::{Children, Nat, Symbol, UNIT, word_type};
use crate::syntax::Literal;
mod retained_layout;
mod runtime;
pub(crate) use runtime::int_program_ir;
pub(crate) use runtime::nat_program_ir;
pub(crate) use runtime::program_ir;
pub(crate) use runtime::retained_program_ir;

pub(crate) fn validate_pure_program_with_words(unit: &Checked, words: usize) -> Result<()> {
    Program::prepare_with_words(unit, words).map(drop)
}

pub(crate) fn validate_session_program(unit: &Checked) -> Result<()> {
    session_kind(unit).map(drop)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SessionKind {
    Replay,
    Retained,
}

pub(crate) fn session_kind(unit: &Checked) -> Result<SessionKind> {
    if matches!(unit.kernel.get(unit.result.ty), Node::Row(_)) {
        Program::prepare_retained(unit)?;
        Ok(SessionKind::Retained)
    } else if matches!(Program::prepare(unit)?.output, Output::Result(_, _)) {
        Ok(SessionKind::Replay)
    } else {
        Err(Diagnostic::unsupported(
            "a session program needs Result (List U8) (List U8) output",
        ))
    }
}

/// An owning evaluator for a checked pure `start` and `step` record.
pub struct RetainedSession {
    program: Program,
    state: Option<Id>,
    limits: crate::Limits,
}

impl RetainedSession {
    /// Check the retained signature and copy the checked state from the unit.
    pub fn new(unit: &Checked) -> Result<Self> {
        Ok(Self {
            program: Program::prepare_retained(unit)?,
            state: None,
            limits: unit.limits,
        })
    }

    /// Advance on either language result; a checking diagnostic leaves the
    /// previous state available for another attempt.
    pub fn step(&mut self, input: &[u8]) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
        // shortcut: cloning makes a failed step atomic; replace it if long-running host sessions need cheaper steps.
        let mut k = self.program.kernel.clone();
        k.renew_budget(self.limits);
        let list = input_list(&mut k, input)?;
        let retained = self.program.retained.as_ref().expect("retained program");
        let state = self.state.unwrap_or(retained.start);
        let frame = k.rewrite(
            retained.resume_root,
            &BTreeMap::from([(retained.state_input, state), (self.program.input, list)]),
            0,
        )?;
        let state = k.project(frame, &"state".into())?;
        let output = k.project(frame, &"output".into())?;
        let bytes = decode_output(&mut k, output, self.program.output)?;
        self.program.kernel = k;
        self.state = Some(state);
        Ok(bytes)
    }
}

pub(crate) fn eval_program_with_words(
    unit: &Checked,
    input: &[u8],
    words: &[u32],
) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
    // DECISION(2026-12-28): Evaluate before target classification. Why: a checked term can exceed an emitter's limits.
    let program = Program::prepare_with_words(unit, words.len())?;
    let mut k = program.kernel;
    let list = input_list(&mut k, input)?;
    let mut result = program.root;
    for (&var, &word) in program.word_inputs.iter().zip(words) {
        let value = k.put(Node::Word(U32, u64::from(word)))?;
        result = k.replace(result, var, value, 0)?;
    }
    result = k.replace(result, program.input, list, 0)?;
    decode_output(&mut k, result, program.output)
}

fn input_list(k: &mut Kernel, input: &[u8]) -> Result<Id> {
    // DECISION(2026-12-28): Construct the checked List U8 family here. Why: the sequence profile's cached constructors belong to its Fin 256 byte carrier.
    let list = k.apply(k.sequence_profile()?.list.value, U8, 0)?;
    let (head, parameters) = k.spine(list)?;
    let family = k.family(head)?;
    let (nil_index, cons_index) = (family.index(&"Nil".into())?, family.index(&"Cons".into())?);
    let nil = k.constructor(head, nil_index, &parameters)?.value;
    let cons = k.constructor(head, cons_index, &parameters)?.value;
    let mut list = nil;
    for &byte in input.iter().rev() {
        let value = k.put(Node::Word(U8, u64::from(byte)))?;
        list = k.specialize(cons, &[value, list], 0)?;
    }
    Ok(list)
}

fn decode_output(
    k: &mut Kernel,
    mut result: Id,
    output: Output,
) -> Result<core::result::Result<Vec<u8>, Vec<u8>>> {
    let mut error = false;
    if let Output::Result(ok, err) | Output::ResultNatList(ok, err) = output {
        let (head, args) = k.spine(result)?;
        let Node::Constructor(_, tag) = *k.get(head) else {
            return Err(Diagnostic::unsupported(
                "a pure program did not produce a Result",
            ));
        };
        error = tag == err;
        if tag != ok && !error {
            return Err(Diagnostic::unsupported(
                "a pure program produced another Result constructor",
            ));
        }
        result = *args
            .last()
            .ok_or_else(|| Diagnostic::unsupported("missing Result payload"))?;
    }
    if matches!(output, Output::Nat | Output::ResultNatList(_, _)) && !error {
        let Node::Natural(n) = k.get(result) else {
            return Err(Diagnostic::unsupported(
                "a pure program did not produce a natural",
            ));
        };
        return Ok(Ok(n.to_bytes()));
    }
    let list = k.apply(k.sequence_profile()?.list.value, U8, 0)?;
    let (head, parameters) = k.spine(list)?;
    let family = k.family(head)?;
    let (nil_index, cons_index) = (family.index(&"Nil".into())?, family.index(&"Cons".into())?);
    let nil = k.constructor(head, nil_index, &parameters)?.value;
    let cons = k.constructor(head, cons_index, &parameters)?.value;
    let mut bytes = Vec::new();
    loop {
        if k.equal(result, nil, 0)? {
            break;
        }
        let Some((head, [value, tail])) = k.split_args::<2>(result) else {
            return Err(Diagnostic::unsupported(
                "a pure program did not produce a byte list",
            ));
        };
        if !k.equal(head, cons, 0)? {
            return Err(Diagnostic::unsupported(
                "a pure program produced another list constructor",
            ));
        }
        let Node::Word(U8, byte) = *k.get(value) else {
            return Err(Diagnostic::unsupported(
                "a pure program produced a non-byte element",
            ));
        };
        bytes.push(byte as u8);
        result = tail;
    }
    Ok(if error { Err(bytes) } else { Ok(bytes) })
}

#[derive(Clone, Debug)]
enum Expr {
    Var(Id),
    Word(u64),
    Construct {
        tag: usize,
        fields: Vec<Id>,
        nullary: Option<usize>,
    },
    ClosedNat(Vec<u8>),
    NatAdd {
        base: Id,
        count: usize,
    },
    NatSum {
        subject: Id,
        seed: Id,
        stride: u32,
    },
    ClosedBytes {
        bytes: crate::kernel::Shared<Vec<u8>>,
        first: usize,
        next: usize,
        cons: usize,
        wrap: usize,
        octets: usize,
    },
    ClosedWords {
        bytes: Vec<u8>,
        cons: usize,
    },
    WordNat {
        var: Id,
    },
    Lam(Id, Id),
    App(Id, Id),
    Project(Id, usize),
    Scalar {
        term: Id,
        ty: Id,
        inputs: Vec<(Id, Id)>,
    },
    BoolCase {
        subject: Id,
        no: Id,
        yes: Id,
    },
    Case {
        subject: Id,
        arms: Vec<CaseArm>,
        nullary: Vec<usize>,
        nat: Option<usize>,
    },
    Recur {
        subject: Id,
        case: Id,
        depth: usize,
    },
}

#[derive(Clone, Debug)]
struct CaseArm {
    body: Id,
    fields: Vec<Id>,
    children: Vec<(usize, Vec<usize>)>,
    answers: Vec<Id>,
    functions: Vec<FunctionChild>,
}

#[derive(Clone, Debug)]
struct FunctionChild {
    field: usize,
    answer: Id,
    var: Id,
    body: Id,
}

struct LiteralMatch {
    id: Id,
    subject: Id,
    elim: alloc::boxed::Box<crate::kernel::Eliminator>,
    fields: Vec<usize>,
}

enum ScalarInputs {
    Ready(Vec<(Id, Id)>),
    Blocked(Id),
}

impl Expr {
    fn literal_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::ClosedNat(bytes) | Self::ClosedWords { bytes, .. } => Some(bytes),
            Self::ClosedBytes { bytes, .. } => Some(bytes),
            _ => None,
        }
    }

    fn children(&self) -> Vec<Id> {
        match *self {
            Self::Var(_)
            | Self::Word(_)
            | Self::ClosedNat(_)
            | Self::ClosedBytes { .. }
            | Self::ClosedWords { .. }
            | Self::WordNat { .. }
            | Self::Scalar { .. } => Vec::new(),
            Self::NatAdd { base, .. } => vec![base],
            Self::NatSum { subject, seed, .. } => vec![subject, seed],
            Self::Construct { ref fields, .. } => fields.clone(),
            Self::App(a, b) => vec![a, b],
            Self::Project(record, _) => vec![record],
            Self::Lam(_, body) => vec![body],
            Self::BoolCase { subject, no, yes } => vec![subject, no, yes],
            Self::Case {
                subject, ref arms, ..
            } => {
                let mut children = vec![subject];
                children.extend(arms.iter().map(|arm| arm.body));
                children.extend(
                    arms.iter()
                        .flat_map(|arm| arm.functions.iter().map(|f| f.body)),
                );
                children
            }
            Self::Recur { subject, .. } => vec![subject],
        }
    }
}

#[derive(Clone, Copy)]
enum Output {
    List,
    Result(usize, usize),
    ResultNatList(usize, usize),
    Nat,
    Int(usize, usize),
}

struct Retained {
    resume_root: Id,
    state_input: Id,
    start: Id,
    state_key: usize,
    output_key: usize,
    state_ty: Id,
    layouts: Option<retained_layout::Layouts>,
}

struct Program {
    terms: BTreeMap<Id, Expr>,
    memo: BTreeMap<Id, BTreeSet<Id>>,
    root: Id,
    input: Id,
    second_input: Option<Id>,
    word_inputs: Vec<Id>,
    list_cons: Option<usize>,
    output: Output,
    retained: Option<Retained>,
    kernel: Kernel,
}

impl Program {
    // DECISION(2026-12-28): Compile checked contracts and packages through the byte-copy program boundary. Why: they change checking evidence, not the pure runtime term. Rejected: a whole-unit export gate (it rejects valid pure programs).
    fn prepare(unit: &Checked) -> Result<Self> {
        Self::prepare_with_words(unit, 0)
    }

    fn prepare_with_words(unit: &Checked, arity: usize) -> Result<Self> {
        let mut k = unit.kernel.clone();
        let list = k
            .sequences
            .as_ref()
            .ok_or_else(|| Diagnostic::unsupported("a pure byte-list program needs List"))?
            .list
            .value;
        let list_u8 = k.apply(list, U8, 0)?;
        let (head, parameters) = k.spine(list_u8)?;
        let family = k.family(head)?;
        let (cons, parameter_count) = (family.index(&"Cons".into())?, family.parameters);
        if parameters.len() != parameter_count {
            return Err(Diagnostic::unsupported("unsupported List U8 declaration"));
        }
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(unit.result.ty)
        else {
            return Err(Diagnostic::unsupported(
                "a pure byte-list program needs a function",
            ));
        };
        if !k.equal(domain, list_u8, 0)? {
            return Err(Diagnostic::unsupported(
                "a pure byte-list program needs List U8 input",
            ));
        }
        let input = k.put(Node::Var)?;
        let mut output = k.replace(result, var, input, 0)?;
        let mut root = k.apply(unit.result.value, input, 0)?;
        let mut word_inputs = Vec::new();
        for _ in 0..arity {
            let Node::Pi {
                domain,
                var,
                result,
            } = *k.get(output)
            else {
                return Err(Diagnostic::unsupported(
                    "a pure program needs the requested U32 arguments",
                ));
            };
            if !k.equal(domain, U32, 0)? {
                return Err(Diagnostic::unsupported(
                    "a pure program needs the requested U32 arguments",
                ));
            }
            let word = k.put(Node::Var)?;
            output = k.replace(result, var, word, 0)?;
            root = k.apply(root, word, 0)?;
            word_inputs.push(word);
        }
        let output_kind = if k.equal(output, list_u8, 0)? {
            Output::List
        } else if k.equal(output, NAT, 0)? {
            Output::Nat
        } else {
            let result = k
                .indices
                .as_ref()
                .ok_or_else(|| Diagnostic::unsupported("a pure program needs standard Result"))?
                .result
                .value;
            let result_list = k.specialize(result, &[list_u8, list_u8], 0)?;
            let result_nat_list = k.specialize(result, &[NAT, list_u8], 0)?;
            let (head, _) = k.spine(result_list)?;
            let family = k.family(head)?;
            let tags = (family.index(&"Ok".into())?, family.index(&"Err".into())?);
            if k.equal(output, result_list, 0)? {
                Output::Result(tags.0, tags.1)
            } else if k.equal(output, result_nat_list, 0)? {
                Output::ResultNatList(tags.0, tags.1)
            } else {
                return Err(Diagnostic::unsupported(
                    "a pure byte-list program needs List U8, Nat, Result (List U8) (List U8), or Result Nat (List U8) output",
                ));
            }
        };
        Ok(Self {
            terms: BTreeMap::new(),
            memo: BTreeMap::new(),
            root,
            input,
            second_input: None,
            word_inputs,
            list_cons: Some(cons),
            output: output_kind,
            retained: None,
            kernel: k,
        })
    }

    fn prepare_nat(unit: &Checked, arity: usize) -> Result<Self> {
        let mut k = unit.kernel.clone();
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(unit.result.ty)
        else {
            return Err(Diagnostic::unsupported("a Nat program needs Nat -> Nat"));
        };
        if !k.equal(domain, NAT, 0)? {
            return Err(Diagnostic::unsupported("a Nat program needs Nat -> Nat"));
        }
        let input = k.put(Node::Var)?;
        let mut output = k.replace(result, var, input, 0)?;
        let mut root = k.apply(unit.result.value, input, 0)?;
        let second_input = if arity == 2 {
            let Node::Pi {
                domain,
                var,
                result,
            } = *k.get(output)
            else {
                return Err(Diagnostic::unsupported(
                    "a Nat program needs Nat -> Nat -> Nat",
                ));
            };
            if !k.equal(domain, NAT, 0)? {
                return Err(Diagnostic::unsupported(
                    "a Nat program needs Nat -> Nat -> Nat",
                ));
            }
            let second = k.put(Node::Var)?;
            output = k.replace(result, var, second, 0)?;
            root = k.apply(root, second, 0)?;
            Some(second)
        } else {
            None
        };
        if !k.equal(output, NAT, 0)? {
            return Err(Diagnostic::unsupported("a Nat program needs a Nat result"));
        }
        Ok(Self {
            terms: BTreeMap::new(),
            memo: BTreeMap::new(),
            root,
            input,
            second_input,
            word_inputs: Vec::new(),
            list_cons: None,
            output: Output::Nat,
            retained: None,
            kernel: k,
        })
    }

    fn prepare_int(unit: &Checked, arity: usize) -> Result<Self> {
        let mut k = unit.kernel.clone();
        let int = k
            .int
            .ok_or_else(|| Diagnostic::unsupported("an Int program needs standard Int"))?;
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(unit.result.ty)
        else {
            return Err(Diagnostic::unsupported("an Int program needs Int -> Int"));
        };
        if !k.equal(domain, int, 0)? {
            return Err(Diagnostic::unsupported("an Int program needs Int -> Int"));
        }
        let input = k.put(Node::Var)?;
        let mut output = k.replace(result, var, input, 0)?;
        let mut root = k.apply(unit.result.value, input, 0)?;
        let second_input = if arity == 2 {
            let Node::Pi {
                domain,
                var,
                result,
            } = *k.get(output)
            else {
                return Err(Diagnostic::unsupported(
                    "an Int program needs Int -> Int -> Int",
                ));
            };
            if !k.equal(domain, int, 0)? {
                return Err(Diagnostic::unsupported(
                    "an Int program needs Int -> Int -> Int",
                ));
            }
            let second = k.put(Node::Var)?;
            output = k.replace(result, var, second, 0)?;
            root = k.apply(root, second, 0)?;
            Some(second)
        } else {
            None
        };
        if !k.equal(output, int, 0)? {
            return Err(Diagnostic::unsupported(
                "an Int program needs an Int result",
            ));
        }
        let (head, _) = k.spine(int)?;
        let family = k.family(head)?;
        let tags = (
            family.index(&"Nonnegative".into())?,
            family.index(&"NegativeStep".into())?,
        );
        Ok(Self {
            terms: BTreeMap::new(),
            memo: BTreeMap::new(),
            root,
            input,
            second_input,
            word_inputs: Vec::new(),
            list_cons: None,
            output: Output::Int(tags.0, tags.1),
            retained: None,
            kernel: k,
        })
    }

    fn prepare_retained(unit: &Checked) -> Result<Self> {
        if unit.has_contracts {
            return Err(Diagnostic::unsupported(
                "a retained pure state cannot carry ownership contracts",
            ));
        }
        let mut k = unit.kernel.clone();
        let list = k
            .sequences
            .as_ref()
            .ok_or_else(|| Diagnostic::unsupported("a retained program needs List"))?
            .list
            .value;
        let list_u8 = k.apply(list, U8, 0)?;
        let (head, parameters) = k.spine(list_u8)?;
        let family = k.family(head)?;
        let (cons, parameter_count) = (family.index(&"Cons".into())?, family.parameters);
        if parameters.len() != parameter_count {
            return Err(Diagnostic::unsupported("unsupported List U8 declaration"));
        }
        let Node::Row(row) = k.get(unit.result.ty).clone() else {
            return Err(Diagnostic::unsupported("a retained program needs a record"));
        };
        if row.len() != 2
            || !row.iter().any(|f| f.name == "start".into())
            || !row.iter().any(|f| f.name == "step".into())
        {
            return Err(Diagnostic::unsupported(
                "a retained program needs exactly start and step fields",
            ));
        }
        let start = k.project(unit.result.value, &"start".into())?;
        let step = k.project(unit.result.value, &"step".into())?;
        let state_ty = k.field_type(&row, unit.result.value, &"start".into(), 0)?;
        let step_ty = k.field_type(&row, unit.result.value, &"step".into(), 0)?;
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(step_ty)
        else {
            return Err(Diagnostic::unsupported("step must take the state"));
        };
        if !k.equal(domain, state_ty, 0)? {
            return Err(Diagnostic::unsupported("step must take the state"));
        }
        let state_input = k.put(Node::Var)?;
        let after_state = k.replace(result, var, state_input, 0)?;
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(after_state)
        else {
            return Err(Diagnostic::unsupported("step must take List U8 input"));
        };
        if !k.equal(domain, list_u8, 0)? {
            return Err(Diagnostic::unsupported("step must take List U8 input"));
        }
        let input = k.put(Node::Var)?;
        let frame_ty = k.replace(result, var, input, 0)?;
        let resumed = k.apply(step, state_input, 0)?;
        let resume_root = k.apply(resumed, input, 0)?;
        let initial = k.put(Node::Lam {
            var: state_input,
            body: resume_root,
        })?;
        let root = k.put(Node::App(initial, start))?;
        let Node::Row(frame) = k.get(frame_ty).clone() else {
            return Err(Diagnostic::unsupported("step must return a frame record"));
        };
        if frame.len() != 2
            || !frame.iter().any(|f| f.name == "state".into())
            || !frame.iter().any(|f| f.name == "output".into())
        {
            return Err(Diagnostic::unsupported(
                "a retained frame needs exactly state and output fields",
            ));
        }
        let state_result = k.field_type(&frame, resume_root, &"state".into(), 0)?;
        if !k.equal(state_result, state_ty, 0)? {
            return Err(Diagnostic::unsupported(
                "a retained frame must return its state type",
            ));
        }
        let output_ty = k.field_type(&frame, resume_root, &"output".into(), 0)?;
        let result = k
            .indices
            .as_ref()
            .ok_or_else(|| Diagnostic::unsupported("a retained program needs Result"))?
            .result
            .value;
        let result_list = k.specialize(result, &[list_u8, list_u8], 0)?;
        if !k.equal(output_ty, result_list, 0)? {
            return Err(Diagnostic::unsupported(
                "a retained frame needs Result (List U8) (List U8) output",
            ));
        }
        let (head, _) = k.spine(result_list)?;
        let family = k.family(head)?;
        let tags = (family.index(&"Ok".into())?, family.index(&"Err".into())?);
        Ok(Self {
            terms: BTreeMap::new(),
            memo: BTreeMap::new(),
            root,
            input,
            second_input: None,
            word_inputs: Vec::new(),
            list_cons: Some(cons),
            output: Output::Result(tags.0, tags.1),
            retained: Some(Retained {
                resume_root,
                state_input,
                start,
                state_key: 0,
                output_key: 0,
                state_ty,
                layouts: None,
            }),
            kernel: k,
        })
    }

    fn build_retained(unit: &Checked) -> Result<Self> {
        Self::build_prepared(Self::prepare_retained(unit)?)
    }

    #[cfg(test)]
    fn build(unit: &Checked) -> Result<Self> {
        Self::build_with_words(unit, 0)
    }

    fn build_with_words(unit: &Checked, arity: usize) -> Result<Self> {
        Self::build_prepared(Self::prepare_with_words(unit, arity)?)
    }

    fn build_nat(unit: &Checked, arity: usize) -> Result<Self> {
        Self::build_prepared(Self::prepare_nat(unit, arity)?)
    }

    fn build_int(unit: &Checked, arity: usize) -> Result<Self> {
        Self::build_prepared(Self::prepare_int(unit, arity)?)
    }

    fn build_prepared(mut program: Self) -> Result<Self> {
        let k = &mut program.kernel;
        let root = program.root;
        let mut terms = BTreeMap::new();
        let mut keys = BTreeMap::new();
        let mut extra = BTreeMap::new();
        let mut answer_modes = BTreeMap::new();
        let mut open_word_lists = BTreeSet::new();
        let mut pending = vec![root];
        if let Some(retained) = &program.retained {
            pending.push(retained.resume_root);
        }
        while let Some(id) = pending.pop() {
            k.spend(1)?;
            if terms.contains_key(&id) {
                continue;
            }
            let expr = if let Some(expr) = extra.remove(&id) {
                expr
            } else {
                Self::classify(
                    k,
                    id,
                    &mut keys,
                    &mut extra,
                    &mut answer_modes,
                    &mut open_word_lists,
                )?
            };
            pending.extend(expr.children());
            terms.insert(id, expr);
        }
        let mut incoming = BTreeMap::new();
        for expr in terms.values() {
            for child in expr.children() {
                k.spend(1)?;
                *incoming.entry(child).or_insert(0usize) += 1;
            }
        }
        let mut memo = BTreeMap::new();
        for (id, count) in incoming {
            if count > 1
                && matches!(
                    terms.get(&id),
                    Some(
                        Expr::App(..)
                            | Expr::Project(..)
                            | Expr::Case { .. }
                            | Expr::BoolCase { .. }
                            | Expr::Construct { nullary: None, .. }
                            | Expr::NatAdd { .. }
                            | Expr::NatSum { .. }
                            | Expr::ClosedNat(_)
                    )
                )
            {
                memo.insert(id, k.free_variables(id)?.iter().copied().collect());
            }
        }
        // DECISION(2026-12-28): Share closed literals across calls. Why: rebuilding them for every input byte can exhaust caller scratch on a valid bounded input.
        for (&id, expr) in &terms {
            if expr.literal_bytes().is_some() {
                memo.insert(id, BTreeSet::new());
            }
        }
        for (&answer, &deferred) in &answer_modes {
            if deferred && terms.contains_key(&answer) {
                memo.insert(answer, k.free_variables(answer)?.iter().copied().collect());
            }
        }
        program.terms = terms;
        program.memo = memo;
        if let Some(retained) = &mut program.retained {
            retained.state_key = *keys
                .get(&"state".into())
                .ok_or_else(|| Diagnostic::unsupported("missing retained state key"))?;
            retained.output_key = *keys
                .get(&"output".into())
                .ok_or_else(|| Diagnostic::unsupported("missing retained output key"))?;
            retained.layouts = retained_layout::Layouts::for_type(k, retained.state_ty, &keys)?;
        }
        Ok(program)
    }

    fn family_fields(k: &Kernel, head: Id) -> Result<(usize, Vec<usize>)> {
        let def = k.family(head)?;
        let mut result = def.head_type;
        let mut arity = 0;
        while let Node::Pi { result: next, .. } = *k.get(result) {
            arity += 1;
            result = next;
        }
        if arity < def.parameters || !matches!(k.get(result), Node::Sort(_)) {
            return Err(Diagnostic::unsupported(
                "a pure program needs a formed family",
            ));
        }
        let counts = def
            .constructors
            .iter()
            .map(|(_, signature)| {
                let mut term = *signature;
                let mut arity = 0usize;
                while let Node::Pi { result, .. } = *k.get(term) {
                    arity += 1;
                    term = result;
                }
                let fields = arity.checked_sub(def.parameters).ok_or_else(|| {
                    Diagnostic::unsupported("a pure program has an incomplete constructor")
                })?;
                if fields > 64 {
                    return Err(Diagnostic::unsupported(
                        "a pure program constructor exceeds 64 fields",
                    ));
                }
                Ok(fields)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok((arity, counts))
    }

    fn branch_only_answer(k: &mut Kernel, body: Id, answer: Id, child: Id) -> Result<bool> {
        // DECISION(2026-12-28): Defer an answer if a nested constructor path avoids it. Why: eager traversal can exhaust scratch before selecting an empty result.
        let mut pending = vec![body];
        let mut seen = BTreeSet::new();
        while let Some(term) = pending.pop() {
            k.spend(1)?;
            if !seen.insert(term) {
                continue;
            }
            if !k.mentions(term, answer)? {
                return Ok(true);
            }
            if let Node::Lam { body, .. } = k.get(term) {
                pending.push(*body);
                continue;
            }
            let Node::Cases { subject, elim } = k.get(term).clone() else {
                continue;
            };
            // DECISION(2026-12-28): Keep direct child inspection eager. Why: deferral saves little at a terminal child but adds scratch to continuing paths.
            if elim.recursive || subject == child || k.mentions(subject, answer)? {
                continue;
            }
            for arm in elim.arms {
                pending.push(k.force_arm(arm, 0)?);
            }
        }
        Ok(false)
    }

    fn scalar(k: &mut Kernel, id: Id, ty: Id, answer_modes: &BTreeMap<Id, bool>) -> Result<Expr> {
        match Self::scalar_inputs(k, id, ty, answer_modes)? {
            ScalarInputs::Ready(inputs) => Ok(Expr::Scalar {
                term: id,
                ty,
                inputs,
            }),
            ScalarInputs::Blocked(operand) => {
                // DECISION(2026-12-27): Isolate one direct scalar operand with a lambda and application. Why: direct rebuilding avoids capturing a shared term under another binder and existing VM frames preserve branch selection. Rejected: another scalar frame (it duplicates VM control flow).
                let var = k.put(Node::Var)?;
                let body = match *k.get(id) {
                    Node::Binary(op, a, b) if a == operand => {
                        k.put(Node::Binary(op, var, if b == operand { var } else { b }))?
                    }
                    Node::Binary(op, a, b) if b == operand => k.put(Node::Binary(op, a, var))?,
                    Node::App(f, arg) if arg == operand => k.put(Node::App(f, var))?,
                    _ => {
                        return Err(Diagnostic::unsupported(
                            "a pure program cannot isolate this scalar operand",
                        ));
                    }
                };
                let function = k.put(Node::Lam { var, body })?;
                Ok(Expr::App(function, operand))
            }
        }
    }

    fn key(keys: &mut BTreeMap<Symbol, usize>, key: Symbol) -> Result<usize> {
        // DECISION(2026-12-27): Give only concrete keys program-local IDs. Why: a fixed ID for an open key could miss an equal runtime record field and trap.
        if matches!(key, Symbol::Open(_)) {
            return Err(Diagnostic::unsupported(
                "a pure program needs concrete record keys",
            ));
        }
        let next = keys.len();
        Ok(*keys.entry(key).or_insert(next))
    }

    fn eta(k: &mut Kernel, id: Id, supplied: usize, arity: usize) -> Result<Expr> {
        let mut applied = id;
        let mut binders = Vec::new();
        for _ in supplied..arity {
            let var = k.put(Node::Var)?;
            applied = k.put(Node::App(applied, var))?;
            binders.push(var);
        }
        for &var in binders.iter().skip(1).rev() {
            applied = k.put(Node::Lam { var, body: applied })?;
        }
        Ok(Expr::Lam(binders[0], applied))
    }

    fn selected_choice_path(k: &mut Kernel, mut id: Id, stop: Id, mut value: Id) -> Result<Id> {
        enum Step {
            App(Id),
            Projection(Symbol),
            Cases(alloc::boxed::Box<crate::kernel::Eliminator>),
        }
        let mut path = Vec::new();
        while id != stop {
            k.spend(1)?;
            match k.get(id).clone() {
                Node::App(f, arg) => {
                    path.push(Step::App(arg));
                    id = f;
                }
                Node::Projection(receiver, key) => {
                    path.push(Step::Projection(key));
                    id = receiver;
                }
                Node::Cases { subject, elim } => {
                    path.push(Step::Cases(elim));
                    id = subject;
                }
                _ => return Err(Diagnostic::unsupported("unsupported literal choice path")),
            }
        }
        for step in path.into_iter().rev() {
            value = match step {
                Step::App(arg) => k.apply(value, arg, 0)?,
                Step::Projection(key) => k.project(value, &key)?,
                Step::Cases(elim) => k.cases(value, elim, 0)?,
            };
        }
        Ok(value)
    }

    fn literal_match(k: &mut Kernel, root: Id) -> Result<Option<LiteralMatch>> {
        let mut id = root;
        loop {
            k.spend(1)?;
            id = match k.get(id).clone() {
                Node::App(f, _) => f,
                Node::Projection(receiver, _) => receiver,
                Node::Cases { subject, elim } => {
                    if id != root && !elim.recursive {
                        let (head, params) = k.spine(elim.family)?;
                        let fields = match Self::family_fields(k, head) {
                            Ok((arity, fields)) if params.len() == arity => Some(fields),
                            Ok(_) => None,
                            Err(error) if error.kind == crate::ErrorKind::Unsupported => None,
                            Err(error) => return Err(error),
                        };
                        if let Some(fields) = fields
                            && !fields.is_empty()
                            && fields.len() == elim.arms.len()
                        {
                            let mut all_literal = true;
                            for (&arm, &count) in elim.arms.iter().zip(&fields) {
                                let mut body = k.force_arm(arm, 0)?;
                                for _ in 0..count {
                                    let Node::Lam { body: next, .. } = *k.get(body) else {
                                        all_literal = false;
                                        break;
                                    };
                                    body = next;
                                }
                                if !all_literal {
                                    break;
                                }
                                if !Self::literal_leaf(k, &[body])? {
                                    all_literal = false;
                                    break;
                                }
                            }
                            if all_literal {
                                return Ok(Some(LiteralMatch {
                                    id,
                                    subject,
                                    elim,
                                    fields,
                                }));
                            }
                        }
                    }
                    subject
                }
                _ => return Ok(None),
            };
        }
    }

    fn literal_leaf(k: &mut Kernel, roots: &[Id]) -> Result<bool> {
        let mut pending = roots.to_vec();
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            k.spend(1)?;
            match k.get(id).clone() {
                Node::Literal(_) => return Ok(true),
                Node::Lam { body, .. } => pending.push(body),
                Node::Record(fields) => pending.extend(fields.into_iter().map(|(_, value)| value)),
                Node::App(..) => {
                    let (head, args) = k.spine(id)?;
                    if let Node::Constructor(owner, _) = *k.get(head) {
                        pending.extend(args.into_iter().skip(k.family(owner)?.parameters));
                    }
                }
                Node::Cases { elim, .. } if !elim.recursive => {
                    for arm in elim.arms {
                        pending.push(k.force_arm(arm, 0)?);
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    // DECISION(2026-12-28): Select a literal-containing arm before constructing its record or consuming its bytes. Why: unary octets can exhaust modest program budgets. Rejected: a literal VM layout (it would require duplicate elimination rules).
    // shortcut: splitting shared arms can copy code; add compact literal cells when a needed program reaches the emission budget.
    fn split_literal_choice(k: &mut Kernel, id: Id) -> Result<Option<Expr>> {
        let choice = match Choice::find(k, id) {
            Ok(choice) => choice,
            Err(error) if error.kind == crate::ErrorKind::Unsupported => return Ok(None),
            Err(error) => return Err(error),
        };
        if !Self::literal_leaf(k, &[choice.yes, choice.no])? {
            return Ok(None);
        }
        Ok(Some(Expr::BoolCase {
            subject: choice.subject,
            yes: Self::selected_choice_path(k, id, choice.id, choice.yes)?,
            no: Self::selected_choice_path(k, id, choice.id, choice.no)?,
        }))
    }

    // DECISION(2026-12-28): Move a literal consumer inside a nonrecursive match. Why: each selected arm can reduce before runtime octets are built.
    // shortcut: copying the consumer into many arms can exhaust emission budgets; use compact literal cells when needed.
    fn push_literal_match(k: &mut Kernel, id: Id) -> Result<Option<Id>> {
        let Some(mut selected) = Self::literal_match(k, id)? else {
            return Ok(None);
        };
        let mut arms = Vec::new();
        for (&arm, &count) in selected.elim.arms.iter().zip(&selected.fields) {
            let mut value = k.force_arm(arm, 0)?;
            let mut vars = Vec::new();
            for _ in 0..count {
                let var = k.put(Node::Var)?;
                value = k.apply(value, var, 0)?;
                vars.push(var);
            }
            let mut body = Self::selected_choice_path(k, id, selected.id, value)?;
            for var in vars.into_iter().rev() {
                body = k.put(Node::Lam { var, body })?;
            }
            arms.push(body);
        }
        selected.elim.arms = arms;
        Ok(Some(k.cases(selected.subject, selected.elim, 0)?))
    }

    // DECISION(2026-12-28): Lower the checked standard word-to-Nat conversion by equality. Why: running its source fold would traverse up to the word's numeric value. Rejected: recognizing a name or a similar shape (either can denote another function).
    fn word_nat(k: &mut Kernel, id: Id) -> Result<Option<Expr>> {
        let Some(word) = word_nat_candidate(k, id) else {
            return Ok(None);
        };
        let from_word = crate::check::word_nat_u64(k)?;
        let Node::Lam { var, body } = *k.get(from_word) else {
            return Ok(None);
        };
        if id == body {
            return Ok(Some(Expr::WordNat { var }));
        }
        let expected = k.apply(from_word, word, 0)?;
        Ok(k.equal(id, expected, 0)?
            .then_some(Expr::App(from_word, word)))
    }

    fn closed_words(
        k: &mut Kernel,
        id: Id,
        open: &mut BTreeSet<Id>,
    ) -> Result<Option<(Vec<u8>, usize)>> {
        // shortcut: pack only closed runs of at least four words; thread an open tail if long prefixes need this path.
        if open.contains(&id) || !matches!(k.get(id), Node::App(..)) {
            return Ok(None);
        }
        let (head, _) = k.spine(id)?;
        if !matches!(k.get(head), Node::Constructor(..)) {
            return Ok(None);
        }
        let Some(profile) = k.sequences.as_ref() else {
            return Ok(None);
        };
        let list = k.apply(profile.list.value, U8, 0)?;
        let (list, parameters) = k.spine(list)?;
        let family = k.family(list)?;
        let nil = family.index(&"Nil".into())?;
        let cons = family.index(&"Cons".into())?;
        let mut seen = Vec::new();
        let mut bytes = Vec::new();
        let mut current = id;
        loop {
            k.spend(1)?;
            if open.contains(&current) {
                break;
            }
            let (head, args) = k.spine(current)?;
            match k.get(head) {
                Node::Constructor(owner, tag) if *owner == list && *tag == cons => {
                    if !args.starts_with(&parameters) {
                        break;
                    }
                    let [value, tail] = &args[parameters.len()..] else {
                        break;
                    };
                    let Node::Word(U8, byte) = *k.get(*value) else {
                        break;
                    };
                    if byte > u8::MAX.into() {
                        break;
                    }
                    seen.push(current);
                    bytes.push(byte as u8);
                    current = *tail;
                }
                Node::Constructor(owner, tag) if *owner == list && *tag == nil => {
                    if args == parameters {
                        return Ok((bytes.len() >= 4).then_some((bytes, cons)));
                    }
                    break;
                }
                _ => break,
            }
        }
        open.extend(seen);
        Ok(None)
    }

    fn classify(
        k: &mut Kernel,
        id: Id,
        keys: &mut BTreeMap<Symbol, usize>,
        extra: &mut BTreeMap<Id, Expr>,
        answer_modes: &mut BTreeMap<Id, bool>,
        open_word_lists: &mut BTreeSet<Id>,
    ) -> Result<Expr> {
        if let Node::Literal(Literal::StoredBytes(bytes)) = k.get(id) {
            let resident = bytes.materialize(k.remaining_steps())?;
            let id = k.put(Node::Literal(Literal::Bytes(resident.into())))?;
            return Self::classify(k, id, keys, extra, answer_modes, open_word_lists);
        }
        if let Some((bytes, cons)) = Self::closed_words(k, id, open_word_lists)? {
            return Ok(Expr::ClosedWords { bytes, cons });
        }
        if matches!(
            k.get(id),
            Node::App(..) | Node::Constructor(..) | Node::Family(..)
        ) {
            let (head, args) = k.spine(id)?;
            if matches!(k.get(head), Node::Family(..)) {
                let arity = Self::family_fields(k, head)?.0;
                if args.len() == arity {
                    // A complete family application is a type value with no runtime inspection.
                    return Ok(Expr::Word(0));
                }
                if args.len() < arity {
                    // DECISION(2026-12-28): Keep partial families as closures. Why: a runtime-selected function can apply one to a type argument. Rejected: erasing it to a word (the call would read that word as a closure).
                    return Self::eta(k, id, args.len(), arity);
                }
            }
            if let Node::Constructor(owner, index) = *k.get(head) {
                if owner == BOOL && args.is_empty() {
                    return Ok(Expr::Word(index as u64));
                }
                if owner == BOOL {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an unsupported constructor",
                    ));
                }
                let (uniform, counts) = {
                    let def = k.family(owner)?;
                    (def.parameters, Self::family_fields(k, owner)?.1)
                };
                let fields = *counts.get(index).ok_or_else(|| {
                    Diagnostic::unsupported("a pure program has an unknown constructor")
                })?;
                if args.len() > uniform + fields {
                    return Err(Diagnostic::unsupported(
                        "a pure program constructor has too many arguments",
                    ));
                }
                if args.len() == uniform + fields {
                    if owner == NAT && fields == 1 {
                        return Ok(Expr::NatAdd {
                            base: args[uniform],
                            count: 1,
                        });
                    }
                    let nullary =
                        (fields == 0).then(|| counts[..index].iter().filter(|&&n| n == 0).count());
                    return Ok(Expr::Construct {
                        tag: index,
                        fields: args[uniform..].to_vec(),
                        nullary,
                    });
                }
                if args.len() <= uniform {
                    // DECISION(2026-12-27): Expand constructor arity without reopening field types. Why: types are erased, and a computed key in one can block an otherwise valid runtime program.
                    return Self::eta(k, id, args.len(), uniform + fields);
                }
                // A supplied value field stays in its ordinary application frame.
            }
        }
        match k.get(id).clone() {
            Node::Var => Ok(Expr::Var(id)),
            // DECISION(2026-12-28): Store closed naturals in packed limb cells. Why: one cell handles values beyond u128 without a term or scratch cell per successor. Rejected: unary successors (space grows with the value).
            Node::Natural(n) => {
                let (tag, fields) = k.select_arm(id, 0)?.expect("natural has a constructor");
                let bytes = n.to_bytes();
                if !bytes.is_empty() {
                    debug_assert_ne!(bytes.last(), Some(&0));
                    return Ok(Expr::ClosedNat(bytes));
                }
                Ok(Expr::Construct {
                    tag,
                    nullary: fields.is_empty().then_some(0),
                    fields,
                })
            }
            // DECISION(2026-12-28): Lower an open successor chain as one addition. Why: the checked node carries its base and length. Rejected: one term per predecessor (IR and scratch grow with the offset).
            Node::Next { base, len, .. } => Ok(Expr::NatAdd { base, count: len }),
            Node::Word(_, bits) => Ok(Expr::Word(bits)),
            Node::Literal(Literal::Bytes(bytes)) => {
                let p = k.sequence_profile()?;
                let (fin, list, byte_string) = (p.fin.value, p.list.value, p.byte_string);
                let bound = k.natural(Nat::Small(256))?;
                let fin = k.apply(fin, bound, 0)?;
                let (fin, _) = k.spine(fin)?;
                let list = k.apply(list, U8, 0)?;
                let (list, _) = k.spine(list)?;
                let (byte_string, _) = k.spine(byte_string)?;
                let first = k.family(fin)?.index(&"First".into())?;
                let next = k.family(fin)?.index(&"Next".into())?;
                let cons = k.family(list)?.index(&"Cons".into())?;
                let wrap = k.family(byte_string)?.index(&"Wrap".into())?;
                let octets = Self::key(keys, "octets".into())?;
                Ok(Expr::ClosedBytes {
                    bytes,
                    first,
                    next,
                    cons,
                    wrap,
                    octets,
                })
            }
            // Supported primitive type values occupy an inert runtime slot.
            // A stored constructor still binds its uniform argument before a value field.
            Node::Atom if word_type(id).is_some() || matches!(id, FLOAT32 | FLOAT64) => {
                Ok(Expr::Word(0))
            }
            // DECISION(2026-12-28): Erase formed type values in pure programs. Why: runtime eliminators cannot inspect function, record, or universe types, and their components are total.
            Node::Pi { .. } | Node::Row(..) | Node::Sort(_) => Ok(Expr::Word(0)),
            // DECISION(2026-12-27): Carry closed floats in word slots by their exact bits. Why: the pure VM performs no floating-point arithmetic, preserving NaN payloads and signed zero.
            Node::Float32(bits) => Ok(Expr::Word(u64::from(bits))),
            Node::Float64(bits) => Ok(Expr::Word(bits)),
            Node::Lam { var, body } => Ok(Expr::Lam(var, body)),
            Node::Builtin(op) => {
                let a = k.put(Node::Var)?;
                let b = k.put(Node::Var)?;
                let body = k.put(Node::Binary(op, a, b))?;
                let inner = k.put(Node::Lam { var: b, body })?;
                Ok(Expr::Lam(a, inner))
            }
            Node::Cast(_, _) => {
                let arg = k.put(Node::Var)?;
                let body = k.put(Node::App(id, arg))?;
                Ok(Expr::Lam(arg, body))
            }
            Node::Record(fields) => {
                // DECISION(2026-12-27): Represent records with the VM's keyed environment cells. Why: the same key/value/parent layout supports projection without a row-type offset. Rejected: positional fields (a projection term carries no row type).
                let Some((key, value)) = fields.first() else {
                    return Ok(Expr::Word(0));
                };
                let tag = Self::key(keys, key.clone())?;
                k.spend(fields.len())?;
                let rest = k.put(Node::Record(fields[1..].to_vec()))?;
                Ok(Expr::Construct {
                    tag,
                    fields: vec![*value, rest],
                    nullary: None,
                })
            }
            Node::Projection(record, key) => {
                if let Some(expr) = Self::word_nat(k, id)? {
                    Ok(expr)
                } else if let Some(expr) = Self::split_literal_choice(k, id)? {
                    Ok(expr)
                } else if let Some(pushed) = Self::push_literal_match(k, id)? {
                    Self::classify(k, pushed, keys, extra, answer_modes, open_word_lists)
                } else {
                    Ok(Expr::Project(record, Self::key(keys, key)?))
                }
            }
            Node::App(f, _) if matches!(k.get(f), Node::Cast(..)) => {
                let Node::Cast(_, dest) = *k.get(f) else {
                    unreachable!()
                };
                Self::scalar(k, id, dest, answer_modes)
            }
            Node::App(f, x) => Ok(Expr::App(f, x)),
            Node::Binary(op, ..) => Self::scalar(k, id, op.result(), answer_modes),
            Node::Cases { subject, elim } if elim.family == BOOL && !elim.recursive => {
                if elim.arms.len() != 2 {
                    return Err(Diagnostic::unsupported(
                        "a pure program needs both Bool arms",
                    ));
                }
                Ok(Expr::BoolCase {
                    subject,
                    no: k.force_arm(elim.arms[bool_index(false)], 0)?,
                    yes: k.force_arm(elim.arms[bool_index(true)], 0)?,
                })
            }
            Node::Cases { subject, elim } => {
                if let Some(expr) = Self::split_literal_choice(k, id)? {
                    return Ok(expr);
                }
                if let Some(pushed) = Self::push_literal_match(k, id)? {
                    return Self::classify(k, pushed, keys, extra, answer_modes, open_word_lists);
                }
                // FAILED(2026-12-29): Matching earlier-argument addition with fixed_fold -> its recursive answer is a function. Now: check that function and its unchanged argument separately below.
                // DECISION(2026-12-29): Lower a checked positive-stride Nat fold to a packed multiply-add. Why: the kernel has established its exact successor equation. Rejected: expanding a DAG of sums (synthetic nodes can have invalid memo keys).
                if let Some((subject, seed, stride)) = k.fixed_fold(id) {
                    return Ok(Expr::NatSum {
                        subject,
                        seed,
                        stride,
                    });
                }
                // DECISION(2026-12-29): Capture the subject of a function-valued fold before its carried argument. Why: a stored partial application keeps its subject while each call supplies a distinct carried argument.
                if let Some((subject, zero, stride)) = k.carried_successor_fold(id) {
                    let subject_var = k.put(Node::Var)?;
                    let arg = k.put(Node::Var)?;
                    // shortcut: a computed zero arm may run again for each call; capture it if scratch use becomes excessive.
                    let seed = k.apply(zero, arg, 0)?;
                    let body = k.put(Node::Var)?;
                    extra.insert(
                        body,
                        Expr::NatSum {
                            subject: subject_var,
                            seed,
                            stride,
                        },
                    );
                    let inner = k.put(Node::Lam { var: arg, body })?;
                    let outer = k.put(Node::Lam {
                        var: subject_var,
                        body: inner,
                    })?;
                    return Ok(Expr::App(outer, subject));
                }
                let (head, params) = k.spine(elim.family)?;
                if head == BOOL {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an unsupported match",
                    ));
                }
                let (arity, counts) = Self::family_fields(k, head)?;
                if params.len() != arity || counts.len() != elim.arms.len() {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an incomplete match",
                    ));
                }
                let mut arms = Vec::new();
                for (index, (&arm, &count)) in elim.arms.iter().zip(&counts).enumerate() {
                    let mut body = k.force_arm(arm, 0)?;
                    let mut binders = Vec::new();
                    for _ in 0..count {
                        let Node::Lam { var, body: next } = *k.get(body) else {
                            return Err(Diagnostic::unsupported(
                                "a pure program has an incomplete match arm",
                            ));
                        };
                        binders.push(var);
                        body = next;
                    }
                    let mut children = Vec::new();
                    if elim.recursive {
                        for (value, shape) in k.children(elim.family, index, &binders, 0)? {
                            let field = binders
                                .iter()
                                .position(|&field| field == value)
                                .ok_or_else(|| {
                                    Diagnostic::unsupported(
                                        "a pure program has an unknown recursive field",
                                    )
                                })?;
                            children.push((field, shape));
                        }
                    }
                    let mut answers = Vec::new();
                    for _ in &children {
                        let Node::Lam { var, body: next } = *k.get(body) else {
                            return Err(Diagnostic::unsupported(
                                "a pure program has an incomplete recursive arm",
                            ));
                        };
                        answers.push(var);
                        body = next;
                    }
                    // DECISION(2026-12-28): Split grouped recursive record answers with the kernel's own template. Why: the VM already evaluates individual leaves and constructs keyed records.
                    let mut replacements = BTreeMap::new();
                    let mut leaves = Vec::new();
                    for ((field, shape), answer) in children.into_iter().zip(answers) {
                        if !k.mentions(body, answer)? {
                            continue;
                        }
                        let mut slots = Vec::new();
                        if shape.grouped() {
                            replacements
                                .insert(answer, shape.template(k, &mut slots, &mut Vec::new())?);
                        } else {
                            slots.push(answer);
                        }
                        let mut parts = Vec::new();
                        shape.leaves(k, &mut Vec::new(), &mut parts)?;
                        if slots.len() != parts.len() {
                            return Err(Diagnostic::unsupported(
                                "a pure program has an incomplete recursive record",
                            ));
                        }
                        leaves.extend(
                            slots
                                .into_iter()
                                .zip(parts)
                                .map(|(slot, part)| (field, part, slot)),
                        );
                    }
                    if !replacements.is_empty() {
                        // shortcut: rebuild grouped templates per case; cache them if repeated specializations hit the checking budget.
                        body = k.rewrite(body, &replacements, 0)?;
                    }
                    let mut used_children = Vec::new();
                    let mut used_answers = Vec::new();
                    let mut functions = Vec::new();
                    // DECISION(2026-12-27): Evaluate only answers referenced by the arm. Why: traversing an unused child of a shared tree can exhaust scratch exponentially.
                    for (field, mut shape, mut answer) in leaves {
                        if k.mentions(body, answer)? {
                            let mut args = Vec::new();
                            let subject = loop {
                                match shape {
                                    Children::Leaf(item) => break item.value,
                                    Children::Function(var, _, inner) => {
                                        args.push(var);
                                        shape = *inner;
                                    }
                                    Children::Record(_) => {
                                        return Err(Diagnostic::unsupported(
                                            "a pure program has an incomplete recursive record",
                                        ));
                                    }
                                }
                            };
                            if args.is_empty() {
                                let eligible = replacements.is_empty()
                                    && Self::branch_only_answer(k, body, answer, subject)?;
                                if answer_modes
                                    .get(&answer)
                                    .is_some_and(|&deferred| deferred != eligible)
                                {
                                    // DECISION(2026-12-28): Give conflicting specializations separate answer binders. Why: one generic fold can use a child eagerly in one call and lazily in another.
                                    // shortcut: nested conflicting folds can copy shared terms; cache rewrites if they reach the checking budget.
                                    let fresh = k.put(Node::Var)?;
                                    body = k.replace(body, answer, fresh, 0)?;
                                    answer = fresh;
                                }
                                let first = !answer_modes.contains_key(&answer);
                                let deferred = *answer_modes.entry(answer).or_insert(eligible);
                                if deferred {
                                    // DECISION(2026-12-28): Bind a branch-only recursive answer as a closure. Why: an untaken pure branch need not evaluate its child.
                                    if first {
                                        let read = k.put(Node::Var)?;
                                        extra.insert(read, Expr::Var(answer));
                                        extra.insert(answer, Expr::App(read, UNIT));
                                    }
                                    let var = k.put(Node::Var)?;
                                    let recur = k.put(Node::Var)?;
                                    extra.insert(
                                        recur,
                                        Expr::Recur {
                                            subject,
                                            case: id,
                                            depth: 1,
                                        },
                                    );
                                    functions.push(FunctionChild {
                                        field,
                                        answer,
                                        var,
                                        body: recur,
                                    });
                                } else {
                                    let mut path = Vec::new();
                                    let mut value = subject;
                                    while value != binders[field] {
                                        let Node::Projection(parent, ref key) = *k.get(value)
                                        else {
                                            return Err(Diagnostic::unsupported(
                                                "a pure program has an unknown recursive field path",
                                            ));
                                        };
                                        path.push(Self::key(keys, key.clone())?);
                                        value = parent;
                                    }
                                    path.reverse();
                                    used_children.push((field, path));
                                    used_answers.push(answer);
                                }
                            } else {
                                // DECISION(2026-12-28): Re-enter the original case from a closure instead of expanding another recursive case. Why: the finite VM graph must handle function-valued children without growing during compilation.
                                let recur = k.put(Node::Var)?;
                                extra.insert(
                                    recur,
                                    Expr::Recur {
                                        subject,
                                        case: id,
                                        depth: args.len(),
                                    },
                                );
                                let mut nested = recur;
                                for &var in args.iter().skip(1).rev() {
                                    nested = k.put(Node::Lam { var, body: nested })?;
                                }
                                functions.push(FunctionChild {
                                    field,
                                    answer,
                                    var: args[0],
                                    body: nested,
                                });
                            }
                        }
                    }
                    arms.push(CaseArm {
                        body,
                        fields: binders,
                        children: used_children,
                        answers: used_answers,
                        functions,
                    });
                }
                let nullary = counts
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &n)| (n == 0).then_some(i))
                    .collect();
                Ok(Expr::Case {
                    subject,
                    arms,
                    nullary,
                    nat: if head == NAT {
                        Some(k.family(NAT)?.index(&"S".into())?)
                    } else {
                        None
                    },
                })
            }
            // shortcut: this runtime stores word-sized fields only; extend its checked term cases when an export needs more.
            _ => Err(Diagnostic::unsupported(
                "a pure program contains an unsupported runtime term",
            )),
        }
    }

    fn scalar_inputs(
        k: &mut Kernel,
        root: Id,
        ty: Id,
        answer_modes: &BTreeMap<Id, bool>,
    ) -> Result<ScalarInputs> {
        let mut pending = vec![(root, ty, None)];
        let mut seen = BTreeMap::new();
        let mut inputs = BTreeMap::new();
        while let Some((id, expected, top)) = pending.pop() {
            k.spend(1)?;
            if let Some(previous) = seen.insert(id, expected) {
                if previous != expected {
                    return Err(Diagnostic::unsupported(
                        "a scalar has inconsistent operand types",
                    ));
                }
                continue;
            }
            match *k.get(id) {
                Node::Var if answer_modes.get(&id) == Some(&true) => {
                    return Ok(ScalarInputs::Blocked(top.unwrap_or(id)));
                }
                Node::Var => {
                    inputs.insert(id, expected);
                }
                Node::Word(actual, _) if actual == expected => {}
                Node::Float32(_) if expected == FLOAT32 => {}
                Node::Float64(_) if expected == FLOAT64 => {}
                Node::Constructor(BOOL, i)
                    if expected == BOOL && (i == bool_index(false) || i == bool_index(true)) => {}
                Node::Binary(op, a, b) if op.result() == expected => {
                    pending.extend([
                        (a, op.input, top.or(Some(a))),
                        (b, op.input, top.or(Some(b))),
                    ]);
                }
                Node::Cases { ref elim, .. }
                    if elim.family == BOOL && !elim.recursive && elim.arms.len() == 2 =>
                {
                    let choice = Choice::find(k, id)?;
                    pending.extend([
                        (choice.subject, BOOL, top),
                        (choice.yes, expected, top),
                        (choice.no, expected, top),
                    ]);
                }
                Node::App(f, arg) if matches!(k.get(f), Node::Cast(..)) => {
                    let Node::Cast(source, dest) = *k.get(f) else {
                        unreachable!()
                    };
                    // shortcut: accept only casts emitted exactly by emit_value; extend both lists together.
                    let widths = (word_type(source), word_type(dest));
                    let supported = match widths {
                        (Some(from), Some(to)) if from.bits == to.bits => true,
                        (Some(_), Some(_)) => matches!(
                            (source, dest),
                            (U8, U32)
                                | (U32, U8)
                                | (U16, U32)
                                | (U32, U16)
                                | (U32, U64)
                                | (U64, U32)
                                | (I8, I32)
                                | (I16, I32)
                                | (I32, I64)
                        ),
                        _ if matches!(
                            (source, dest),
                            (FLOAT32, U32) | (U32, FLOAT32) | (FLOAT64, U64) | (U64, FLOAT64)
                        ) =>
                        {
                            true
                        }
                        _ => false,
                    };
                    if !supported || dest != expected {
                        return Err(Diagnostic::unsupported(
                            "a pure program contains an unsupported scalar cast",
                        ));
                    }
                    pending.push((arg, source, top.or(Some(arg))));
                }
                Node::Cases { .. } | Node::App(..) | Node::Projection(..) => {
                    return Ok(ScalarInputs::Blocked(top.unwrap_or(id)));
                }
                _ => {
                    return Err(Diagnostic::unsupported(
                        "a pure program contains an unsupported scalar operand",
                    ));
                }
            }
        }
        Ok(ScalarInputs::Ready(inputs.into_iter().collect()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{TYPE, UNIT_TYPE, ZERO};
    use crate::{Compiler, ErrorKind, Limits};

    #[test]
    fn retained_step_uses_its_own_budget() -> Result<()> {
        let mut checked = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-retained-session.sigmal"
        ))?;
        checked.limits.steps = 1;
        let mut session = RetainedSession::new(&checked)?;
        assert_eq!(session.step(&[]).unwrap_err().kind, ErrorKind::Limit);
        Ok(())
    }

    #[test]
    fn closed_words_can_extend_a_short_shared_tail() -> Result<()> {
        let checked = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-reverse.sigmal"
        ))?;
        let mut k = checked.kernel;
        let list = k.apply(k.sequence_profile()?.list.value, U8, 0)?;
        let (head, parameters) = k.spine(list)?;
        let family = k.family(head)?;
        let (nil_index, cons_index) = (family.index(&"Nil".into())?, family.index(&"Cons".into())?);
        let nil = k.constructor(head, nil_index, &parameters)?.value;
        let cons = k.constructor(head, cons_index, &parameters)?.value;
        let word = k.put(Node::Word(U8, 65))?;
        let short = k.specialize(cons, &[word, nil], 0)?;
        let mut long = short;
        for _ in 0..40 {
            long = k.specialize(cons, &[word, long], 0)?;
        }
        let mut open = BTreeSet::new();
        assert!(Program::closed_words(&mut k, short, &mut open)?.is_none());
        assert_eq!(
            Program::closed_words(&mut k, long, &mut open)?
                .unwrap()
                .0
                .len(),
            41
        );
        let mut reverse = BTreeSet::new();
        assert_eq!(
            Program::closed_words(&mut k, long, &mut reverse)?
                .unwrap()
                .0
                .len(),
            41
        );
        assert!(Program::closed_words(&mut k, short, &mut reverse)?.is_none());
        Ok(())
    }

    #[test]
    fn generic_fold_separates_eager_and_deferred_answers() -> Result<()> {
        let checked = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-stop-specialized.sigmal"
        ))?;
        let program = Program::build(&checked)?;
        let mut eager = BTreeSet::<Id>::new();
        let mut deferred = BTreeSet::<Id>::new();
        for term in program.terms.values() {
            if let Expr::Case { arms, .. } = term {
                for arm in arms {
                    eager.extend(arm.answers.iter().copied());
                    deferred.extend(arm.functions.iter().map(|function| function.answer));
                }
            }
        }
        assert!(!eager.is_empty());
        assert!(!deferred.is_empty());
        assert!(eager.is_disjoint(&deferred));
        Ok(())
    }

    #[test]
    fn nested_constructor_skip_defers_a_recursive_answer() -> Result<()> {
        let source = include_str!("../../../book/src/examples/program-stop-nested.sigmal");
        let checked = Compiler::new().check(source.as_bytes())?;
        let program = Program::build(&checked)?;
        assert!(
            program
                .terms
                .values()
                .any(|term| matches!(term, Expr::Recur { depth: 1, .. }))
        );
        let eager = source.replace(
            "True => List.Nil U8;",
            "True => List.Cons U8 byte (stop tail);",
        );
        let checked = Compiler::new().check(eager.as_bytes())?;
        let program = Program::build(&checked)?;
        assert!(
            !program
                .terms
                .values()
                .any(|term| matches!(term, Expr::Recur { depth: 1, .. }))
        );
        Ok(())
    }

    #[test]
    fn three_way_nominal_choice_defers_a_recursive_answer() -> Result<()> {
        let source = br"&{ List; } = .std.core;
&{ U8; eqWord; widen; } = .machine;
Mode = #@{} { Keep(value : U8); Skip; Stop; };
choose = \ (byte : U8) -> Mode = ^ eqWord (widen byte) 0 {
    True => Mode.Stop;
    False => ^ eqWord (widen byte) 1 {
        True => Mode.Skip;
        False => Mode.Keep byte;
    };
};
run = \ (xs : List U8) -> List U8 = ^ xs {
    Nil => List.Nil U8;
    Cons byte tail => ^ choose byte {
        Keep value => List.Cons U8 value (run tail);
        Skip => run tail;
        Stop => List.Nil U8;
    };
};
run";
        let checked = Compiler::new().check(source)?;
        let program = Program::build(&checked)?;
        assert!(
            program
                .terms
                .values()
                .any(|term| matches!(term, Expr::Recur { depth: 1, .. }))
        );
        for target in [Target::X86_64, Target::Wasm32] {
            checked.program_ir("modeChoice", target)?;
        }
        Ok(())
    }

    #[test]
    fn inspecting_the_child_stays_eager() -> Result<()> {
        let source = br"&{ List; } = .std.core;
&{ U8; } = .machine;
run = \ (xs : List U8) -> List U8 = ^ xs {
    Nil => List.Nil U8;
    Cons byte tail => ^ tail {
        Nil => List.Cons U8 byte (List.Nil U8);
        Cons _ _ => List.Cons U8 byte (run tail);
    };
};
run";
        let checked = Compiler::new().check(source)?;
        let program = Program::build(&checked)?;
        assert!(
            !program
                .terms
                .values()
                .any(|term| matches!(term, Expr::Recur { depth: 1, .. }))
        );
        Ok(())
    }

    #[test]
    fn answer_dependent_boolean_subject_stays_eager() -> Result<()> {
        let source = br"&{ List; Bool; } = .std.core;
&{ U8; eqWord; widen; } = .machine;
empty = \ (ys : List U8) -> Bool = ^ ys {
    Nil => Bool.True;
    Cons _ _ => Bool.False;
};
stop = \ (xs : List U8) -> List U8 = ^ xs {
    Nil => List.Nil U8;
    Cons byte tail => ^ eqWord (widen byte) 1 {
        True => List.Cons U8 byte (stop tail);
        False => ^ (empty (stop tail)) {
            True => List.Nil U8;
            False => List.Cons U8 byte (stop tail);
        };
    };
};
stop";
        let checked = Compiler::new().check(source)?;
        let program = Program::build(&checked)?;
        assert!(
            !program
                .terms
                .values()
                .any(|term| matches!(term, Expr::Recur { depth: 1, .. }))
        );
        Ok(())
    }

    #[test]
    fn primitive_and_family_type_values_get_runtime_representations() -> Result<()> {
        let mut k = Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-constructor-value.sigmal"
            ))?
            .kernel;
        let mut keys = BTreeMap::new();
        let mut extra = BTreeMap::new();
        let mut answer_modes = BTreeMap::new();
        let mut open_word_lists = BTreeSet::new();
        for id in [U8, U32, I64, FLOAT32, FLOAT64, NAT, BOOL, UNIT_TYPE, TYPE] {
            assert!(matches!(
                Program::classify(
                    &mut k,
                    id,
                    &mut keys,
                    &mut extra,
                    &mut answer_modes,
                    &mut open_word_lists
                )?,
                Expr::Word(0)
            ));
        }
        let list = k.sequences.as_ref().unwrap().list.value;
        let list_u8 = k.apply(list, U8, 0)?;
        assert!(matches!(
            Program::classify(
                &mut k,
                list_u8,
                &mut keys,
                &mut extra,
                &mut answer_modes,
                &mut open_word_lists
            )?,
            Expr::Word(0)
        ));
        assert!(matches!(
            Program::classify(
                &mut k,
                list,
                &mut keys,
                &mut extra,
                &mut answer_modes,
                &mut open_word_lists
            )?,
            Expr::Lam(..)
        ));
        let vector = k.indices.as_ref().unwrap().vector.value;
        let vec_u8 = k.apply(vector, U8, 0)?;
        let vec_u8_zero = k.apply(vec_u8, ZERO, 0)?;
        assert!(matches!(
            Program::classify(
                &mut k,
                vec_u8_zero,
                &mut keys,
                &mut extra,
                &mut answer_modes,
                &mut open_word_lists
            )?,
            Expr::Word(0)
        ));
        assert!(matches!(
            Program::classify(
                &mut k,
                vec_u8,
                &mut keys,
                &mut extra,
                &mut answer_modes,
                &mut open_word_lists
            )?,
            Expr::Lam(..)
        ));
        let (head, _) = k.spine(list)?;
        assert!(matches!(
            Program::classify(
                &mut k,
                head,
                &mut keys,
                &mut extra,
                &mut answer_modes,
                &mut open_word_lists
            )?,
            Expr::Lam(..)
        ));
        for id in [MEMORY, FOLD_BYTES] {
            assert_eq!(
                Program::classify(
                    &mut k,
                    id,
                    &mut keys,
                    &mut extra,
                    &mut answer_modes,
                    &mut open_word_lists
                )
                .unwrap_err()
                .kind,
                ErrorKind::Unsupported
            );
        }
        Ok(())
    }

    #[test]
    fn branch_result_reuses_one_checked_application() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-share-branch.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        let mut counts = BTreeMap::new();
        for expr in program.terms.values() {
            for child in expr.children() {
                *counts.entry(child).or_insert(0usize) += 1;
            }
        }
        assert!(counts.iter().any(|(&id, &count)| {
            count >= 2
                && matches!(program.terms.get(&id), Some(Expr::App(..)))
                && program.memo.contains_key(&id)
        }));
        Ok(())
    }

    #[test]
    fn older_environment_reuses_one_checked_match() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-share-older-env.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        let mut counts = BTreeMap::new();
        for expr in program.terms.values() {
            for child in expr.children() {
                *counts.entry(child).or_insert(0usize) += 1;
            }
        }
        assert!(counts.iter().any(|(&id, &count)| {
            count >= 2
                && matches!(program.terms.get(&id), Some(Expr::Case { subject, .. })
                    if program.memo.get(&id).is_some_and(|vars| vars.len() == 1 && vars.contains(subject)))
        }));
        Ok(())
    }

    #[test]
    fn a_runtime_record_choice_keeps_its_projection() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-record-choice.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Project(..)))
        );
        Ok(())
    }

    #[test]
    fn a_natural_record_keeps_its_projection_and_successor_value() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-nat-length.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Project(..)))
        );
        assert!(program.terms.iter().any(|(&id, expr)| {
            matches!(program.kernel.get(id), Node::Constructor(NAT, _))
                && matches!(expr, Expr::Lam(..))
        }));
        assert!(program.terms.iter().any(|(&id, expr)| {
            matches!(program.kernel.get(id), Node::Cases { elim, .. } if elim.family == NAT && elim.recursive)
                && matches!(expr, Expr::NatSum { .. })
        }));
        Ok(())
    }

    #[test]
    fn a_reused_carried_nat_stride_keeps_its_call_environment() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-nat-carried-repeat.sigmal"
        ))?;
        let program = Program::build_nat(&unit, 1)?;
        assert!(program.terms.iter().any(|(&id, expr)| {
            matches!(expr, Expr::NatSum { stride: 257, .. })
                && matches!(program.kernel.get(id), Node::Var)
                && !program.memo.contains_key(&id)
        }));
        Ok(())
    }

    #[test]
    fn an_impossible_vec_arm_remains_checked_in_the_program() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-vec-nonempty.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        assert!(
            program
                .terms
                .values()
                .any(|expr| { matches!(expr, Expr::Case { arms, .. } if arms.is_empty()) })
        );
        Ok(())
    }

    #[test]
    fn closed_naturals_keep_their_canonical_bytes_without_predecessor_terms() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-nat-closed.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        let mut values = BTreeSet::new();
        for (&id, expr) in &program.terms {
            let Node::Natural(Nat::Small(n)) = program.kernel.get(id) else {
                continue;
            };
            if *n == 0 {
                assert!(
                    matches!(expr, Expr::Construct { fields, nullary: Some(0), .. } if fields.is_empty())
                );
            } else {
                values.insert(*n);
                assert!(
                    matches!(expr, Expr::ClosedNat(bytes) if bytes == &Nat::Small(*n).to_bytes())
                );
            }
        }
        assert_eq!(values, BTreeSet::from([300, 301, 302, 303]));
        Ok(())
    }

    #[test]
    fn word_nat_recognition_uses_checked_conversion_equality() -> Result<()> {
        let mut unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/list-byte-state-fold.sigmal"
        ))?;
        assert!(unit.kernel.word_nat_u64.is_some());
        unit.kernel.word_nat_u64 = None;
        let program = Program::build(&unit)?;
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::WordNat { .. }))
        );

        let lookalike = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-word-nat-lookalike.sigmal"
        ))?;
        assert!(lookalike.kernel.word_nat_u64.is_some());
        let program = Program::build(&lookalike)?;
        assert!(
            !program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::WordNat { .. }))
        );
        Ok(())
    }

    #[test]
    fn a_supplied_constructor_field_stays_in_an_application_frame() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-constructor-value.sigmal"
        ))?;
        let mut program = Program::build(&unit)?;
        let mut partial = false;
        for (&id, expr) in &program.terms {
            let (head, args) = program.kernel.spine(id)?;
            let Node::Constructor(owner, index) = *program.kernel.get(head) else {
                continue;
            };
            let uniform = program.kernel.family(owner)?.parameters;
            let fields = Program::family_fields(&program.kernel, owner)?.1[index];
            if args.len() > uniform && args.len() < uniform + fields {
                assert!(matches!(expr, Expr::App(..)));
                partial = true;
            }
        }
        assert!(partial);
        Ok(())
    }

    #[test]
    fn open_record_keys_cannot_become_runtime_ids() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let key = k.put(Node::Var)?;
        let value = k.put(Node::Var)?;
        let record = k.put(Node::Record(vec![(Symbol::Open(key), value)]))?;
        let projection = k.put(Node::Projection(record, Symbol::Open(key)))?;
        let mut keys = BTreeMap::new();
        for id in [record, projection] {
            let error = Program::classify(
                &mut k,
                id,
                &mut keys,
                &mut BTreeMap::new(),
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
            )
            .unwrap_err();
            assert_eq!(error.kind, ErrorKind::Unsupported);
            assert!(error.message.contains("concrete record keys"));
        }
        Ok(())
    }

    #[test]
    fn float_literals_reach_runtime_word_slots_without_losing_bits() -> Result<()> {
        let unit = Compiler::new().check(include_bytes!(
            "../../../book/src/examples/program-float-literals.sigmal"
        ))?;
        let program = Program::build(&unit)?;
        for (literal, bits) in [
            (FLOAT32, 0x7fa0_0001_u64),
            (FLOAT64, 0x7ff0_0000_0000_0001_u64),
        ] {
            assert!(program.terms.iter().any(|(&id, expr)| {
                let source = match literal {
                    FLOAT32 => {
                        matches!(program.kernel.get(id), Node::Float32(n) if u64::from(*n) == bits)
                    }
                    FLOAT64 => matches!(program.kernel.get(id), Node::Float64(n) if *n == bits),
                    _ => unreachable!(),
                };
                source && matches!(expr, Expr::Word(n) if *n == bits)
            }));
        }
        let mut k = program.kernel;
        let wrong_type = k.put(Node::Float32(0x7fa0_0001))?;
        assert!(Program::scalar_inputs(&mut k, wrong_type, FLOAT64, &BTreeMap::new()).is_err());
        Ok(())
    }

    #[test]
    fn isolating_a_scalar_operand_preserves_shared_terms_under_binders() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let bound = k.put(Node::Var)?;
        let function = k.put(Node::Var)?;
        let zero = k.put(Node::Word(U32, 0))?;
        let blocked = k.put(Node::App(function, bound))?;
        let inner = k.put(Node::Lam {
            var: bound,
            body: blocked,
        })?;
        let left = k.put(Node::App(inner, zero))?;
        let add = WordOp {
            kind: Op::Add,
            input: U32,
        };
        let root = k.put(Node::Binary(add, left, blocked))?;
        let Expr::App(lambda, operand) = Program::scalar(&mut k, root, U32, &BTreeMap::new())?
        else {
            panic!("a blocked operand should become an application");
        };
        let Node::Lam { var, body } = *k.get(lambda) else {
            panic!("the application should isolate its operand");
        };
        assert_eq!(operand, blocked);
        assert!(matches!(k.get(body), Node::Binary(_, a, b) if *a == left && *b == var));
        assert!(matches!(k.get(inner), Node::Lam { body, .. } if *body == blocked));
        let repeated = k.put(Node::Binary(add, blocked, blocked))?;
        let Expr::App(lambda, arg) = Program::scalar(&mut k, repeated, U32, &BTreeMap::new())?
        else {
            panic!("a repeated blocked operand should become one application");
        };
        assert_eq!(arg, blocked);
        let Node::Lam { var, body } = *k.get(lambda) else {
            panic!("the repeated operand should be bound once");
        };
        assert!(matches!(k.get(body), Node::Binary(_, a, b) if *a == var && *b == var));
        let cast = k.put(Node::Cast(U8, U32))?;
        let ready = k.put(Node::App(cast, bound))?;
        let repeated_ready = k.put(Node::Binary(add, ready, ready))?;
        assert!(matches!(
            Program::scalar(&mut k, repeated_ready, U32, &BTreeMap::new())?,
            Expr::Scalar { .. }
        ));
        Ok(())
    }

    #[test]
    fn reverse_has_only_generic_runtime_terms() {
        let unit = Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-reverse.sigmal"
            ))
            .unwrap();
        let program = Program::build(&unit).unwrap();
        assert!(program.terms.contains_key(&program.root));
        assert!(program.terms.values().any(|expr| matches!(
            expr,
            Expr::Case { arms, .. } if arms.iter().any(|arm| !arm.children.is_empty())
        )));
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Construct { fields, .. } if fields.len() == 2))
        );
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Var(id) if *id == program.input))
        );
    }

    #[test]
    fn grouped_record_answer_skips_an_unused_child() {
        let unit = Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-record-unused-child.sigmal"
            ))
            .unwrap();
        let program = Program::build(&unit).unwrap();
        let left_key: Symbol = "left".into();
        let left = program
            .terms
            .iter()
            .find_map(|(&id, expr)| match (program.kernel.get(id), expr) {
                (Node::Record(row), Expr::Construct { tag, .. })
                    if row.first().is_some_and(|(key, _)| key == &left_key) =>
                {
                    Some(*tag)
                }
                _ => None,
            })
            .unwrap();
        let mut found = false;
        for expr in program.terms.values() {
            let Expr::Case { arms, .. } = expr else {
                continue;
            };
            for arm in arms {
                if arm.fields.len() == 1 && !arm.children.is_empty() {
                    assert_eq!(arm.children.len(), 1);
                    assert_eq!(arm.answers.len(), 1);
                    assert_eq!(arm.children[0].1, [left]);
                    found = true;
                }
            }
        }
        assert!(found);
        for target in [crate::Target::X86_64, crate::Target::Wasm32] {
            unit.program_ir("leftmostGrouped", target).unwrap();
        }
    }
}
