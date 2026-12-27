// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A checked byte-list producer writes to caller-owned storage.
use super::*;
use alloc::boxed::Box;

enum Plan {
    Done(Option<Id>),
    Emit(Vec<Id>, Box<Self>),
    If(Id, Box<Self>, Box<Self>),
}

#[derive(Clone, Copy)]
struct Scope<'a> {
    byte: Option<Id>,
    state: Option<Id>,
    ih: Option<Id>,
    words: &'a [Id],
}

fn leading(emits: Vec<Id>, rest: Plan) -> Plan {
    if emits.is_empty() {
        rest
    } else {
        Plan::Emit(emits, Box::new(rest))
    }
}

fn unsupported() -> Diagnostic {
    Diagnostic::unsupported("a List U8 output needs one forward recursive constructor tree")
}

fn uses_only(k: &mut Kernel, term: Id, scope: Scope<'_>) -> Result<bool> {
    Ok(k.free_variables(term)?.iter().all(|var| {
        Some(*var) == scope.byte || Some(*var) == scope.state || scope.words.contains(var)
    }))
}

fn plan(
    k: &mut Kernel,
    mut value: Id,
    family: Id,
    expected: &[Id],
    scope: Scope<'_>,
    depth: usize,
) -> Result<Plan> {
    // shortcut: nested choice plans stop at 64; use an explicit stack if deeper trees are needed.
    if depth > 64 {
        return Err(Diagnostic::limit(
            "byte-list output choice tree is too deep",
        ));
    }
    let mut emits = Vec::new();
    loop {
        k.step(0)?;
        if Some(value) == scope.ih && scope.state.is_none() {
            return Ok(leading(emits, Plan::Done(None)));
        }
        if let Node::App(f, next) = *k.get(value)
            && Some(f) == scope.ih
            && scope.state.is_some()
        {
            if !uses_only(k, next, scope)? {
                return Err(unsupported());
            }
            return Ok(leading(emits, Plan::Done(Some(next))));
        }
        let (head, args) = k.spine(value)?;
        if let Node::Constructor(owner, index) = *k.get(head)
            && k.equal(owner, family, 0)?
        {
            let constructors = k.family(family)?;
            let (parameters, nil, cons) = (
                constructors.parameters,
                constructors.index(&"Nil".into())?,
                constructors.index(&"Cons".into())?,
            );
            if args.len() < parameters || parameters != expected.len() {
                return Err(unsupported());
            }
            for (&actual, &required) in args[..parameters].iter().zip(expected) {
                if !k.equal(actual, required, 0)? {
                    return Err(unsupported());
                }
            }
            if index == nil && scope.ih.is_none() && args.len() == parameters {
                return Ok(leading(emits, Plan::Done(None)));
            }
            if index == cons && args.len() == parameters + 2 {
                if !uses_only(k, args[parameters], scope)? {
                    return Err(unsupported());
                }
                emits.push(args[parameters]);
                value = args[parameters + 1];
                continue;
            }
        }
        if matches!(k.get(value), Node::Cases { elim, .. } if elim.family == BOOL) {
            let choice = Choice::find(k, value)?;
            if !uses_only(k, choice.subject, scope)? {
                return Err(unsupported());
            }
            let yes = choice.reduce(k, value, true)?;
            let no = choice.reduce(k, value, false)?;
            if yes == no {
                return Ok(leading(
                    emits,
                    plan(k, yes, family, expected, scope, depth + 1)?,
                ));
            }
            let branch = Plan::If(
                choice.subject,
                Box::new(plan(k, yes, family, expected, scope, depth + 1)?),
                Box::new(plan(k, no, family, expected, scope, depth + 1)?),
            );
            return Ok(leading(emits, branch));
        }
        return Err(unsupported());
    }
}

impl Body<'_> {
    fn list_cells(
        &mut self,
        k: &mut Kernel,
        plan: &Plan,
        index: String,
        write: bool,
        size: &str,
    ) -> Result<(String, Option<String>)> {
        k.step(0)?;
        self.charge_output(k)?;
        match plan {
            Plan::Done(next) => Ok((
                index,
                next.map(|value| self.scalar_bits_with_folds(k, value, U32, 0))
                    .transpose()?,
            )),
            Plan::Emit(values, rest) => {
                let mut index = index;
                for value in values {
                    self.charge_output(k)?;
                    let n = self.calls;
                    self.calls += 1;
                    if write {
                        writeln!(
                        self.ir,
                        "  %list_room{n} = icmp ult {size} {index}, %output_cap\n  br i1 %list_room{n}, label %list_store{n}, label %list_trap{n}"
                    )
                    .unwrap();
                        self.label(format!("list_trap{n}"));
                        self.ir
                            .push_str("  call void @llvm.trap()\n  unreachable\n");
                        self.label(format!("list_store{n}"));
                        let byte = self.scalar_bits_with_folds(k, *value, U8, 0)?;
                        writeln!(
                        self.ir,
                        "  %list_ptr{n} = getelementptr i8, ptr %output, {size} {index}\n  store i8 {byte}, ptr %list_ptr{n}, align 1"
                    )
                    .unwrap();
                    } else {
                        writeln!(
                        self.ir,
                        "  %list_full{n} = icmp eq {size} {index}, -1\n  br i1 %list_full{n}, label %list_overflow{n}, label %list_count{n}"
                    )
                    .unwrap();
                        self.label(format!("list_overflow{n}"));
                        self.ir.push_str("  ret i32 2\n");
                        self.label(format!("list_count{n}"));
                    }
                    let next = format!("%list_next{n}");
                    writeln!(self.ir, "  {next} = add {size} {index}, 1").unwrap();
                    index = next;
                }
                self.list_cells(k, rest, index, write, size)
            }
            Plan::If(test, yes, no) => {
                let condition = self.scalar_bits_with_folds(k, *test, BOOL, 0)?;
                let n = self.calls;
                self.calls += 1;
                writeln!(
                    self.ir,
                    "  br i1 {condition}, label %list_yes{n}, label %list_no{n}"
                )
                .unwrap();
                self.label(format!("list_yes{n}"));
                let (yes_index, yes_state) = self.list_cells(k, yes, index.clone(), write, size)?;
                let yes_exit = self.block.clone();
                writeln!(self.ir, "  br label %list_join{n}").unwrap();
                self.label(format!("list_no{n}"));
                let (no_index, no_state) = self.list_cells(k, no, index, write, size)?;
                let no_exit = self.block.clone();
                writeln!(self.ir, "  br label %list_join{n}").unwrap();
                self.label(format!("list_join{n}"));
                let result = format!("%list_index{n}");
                writeln!(
                    self.ir,
                    "  {result} = phi {size} [ {yes_index}, %{yes_exit} ], [ {no_index}, %{no_exit} ]"
                )
                .unwrap();
                let state = match (yes_state, no_state) {
                    (Some(yes), Some(no)) => {
                        let merged = format!("%list_state{n}");
                        writeln!(
                            self.ir,
                            "  {merged} = phi i32 [ {yes}, %{yes_exit} ], [ {no}, %{no_exit} ]"
                        )
                        .unwrap();
                        Some(merged)
                    }
                    (None, None) => None,
                    _ => return Err(unsupported()),
                };
                Ok((result, state))
            }
        }
    }

    fn list_pass(
        &mut self,
        k: &mut Kernel,
        step: &Plan,
        suffix: &Plan,
        byte: Id,
        write: bool,
        state: Option<(Id, &str)>,
    ) -> Result<String> {
        let size = count_type(self.target);
        let tag = if write { "write" } else { "count" };
        let from = self.block.clone();
        writeln!(self.ir, "  br label %{tag}_test").unwrap();
        self.label(format!("{tag}_test"));
        writeln!(
            self.ir,
            "  %{tag}_i = phi {size} [ 0, %{from} ], [ %{tag}_next, %{tag}_latch ]\n  %{tag}_j = phi {size} [ 0, %{from} ], [ %{tag}_body_j, %{tag}_latch ]"
        )
        .unwrap();
        if let Some((_, seed)) = state {
            writeln!(
                self.ir,
                "  %{tag}_state = phi i32 [ {seed}, %{from} ], [ %{tag}_body_state, %{tag}_latch ]"
            )
            .unwrap();
        }
        writeln!(
            self.ir,
            "  %{tag}_more = icmp ult {size} %{tag}_i, %input_len\n  br i1 %{tag}_more, label %{tag}_loop, label %{tag}_suffix"
        )
        .unwrap();
        self.label(format!("{tag}_loop"));
        writeln!(
            self.ir,
            "  %{tag}_ptr = getelementptr i8, ptr %input, {size} %{tag}_i\n  %{tag}_byte = load i8, ptr %{tag}_ptr, align 1"
        )
        .unwrap();
        self.inputs.insert(byte, (U8, format!("%{tag}_byte")));
        if let Some((var, _)) = state {
            self.inputs.insert(var, (U32, format!("%{tag}_state")));
        }
        let result = self.list_cells(k, step, format!("%{tag}_j"), write, size);
        self.inputs.remove(&byte);
        if let Some((var, _)) = state {
            self.inputs.remove(&var);
        }
        let (result, next_state) = result?;
        let exit = self.block.clone();
        writeln!(self.ir, "  br label %{tag}_latch").unwrap();
        self.label(format!("{tag}_latch"));
        writeln!(
            self.ir,
            "  %{tag}_body_j = phi {size} [ {result}, %{exit} ]"
        )
        .unwrap();
        if state.is_some() {
            let next_state = next_state.ok_or_else(unsupported)?;
            writeln!(
                self.ir,
                "  %{tag}_body_state = phi i32 [ {next_state}, %{exit} ]"
            )
            .unwrap();
        }
        writeln!(
            self.ir,
            "  %{tag}_next = add {size} %{tag}_i, 1\n  br label %{tag}_test"
        )
        .unwrap();
        self.label(format!("{tag}_suffix"));
        if let Some((var, _)) = state {
            self.inputs.insert(var, (U32, format!("%{tag}_state")));
        }
        let result = self.list_cells(k, suffix, format!("%{tag}_j"), write, size);
        if let Some((var, _)) = state {
            self.inputs.remove(&var);
        }
        result.map(|(index, _)| index)
    }
}

pub(crate) fn list_ir(unit: &Checked, name: &str, arity: usize, target: Target) -> Result<String> {
    let mut k = unit.kernel.clone();
    let list = k.sequences.as_ref().ok_or_else(unsupported)?.list.value;
    let list_u8 = k.apply(list, U8, 0)?;
    let Node::Pi {
        domain,
        var,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "byte-list export needs a function type",
        ));
    };
    let (input, view) = if k.equal(domain, list_u8, 0)? {
        let input = k.put(Node::Var)?;
        (input, input)
    } else if let Some(string) = k.sequences.as_ref().map(|profile| profile.byte_string)
        && k.equal(domain, string, 0)?
    {
        let (_, input, view) = byte_string_view(&mut k)?;
        (input, view)
    } else {
        return Err(Diagnostic::unsupported(
            "byte-list export needs List U8 or ByteString input",
        ));
    };
    let applied = Item {
        ty: k.replace(result, var, input, 0)?,
        value: k.apply(unit.result.value, input, 0)?,
    };
    let parameters = core::iter::repeat_n(Scalar::U32, arity);
    let (names, words) = scalar_inputs(&mut k, parameters.clone())?;
    let Item { ty, value } = apply_scalars(&mut k, applied, words.iter().copied().zip(parameters))?;
    if !k.equal(ty, list_u8, 0)? {
        return Err(Diagnostic::unsupported(
            "byte-list export needs a List U8 result after the requested U32 arguments",
        ));
    }
    if value == view || k.equal(value, view, 0)? {
        let byte = k.put(Node::Var)?;
        let step = Plan::Emit(alloc::vec![byte], Box::new(Plan::Done(None)));
        return emit_list(k, name, target, (step, Plan::Done(None)), byte, None, names);
    }
    let (match_value, seed) = match *k.get(value) {
        Node::Cases { .. } => (value, None),
        Node::App(fold, seed) if matches!(k.get(fold), Node::Cases { .. }) => (fold, Some(seed)),
        _ => {
            return Err(Diagnostic::unsupported(
                "byte-list export needs identity or one recursive match, with at most one post-match U32 state",
            ));
        }
    };
    let Node::Cases { subject, elim } = k.get(match_value).clone() else {
        return Err(Diagnostic::unsupported(
            "byte-list export needs a recursive match",
        ));
    };
    if !k.equal(subject, view, 0)? || !elim.recursive || !k.equal(elim.family, list_u8, 0)? {
        return Err(Diagnostic::unsupported(
            "byte-list export must match its whole input",
        ));
    }
    let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
        return Err(Diagnostic::unsupported(
            "byte-list match needs a result motive",
        ));
    };
    let state = if let Some(seed) = seed {
        let Node::Pi {
            domain: U32,
            result,
            ..
        } = *k.get(motive)
        else {
            return Err(Diagnostic::unsupported(
                "byte-list state must have type U32",
            ));
        };
        if !k.equal(result, list_u8, 0)?
            || !k
                .free_variables(seed)?
                .iter()
                .all(|var| words.contains(var))
        {
            return Err(unsupported());
        }
        Some((k.put(Node::Var)?, seed))
    } else {
        if !k.equal(motive, list_u8, 0)? {
            return Err(Diagnostic::unsupported(
                "byte-list match must return List U8",
            ));
        }
        None
    };
    let (head, parameters) = k.spine(elim.family)?;
    let family = k.family(head)?;
    let nil = elim.arms[family.index(&"Nil".into())?];
    let cons = elim.arms[family.index(&"Cons".into())?];
    let byte = k.put(Node::Var)?;
    let tail = k.put(Node::Var)?;
    let ih = k.put(Node::Var)?;
    let nil_value = if let Some((state_var, _)) = state {
        k.apply(nil, state_var, 0)?
    } else {
        k.force_arm(nil, 0)?
    };
    let suffix = plan(
        &mut k,
        nil_value,
        head,
        &parameters,
        Scope {
            byte: None,
            state: state.map(|(var, _)| var),
            ih: None,
            words: &words,
        },
        0,
    )?;
    let step = if let Some((state_var, _)) = state {
        k.specialize(cons, &[byte, tail, ih, state_var], 0)?
    } else {
        k.specialize(cons, &[byte, tail, ih], 0)?
    };
    let step = plan(
        &mut k,
        step,
        head,
        &parameters,
        Scope {
            byte: Some(byte),
            state: state.map(|(var, _)| var),
            ih: Some(ih),
            words: &words,
        },
        0,
    )?;
    emit_list(k, name, target, (step, suffix), byte, state, names)
}

fn emit_list(
    mut k: Kernel,
    name: &str,
    target: Target,
    (step, suffix): (Plan, Plan),
    byte: Id,
    state: Option<(Id, Id)>,
    names: Inputs,
) -> Result<String> {
    let size = count_type(target);
    let mut params = String::new();
    for i in 0..names.len() {
        write!(params, ", i32 %arg{i}").unwrap();
    }
    let mut ir = format!(
        "define i32 @{name}(ptr %input, {size} %input_len{params}, ptr %output, {size} %output_cap, ptr %output_len) #0 {{\n"
    );
    let mut body = Body::new(&mut ir, names, target);
    let seed = state
        .map(|(var, seed)| {
            body.scalar_bits_with_folds(&mut k, seed, U32, 0)
                .map(|value| (var, value))
        })
        .transpose()?;
    let binding = seed.as_ref().map(|(var, value)| (*var, value.as_str()));
    let need = body.list_pass(&mut k, &step, &suffix, byte, false, binding)?;
    writeln!(
        body.ir,
        "  %short = icmp ugt {size} {need}, %output_cap\n  br i1 %short, label %short_output, label %ready"
    )
    .unwrap();
    body.label("short_output".into());
    writeln!(
        body.ir,
        "  store {size} {need}, ptr %output_len, align 1\n  ret i32 3"
    )
    .unwrap();
    body.label("ready".into());
    let written = body.list_pass(&mut k, &step, &suffix, byte, true, binding)?;
    writeln!(
        body.ir,
        "  %same = icmp eq {size} {written}, {need}\n  br i1 %same, label %success, label %changed"
    )
    .unwrap();
    body.label("changed".into());
    body.ir
        .push_str("  call void @llvm.trap()\n  unreachable\n");
    body.label("success".into());
    writeln!(
        body.ir,
        "  store {size} {need}, ptr %output_len, align 1\n  ret i32 0"
    )
    .unwrap();
    body.charge_output(&mut k)?;
    body.finish();
    ir.push_str("}\ndeclare void @llvm.trap()\nattributes #0 = { \"no-builtins\" }\n");
    Ok(ir)
}
