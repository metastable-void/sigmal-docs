// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A checked byte-list producer writes to caller-owned storage.
use super::*;
use alloc::boxed::Box;

enum Plan {
    Done,
    Emit(Vec<Id>, Box<Self>),
    If(Id, Box<Self>, Box<Self>),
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

fn uses_only(k: &mut Kernel, term: Id, byte: Option<Id>) -> Result<bool> {
    Ok(k.free_variables(term)?.iter().all(|var| Some(*var) == byte))
}

fn plan(
    k: &mut Kernel,
    mut value: Id,
    family: Id,
    expected: &[Id],
    byte: Option<Id>,
    ih: Option<Id>,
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
        if Some(value) == ih {
            return Ok(leading(emits, Plan::Done));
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
            if index == nil && ih.is_none() && args.len() == parameters {
                return Ok(leading(emits, Plan::Done));
            }
            if index == cons && args.len() == parameters + 2 {
                if !uses_only(k, args[parameters], byte)? {
                    return Err(unsupported());
                }
                emits.push(args[parameters]);
                value = args[parameters + 1];
                continue;
            }
        }
        if matches!(k.get(value), Node::Cases { elim, .. } if elim.family == BOOL) {
            let choice = Choice::find(k, value)?;
            if !uses_only(k, choice.subject, byte)? {
                return Err(unsupported());
            }
            let yes = choice.reduce(k, value, true)?;
            let no = choice.reduce(k, value, false)?;
            if yes == no {
                return Ok(leading(
                    emits,
                    plan(k, yes, family, expected, byte, ih, depth + 1)?,
                ));
            }
            let branch = Plan::If(
                choice.subject,
                Box::new(plan(k, yes, family, expected, byte, ih, depth + 1)?),
                Box::new(plan(k, no, family, expected, byte, ih, depth + 1)?),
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
    ) -> Result<String> {
        k.step(0)?;
        self.charge_output(k)?;
        match plan {
            Plan::Done => Ok(index),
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
                let yes_index = self.list_cells(k, yes, index.clone(), write, size)?;
                let yes_exit = self.block.clone();
                writeln!(self.ir, "  br label %list_join{n}").unwrap();
                self.label(format!("list_no{n}"));
                let no_index = self.list_cells(k, no, index, write, size)?;
                let no_exit = self.block.clone();
                writeln!(self.ir, "  br label %list_join{n}").unwrap();
                self.label(format!("list_join{n}"));
                let result = format!("%list_index{n}");
                writeln!(
                    self.ir,
                    "  {result} = phi {size} [ {yes_index}, %{yes_exit} ], [ {no_index}, %{no_exit} ]"
                )
                .unwrap();
                Ok(result)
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
        size: &str,
    ) -> Result<String> {
        let tag = if write { "write" } else { "count" };
        let from = self.block.clone();
        writeln!(self.ir, "  br label %{tag}_test").unwrap();
        self.label(format!("{tag}_test"));
        writeln!(
            self.ir,
            "  %{tag}_i = phi {size} [ 0, %{from} ], [ %{tag}_next, %{tag}_latch ]\n  %{tag}_j = phi {size} [ 0, %{from} ], [ %{tag}_body_j, %{tag}_latch ]\n  %{tag}_more = icmp ult {size} %{tag}_i, %input_len\n  br i1 %{tag}_more, label %{tag}_loop, label %{tag}_suffix"
        )
        .unwrap();
        self.label(format!("{tag}_loop"));
        writeln!(
            self.ir,
            "  %{tag}_ptr = getelementptr i8, ptr %input, {size} %{tag}_i\n  %{tag}_byte = load i8, ptr %{tag}_ptr, align 1"
        )
        .unwrap();
        self.inputs.insert(byte, (U8, format!("%{tag}_byte")));
        let result = self.list_cells(k, step, format!("%{tag}_j"), write, size);
        self.inputs.remove(&byte);
        let result = result?;
        let exit = self.block.clone();
        writeln!(self.ir, "  br label %{tag}_latch").unwrap();
        self.label(format!("{tag}_latch"));
        writeln!(
            self.ir,
            "  %{tag}_body_j = phi {size} [ {result}, %{exit} ]\n  %{tag}_next = add {size} %{tag}_i, 1\n  br label %{tag}_test"
        )
        .unwrap();
        self.label(format!("{tag}_suffix"));
        self.list_cells(k, suffix, format!("%{tag}_j"), write, size)
    }
}

pub(crate) fn list_ir(unit: &Checked, name: &str, target: Target) -> Result<String> {
    if target == Target::WindowsX86_64 {
        return Err(Diagnostic::unsupported(
            "buffered List U8 exports do not yet support the Windows C ABI",
        ));
    }
    let mut k = unit.kernel.clone();
    let list = k.sequences.as_ref().ok_or_else(unsupported)?.list.value;
    let list_u8 = k.apply(list, U8, 0)?;
    let Node::Pi {
        domain,
        var: _,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "byte-list export needs a function type",
        ));
    };
    if !k.equal(domain, list_u8, 0)? || !k.equal(result, list_u8, 0)? {
        return Err(Diagnostic::unsupported(
            "byte-list export needs List U8 -> List U8",
        ));
    }
    let input = k.put(Node::Var)?;
    let value = k.apply(unit.result.value, input, 0)?;
    let Node::Cases { subject, elim } = k.get(value).clone() else {
        return Err(Diagnostic::unsupported(
            "byte-list export needs a recursive match",
        ));
    };
    if subject != input || !elim.recursive || !k.equal(elim.family, list_u8, 0)? {
        return Err(Diagnostic::unsupported(
            "byte-list export must match its whole input",
        ));
    }
    let Node::Lam { body: motive, .. } = *k.get(elim.motive) else {
        return Err(Diagnostic::unsupported(
            "byte-list match needs a result motive",
        ));
    };
    if !k.equal(motive, list_u8, 0)? {
        return Err(Diagnostic::unsupported(
            "byte-list match must return List U8",
        ));
    }
    let (head, parameters) = k.spine(elim.family)?;
    let family = k.family(head)?;
    let nil = elim.arms[family.index(&"Nil".into())?];
    let cons = elim.arms[family.index(&"Cons".into())?];
    let byte = k.put(Node::Var)?;
    let tail = k.put(Node::Var)?;
    let ih = k.put(Node::Var)?;
    let nil_value = k.force_arm(nil, 0)?;
    let suffix = plan(&mut k, nil_value, head, &parameters, None, None, 0)?;
    let step = k.specialize(cons, &[byte, tail, ih], 0)?;
    let step = plan(&mut k, step, head, &parameters, Some(byte), Some(ih), 0)?;
    let size = count_type(target);
    let mut ir = format!(
        "define i32 @{name}(ptr %input, {size} %input_len, ptr %output, {size} %output_cap, ptr %output_len) #0 {{\n"
    );
    let mut body = Body::new(&mut ir, BTreeMap::new(), target);
    let need = body.list_pass(&mut k, &step, &suffix, byte, false, size)?;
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
    let written = body.list_pass(&mut k, &step, &suffix, byte, true, size)?;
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
