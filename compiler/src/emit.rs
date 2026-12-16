// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A requested ABI determines how many curried arguments to expose.
use crate::{
    Checked, Diagnostic, Export, Result, Target,
    kernel::{
        BOOL, BYTES, FOLD_BYTES, Id, Item, Kernel, LOW_BYTE, MEMORY, Node, Op, U8, U32, WIDEN,
        bool_index,
    },
};
use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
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

pub fn llvm_ir(unit: &Checked, export: Export<'_>) -> Result<String> {
    export.validate()?;
    let Export {
        name,
        arity,
        import_u32,
    } = export;
    let mut ir = String::new();
    if let Some(import) = import_u32 {
        writeln!(ir, "declare hidden i32 @{import}()").unwrap();
    }
    write!(ir, "define i32 @{name}(").unwrap();
    let mut k = unit.kernel.clone();
    let mut value = unit.result.value;
    let mut ty = unit.result.ty;
    let mut names = BTreeMap::new();
    for index in 0..arity + usize::from(import_u32.is_some()) {
        let Node::Pi {
            var,
            domain: U32,
            result,
        } = *k.get(ty)
        else {
            return Err(Diagnostic::unsupported(
                "export expects a function with the requested U32 parameters",
            ));
        };
        let x = k.put(Node::Var)?;
        if index == 0 && import_u32.is_some() {
            names.insert(x, "%import".into());
        } else {
            let i = index - usize::from(import_u32.is_some());
            let symbol = format!("%arg{i}");
            if i > 0 {
                ir.push_str(", ");
            }
            write!(&mut ir, "i32 {symbol}").unwrap();
            names.insert(x, symbol);
        }
        ty = k.replace(result, var, x, 0)?;
        value = k.apply(value, x, 0)?;
    }
    if ty != U32 {
        return Err(Diagnostic::unsupported(
            "the requested export must return U32 after exactly the requested arguments",
        ));
    }
    ir.push_str(") {\nentry:\n");

    // Execute once, even if the pure continuation ignores or reuses its input.
    if let Some(import) = import_u32 {
        writeln!(ir, "  %import = call i32 @{import}()").unwrap();
    }

    let result = emit_value(&mut k, value, names, &mut ir)?;
    writeln!(ir, "  ret i32 {result}\n}}").unwrap();
    Ok(ir)
}

fn emit_value(
    k: &mut Kernel,
    value: Id,
    mut names: BTreeMap<Id, String>,
    ir: &mut String,
) -> Result<String> {
    // The checked term is a DAG. Emit a shared operation once, after its inputs.
    enum Task {
        Visit,
        Cast(&'static str, Id, &'static str),
        Binary(Op, Id, Id),
        Select(Choice),
    }
    use Task::*;
    let mut stack = vec![(value, Visit)];
    while let Some((id, task)) = stack.pop() {
        if names.contains_key(&id) {
            continue;
        }
        k.step(0)?;
        let operand = match task {
            Visit => match *k.get(id) {
                Node::Word(n) => n.to_string(),
                Node::Byte(n) => n.to_string(),
                Node::Constructor(BOOL, i) if i == bool_index(false) => "false".into(),
                Node::Constructor(BOOL, i) if i == bool_index(true) => "true".into(),
                Node::App(WIDEN, x) => {
                    stack.extend([(id, Cast("zext i8", x, "i32")), (x, Visit)]);
                    continue;
                }
                Node::App(LOW_BYTE, x) => {
                    stack.extend([(id, Cast("trunc i32", x, "i8")), (x, Visit)]);
                    continue;
                }
                Node::Binary(op, a, b) => {
                    stack.extend([(id, Binary(op, a, b)), (b, Visit), (a, Visit)]);
                    continue;
                }
                _ => {
                    let choice = Choice::lower(k, id)?;
                    let Choice {
                        subject, yes, no, ..
                    } = choice;
                    stack.extend([
                        (id, Select(choice)),
                        (no, Visit),
                        (yes, Visit),
                        (subject, Visit),
                    ]);
                    continue;
                }
            },
            Cast(op, arg, ty) => {
                let reg = format!("%v{}", names.len());
                writeln!(ir, "  {reg} = {op} {} to {ty}", names[&arg]).unwrap();
                reg
            }
            Binary(op, a, b) => instruction(ir, &names, op, a, b),
            Select(Choice {
                subject,
                yes,
                no,
                ty,
            }) => {
                // All supported instructions are pure and defined for every input.
                let ty = match ty {
                    BOOL => "i1",
                    U8 => "i8",
                    U32 => "i32",
                    _ => {
                        return Err(Diagnostic::unsupported(
                            "a runtime selection must yield Bool, U8 or U32",
                        ));
                    }
                };
                let reg = format!("%v{}", names.len());
                writeln!(
                    ir,
                    "  {reg} = select i1 {}, {ty} {}, {ty} {}",
                    names[&subject], names[&yes], names[&no]
                )
                .unwrap();
                reg
            }
        };
        names.insert(id, operand);
    }
    Ok(names.remove(&value).unwrap())
}

// Follow the receiver of a stuck application, projection or match to
// the Bool that picks its value. Replay the same uses in both arms in the
// private emission arena. This optimization has no role in conversion.
struct Choice {
    subject: Id,
    yes: Id,
    no: Id,
    ty: Id,
}

impl Choice {
    fn lower(k: &mut Kernel, mut id: Id) -> Result<Self> {
        let mut uses = vec![];
        let (subject, motive, yes, no) = loop {
            k.step(0)?;
            let receiver = match *k.get(id) {
                Node::Cases { subject, ref elim } if elim.family == BOOL => {
                    break (
                        subject,
                        elim.motive,
                        elim.arms[bool_index(true)],
                        elim.arms[bool_index(false)],
                    );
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
            uses.push(id);
            id = receiver;
        };

        // A fresh value tests independence even when the actual condition
        // also appears elsewhere in the motive or in a subsequent argument.
        let fresh = k.put(Node::Var)?;
        let ty = k.apply_motive(
            motive,
            Item {
                ty: BOOL,
                value: fresh,
            },
            0,
        )?;
        let mut choice = Self {
            subject,
            yes,
            no,
            ty,
        };
        for usage in uses.into_iter().rev() {
            k.step(0)?;
            if k.mentions(choice.ty, fresh)? {
                return Err(Diagnostic::unsupported(
                    "runtime choice has a dependent intermediate type",
                ));
            }
            match k.get(usage).clone() {
                Node::App(_, arg) => {
                    let Node::Pi { var, result, .. } = *k.get(choice.ty) else {
                        return Err(Diagnostic::unsupported("expected a callable choice"));
                    };
                    choice.ty = k.replace(result, var, arg, 0)?;
                    choice.map(|f| k.apply(f, arg, 0))?;
                }
                Node::Projection(_, key) => {
                    let Node::Row(row) = k.get(choice.ty).clone() else {
                        return Err(Diagnostic::unsupported("expected a record choice"));
                    };
                    choice.ty = k.field_type(&row, fresh, &key, 0)?;
                    choice.map(|r| k.project(r, &key))?;
                }
                Node::Cases { elim, .. } => {
                    choice.ty = k.apply_motive(
                        elim.motive,
                        Item {
                            ty: choice.ty,
                            value: fresh,
                        },
                        0,
                    )?;
                    choice.map(|value| k.cases(value, elim.clone(), 0))?;
                }
                _ => unreachable!(),
            }
        }
        Ok(choice)
    }

    fn map(&mut self, mut f: impl FnMut(Id) -> Result<Id>) -> Result<()> {
        let yes = f(self.yes)?;
        self.no = if self.yes == self.no {
            yes
        } else {
            f(self.no)?
        };
        self.yes = yes;
        Ok(())
    }
}

fn instruction(ir: &mut String, names: &BTreeMap<Id, String>, op: Op, a: Id, b: Id) -> String {
    let op = match op {
        Op::Add => "add",
        Op::Sub => "sub",
        Op::Mul => "mul",
        Op::And => "and",
        Op::Or => "or",
        Op::Xor => "xor",
        Op::Eq => "icmp eq",
        Op::Lt => "icmp ult",
    };
    let register = format!("%v{}", names.len());
    writeln!(ir, "  {register} = {op} i32 {}, {}", names[&a], names[&b]).unwrap();
    register
}

// Run a single borrowed read action. The checker never dereferences a pointer.
pub fn byte_fold_ir(unit: &Checked, name: &str, target: Target) -> Result<String> {
    validate_export(name, 0)?;
    let mut k = unit.kernel.clone();
    let Node::Pi {
        domain: BYTES,
        var,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported("expected Bytes -> M U32"));
    };
    let input = k.put(Node::Var)?;
    let ty = k.replace(result, var, input, 0)?;
    if !matches!(k.get(ty), Node::App(MEMORY, U32)) {
        return Err(Diagnostic::unsupported("expected Bytes -> M U32"));
    }
    let action = k.apply(unit.result.value, input, 0)?;
    let (head, args) = k.spine(action)?;
    let (FOLD_BYTES, &[step, seed, source]) = (head, args.as_slice()) else {
        return Err(Diagnostic::unsupported(
            "expected a single machine byte fold",
        ));
    };
    if source != input {
        return Err(Diagnostic::unsupported(
            "the fold must read the borrowed input",
        ));
    }
    let Node::Word(seed) = *k.get(seed) else {
        return Err(Diagnostic::unsupported("expected a constant U32 seed"));
    };
    let acc = k.put(Node::Var)?;
    let byte = k.put(Node::Var)?;
    let value = k.specialize(step, &[acc, byte], 0)?;
    let names = BTreeMap::from([(acc, "%acc".into()), (byte, "%byte".into())]);
    let mut body = String::new();
    let next = emit_value(&mut k, value, names, &mut body)?;
    let size = match target {
        Target::Wasm32 => "i32",
        Target::X86_64 => "i64",
    };
    Ok(format!(
        "define i32 @{name}(ptr %data, {size} %len) {{
entry:
  br label %test
test:
  %i = phi {size} [ 0, %entry ], [ %next, %loop ]
  %acc = phi i32 [ {seed}, %entry ], [ {next}, %loop ]
  %more = icmp ult {size} %i, %len
  br i1 %more, label %loop, label %done
loop:
  %p = getelementptr i8, ptr %data, {size} %i
  %byte = load i8, ptr %p, align 1
{body}  %next = add {size} %i, 1
  br label %test
done:
  ret i32 %acc
}}
"
    ))
}
