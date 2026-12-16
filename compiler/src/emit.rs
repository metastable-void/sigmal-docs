// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A requested ABI determines how many curried arguments to expose.
use crate::{
    Checked, Diagnostic, Export, Result,
    kernel::{BOOL, Id, Item, Node, Op, U32, bool_index},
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

    // The checked term is a DAG. Emit a shared operation once, after its inputs.
    let mut stack = vec![(value, false)];
    while let Some((id, visited)) = stack.pop() {
        if names.contains_key(&id) {
            continue;
        }
        k.step(0)?;
        let operand = match *k.get(id) {
            Node::Word(n) => n.to_string(),
            Node::Constructor(BOOL, i) if i == bool_index(false) => "false".into(),
            Node::Constructor(BOOL, i) if i == bool_index(true) => "true".into(),
            Node::Cases { subject, ref elim } if elim.family == BOOL => {
                let motive = elim.motive;
                let arms = &elim.arms;
                let no = arms[bool_index(false)];
                let yes = arms[bool_index(true)];
                if !visited {
                    stack.extend([(id, true), (no, false), (yes, false), (subject, false)]);
                    continue;
                }
                // All supported instructions are pure and defined for every input.
                let ty = match k.apply_motive(
                    motive,
                    Item {
                        ty: BOOL,
                        value: subject,
                    },
                    0,
                )? {
                    BOOL => "i1",
                    U32 => "i32",
                    _ => {
                        return Err(Diagnostic::unsupported(
                            "a runtime match must return Bool or U32",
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
            Node::Binary(op, a, b) => {
                if !visited {
                    stack.extend([(id, true), (b, false), (a, false)]);
                    continue;
                }
                instruction(&mut ir, &names, op, a, b)
            }
            _ => {
                return Err(Diagnostic::unsupported(
                    "export did not reduce to machine arithmetic",
                ));
            }
        };
        names.insert(id, operand);
    }
    writeln!(&mut ir, "  ret i32 {}\n}}", names[&value]).unwrap();
    Ok(ir)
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
