// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A requested ABI determines how many curried arguments to expose.
use crate::{
    Checked, Diagnostic, Export, Result, Target,
    kernel::{
        BOOL, BYTES, FOLD_BYTES, Id, Kernel, LOW_BYTE, MEMORY, Node, Op, U8, U32, WIDEN, bool_index,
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
            names.insert(x, (U32, "%import".into()));
        } else {
            let i = index - usize::from(import_u32.is_some());
            let symbol = format!("%arg{i}");
            if i > 0 {
                ir.push_str(", ");
            }
            write!(&mut ir, "i32 {symbol}").unwrap();
            names.insert(x, (U32, symbol));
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
    inputs: BTreeMap<Id, (Id, String)>,
    ir: &mut String,
) -> Result<String> {
    enum Task {
        Visit,
        Alias(Id, Scope),
        Cast(&'static str, Id, &'static str),
        Binary(Op, Id, Id),
        Select(Id, Slot, Slot),
    }
    use Task::*;
    let mut path = Vec::<Assumption>::new();
    let mut names: BTreeMap<Slot, Operand> = BTreeMap::new();
    let mut stack = vec![((None, value), U32, Visit)];
    let mut next = 0;
    let mut register = || {
        let reg = format!("%v{next}");
        next += 1;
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
                Node::Word(n) if ty == U32 => n.to_string(),
                Node::Byte(n) if ty == U8 => n.to_string(),
                Node::Constructor(BOOL, i) if ty == BOOL && i == bool_index(false) => {
                    "false".into()
                }
                Node::Constructor(BOOL, i) if ty == BOOL && i == bool_index(true) => "true".into(),
                Node::App(WIDEN, x) if ty == U32 => {
                    stack.extend([
                        (slot, ty, Cast("zext i8", x, "i32")),
                        ((scope, x), U8, Visit),
                    ]);
                    continue;
                }
                Node::App(LOW_BYTE, x) if ty == U8 => {
                    stack.extend([
                        (slot, ty, Cast("trunc i32", x, "i8")),
                        ((scope, x), U32, Visit),
                    ]);
                    continue;
                }
                Node::Binary(op, a, b) if ty == op.result() => {
                    stack.extend([
                        (slot, ty, Binary(op, a, b)),
                        ((scope, b), U32, Visit),
                        ((scope, a), U32, Visit),
                    ]);
                    continue;
                }
                _ => {
                    let mut choice = Choice::find(k, id)?;
                    if choice.yes != choice.no && (choice.id != id || scope.is_some()) {
                        choice = choice.innermost(k)?;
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
                let reg = register();
                let op = instruction(op);
                writeln!(
                    ir,
                    "  {reg} = {op} i32 {}, {}",
                    read((scope, a))?,
                    read((scope, b))?
                )
                .unwrap();
                reg
            }
            Select(subject, yes, no) => {
                // All supported instructions are pure and defined for every input.
                let ty = match ty {
                    BOOL => "i1",
                    U8 => "i8",
                    U32 => "i32",
                    _ => unreachable!(),
                };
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
    fn find(k: &mut Kernel, mut id: Id) -> Result<Self> {
        loop {
            k.step(0)?;
            id = match *k.get(id) {
                Node::Cases { subject, ref elim } if elim.family == BOOL => {
                    return Ok(Self {
                        id,
                        subject,
                        yes: elim.arms[bool_index(true)],
                        no: elim.arms[bool_index(false)],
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

    // Keep every assumption free of choices. A comparison on a selected
    // word may equal a previous test only after selecting that word.
    // Follow scalar operands, never an unapplied function body.
    fn innermost(mut self, k: &mut Kernel) -> Result<Self> {
        let mut seen = BTreeSet::new();
        let mut work = vec![self.subject];
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            k.step(0)?;
            match *k.get(id) {
                Node::Var | Node::Word(_) | Node::Byte(_) => {}
                Node::Binary(_, a, b) => work.extend([b, a]),
                Node::App(WIDEN | LOW_BYTE, x) => work.push(x),
                _ => {
                    self = Self::find(k, id)?;
                    work.clear();
                    work.push(self.subject);
                }
            }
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

fn instruction(op: Op) -> &'static str {
    match op {
        Op::Add => "add",
        Op::Sub => "sub",
        Op::Mul => "mul",
        Op::And => "and",
        Op::Or => "or",
        Op::Xor => "xor",
        Op::Eq => "icmp eq",
        Op::Lt => "icmp ult",
    }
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
    let names = BTreeMap::from([(acc, (U32, "%acc".into())), (byte, (U8, "%byte".into()))]);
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
