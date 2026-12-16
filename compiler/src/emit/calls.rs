// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Instantiate a pure program with neutral operations and lower each
//! request on its own control-flow path.
use super::*;
use crate::{
    Binding, BoundExport, Operation,
    kernel::{Field, TYPE, UNIT, UNIT_TYPE},
};

type Imports<'a> = BTreeMap<Id, (&'a str, Binding)>;

pub fn llvm_ir(unit: &Checked, bound: &BoundExport<'_>) -> Result<String> {
    let export = bound.export;
    let calls = &bound.imports;
    let mut k = unit.kernel.clone();
    let mut ir = String::new();
    let done = k.put(Node::Var)?;
    let mut imports = Imports::new();
    let mut inputs = BTreeMap::new();
    let mut args = Vec::new();
    for i in 0..export.arity {
        let id = k.put(Node::Var)?;
        inputs.insert(id, (U32, format!("%arg{i}")));
        args.push(id);
    }

    let action = if !calls.is_empty() {
        let mut fields = Vec::new();
        let mut ops = Vec::new();
        let r = k.put(Node::Var)?;
        let finish = k.arrows(&[U32], r)?;
        let handler = k.arrows(&[finish], r)?;
        for (&name, &binding) in calls {
            let var = k.put(Node::Var)?;
            let ty = match binding.operation {
                Operation::LoadU8 => {
                    let next = k.arrows(&[U8], r)?;
                    k.arrows(&[U32, next], r)?
                }
                Operation::StoreU8 => {
                    let next = k.arrows(&[UNIT_TYPE], r)?;
                    k.arrows(&[U32, U8, next], r)?
                }
                Operation::CallU32(n) | Operation::CallbackU32(n) => {
                    k.arrows(&vec![U32; n], handler)?
                }
            };
            fields.push(Field {
                name: name.into(),
                var,
                ty,
            });
            let op = k.put(Node::Var)?;
            imports.insert(op, (name, binding));
            ops.push((name.into(), op));
        }
        let row = k.put(Node::Row(fields))?;
        let result = k.arrows(&vec![U32; args.len()], r)?;
        let result = k.arrows(&[finish, row], result)?;
        let expected = k.put(Node::Pi {
            var: r,
            domain: TYPE,
            result,
        })?;
        if !k.equal(unit.result.ty, expected, 0)? {
            return Err(Diagnostic::unsupported(
                "expected a generic result type, a U32 continuation, the declared operation record and the exported U32 parameters",
            ));
        }
        let record = k.put(Node::Record(ops))?;
        let body = k.specialize(unit.result.value, &[r, done, record], 0)?;
        k.specialize(body, &args, 0)?
    } else {
        let mut value = unit.result.value;
        let mut ty = unit.result.ty;
        let result = export.import_u32.map(|_| k.put(Node::Var)).transpose()?;
        for x in result.into_iter().chain(args) {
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
            ty = k.replace(result, var, x, 0)?;
            value = k.apply(value, x, 0)?;
        }
        if ty != U32 {
            return Err(Diagnostic::unsupported(
                "the requested export must return U32 after exactly the requested arguments",
            ));
        }
        // The original nullary binding is one request whose continuation
        // returns the value of the checked entry, even if it ignores x.
        let body = k.apply(done, value, 0)?;
        if let (Some(name), Some(var)) = (export.import_u32, result) {
            let op = k.put(Node::Var)?;
            imports.insert(
                op,
                (
                    name,
                    Binding {
                        operation: Operation::CallU32(0),
                        first: 0,
                    },
                ),
            );
            let cont = k.put(Node::Lam { var, body })?;
            k.apply(op, cont, 0)?
        } else {
            body
        }
    };

    for &(symbol, binding) in imports.values() {
        let Operation::CallU32(arity) = binding.operation else {
            continue;
        };
        write!(ir, "declare hidden i32 @{symbol}(").unwrap();
        for i in 0..arity {
            if i > 0 {
                ir.push_str(", ");
            }
            ir.push_str("i32");
        }
        ir.push_str(") nobuiltin\n");
    }
    write!(ir, "define i32 @{}(", export.name).unwrap();
    for i in 0..bound.pointers {
        if i > 0 {
            ir.push_str(", ");
        }
        write!(ir, "ptr %ptr{i}").unwrap();
    }
    for i in 0..export.arity {
        if i > 0 || bound.pointers > 0 {
            ir.push_str(", ");
        }
        write!(ir, "i32 %arg{i}").unwrap();
    }
    ir.push_str(") {\nentry:\n");
    Body {
        inputs,
        ir: &mut ir,
        next: 0,
        calls: 0,
    }
    .emit(&mut k, action, done, &imports, !calls.is_empty())?;
    ir.push_str("}\n");
    // Keep the table requirement with its entry, even if the optimizer
    // eliminates every call. A private table used by a dependency does
    // not grant the host permission to replace its functions.
    if calls
        .values()
        .any(|b| matches!(b.operation, Operation::CallbackU32(_)))
    {
        writeln!(
            ir,
            "!wasm.custom_sections = !{{!0}}\n!0 = !{{!\"sigmal.callbacks\", !\"{}\"}}",
            export.name
        )
        .unwrap();
    }
    Ok(ir)
}

enum Reply {
    Scalar(Id, String),
    Unit,
}

struct Request<'a> {
    name: &'a str,
    binding: Binding,
    args: Vec<Id>,
    continuation: Id,
}

impl Request<'_> {
    fn reply_type(&self) -> Id {
        match self.binding.operation {
            Operation::LoadU8 => U8,
            Operation::StoreU8 => UNIT_TYPE,
            Operation::CallU32(_) | Operation::CallbackU32(_) => U32,
        }
    }
}

fn request<'a>(imports: &Imports<'a>, head: Id, mut args: Vec<Id>) -> Result<Option<Request<'a>>> {
    let Some(&(name, binding)) = imports.get(&head) else {
        return Ok(None);
    };
    let arity = match binding.operation {
        Operation::LoadU8 => 1,
        Operation::StoreU8 => 2,
        Operation::CallU32(n) | Operation::CallbackU32(n) => n,
    };
    if args.len() != arity + 1 {
        return Err(Diagnostic::unsupported("wrong operation arity"));
    }
    Ok(Some(Request {
        name,
        binding,
        continuation: args.pop().unwrap(),
        args,
    }))
}

// Each call result occupies a fresh slot. A sibling branch cannot name
// that slot. emit_value must stay in the current block, using select for
// scalar choices. The phi in shared names the two blocks that issue uses.
struct Body<'a> {
    inputs: Inputs,
    ir: &'a mut String,
    next: usize,
    calls: usize,
}

impl Body<'_> {
    fn scalar(&mut self, k: &mut Kernel, value: Id, ty: Id) -> Result<String> {
        emit_value(k, value, ty, &self.inputs, &mut self.next, self.ir)
    }

    fn issue(&mut self, k: &mut Kernel, op: Request<'_>) -> Result<Reply> {
        let n = self.calls;
        self.calls += 1;
        let Binding { operation, first } = op.binding;
        let reg = if n == 0 {
            "%import".into()
        } else {
            format!("%import{n}")
        };
        match operation {
            Operation::LoadU8 | Operation::StoreU8 => {
                let index = self.scalar(k, op.args[0], U32)?;
                // GEP sign-extends narrower indices. Widen the unsigned
                // offset first. Wasm32 takes the low 32 bits of the i64.
                writeln!(self.ir, "  %offset{n} = zext i32 {index} to i64").unwrap();
                writeln!(
                    self.ir,
                    "  %addr{n} = getelementptr i8, ptr %ptr{first}, i64 %offset{n}"
                )
                .unwrap();
                if operation == Operation::StoreU8 {
                    let byte = self.scalar(k, op.args[1], U8)?;
                    writeln!(self.ir, "  store i8 {byte}, ptr %addr{n}, align 1").unwrap();
                    Ok(Reply::Unit)
                } else {
                    writeln!(self.ir, "  {reg} = load i8, ptr %addr{n}, align 1").unwrap();
                    Ok(Reply::Scalar(U8, reg))
                }
            }
            Operation::CallU32(_) | Operation::CallbackU32(_) => {
                let mut operands = String::new();
                let callee = if matches!(operation, Operation::CallbackU32(_)) {
                    write!(operands, "ptr %ptr{}", first + 1).unwrap();
                    format!("%ptr{first}")
                } else {
                    format!("@{}", op.name)
                };
                for arg in op.args {
                    let value = self.scalar(k, arg, U32)?;
                    if !operands.is_empty() {
                        operands.push_str(", ");
                    }
                    write!(operands, "i32 {value}").unwrap();
                }
                writeln!(self.ir, "  {reg} = call i32 {callee}({operands}) nobuiltin").unwrap();
                Ok(Reply::Scalar(U32, reg))
            }
        }
    }

    fn resume(&mut self, k: &mut Kernel, continuation: Id, reply: Reply) -> Result<Id> {
        let value = match reply {
            Reply::Unit => UNIT,
            Reply::Scalar(ty, reg) => {
                let var = k.put(Node::Var)?;
                self.inputs.insert(var, (ty, reg));
                var
            }
        };
        k.apply(continuation, value, 0)
    }

    // A shared continuation runs outside either branch's assumptions.
    // Stores pass the sole Unit value, so they need no phi.
    fn shared(
        &mut self,
        k: &mut Kernel,
        imports: &Imports<'_>,
        test: &str,
        yes: Id,
        no: Id,
    ) -> Result<Option<Id>> {
        let (head, args) = k.spine(yes)?;
        let Some(left) = request(imports, head, args)? else {
            return Ok(None);
        };
        let (head, args) = k.spine(no)?;
        let Some(right) = request(imports, head, args)? else {
            return Ok(None);
        };
        let cont = left.continuation;
        // An unused lambda argument may have different types at two
        // specializations that share the same unannotated core lambda.
        if cont != right.continuation || left.reply_type() != right.reply_type() {
            return Ok(None);
        }
        let n = self.calls;
        writeln!(
            self.ir,
            "  br i1 {test}, label %yes{n}, label %no{n}\nyes{n}:"
        )
        .unwrap();
        let a = self.issue(k, left)?;
        writeln!(self.ir, "  br label %join{n}\nno{n}:").unwrap();
        let b = self.issue(k, right)?;
        writeln!(self.ir, "  br label %join{n}\njoin{n}:").unwrap();
        let reply = match (a, b) {
            (Reply::Unit, Reply::Unit) => Reply::Unit,
            (Reply::Scalar(ty, a), Reply::Scalar(t, b)) if ty == t => {
                let value = format!("%result{n}");
                let width = if ty == U8 { "i8" } else { "i32" };
                writeln!(
                    self.ir,
                    "  {value} = phi {width} [ {a}, %yes{n} ], [ {b}, %no{n} ]"
                )
                .unwrap();
                Reply::Scalar(ty, value)
            }
            // Defend against a future mismatch between issue and reply_type.
            _ => return Err(Diagnostic::unsupported("inconsistent operation results")),
        };
        self.resume(k, cont, reply).map(Some)
    }

    fn emit(
        &mut self,
        k: &mut Kernel,
        entry: Id,
        done: Id,
        imports: &Imports<'_>,
        budget_output: bool,
    ) -> Result<()> {
        let mut path = Vec::new();
        let mut work = vec![(None, entry)];
        let mut charged = self.ir.len();
        while let Some((scope, mut action)) = work.pop() {
            if let Some(block) = scope {
                writeln!(self.ir, "b{block}:").unwrap();
            }
            loop {
                // Distinct continuations can duplicate the rest of the
                // computation. Charge for expansion as well as kernel work.
                if budget_output {
                    k.spend(self.ir.len() - charged)?;
                    charged = self.ir.len();
                }
                k.step(0)?;
                let (head, args) = k.spine(action)?;
                if head == done {
                    let [result] = args[..] else {
                        return Err(Diagnostic::unsupported("expected one U32 result"));
                    };
                    let value = self.scalar(k, result, U32)?;
                    writeln!(self.ir, "  ret i32 {value}").unwrap();
                    break;
                }
                if let Some(op) = request(imports, head, args)? {
                    let continuation = op.continuation;
                    let reply = self.issue(k, op)?;
                    action = self.resume(k, continuation, reply)?;
                    continue;
                }
                // A choice can select a computation, operation or continuation.
                // Carry any surrounding applications into each arm.
                let choice = Choice::find(k, action)?;
                let test = choice.subject;
                if choice.yes == choice.no {
                    action = choice.reduce(k, action, true)?;
                    continue;
                }
                if let Some((arm, _)) = Assumption::lookup(k, &path, scope, test)? {
                    action = choice.reduce(k, action, arm)?;
                    continue;
                }
                let condition = self.scalar(k, test, BOOL)?;
                let yes = choice.reduce(k, action, true)?;
                let no = choice.reduce(k, action, false)?;
                if let Some(joined) = self.shared(k, imports, &condition, yes, no)? {
                    action = joined;
                    continue;
                }
                let n = path.len();
                writeln!(
                    self.ir,
                    "  br i1 {condition}, label %b{}, label %b{n}",
                    n + 1
                )
                .unwrap();
                for (arm, body) in [(false, no), (true, yes)] {
                    work.push((Some(path.len()), body));
                    path.push(Assumption {
                        parent: scope,
                        subject: test,
                        arm,
                    });
                }
                break;
            }
        }
        if budget_output {
            k.spend(self.ir.len() - charged)?;
        }
        Ok(())
    }
}
