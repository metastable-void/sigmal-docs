// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Instantiate a pure program with neutral operations. Only this adapter
//! interprets their applications as calls in the target program.
use super::*;
use crate::kernel::{Field, TYPE};

type Imports<'a> = BTreeMap<Id, (&'a str, usize)>;

pub fn llvm_ir(
    unit: &Checked,
    export: Export<'_>,
    calls: &BTreeMap<&str, usize>,
) -> Result<String> {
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
        for (&name, &arity) in calls {
            let var = k.put(Node::Var)?;
            let ty = k.arrows(&vec![U32; arity], handler)?;
            fields.push(Field {
                name: name.into(),
                var,
                ty,
            });
            let op = k.put(Node::Var)?;
            imports.insert(op, (name, arity));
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
            imports.insert(op, (name, 0));
            let cont = k.put(Node::Lam { var, body })?;
            k.apply(op, cont, 0)?
        } else {
            body
        }
    };

    for &(symbol, arity) in imports.values() {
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
    for i in 0..export.arity {
        if i > 0 {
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
    Ok(ir)
}

struct Request<'a> {
    name: &'a str,
    args: Vec<Id>,
    continuation: Id,
}

fn request<'a>(imports: &Imports<'a>, head: Id, mut args: Vec<Id>) -> Result<Option<Request<'a>>> {
    let Some(&(name, arity)) = imports.get(&head) else {
        return Ok(None);
    };
    if args.len() != arity + 1 {
        return Err(Diagnostic::unsupported("wrong word call arity"));
    }
    Ok(Some(Request {
        name,
        continuation: args.pop().unwrap(),
        args,
    }))
}

// Each call result occupies a fresh slot. A sibling branch cannot name
// that slot. Pure temporaries are local to one invocation of emit_value.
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

    fn call(&mut self, k: &mut Kernel, op: Request<'_>) -> Result<String> {
        let mut operands = String::new();
        for (i, &arg) in op.args.iter().enumerate() {
            let value = self.scalar(k, arg, U32)?;
            if i > 0 {
                operands.push_str(", ");
            }
            write!(operands, "i32 {value}").unwrap();
        }
        let reg = if self.calls == 0 {
            "%import".into()
        } else {
            format!("%import{}", self.calls)
        };
        self.calls += 1;
        writeln!(
            self.ir,
            "  {reg} = call i32 @{}({operands}) nobuiltin",
            op.name
        )
        .unwrap();
        Ok(reg)
    }

    fn resume(&mut self, k: &mut Kernel, continuation: Id, reg: String) -> Result<Id> {
        let result = k.put(Node::Var)?;
        self.inputs.insert(result, (U32, reg));
        k.apply(continuation, result, 0)
    }

    // If both requests resume the exact same continuation, it needs just
    // the returned word. Keep both calls conditional and pass that word
    // through a phi at the merge, outside either branch's assumptions.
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
        if cont != right.continuation {
            return Ok(None);
        }
        let n = self.calls;
        writeln!(
            self.ir,
            "  br i1 {test}, label %yes{n}, label %no{n}\nyes{n}:"
        )
        .unwrap();
        let a = self.call(k, left)?;
        writeln!(self.ir, "  br label %join{n}\nno{n}:").unwrap();
        let b = self.call(k, right)?;
        writeln!(self.ir, "  br label %join{n}\njoin{n}:").unwrap();
        let value = format!("%result{n}");
        writeln!(
            self.ir,
            "  {value} = phi i32 [ {a}, %yes{n} ], [ {b}, %no{n} ]"
        )
        .unwrap();
        self.resume(k, cont, value).map(Some)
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
                    let reg = self.call(k, op)?;
                    action = self.resume(k, continuation, reg)?;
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
