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
    function(&mut unit.kernel.clone(), unit.result, bound)
}

pub(crate) fn record_ir(unit: &Checked, entries: &[BoundExport<'_>]) -> Result<String> {
    let mut k = unit.kernel.clone();
    let (obj, row) = crate::check::export_record(&mut k, unit.result)?;
    let mut module = String::new();
    for entry in entries {
        let name = entry.export.name;
        let field = name.into();
        let mut lower = || -> Result<String> {
            let ty = k.field_type(&row, obj, &field, 0)?;
            let value = k.project(obj, &field)?;
            function(&mut k, Item { value, ty }, entry)
        };
        let ir = lower().map_err(|e| Diagnostic {
            message: format!("export {name}: {}", e.message),
            kind: if e.kind == crate::ErrorKind::Invalid {
                crate::ErrorKind::Unsupported
            } else {
                e.kind
            },
            ..e
        })?;
        module.push_str(&ir);
    }
    Ok(module)
}

fn function(k: &mut Kernel, item: Item, bound: &BoundExport<'_>) -> Result<String> {
    let export = bound.export;
    let calls = &bound.imports;
    let mut ir = String::new();
    let done = k.put(Node::Var)?;
    let mut imports = Imports::new();
    let parameters = bound.parameters.iter().copied();
    let (inputs, args) = scalar_inputs(k, parameters.clone())?;

    let action = if !calls.is_empty() {
        let mut fields = Vec::new();
        let mut ops = Vec::new();
        let r = k.put(Node::Var)?;
        let finish = k.arrows(&[U32], r)?;
        let handler = k.arrows(&[finish], r)?;
        for (&name, &binding) in calls {
            let var = k.put(Node::Var)?;
            let ty = match binding.operation {
                Operation::FoldU8 => {
                    let step = k.arrows(&[U32, U8], U32)?;
                    k.arrows(&[U32, U32, step, U32], handler)?
                }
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
        if !k.equal(item.ty, expected, 0)? {
            return Err(Diagnostic::unsupported(
                "expected a generic result type, a U32 continuation, the declared operation record and the exported U32 parameters",
            ));
        }
        let record = k.put(Node::Record(ops))?;
        let body = k.specialize(item.value, &[r, done, record], 0)?;
        k.specialize(body, &args, 0)?
    } else {
        let result = export.import_u32.map(|_| k.put(Node::Var)).transpose()?;
        let first = result.into_iter().map(|x| (x, Scalar::U32));
        let args = first.chain(args.into_iter().zip(parameters));
        let Item { value, ty } = apply_scalars(k, item, args)?;
        if ty != bound.result.ty() {
            return Err(Diagnostic::unsupported(format!(
                "the requested export must return {:?} after exactly the requested arguments",
                bound.result
            )));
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
    // LLVM puts the ABI attribute before a result type and after a parameter
    // type. The body and ret use the original integer width.
    ir.push_str("define ");
    if let Some(ext) = bound.result.extension() {
        write!(ir, "{ext} ").unwrap();
    }
    write!(ir, "{} @{}(", bound.result.abi(), export.name).unwrap();
    for i in 0..bound.pointers {
        if i > 0 {
            ir.push_str(", ");
        }
        write!(ir, "ptr %ptr{i}").unwrap();
    }
    for (i, param) in bound.parameters.iter().enumerate() {
        if i > 0 || bound.pointers > 0 {
            ir.push_str(", ");
        }
        ir.push_str(param.abi());
        if let Some(ext) = param.extension() {
            write!(ir, " {ext}").unwrap();
        }
        write!(ir, " %arg{i}").unwrap();
    }
    ir.push_str(") {\n");
    let mut body = Body::new(&mut ir, inputs);
    for (i, param) in bound.parameters.iter().enumerate() {
        if let Some(width) = param.bit_width() {
            writeln!(
                body.ir,
                "  %bits{i} = bitcast {} %arg{i} to {width}",
                param.abi()
            )
            .unwrap();
        }
    }
    body.emit(
        k,
        action,
        Exit::Scalar {
            done,
            ty: bound.result,
        },
        &imports,
        !calls.is_empty(),
    )?;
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

impl Reply {
    fn ty(&self) -> Id {
        match self {
            Self::Unit => UNIT_TYPE,
            Self::Scalar(ty, _) => *ty,
        }
    }
}

// Each incoming edge names the block in which the request finished.
// Only decisions common to all predecessors still hold at the join.
struct Pending {
    label: usize,
    scope: Scope,
    incoming: Vec<(String, Reply)>,
}

impl Pending {
    fn add(
        &mut self,
        k: &mut Kernel,
        path: &[Assumption],
        mut scope: Scope,
        block: String,
        reply: Reply,
    ) -> Result<()> {
        while self.scope != scope {
            k.step(0)?;
            // A decision is always younger than its parent.
            if self.scope > scope {
                self.scope = path[self.scope.unwrap()].parent;
            } else {
                scope = path[scope.unwrap()].parent;
            }
        }
        self.incoming.push((block, reply));
        Ok(())
    }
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
            Operation::CallU32(_) | Operation::CallbackU32(_) | Operation::FoldU8 => U32,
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
        Operation::FoldU8 => 4,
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

fn direct<'a>(k: &mut Kernel, imports: &Imports<'a>, action: Id) -> Result<Option<Request<'a>>> {
    let (head, args) = k.spine(action)?;
    request(imports, head, args)
}

// Walk the two request chains without substituting replies or emitting IR.
// An application and a lambda both point to older arena entries. If one
// continuation is newer, only that chain can still reach the other one.
struct Join {
    lengths: [usize; 2],
    next: Id,
    // If both paths end in the same request, issue it once after the join.
    shared_request: bool,
}

fn common_tail(k: &mut Kernel, imports: &Imports<'_>, mut arms: [Id; 2]) -> Result<Option<Join>> {
    let Some(left) = direct(k, imports, arms[0])? else {
        return Ok(None);
    };
    let Some(right) = direct(k, imports, arms[1])? else {
        return Ok(None);
    };
    let mut ops = [left, right];
    let mut lengths = [0; 2];
    let mut crossed = Vec::new();
    while ops[0].continuation != ops[1].continuation {
        let i = usize::from(ops[0].continuation < ops[1].continuation);
        let Node::Lam { var, body } = *k.get(ops[i].continuation) else {
            return Ok(None);
        };
        let Some(next) = direct(k, imports, body)? else {
            return Ok(None);
        };
        crossed.push(var);
        lengths[i] += 1;
        arms[i] = body;
        ops[i] = next;
    }
    let [left, right] = ops;
    // The same unannotated lambda can ignore arguments of different types.
    if left.reply_type() != right.reply_type() {
        return Ok(None);
    }
    let mut shared_request = left.name == right.name && left.args == right.args;
    for var in crossed {
        // Reusing a lambda can give two different replies the same binder
        // in the original term. Neither reply exists outside its branch.
        if k.mentions(left.continuation, var)? {
            return Ok(None);
        }
        if shared_request && k.mentions(arms[0], var)? {
            shared_request = false;
        }
    }
    let next = if shared_request {
        arms[0]
    } else {
        lengths[0] += 1;
        lengths[1] += 1;
        left.continuation
    };
    Ok(Some(Join {
        lengths,
        next,
        shared_request,
    }))
}

// Each reply gets a fresh slot that no sibling branch can name.
impl Body<'_> {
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
            Operation::FoldU8 => {
                let range = ByteRange::Ram {
                    index: n,
                    pointer: first,
                    offset: op.args[0],
                    count: op.args[1],
                };
                let result = self.fold(k, op.args[2], op.args[3], range)?;
                Ok(Reply::Scalar(U32, result))
            }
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

    fn merge(
        &mut self,
        k: &mut Kernel,
        name: String,
        mut incoming: Vec<(String, Reply)>,
    ) -> Result<Reply> {
        k.spend(incoming.len())?;
        let ty = incoming[0].1.ty();
        if incoming.iter().any(|(_, reply)| reply.ty() != ty) {
            return Err(Diagnostic::unsupported("inconsistent operation results"));
        }
        if incoming.len() == 1 || ty == UNIT_TYPE {
            return Ok(incoming.pop().unwrap().1);
        }
        let width = if ty == U8 { "i8" } else { "i32" };
        write!(self.ir, "  {name} = phi {width} ").unwrap();
        for (i, (block, reply)) in incoming.into_iter().enumerate() {
            let Reply::Scalar(_, value) = reply else {
                unreachable!()
            };
            if i > 0 {
                self.ir.push_str(", ");
            }
            write!(self.ir, "[ {value}, %{block} ]").unwrap();
        }
        self.ir.push('\n');
        Ok(Reply::Scalar(ty, name))
    }

    fn charge_output(&mut self, k: &mut Kernel) -> Result<()> {
        k.spend(self.ir.len() - self.charged)?;
        self.charged = self.ir.len();
        Ok(())
    }

    // Instantiate each intermediate binder with a fresh reply, exactly as
    // for an unconditional request. Only the last reply can reach the phi.
    fn issue_chain(
        &mut self,
        k: &mut Kernel,
        imports: &Imports<'_>,
        mut action: Id,
        count: usize,
    ) -> Result<Reply> {
        for remaining in (0..count).rev() {
            let op = direct(k, imports, action)?
                .ok_or_else(|| Diagnostic::unsupported("expected a request before the join"))?;
            let continuation = op.continuation;
            let reply = self.issue(k, op)?;
            if remaining == 0 {
                return Ok(reply);
            }
            self.charge_output(k)?;
            action = self.resume(k, continuation, reply)?;
        }
        Ok(Reply::Unit)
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
        let Some(join) = common_tail(k, imports, [yes, no])? else {
            return Ok(None);
        };
        if join.lengths == [0, 0] {
            return Ok(Some(join.next));
        }
        let n = self.calls;
        writeln!(self.ir, "  br i1 {test}, label %yes{n}, label %no{n}").unwrap();
        self.label(format!("yes{n}"));
        let a = self.issue_chain(k, imports, yes, join.lengths[0])?;
        // A fold ends in a different block from the one that started it.
        let a_exit = self.block.clone();
        writeln!(self.ir, "  br label %join{n}").unwrap();
        self.label(format!("no{n}"));
        let b = self.issue_chain(k, imports, no, join.lengths[1])?;
        let b_exit = self.block.clone();
        writeln!(self.ir, "  br label %join{n}").unwrap();
        self.label(format!("join{n}"));
        if join.shared_request {
            return Ok(Some(join.next));
        }
        let reply = self.merge(k, format!("%result{n}"), vec![(a_exit, a), (b_exit, b)])?;
        self.resume(k, join.next, reply).map(Some)
    }

    pub(super) fn emit(
        &mut self,
        k: &mut Kernel,
        entry: Id,
        exit: Exit,
        imports: &Imports<'_>,
        mut budget_output: bool,
    ) -> Result<()> {
        let mut path = Vec::new();
        let mut work = vec![(None, entry)];
        self.charged = self.ir.len();
        let mut pending = BTreeMap::<(Id, Id), Pending>::new();
        loop {
            let (scope, mut action) = if let Some((scope, action)) = work.pop() {
                if let Some(block) = scope {
                    self.label(format!("b{block}"));
                }
                (scope, action)
            } else if let Some(((continuation, _), block)) = pending.pop_last() {
                // Finish all open branches first. An older lambda can only
                // reach older subterms or fresh ones after substitution, so
                // resume the newest pending lambda first.
                self.label(format!("resume{}", block.label));
                let reply = self.merge(k, format!("%value{}", block.label), block.incoming)?;
                (block.scope, self.resume(k, continuation, reply)?)
            } else {
                break;
            };
            loop {
                // Distinct continuations and selected folds can duplicate
                // code. Charge for expansion as well as kernel work.
                if budget_output {
                    self.charge_output(k)?;
                }
                k.step(0)?;
                let (head, args) = k.spine(action)?;
                let receiver = match exit {
                    Exit::Slice { input, target } if head == FOLD_BYTES => {
                        let [step, seed, source] = args[..] else {
                            return Err(Diagnostic::unsupported("expected a complete byte fold"));
                        };
                        if source == input {
                            let result = self.fold(k, step, seed, ByteRange::Slice(target))?;
                            writeln!(self.ir, "  ret i32 {result}").unwrap();
                            break;
                        }
                        // A selected record or function can return the slice.
                        // Every path must still resolve to the original borrow.
                        source
                    }
                    Exit::Scalar {
                        done,
                        ty: result_type,
                    } if head == done => {
                        let [result] = args[..] else {
                            return Err(Diagnostic::unsupported("expected one scalar result"));
                        };
                        let value = self.scalar(k, result, result_type.ty())?;
                        let abi = result_type.abi();
                        if let Some(width) = result_type.bit_width() {
                            // Scalar signatures are pure and have a single exit.
                            writeln!(self.ir, "  %result = bitcast {width} {value} to {abi}")
                                .unwrap();
                            writeln!(self.ir, "  ret {abi} %result").unwrap();
                        } else {
                            writeln!(self.ir, "  ret {abi} {value}").unwrap();
                        }
                        break;
                    }
                    _ => {
                        if let Some(op) = request(imports, head, args)? {
                            let continuation = op.continuation;
                            let reply = self.issue(k, op)?;
                            if (!work.is_empty() || !pending.is_empty())
                                && matches!(k.get(continuation), Node::Lam { .. })
                            {
                                // The same erased lambda may accept distinct reply types.
                                let block = pending
                                    .entry((continuation, reply.ty()))
                                    .or_insert_with(|| Pending {
                                        label: self.calls,
                                        scope,
                                        incoming: Vec::new(),
                                    });
                                block.add(k, &path, scope, self.block.clone(), reply)?;
                                writeln!(self.ir, "  br label %resume{}", block.label).unwrap();
                                break;
                            }
                            action = self.resume(k, continuation, reply)?;
                            continue;
                        }
                        action
                    }
                };
                // Carry surrounding applications into each arm.
                let choice = Choice::find(k, receiver)?;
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
                // A local join must not consume a continuation another
                // open path could reach. Let the pending blocks join it.
                if !imports.is_empty()
                    && work.is_empty()
                    && pending.is_empty()
                    && let Some(joined) = self.shared(k, imports, &condition, yes, no)?
                {
                    action = joined;
                    continue;
                }
                budget_output = true;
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
            self.charge_output(k)?;
        }
        Ok(())
    }
}
