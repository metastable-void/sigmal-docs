// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Instantiate a pure program with neutral operations and lower each
//! request on its own control-flow path.
use super::c_abi::{
    Passing, direct_result, indirect_result, pack_word_pair, passing, record_align,
    unpack_word_pair,
};
use super::*;
use crate::{
    Binding, BoundExport, CAbiType, FieldExport,
    kernel::{TYPE, UNIT, UNIT_TYPE},
    word_pair,
};

type Imports<'a> = BTreeMap<Id, (&'a str, &'a Binding<'a>, Id)>;

// LLVM places the extension attribute before the result type and after
// each parameter type, on both the declaration and the call.
pub(super) fn abi_result(ir: &mut String, ty: Scalar, target: Target) {
    if let Some(ext) = ty.extension(target) {
        write!(ir, "{ext} ").unwrap();
    }
    ir.push_str(ty.abi());
}

pub(super) fn abi_parameter(ir: &mut String, ty: Scalar, target: Target) {
    ir.push_str(ty.abi());
    if let Some(ext) = ty.extension(target) {
        write!(ir, " {ext}").unwrap();
    }
}

fn check_record_grants(unit: &Checked, bound: &BoundExport<'_>) -> Result<()> {
    if (unit.has_contracts || unit.package_evidence) && bound.record_calls().next().is_some() {
        return Err(Diagnostic::unsupported(
            "C record call needs explicit ownership grants for contract or package evidence",
        ));
    }
    Ok(())
}

pub fn llvm_ir(unit: &Checked, bound: &BoundExport<'_>) -> Result<String> {
    llvm_ir_for(unit, bound, None)
}

pub(crate) fn llvm_ir_for(
    unit: &Checked,
    bound: &BoundExport<'_>,
    target: Option<Target>,
) -> Result<String> {
    check_record_grants(unit, bound)?;
    let mut ir = function(
        &mut unit.kernel.clone(),
        unit.result,
        bound,
        &mut BTreeSet::new(),
        target,
    )?;
    if bound.has_callbacks() {
        mark_exports(&mut ir, &[bound.export.name], &[]);
    }
    Ok(ir)
}

pub(crate) fn record_ir(
    unit: &Checked,
    entries: &[FieldExport<'_>],
    target: Option<Target>,
) -> Result<String> {
    // DECISION(2026-12-27): Reject mixed Wasm byte-fold and buffered Nat objects. Why: saved-object links have no Nat marker to reject selecting both incompatible memory contracts. Rejected: permit mixed objects before the linker can check them (a saved link could silently cap Nat buffers to one page).
    if target == Some(Target::Wasm32)
        && entries
            .iter()
            .any(|f| matches!(f, FieldExport::ByteFold { .. }))
        && entries.iter().any(|f| matches!(f, FieldExport::Nat { .. }))
    {
        return Err(Diagnostic::unsupported(
            "a Wasm byte fold cannot share a module with a buffered Nat export",
        ));
    }
    let mut k = unit.kernel.clone();
    let (obj, row) = crate::check::export_record(&mut k, unit.result)?;
    let mut module = String::new();
    let mut declared = BTreeSet::new();
    let mut callbacks = Vec::new();
    let mut folds = Vec::new();
    for entry in entries {
        let name = entry.name();
        let field = name.into();
        let mut lower = || -> Result<String> {
            let ty = k.field_type(&row, obj, &field, 0)?;
            let value = k.project(obj, &field)?;
            let item = Item { value, ty };
            match entry {
                FieldExport::Scalar(bound) => {
                    check_record_grants(unit, bound)?;
                    if bound.has_callbacks() {
                        callbacks.push(name);
                    }
                    function(&mut k, item, bound, &mut declared, target)
                }
                FieldExport::ByteFold { words, .. } => {
                    let target = target.ok_or_else(|| {
                        Diagnostic::unsupported("a byte fold needs a target-specific IR format")
                    })?;
                    if target == Target::Wasm32 {
                        folds.push(name);
                    }
                    fold_function(&mut k, item, name, *words, target)
                }
                FieldExport::Nat { arity, .. } => {
                    let target = target.ok_or_else(|| {
                        Diagnostic::unsupported("a buffered Nat needs a target-specific IR format")
                    })?;
                    super::nat::nat_ir_item(&mut k, item, name, *arity, target)
                }
            }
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
    mark_exports(&mut module, &callbacks, &folds);
    Ok(module)
}

pub(super) fn function<'a>(
    k: &mut Kernel,
    item: Item,
    bound: &BoundExport<'a>,
    declared: &mut BTreeSet<&'a str>,
    target: Option<Target>,
) -> Result<String> {
    let record_target = target.unwrap_or(Target::X86_64);
    let export = bound.export;
    let calls = &bound.imports;
    if matches!(record_target, Target::Wasm32 | Target::AArch64)
        && calls.values().any(|binding| {
            matches!(
                binding,
                Binding::ReadRegisterU32(_) | Binding::WriteRegisterU32(_)
            )
        })
    {
        return Err(Diagnostic::unsupported(
            "device register operations require an x86-64 target",
        ));
    }
    let mut ir = String::new();
    let done = k.put(Node::Var)?;
    let mut imports = Imports::new();
    let nullary;
    let parameters = bound.parameters.iter().copied();
    let (inputs, args) = scalar_inputs(k, parameters.clone())?;

    let repeat = bound.repeat.map(|_| k.put(Node::Var)).transpose()?;
    let operations = repeat.is_some() || !calls.is_empty();
    let action = if operations {
        let mut fields = Vec::new();
        let mut ops = Vec::new();
        let r = k.put(Node::Var)?;
        let finish = k.arrows(&[bound.result.ty()], r)?;
        for (&name, binding) in calls {
            let var = k.put(Node::Var)?;
            let reply_ty = binding.reply_type(k)?;
            let reply = k.arrows(&[reply_ty], r)?;
            let ty = match binding {
                Binding::FoldU8(_) => {
                    let step = k.arrows(&[U32, U8], U32)?;
                    k.arrows(&[U32, U32, step, U32, reply], r)?
                }
                Binding::LoadU8(_) | Binding::ReadRegisterU32(_) => k.arrows(&[U32, reply], r)?,
                Binding::StoreU8(_) => k.arrows(&[U32, U8, reply], r)?,
                Binding::WriteRegisterU32(_) => k.arrows(&[U32, U32, reply], r)?,
                Binding::Call { parameters, .. } => {
                    let mut args: Vec<_> = parameters.iter().map(|p| p.ty()).collect();
                    args.push(reply);
                    k.arrows(&args, r)?
                }
                Binding::RecordCall { parameters, .. } => {
                    let mut args = Vec::new();
                    for ty in parameters {
                        args.push(match ty {
                            CAbiType::Scalar(scalar) => scalar.ty(),
                            CAbiType::Record(fields) => record_row(k, fields)?,
                        });
                    }
                    args.push(reply);
                    k.arrows(&args, r)?
                }
            };
            fields.push(Field {
                name: name.into(),
                var,
                ty,
            });
            let op = k.put(Node::Var)?;
            imports.insert(op, (name, binding, reply_ty));
            ops.push((name.into(), op));
        }
        let result = k.arrows(&parameters.map(Scalar::ty).collect::<Vec<_>>(), r)?;
        if let Some((name, op)) = bound.repeat.zip(repeat) {
            fields.push(Field {
                name: name.into(),
                var: op,
                ty: result,
            });
            ops.push((name.into(), op));
        }
        let row = k.put(Node::Row(fields))?;
        let result = k.arrows(&[finish, row], result)?;
        let expected = k.put(Node::Pi {
            var: r,
            domain: TYPE,
            result,
        })?;
        if !k.equal(item.ty, expected, 0)? {
            return Err(Diagnostic::unsupported(
                "expected a generic result type, the declared result continuation, the exact operation record and the exported scalar parameters",
            ));
        }
        let record = k.put(Node::Record(ops))?;
        let body = k.specialize(item.value, &[r, done, record], 0)?;
        k.specialize(body, &args, 0)?
    } else {
        let result = export.import_u32.map(|_| k.put(Node::Var)).transpose()?;
        let first = result.into_iter().map(|x| (x, Scalar::U32));
        let args = first.chain(args.iter().copied().zip(parameters));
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
            nullary = Binding::Call {
                parameters: Vec::new(),
                result: Scalar::U32,
                callback: None,
            };
            imports.insert(op, (name, &nullary, Scalar::U32.ty()));
            let cont = k.put(Node::Lam { var, body })?;
            k.apply(op, cont, 0)?
        } else {
            body
        }
    };

    for (symbol, parameters, result) in bound.linked_calls() {
        if !declared.insert(symbol) {
            continue;
        }
        ir.push_str("declare hidden ");
        abi_result(&mut ir, result, record_target);
        write!(ir, " @{symbol}(").unwrap();
        for (i, &ty) in parameters.iter().enumerate() {
            if i > 0 {
                ir.push_str(", ");
            }
            abi_parameter(&mut ir, ty, record_target);
        }
        ir.push_str(") nobuiltin\n");
    }
    for (symbol, parameters, fields) in bound.record_calls() {
        if !declared.insert(symbol) {
            continue;
        }
        ir.push_str("declare hidden ");
        let indirect = indirect_result(fields.len(), record_target)?;
        if indirect {
            ir.push_str("void");
        } else {
            ir.push_str(&direct_result(fields));
        }
        write!(ir, " @{symbol}(").unwrap();
        let mut first = true;
        if indirect {
            write!(
                ir,
                "ptr sret({}) align {}",
                record_type(fields),
                record_align(fields)
            )
            .unwrap();
            first = false;
        }
        let modes = passing(parameters, indirect, record_target)?;
        for (&ty, mode) in parameters.iter().zip(&modes) {
            if !first {
                ir.push_str(", ");
            }
            first = false;
            match (ty, mode) {
                (CAbiType::Scalar(scalar), _) => abi_parameter(&mut ir, scalar, record_target),
                (CAbiType::Record(fields), Passing::Direct) => {
                    for (i, &(_, scalar)) in fields.iter().enumerate() {
                        if i != 0 {
                            ir.push_str(", ");
                        }
                        abi_parameter(&mut ir, scalar, record_target);
                    }
                }
                (CAbiType::Record(_), Passing::WordPair) => ir.push_str("i64"),
                (CAbiType::Record(fields), Passing::ByValue) => {
                    write!(
                        ir,
                        "ptr byval({}) align {}",
                        record_type(fields),
                        record_align(fields)
                    )
                    .unwrap();
                }
            }
        }
        ir.push_str(") nobuiltin\n");
    }
    ir.push_str("define ");
    abi_result(&mut ir, bound.result, record_target);
    write!(ir, " @{}(", export.name).unwrap();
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
        abi_parameter(&mut ir, *param, record_target);
        write!(ir, " %arg{i}").unwrap();
    }
    ir.push_str(") {\n");
    let mut body = Body::new(&mut ir, inputs, record_target);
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
            repeat: repeat.map(|op| (op, args.as_slice())),
        },
        &imports,
        operations,
    )?;
    body.finish();
    ir.push_str("}\n");

    Ok(ir)
}

enum Reply {
    Scalar(Id, String),
    Record(Id, Vec<(String, Scalar, String)>),
    Unit,
}

impl Reply {
    fn ty(&self) -> Id {
        match self {
            Self::Unit => UNIT_TYPE,
            Self::Scalar(ty, _) => *ty,
            Self::Record(ty, _) => *ty,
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
    binding: &'a Binding<'a>,
    reply_ty: Id,
    args: Vec<Id>,
    continuation: Id,
}

impl Binding<'_> {
    fn reply_type(&self, k: &mut Kernel) -> Result<Id> {
        match self {
            Self::LoadU8(_) => Ok(U8),
            Self::ReadRegisterU32(_) => Ok(U32),
            Self::StoreU8(_) | Self::WriteRegisterU32(_) => Ok(UNIT_TYPE),
            Self::FoldU8(_) => Ok(U32),
            Self::Call { result, .. } => Ok(result.ty()),
            Self::RecordCall { fields, .. } => record_row(k, fields),
        }
    }
}

fn request<'a>(imports: &Imports<'a>, head: Id, mut args: Vec<Id>) -> Result<Option<Request<'a>>> {
    let Some(&(name, binding, reply_ty)) = imports.get(&head) else {
        return Ok(None);
    };
    let arity = match binding {
        Binding::LoadU8(_) | Binding::ReadRegisterU32(_) => 1,
        Binding::StoreU8(_) | Binding::WriteRegisterU32(_) => 2,
        Binding::FoldU8(_) => 4,
        Binding::Call { parameters, .. } => parameters.len(),
        Binding::RecordCall { parameters, .. } => parameters.len(),
    };
    if args.len() != arity + 1 {
        return Err(Diagnostic::unsupported("wrong operation arity"));
    }
    Ok(Some(Request {
        name,
        binding,
        reply_ty,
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
    if left.reply_ty != right.reply_ty {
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

// Each reply gets fresh SSA names that no sibling branch can name.
impl Body<'_> {
    fn issue(&mut self, k: &mut Kernel, op: Request<'_>) -> Result<Reply> {
        let n = self.calls;
        self.calls += 1;
        let reg = if n == 0 {
            "%import".into()
        } else {
            format!("%import{n}")
        };
        match op.binding {
            &Binding::FoldU8(first) => {
                let range = ByteRange::Ram {
                    index: n,
                    pointer: first,
                    offset: op.args[0],
                    count: op.args[1],
                };
                let result = self.fold(k, op.args[2], op.args[3], range, false)?;
                Ok(Reply::Scalar(U32, result))
            }
            Binding::LoadU8(first)
            | Binding::StoreU8(first)
            | Binding::ReadRegisterU32(first)
            | Binding::WriteRegisterU32(first) => {
                let index = self.scalar_with_folds(k, op.args[0], Scalar::U32)?;
                // GEP sign-extends narrower indices. Widen the unsigned
                // offset first. Wasm32 takes the low 32 bits of the i64.
                writeln!(self.ir, "  %offset{n} = zext i32 {index} to i64").unwrap();
                writeln!(
                    self.ir,
                    "  %addr{n} = getelementptr i8, ptr %ptr{first}, i64 %offset{n}"
                )
                .unwrap();
                let register = matches!(
                    op.binding,
                    Binding::ReadRegisterU32(_) | Binding::WriteRegisterU32(_)
                );
                let (scalar, width, volatile, align) = if register {
                    (Scalar::U32, "i32", "volatile ", 4)
                } else {
                    (Scalar::U8, "i8", "", 1)
                };
                if matches!(
                    op.binding,
                    Binding::StoreU8(_) | Binding::WriteRegisterU32(_)
                ) {
                    let value = self.scalar_with_folds(k, op.args[1], scalar)?;
                    writeln!(
                        self.ir,
                        "  store {volatile}{width} {value}, ptr %addr{n}, align {align}"
                    )
                    .unwrap();
                    Ok(Reply::Unit)
                } else {
                    writeln!(
                        self.ir,
                        "  {reg} = load {volatile}{width}, ptr %addr{n}, align {align}"
                    )
                    .unwrap();
                    Ok(Reply::Scalar(scalar.ty(), reg))
                }
            }
            Binding::Call {
                parameters,
                result,
                callback,
            } => {
                let mut operands = String::new();
                let callee = if let Some(first) = callback {
                    write!(operands, "ptr %ptr{}", first + 1).unwrap();
                    format!("%ptr{first}")
                } else {
                    format!("@{}", op.name)
                };
                for (arg, &ty) in op.args.into_iter().zip(parameters) {
                    let value = self.scalar_with_folds(k, arg, ty)?;
                    if !operands.is_empty() {
                        operands.push_str(", ");
                    }
                    abi_parameter(&mut operands, ty, self.target);
                    write!(operands, " {value}").unwrap();
                }
                self.ir.push_str("  ");
                if *result != Scalar::Unit {
                    write!(self.ir, "{reg} = ").unwrap();
                }
                self.ir.push_str("call ");
                abi_result(self.ir, *result, self.target);
                writeln!(self.ir, " {callee}({operands}) nobuiltin").unwrap();
                if *result == Scalar::Unit {
                    Ok(Reply::Unit)
                } else if let Some(width) = result.bit_width() {
                    let bits = format!("%reply{n}");
                    writeln!(
                        self.ir,
                        "  {bits} = bitcast {} {reg} to {width}",
                        result.abi()
                    )
                    .unwrap();
                    Ok(Reply::Scalar(result.ty(), bits))
                } else {
                    Ok(Reply::Scalar(result.ty(), reg))
                }
            }
            Binding::RecordCall { parameters, fields } => {
                let ty = record_type(fields);
                let indirect = indirect_result(fields.len(), self.target)?;
                let mut operands = String::new();
                let result_slot = if indirect {
                    Some(self.record_slot(k, &ty, n, None)?)
                } else {
                    None
                };
                if let Some(slot) = &result_slot {
                    write!(
                        operands,
                        "ptr sret({ty}) align {} {slot}",
                        record_align(fields)
                    )
                    .unwrap();
                }
                let modes = passing(parameters, indirect, self.target)?;
                for (i, (arg, (&ty, mode))) in op
                    .args
                    .into_iter()
                    .zip(parameters.iter().zip(&modes))
                    .enumerate()
                {
                    if !operands.is_empty() {
                        operands.push_str(", ");
                    }
                    match (ty, mode) {
                        (CAbiType::Scalar(scalar), _) => {
                            let value = self.scalar_with_folds(k, arg, scalar)?;
                            abi_parameter(&mut operands, scalar, self.target);
                            write!(operands, " {value}").unwrap();
                        }
                        (CAbiType::Record(fields), Passing::Direct) => {
                            for (j, &(name, scalar)) in fields.iter().enumerate() {
                                let field = k.project(arg, &name.into())?;
                                let value = self.scalar_with_folds(k, field, scalar)?;
                                if j != 0 {
                                    operands.push_str(", ");
                                }
                                abi_parameter(&mut operands, scalar, self.target);
                                write!(operands, " {value}").unwrap();
                            }
                        }
                        (CAbiType::Record(fields), Passing::WordPair) => {
                            let mut values = Vec::new();
                            for &(name, scalar) in fields {
                                let field = k.project(arg, &name.into())?;
                                values.push(self.scalar_with_folds(k, field, scalar)?);
                            }
                            let word = pack_word_pair(
                                self.ir,
                                &values[0],
                                &values[1],
                                &format!("record_arg{n}_{i}_word"),
                            );
                            write!(operands, "i64 {word}").unwrap();
                        }
                        (CAbiType::Record(fields), Passing::ByValue) => {
                            let ty = record_type(fields);
                            let slot = self.record_slot(k, &ty, n, Some(i))?;
                            for (j, &(name, scalar)) in fields.iter().enumerate() {
                                let field = k.project(arg, &name.into())?;
                                let value = self.scalar_with_folds(k, field, scalar)?;
                                let ptr = format!("%record_argptr{n}_{i}_{j}");
                                writeln!(
                                    self.ir,
                                    "  {ptr} = getelementptr {ty}, ptr {slot}, i32 0, i32 {j}"
                                )
                                .unwrap();
                                writeln!(
                                    self.ir,
                                    "  store {} {value}, ptr {ptr}, align {}",
                                    scalar.abi(),
                                    record_align(fields)
                                )
                                .unwrap();
                            }
                            write!(
                                operands,
                                "ptr byval({ty}) align {} {slot}",
                                record_align(fields)
                            )
                            .unwrap();
                        }
                    }
                }
                if indirect {
                    writeln!(self.ir, "  call void @{}({operands}) nobuiltin", op.name).unwrap();
                } else {
                    writeln!(
                        self.ir,
                        "  {reg} = call {} @{}({operands}) nobuiltin",
                        direct_result(fields),
                        op.name
                    )
                    .unwrap();
                }
                let word_values = if !indirect && word_pair(fields) {
                    Some(unpack_word_pair(self.ir, &reg, &format!("record{n}_word")))
                } else {
                    None
                };
                let mut values = Vec::new();
                for (i, (name, scalar)) in fields.iter().enumerate() {
                    let field = format!("%record{n}_{i}");
                    let value = if let Some(slot) = &result_slot {
                        let ptr = format!("%record_ptr{n}_{i}");
                        writeln!(
                            self.ir,
                            "  {ptr} = getelementptr {ty}, ptr {slot}, i32 0, i32 {i}"
                        )
                        .unwrap();
                        writeln!(
                            self.ir,
                            "  {field} = load {}, ptr {ptr}, align {}",
                            scalar.abi(),
                            record_align(fields)
                        )
                        .unwrap();
                        field
                    } else if fields.len() == 1 {
                        reg.clone()
                    } else if let Some(word_values) = &word_values {
                        word_values[i].clone()
                    } else {
                        writeln!(self.ir, "  {field} = extractvalue {ty} {reg}, {i}").unwrap();
                        field
                    };
                    let value = if let Some(width) = scalar.bit_width() {
                        let bits = format!("%record_bits{n}_{i}");
                        writeln!(
                            self.ir,
                            "  {bits} = bitcast {} {value} to {width}",
                            scalar.abi()
                        )
                        .unwrap();
                        bits
                    } else {
                        value
                    };
                    values.push((name.clone(), *scalar, value));
                }
                Ok(Reply::Record(op.reply_ty, values))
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
            Reply::Record(_, fields) => {
                let mut values = Vec::new();
                for (name, scalar, reg) in fields {
                    let var = k.put(Node::Var)?;
                    self.inputs.insert(var, (scalar.ty(), reg));
                    values.push((name.as_str().into(), var));
                }
                k.put(Node::Record(values))?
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
        if let Reply::Record(_, fields) = &incoming[0].1 {
            let mut merged = Vec::new();
            for (i, (key, scalar, _)) in fields.iter().enumerate() {
                let field_name = format!("{name}_{i}");
                let width = scalar_width(scalar.ty());
                write!(self.ir, "  {field_name} = phi {width} ").unwrap();
                for (j, (block, reply)) in incoming.iter().enumerate() {
                    let Reply::Record(_, other) = reply else {
                        return Err(Diagnostic::unsupported("inconsistent record replies"));
                    };
                    let Some((other_key, other_scalar, value)) = other.get(i) else {
                        return Err(Diagnostic::unsupported("inconsistent record replies"));
                    };
                    if other_key != key || other_scalar != scalar || other.len() != fields.len() {
                        return Err(Diagnostic::unsupported("inconsistent record replies"));
                    }
                    if j > 0 {
                        self.ir.push_str(", ");
                    }
                    write!(self.ir, "[ {value}, %{block} ]").unwrap();
                }
                self.ir.push('\n');
                merged.push((key.clone(), *scalar, field_name));
            }
            return Ok(Reply::Record(ty, merged));
        }
        let width = scalar_width(ty);
        write!(self.ir, "  {name} = phi {width} ").unwrap();
        for (i, (block, reply)) in incoming.into_iter().enumerate() {
            let Reply::Scalar(_, value) = reply else {
                return Err(Diagnostic::unsupported("inconsistent operation results"));
            };
            if i > 0 {
                self.ir.push_str(", ");
            }
            write!(self.ir, "[ {value}, %{block} ]").unwrap();
        }
        self.ir.push('\n');
        Ok(Reply::Scalar(ty, name))
    }

    pub(super) fn charge_output(&mut self, k: &mut Kernel) -> Result<()> {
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
    // Stores and void calls pass the sole Unit value, so they need no phi.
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
        exit: Exit<'_>,
        imports: &Imports<'_>,
        mut budget_output: bool,
    ) -> Result<()> {
        let mut path = Vec::new();
        let mut work = vec![(None, entry)];
        self.charged = self.ir.len();
        let mut state = Vec::new();
        let repeat = match exit {
            Exit::Scalar { repeat, .. } => repeat,
            Exit::Slice { .. } => None,
        };
        if let Some((_, args)) = repeat {
            // The header comes last so each phi has every predecessor.
            self.ir.push_str("  br label %repeat\n");
            for (i, id) in args.iter().enumerate() {
                let (ty, input) = self
                    .inputs
                    .get_mut(id)
                    .ok_or_else(|| Diagnostic::unsupported("missing repeat input"))?;
                let name = format!("%state{i}");
                let width = scalar_width(*ty);
                let phi = format!("  {name} = phi {width} [ {input}, %{} ]", self.block);
                k.spend(phi.len() + 1)?;
                state.push((*ty, phi));
                *input = name;
            }
            self.label("step".into());
        }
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
                            let result =
                                self.fold(k, step, seed, ByteRange::Slice(target), false)?;
                            writeln!(self.ir, "  ret i32 {result}").unwrap();
                            break;
                        }
                        // A selected record or function can return the slice.
                        // Every path must still resolve to the original borrow.
                        source
                    }
                    Exit::Scalar {
                        repeat: Some((op, _)),
                        ..
                    } if head == op => {
                        if args.len() != state.len() {
                            return Err(Diagnostic::unsupported("wrong repeat arity"));
                        }
                        let mut values = Vec::with_capacity(state.len());
                        for ((ty, _), arg) in state.iter().zip(args) {
                            values.push(self.scalar_bits_with_folds(k, arg, *ty, 0)?);
                        }
                        for ((_, phi), next) in state.iter_mut().zip(values) {
                            let before = phi.len();
                            write!(phi, ", [ {next}, %{} ]", self.block).unwrap();
                            k.spend(phi.len() - before)?;
                        }
                        self.ir.push_str("  br label %repeat\n");
                        break;
                    }
                    Exit::Scalar {
                        done,
                        ty: result_type,
                        ..
                    } if head == done => {
                        let [result] = args[..] else {
                            return Err(Diagnostic::unsupported("expected one scalar result"));
                        };
                        // DECISION(2026-12-26): Split the first strict Bool choice whose arms can run a checked word fold. Why: a scalar select cannot carry a loop, and an unselected arm must not run one. Rejected: splitting every Bool result (changes scalar lowering and its budget).
                        let split = if result_type == Scalar::Unit {
                            None
                        } else {
                            branches_to_fold(k, result, result_type.ty())?
                        };
                        if let Some(choice) = split {
                            choice
                        } else {
                            if result_type == Scalar::Unit {
                                self.ir.push_str("  ret void\n");
                            } else {
                                let value = self.scalar_with_folds(k, result, result_type)?;
                                writeln!(self.ir, "  ret {} {value}", result_type.abi()).unwrap();
                            }
                            break;
                        }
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
                let condition = self.scalar_with_folds(k, test, Scalar::Bool)?;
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
        if repeat.is_some() {
            self.label("repeat".into());
            for (_, phi) in state {
                // The phi was charged incrementally as each edge was added.
                self.charged += phi.len() + 1;
                writeln!(self.ir, "{phi}").unwrap();
            }
            self.ir.push_str("  br label %step\n");
            self.charge_output(k)?;
        }
        Ok(())
    }
}
