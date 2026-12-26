// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Checked Nat arithmetic over caller-supplied byte buffers.
use super::*;
mod plan;

// DECISION(2026-12-26): Identify one checked arithmetic producer by its operation and arguments. Why: equivalent folds can have different arena IDs but the same value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NatProducer {
    Product,
    Subtract(bool),
}

type AffineShape = (Vec<u32>, u64, Option<(NatProducer, u32)>);

fn producer(k: &Kernel, id: Id, inputs: &[Id]) -> Option<NatProducer> {
    let a = inputs[0];
    let b = *inputs.get(1).unwrap_or(&a);
    if k.product_fold(id, a, b) || k.product_fold(id, b, a) {
        Some(NatProducer::Product)
    } else if inputs.len() == 2 && k.subtraction_fold(id, a, b) {
        Some(NatProducer::Subtract(false))
    } else if inputs.len() == 2 && k.subtraction_fold(id, b, a) {
        Some(NatProducer::Subtract(true))
    } else {
        None
    }
}

fn add_work(work: &mut BTreeMap<Id, u64>, id: Id, count: u64) -> Result<()> {
    let entry = work.entry(id).or_default();
    *entry = entry
        .checked_add(count)
        .ok_or_else(|| Diagnostic::unsupported("buffered Nat affine multiplicity exceeds U64"))?;
    Ok(())
}

// DECISION(2026-12-26): Erase only nonrecursive matches with equal, field-independent Nat arms. Why: their total pure scrutinee cannot change the result.
fn uniform_match(k: &mut Kernel, mut value: Id) -> Result<Id> {
    loop {
        let Node::Cases { elim, .. } = k.get(value) else {
            return Ok(value);
        };
        if elim.recursive {
            return Ok(value);
        }
        let (family, arms) = (elim.family, elim.arms.clone());
        k.step(0)?;
        let (head, _) = k.spine(family)?;
        let def = k.family(head)?;
        let (parameters, signatures): (_, Vec<_>) = (
            def.parameters,
            def.constructors
                .iter()
                .map(|(_, signature)| *signature)
                .collect(),
        );
        if signatures.len() != arms.len() {
            return Ok(value);
        }
        let mut common = None;
        for (mut signature, arm) in signatures.into_iter().zip(arms) {
            let mut arity = 0usize;
            while let Node::Pi { result, .. } = *k.get(signature) {
                k.step(0)?;
                arity += 1;
                signature = result;
            }
            let Some(fields) = arity.checked_sub(parameters) else {
                return Ok(value);
            };
            let mut body = k.force_arm(arm, 0)?;
            for _ in 0..fields {
                let Node::Lam { var, body: next } = *k.get(body) else {
                    return Ok(value);
                };
                if k.mentions(next, var)? {
                    return Ok(value);
                }
                body = next;
            }
            if let Some(first) = common {
                if !k.equal(first, body, 0)? {
                    return Ok(value);
                }
            } else {
                common = Some(body);
            }
        }
        let Some(next) = common else { return Ok(value) };
        value = next;
    }
}

fn affine(k: &mut Kernel, value: Id, inputs: &[Id]) -> Result<Option<AffineShape>> {
    let mut work = BTreeMap::from([(value, 1)]);
    let (mut coefficients, mut offset) = (vec![0u64; inputs.len()], 0u64);
    let mut leaf = None::<(NatProducer, u64)>;
    // DECISION(2026-12-26): Visit affine terms by descending arena ID. Why: parents precede shared children unless a match exposes a new body. Rejected: recursive traversal (deep compositions could exhaust the host stack).
    while let Some((id, count)) = work.pop_last() {
        k.spend(1)?;
        let id = uniform_match(k, id)?;
        if let Some(index) = inputs.iter().position(|input| *input == id) {
            coefficients[index] = coefficients[index]
                .checked_add(count)
                .ok_or_else(|| Diagnostic::unsupported("buffered Nat coefficient exceeds U64"))?;
            continue;
        }
        let (base, successors) = k.open_successors(id);
        if base != id {
            offset = offset
                .checked_add(
                    u64::try_from(successors)
                        .ok()
                        .and_then(|n| n.checked_mul(count))
                        .ok_or_else(|| {
                            Diagnostic::unsupported("buffered Nat offset exceeds U64")
                        })?,
                )
                .ok_or_else(|| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
            add_work(&mut work, base, count)?;
        } else if let Node::Natural(n) = k.get(id) {
            offset = offset
                .checked_add(
                    n.as_u128()
                        .and_then(|n| u64::try_from(n).ok())
                        .and_then(|n| n.checked_mul(count))
                        .ok_or_else(|| {
                            Diagnostic::unsupported("buffered Nat offset exceeds U64")
                        })?,
                )
                .ok_or_else(|| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
        } else if let Some((subject, zero, stride)) = k.fixed_fold(id) {
            add_work(&mut work, zero, count)?;
            add_work(
                &mut work,
                subject,
                count.checked_mul(stride.into()).ok_or_else(|| {
                    Diagnostic::unsupported("buffered Nat affine multiplicity exceeds U64")
                })?,
            )?;
        } else {
            let Some(kind) = producer(k, id, inputs) else {
                return Ok(None);
            };
            let entry = leaf.get_or_insert((kind, 0));
            if entry.0 != kind {
                return Ok(None);
            }
            entry.1 = entry.1.checked_add(count).ok_or_else(|| {
                Diagnostic::unsupported("buffered Nat producer coefficient exceeds U64")
            })?;
        }
    }
    let coefficients = coefficients
        .into_iter()
        .map(|n| {
            u32::try_from(n)
                .map_err(|_| Diagnostic::unsupported("buffered Nat coefficient exceeds U32"))
        })
        .collect::<Result<Vec<_>>>()?;
    let leaf = leaf
        .map(|(kind, count)| {
            u32::try_from(count)
                .map(|coefficient| (kind, coefficient))
                .map_err(|_| {
                    Diagnostic::unsupported("buffered Nat producer coefficient exceeds U32")
                })
        })
        .transpose()?;
    Ok(Some((coefficients, offset, leaf)))
}

pub(crate) fn nat_ir(unit: &Checked, name: &str, arity: usize, target: Target) -> Result<String> {
    if arity == 2 {
        return nat2_ir(unit, name, 2, target);
    }
    if target == Target::WindowsX86_64 {
        return Err(Diagnostic::unsupported(
            "buffered Nat exports do not yet support the Windows C ABI",
        ));
    }
    let mut k = unit.kernel.clone();
    let Node::Pi {
        var,
        domain: NAT,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "a buffered Nat export needs a Nat argument",
        ));
    };
    let input = k.put(Node::Var)?;
    let ty = k.replace(result, var, input, 0)?;
    if !k.equal(ty, NAT, 0)? {
        return Err(Diagnostic::unsupported(
            "a buffered Nat export must return Nat",
        ));
    }
    let value = k.apply(unit.result.value, input, 0)?;
    let value = uniform_match(&mut k, value)?;
    let (base, successors) = k.open_successors(value);
    // DECISION(2026-12-26): Reuse the checked product byte loop for a one-input square. Why: both operands denote the same validated input and the loop already stages its result in scratch.
    if k.product_fold(base, input, input) {
        return nat2_ir(unit, name, 1, target);
    }
    let predecessor_base = k.plain_predecessor(base, input);
    let predecessor = predecessor_base && successors == 0;
    let after_predecessor = if predecessor_base && successors > 0 {
        u64::try_from(successors)
            .map_err(|_| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?
    } else {
        0
    };
    let (input_end, source, carry, stride, constant) = if predecessor {
        ("%input_len".into(), "%input".into(), "1".into(), 1, None)
    } else if after_predecessor > 0 {
        (
            "%input_len".into(),
            "%input".into(),
            "%initial_carry".into(),
            1,
            None,
        )
    } else if let Node::Natural(seed) = k.get(base) {
        let bytes = seed.to_bytes();
        if target == Target::Wasm32 && u32::try_from(bytes.len()).is_err() {
            return Err(Diagnostic::unsupported(
                "buffered Nat constant exceeds target size_t",
            ));
        }
        let source = if bytes.is_empty() {
            "%input".into()
        } else {
            format!("@{name}.nat")
        };
        (
            bytes.len().to_string(),
            source,
            u64::try_from(successors)
                .map_err(|_| Diagnostic::unsupported("buffered Nat seed exceeds U64"))?
                .to_string(),
            1,
            (!bytes.is_empty()).then_some(bytes),
        )
    } else if let Some((coefficients, carry, leaf)) = affine(&mut k, value, &[input])? {
        if leaf.is_some() {
            return nat2_ir(unit, name, 1, target);
        }
        let stride = coefficients[0];
        (
            if stride == 0 { "0" } else { "%input_len" }.into(),
            "%input".into(),
            carry.to_string(),
            stride,
            None,
        )
    } else {
        if let Some(plan) = plan::build(&mut k, value, &[input])? {
            return plan.ir(name, 1, target);
        }
        return Err(Diagnostic::unsupported(
            "a buffered Nat export needs a checked composition of constants, fixed-stride folds, products, saturating subtraction, or predecessor",
        ));
    };
    let size = count_type(target);
    let mut ir = String::new();
    if let Some(bytes) = constant {
        write!(
            ir,
            "@{name}.nat = private unnamed_addr constant [{} x i8] c\"",
            bytes.len()
        )
        .unwrap();
        for byte in bytes {
            write!(ir, "\\{byte:02X}").unwrap();
        }
        ir.push_str("\"\n");
    }
    write!(ir, "define i32 @{name}(ptr %input, {size} %input_len, ptr %output, {size} %output_cap, ptr %output_len, ptr %scratch, {size} %scratch_cap) #0 {{\nentry:\n").unwrap();
    writeln!(ir, "  %nonempty = icmp ne {size} %input_len, 0").unwrap();
    ir.push_str("  br i1 %nonempty, label %check_last, label %start\ncheck_last:\n");
    writeln!(ir, "  %last_index = sub {size} %input_len, 1").unwrap();
    writeln!(
        ir,
        "  %last_ptr = getelementptr i8, ptr %input, {size} %last_index"
    )
    .unwrap();
    ir.push_str("  %last = load i8, ptr %last_ptr, align 1\n  %bad = icmp eq i8 %last, 0\n  br i1 %bad, label %invalid, label %start\ninvalid:\n  ret i32 1\nstart:\n");
    if after_predecessor > 0 {
        // DECISION(2026-12-26): Lower positive successors after predecessor in one pass. Why: zero maps to c and nonzero n maps to n + (c - 1).
        writeln!(
            ir,
            "  %initial_carry = select i1 %nonempty, i64 {}, i64 {after_predecessor}",
            after_predecessor - 1
        )
        .unwrap();
    }
    ir.push_str("  br label %loop\nloop:\n");
    writeln!(
        ir,
        "  %index = phi {size} [ 0, %start ], [ %next_index, %write ]"
    )
    .unwrap();
    writeln!(
        ir,
        "  %carry = phi i64 [ {carry}, %start ], [ %next_carry, %write ]"
    )
    .unwrap();
    writeln!(ir, "  %has_input = icmp ult {size} %index, {input_end}").unwrap();
    if predecessor {
        ir.push_str("  br i1 %has_input, label %need_space, label %complete\nneed_space:\n");
    } else {
        ir.push_str("  %has_carry = icmp ne i64 %carry, 0\n  %more = or i1 %has_input, %has_carry\n  br i1 %more, label %need_space, label %complete\nneed_space:\n");
    }
    writeln!(ir, "  %space = icmp ult {size} %index, %scratch_cap").unwrap();
    ir.push_str("  br i1 %space, label %select_byte, label %exhausted\nexhausted:\n  ret i32 2\nselect_byte:\n");
    if predecessor {
        ir.push_str("  br label %read\nread:\n");
    } else {
        ir.push_str("  br i1 %has_input, label %read, label %missing\nread:\n");
    }
    writeln!(
        ir,
        "  %input_ptr = getelementptr i8, ptr {source}, {size} %index"
    )
    .unwrap();
    ir.push_str(
        "  %input_byte = load i8, ptr %input_ptr, align 1\n  %digit = zext i8 %input_byte to i64\n",
    );
    if predecessor {
        ir.push_str("  %sum = sub i64 %digit, %carry\n  %result_byte = trunc i64 %sum to i8\n  %next_carry = lshr i64 %sum, 63\n  br label %write\nwrite:\n");
    } else {
        writeln!(ir, "  %product = mul i64 %digit, {stride}").unwrap();
        ir.push_str("  br label %add_byte\nmissing:\n  br label %add_byte\nadd_byte:\n  %from_input = phi i64 [ %product, %read ], [ 0, %missing ]\n  %carry_byte = and i64 %carry, 255\n  %sum = add i64 %from_input, %carry_byte\n  %result_byte = trunc i64 %sum to i8\n  %overflow = lshr i64 %sum, 8\n  %carry_high = lshr i64 %carry, 8\n  %next_carry = add i64 %carry_high, %overflow\n  br label %write\nwrite:\n");
    }
    writeln!(
        ir,
        "  %scratch_ptr = getelementptr i8, ptr %scratch, {size} %index"
    )
    .unwrap();
    ir.push_str("  store i8 %result_byte, ptr %scratch_ptr, align 1\n");
    writeln!(ir, "  %next_index = add {size} %index, 1").unwrap();
    ir.push_str("  br label %loop\ncomplete:\n");
    if predecessor {
        writeln!(ir, "  br i1 %nonempty, label %trim, label %empty_result\ntrim:\n  %last_result_index = sub {size} %index, 1\n  %last_result_ptr = getelementptr i8, ptr %scratch, {size} %last_result_index\n  %last_result = load i8, ptr %last_result_ptr, align 1\n  %last_zero = icmp eq i8 %last_result, 0\n  %trimmed_len = sub {size} %index, 1\n  %length = select i1 %last_zero, {size} %trimmed_len, {size} %index\n  br label %finish\nempty_result:\n  br label %finish\nfinish:\n  %result_len = phi {size} [ %length, %trim ], [ 0, %empty_result ]").unwrap();
    }
    let length = if predecessor { "%result_len" } else { "%index" };
    writeln!(ir, "  %fits = icmp ule {size} {length}, %output_cap").unwrap();
    ir.push_str("  br i1 %fits, label %copy_start, label %short_output\nshort_output:\n");
    writeln!(ir, "  store {size} {length}, ptr %output_len, align 1").unwrap();
    ir.push_str("  ret i32 3\ncopy_start:\n  br label %copy\ncopy:\n");
    writeln!(
        ir,
        "  %copy_index = phi {size} [ 0, %copy_start ], [ %copy_next, %copy_byte ]"
    )
    .unwrap();
    writeln!(ir, "  %copy_more = icmp ult {size} %copy_index, {length}").unwrap();
    ir.push_str("  br i1 %copy_more, label %copy_byte, label %done\ncopy_byte:\n");
    writeln!(
        ir,
        "  %copy_src = getelementptr i8, ptr %scratch, {size} %copy_index"
    )
    .unwrap();
    ir.push_str("  %copy_value = load i8, ptr %copy_src, align 1\n");
    writeln!(
        ir,
        "  %copy_dst = getelementptr i8, ptr %output, {size} %copy_index"
    )
    .unwrap();
    ir.push_str("  store i8 %copy_value, ptr %copy_dst, align 1\n");
    writeln!(ir, "  %copy_next = add {size} %copy_index, 1").unwrap();
    ir.push_str("  br label %copy\ndone:\n");
    writeln!(ir, "  store {size} {length}, ptr %output_len, align 1").unwrap();
    ir.push_str("  ret i32 0\n}\nattributes #0 = { \"no-builtins\" }\n");
    Ok(ir)
}

// shortcut: two-operand IR has its own loop; unify emission before adding a third input.
fn nat2_ir(unit: &Checked, name: &str, arity: usize, target: Target) -> Result<String> {
    if target == Target::WindowsX86_64 {
        return Err(Diagnostic::unsupported(
            "buffered Nat exports do not yet support the Windows C ABI",
        ));
    }
    let mut k = unit.kernel.clone();
    let Node::Pi {
        var,
        domain: NAT,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "a buffered Nat export needs two Nat arguments",
        ));
    };
    let a = k.put(Node::Var)?;
    let next = k.replace(result, var, a, 0)?;
    let first = k.apply(unit.result.value, a, 0)?;
    let (b, value) = if arity == 1 {
        if !k.equal(next, NAT, 0)? {
            return Err(Diagnostic::unsupported(
                "a buffered Nat export must return Nat",
            ));
        }
        (a, first)
    } else {
        let Node::Pi {
            var,
            domain: NAT,
            result,
        } = *k.get(next)
        else {
            return Err(Diagnostic::unsupported(
                "a buffered Nat export needs two Nat arguments",
            ));
        };
        let b = k.put(Node::Var)?;
        let result = k.replace(result, var, b, 0)?;
        if !k.equal(result, NAT, 0)? {
            return Err(Diagnostic::unsupported(
                "a buffered Nat export must return Nat",
            ));
        }
        (b, k.apply(first, b, 0)?)
    };
    let value = uniform_match(&mut k, value)?;
    let (base, successors) = k.open_successors(value);
    let size = count_type(target);
    let constant = match k.get(value) {
        Node::Natural(n) => {
            let bytes = n.to_bytes();
            (bytes.len() > 8).then_some(bytes)
        }
        _ => None,
    };
    let mut successors_after = 0;
    let mut post_affine = None;
    let middle = if let Some(bytes) = &constant {
        if target == Target::Wasm32 && u32::try_from(bytes.len()).is_err() {
            return Err(Diagnostic::unsupported(
                "buffered Nat constant exceeds target size_t",
            ));
        }
        // DECISION(2026-12-26): Require full scratch capacity for a closed constant. Why: every buffered Nat result uses the same exhaustion status contract.
        let len = bytes.len();
        format!(
            "start:\n  %scratch_fits = icmp ule {size} {len}, %scratch_cap\n  br i1 %scratch_fits, label %complete, label %exhausted\nexhausted:\n  ret i32 2\ncomplete:\n  %index = add {size} 0, {len}"
        )
    } else if k.product_fold(base, a, b) || k.product_fold(base, b, a) {
        successors_after = u64::try_from(successors)
            .map_err(|_| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
        nat2_product_middle(size)
    } else if k.subtraction_fold(base, a, b) {
        successors_after = u64::try_from(successors)
            .map_err(|_| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
        nat2_subtraction_middle(size, false)
    } else if k.subtraction_fold(base, b, a) {
        successors_after = u64::try_from(successors)
            .map_err(|_| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
        nat2_subtraction_middle(size, true)
    } else if let Some((coefficients, carry, leaf)) = affine(&mut k, value, &[a, b])? {
        if let Some((kind, coefficient)) = leaf {
            post_affine = Some((coefficient, coefficients[0], coefficients[1], carry));
            match kind {
                NatProducer::Product => nat2_product_middle(size),
                NatProducer::Subtract(swapped) => nat2_subtraction_middle(size, swapped),
            }
        } else {
            nat2_affine_middle(size, coefficients[0], coefficients[1], carry)
        }
    } else {
        if let Some(plan) = plan::build(&mut k, value, &[a, b])? {
            return plan.ir(name, arity, target);
        }
        return Err(Diagnostic::unsupported(
            "a buffered Nat export needs a checked composition of constants, fixed-stride folds, products, saturating subtraction, or predecessor",
        ));
    };
    // shortcut: this stage needs %complete, %exhausted and canonical scratch[0..%index]; generalize when another producer is added.
    let post = if let Some((cp, ca, cb, offset)) = post_affine {
        nat2_post_successors_middle(size, offset, cp, ca, cb)
    } else if successors_after > 0 {
        nat2_post_successors_middle(size, successors_after, 1, 0, 0)
    } else {
        String::new()
    };
    let length = if !post.is_empty() {
        "%post_i"
    } else {
        "%index"
    };
    let mut prefix = String::new();
    let source = if let Some(bytes) = &constant {
        write!(
            prefix,
            "@{name}.nat = private unnamed_addr constant [{} x i8] c\"",
            bytes.len()
        )
        .unwrap();
        for byte in bytes {
            write!(prefix, "\\{byte:02X}").unwrap();
        }
        prefix.push_str("\"\n");
        format!("@{name}.nat")
    } else {
        "%scratch".into()
    };
    let second_parameters = if arity == 1 {
        String::new()
    } else {
        format!("ptr %b, {size} %b_len, ")
    };
    let second_alias = if arity == 1 {
        format!("  %b = getelementptr i8, ptr %a, {size} 0\n  %b_len = add {size} %a_len, 0\n")
    } else {
        String::new()
    };
    Ok(format!(
        r#"{prefix}define i32 @{name}(ptr %a, {size} %a_len, {second_parameters}ptr %output, {size} %output_cap, ptr %output_len, ptr %scratch, {size} %scratch_cap) #0 {{
entry:
{second_alias}  %a_nonempty = icmp ne {size} %a_len, 0
  br i1 %a_nonempty, label %check_a, label %next_a
check_a:
  %a_last_index = sub {size} %a_len, 1
  %a_last_ptr = getelementptr i8, ptr %a, {size} %a_last_index
  %a_last = load i8, ptr %a_last_ptr, align 1
  %a_bad = icmp eq i8 %a_last, 0
  br i1 %a_bad, label %invalid, label %next_a
next_a:
  %b_nonempty = icmp ne {size} %b_len, 0
  br i1 %b_nonempty, label %check_b, label %start
check_b:
  %b_last_index = sub {size} %b_len, 1
  %b_last_ptr = getelementptr i8, ptr %b, {size} %b_last_index
  %b_last = load i8, ptr %b_last_ptr, align 1
  %b_bad = icmp eq i8 %b_last, 0
  br i1 %b_bad, label %invalid, label %start
invalid:
  ret i32 1
{middle}
{post}
  %fits = icmp ule {size} {length}, %output_cap
  br i1 %fits, label %copy_start, label %short_output
short_output:
  store {size} {length}, ptr %output_len, align 1
  ret i32 3
copy_start:
  br label %copy
copy:
  %copy_index = phi {size} [ 0, %copy_start ], [ %copy_next, %copy_byte ]
  %copy_more = icmp ult {size} %copy_index, {length}
  br i1 %copy_more, label %copy_byte, label %done
copy_byte:
  %copy_src = getelementptr i8, ptr {source}, {size} %copy_index
  %copy_value = load i8, ptr %copy_src, align 1
  %copy_dst = getelementptr i8, ptr %output, {size} %copy_index
  store i8 %copy_value, ptr %copy_dst, align 1
  %copy_next = add {size} %copy_index, 1
  br label %copy
done:
  store {size} {length}, ptr %output_len, align 1
  ret i32 0
}}
attributes #0 = {{ "no-builtins" }}
"#
    ))
}

fn nat2_affine_middle(size: &str, ca: u32, cb: u32, carry: u64) -> String {
    let alen = if ca == 0 { "0" } else { "%a_len" };
    let blen = if cb == 0 { "0" } else { "%b_len" };
    format!(
        r#"start:
  br label %loop
loop:
  %index = phi {size} [ 0, %start ], [ %next_index, %write ]
  %carry = phi i64 [ {carry}, %start ], [ %next_carry, %write ]
  %has_a = icmp ult {size} %index, {alen}
  %has_b = icmp ult {size} %index, {blen}
  %has_input = or i1 %has_a, %has_b
  %has_carry = icmp ne i64 %carry, 0
  %more = or i1 %has_input, %has_carry
  br i1 %more, label %need_space, label %complete
need_space:
  %space = icmp ult {size} %index, %scratch_cap
  br i1 %space, label %select_a, label %exhausted
exhausted:
  ret i32 2
select_a:
  br i1 %has_a, label %read_a, label %missing_a
read_a:
  %a_ptr = getelementptr i8, ptr %a, {size} %index
  %a_byte = load i8, ptr %a_ptr, align 1
  %a_digit = zext i8 %a_byte to i64
  %a_product = mul i64 %a_digit, {ca}
  br label %add_a
missing_a:
  br label %add_a
add_a:
  %from_a = phi i64 [ %a_product, %read_a ], [ 0, %missing_a ]
  br i1 %has_b, label %read_b, label %missing_b
read_b:
  %b_ptr = getelementptr i8, ptr %b, {size} %index
  %b_byte = load i8, ptr %b_ptr, align 1
  %b_digit = zext i8 %b_byte to i64
  %b_product = mul i64 %b_digit, {cb}
  br label %add_b
missing_b:
  br label %add_b
add_b:
  %from_b = phi i64 [ %b_product, %read_b ], [ 0, %missing_b ]
  %sum_ab = add i64 %from_a, %from_b
  %carry_byte = and i64 %carry, 255
  %sum = add i64 %sum_ab, %carry_byte
  %result_byte = trunc i64 %sum to i8
  %overflow = lshr i64 %sum, 8
  %carry_high = lshr i64 %carry, 8
  %next_carry = add i64 %carry_high, %overflow
  br label %write
write:
  %scratch_ptr = getelementptr i8, ptr %scratch, {size} %index
  store i8 %result_byte, ptr %scratch_ptr, align 1
  %next_index = add {size} %index, 1
  br label %loop
complete:"#
    )
}

fn nat2_product_middle(size: &str) -> String {
    // Each row writes its new high byte; later rows read only bytes already written.
    format!(
        r#"start:
  %a_empty = icmp eq {size} %a_len, 0
  %b_empty = icmp eq {size} %b_len, 0
  %zero = or i1 %a_empty, %b_empty
  br i1 %zero, label %zero_result, label %capacity
zero_result:
  br label %complete
capacity:
  %scratch_needed = add {size} %a_len, %b_len
  %wrapped = icmp ult {size} %scratch_needed, %a_len
  br i1 %wrapped, label %exhausted, label %check_capacity
check_capacity:
  %scratch_fits = icmp ule {size} %scratch_needed, %scratch_cap
  br i1 %scratch_fits, label %calculate, label %exhausted
exhausted:
  ret i32 2
calculate:
  br label %row
row:
  %i = phi {size} [ 0, %calculate ], [ %i_next, %row_next ]
  %row_more = icmp ult {size} %i, %a_len
  br i1 %row_more, label %column_start, label %finish_product
column_start:
  %a_ptr = getelementptr i8, ptr %a, {size} %i
  %a_byte = load i8, ptr %a_ptr, align 1
  %a_digit = zext i8 %a_byte to i32
  br label %column
column:
  %j = phi {size} [ 0, %column_start ], [ %j_next, %column_write ]
  %carry = phi i32 [ 0, %column_start ], [ %carry_next, %column_write ]
  %column_more = icmp ult {size} %j, %b_len
  br i1 %column_more, label %column_body, label %row_next
column_body:
  %at = add {size} %i, %j
  %scratch_ptr = getelementptr i8, ptr %scratch, {size} %at
  %b_ptr = getelementptr i8, ptr %b, {size} %j
  %b_byte = load i8, ptr %b_ptr, align 1
  %b_digit = zext i8 %b_byte to i32
  %first_row = icmp eq {size} %i, 0
  br i1 %first_row, label %old_zero, label %old_load
old_zero:
  br label %old_merge
old_load:
  %old_value = load i8, ptr %scratch_ptr, align 1
  br label %old_merge
old_merge:
  %old_byte = phi i8 [ 0, %old_zero ], [ %old_value, %old_load ]
  %old_digit = zext i8 %old_byte to i32
  %partial = mul i32 %a_digit, %b_digit
  %with_old = add i32 %partial, %old_digit
  %total = add i32 %with_old, %carry
  %low = trunc i32 %total to i8
  %carry_next = lshr i32 %total, 8
  br label %column_write
column_write:
  store i8 %low, ptr %scratch_ptr, align 1
  %j_next = add {size} %j, 1
  br label %column
row_next:
  %tail_at = add {size} %i, %b_len
  %tail_ptr = getelementptr i8, ptr %scratch, {size} %tail_at
  %tail_byte = trunc i32 %carry to i8
  store i8 %tail_byte, ptr %tail_ptr, align 1
  %i_next = add {size} %i, 1
  br label %row
finish_product:
  %last_at = sub {size} %scratch_needed, 1
  %last_ptr = getelementptr i8, ptr %scratch, {size} %last_at
  %last_byte = load i8, ptr %last_ptr, align 1
  %top_zero = icmp eq i8 %last_byte, 0
  %product_length = select i1 %top_zero, {size} %last_at, {size} %scratch_needed
  br label %complete
complete:
  %index = phi {size} [ 0, %zero_result ], [ %product_length, %finish_product ]"#
    )
}

// shortcut: composed Nat operations need a checked runtime expression plan, when more than one result must be staged.
fn nat2_subtraction_middle(size: &str, swapped: bool) -> String {
    let (left, right) = if swapped { ("b", "a") } else { ("a", "b") };
    format!(
        r#"start:
  %left_empty = icmp eq {size} %{left}_len, 0
  %right_longer = icmp ugt {size} %{right}_len, %{left}_len
  %zero = or i1 %left_empty, %right_longer
  br i1 %zero, label %zero_result, label %capacity
zero_result:
  br label %complete
capacity:
  %scratch_fits = icmp ule {size} %{left}_len, %scratch_cap
  br i1 %scratch_fits, label %calculate, label %exhausted
exhausted:
  ret i32 2
calculate:
  br label %loop
loop:
  %i = phi {size} [ 0, %calculate ], [ %next_i, %write ]
  %borrow = phi i32 [ 0, %calculate ], [ %next_borrow, %write ]
  %used = phi {size} [ 0, %calculate ], [ %next_used, %write ]
  %more = icmp ult {size} %i, %{left}_len
  br i1 %more, label %read_left, label %finish_subtraction
read_left:
  %left_ptr = getelementptr i8, ptr %{left}, {size} %i
  %left_byte = load i8, ptr %left_ptr, align 1
  %left_digit = zext i8 %left_byte to i32
  %has_right = icmp ult {size} %i, %{right}_len
  br i1 %has_right, label %read_right, label %missing_right
read_right:
  %right_ptr = getelementptr i8, ptr %{right}, {size} %i
  %right_byte = load i8, ptr %right_ptr, align 1
  %right_digit = zext i8 %right_byte to i32
  br label %subtract
missing_right:
  br label %subtract
subtract:
  %digit = phi i32 [ %right_digit, %read_right ], [ 0, %missing_right ]
  %difference = sub i32 %left_digit, %digit
  %with_borrow = sub i32 %difference, %borrow
  %negative = icmp slt i32 %with_borrow, 0
  %next_borrow = zext i1 %negative to i32
  %result_byte = trunc i32 %with_borrow to i8
  %nonzero = icmp ne i8 %result_byte, 0
  %next_i = add {size} %i, 1
  %next_used = select i1 %nonzero, {size} %next_i, {size} %used
  br label %write
write:
  %scratch_ptr = getelementptr i8, ptr %scratch, {size} %i
  store i8 %result_byte, ptr %scratch_ptr, align 1
  br label %loop
finish_subtraction:
  %underflow = icmp ne i32 %borrow, 0
  %subtraction_length = select i1 %underflow, {size} 0, {size} %used
  br label %complete
complete:
  %index = phi {size} [ 0, %zero_result ], [ %subtraction_length, %finish_subtraction ]"#
    )
}

// DECISION(2026-12-26): Apply fixed successors after a checked producer finishes. Why: subtraction underflow must be settled before adding to its result.
fn nat2_post_successors_middle(size: &str, carry: u64, cp: u32, ca: u32, cb: u32) -> String {
    // The producer byte is read before this pass replaces it in scratch.
    let alen = if ca == 0 { "0" } else { "%a_len" };
    let blen = if cb == 0 { "0" } else { "%b_len" };
    format!(
        r#"  br label %post_loop
post_loop:
  %post_i = phi {size} [ 0, %complete ], [ %post_next_i, %post_write ]
  %post_carry = phi i64 [ {carry}, %complete ], [ %post_next_carry, %post_write ]
  %post_has_input = icmp ult {size} %post_i, %index
  %post_has_a = icmp ult {size} %post_i, {alen}
  %post_has_b = icmp ult {size} %post_i, {blen}
  %post_has_carry = icmp ne i64 %post_carry, 0
  %post_more_input = or i1 %post_has_input, %post_has_a
  %post_more_b = or i1 %post_more_input, %post_has_b
  %post_more = or i1 %post_more_b, %post_has_carry
  br i1 %post_more, label %post_need_space, label %post_complete
post_need_space:
  %post_space = icmp ult {size} %post_i, %scratch_cap
  br i1 %post_space, label %post_select, label %exhausted
post_select:
  br i1 %post_has_input, label %post_read, label %post_missing
post_read:
  %post_ptr = getelementptr i8, ptr %scratch, {size} %post_i
  %post_byte = load i8, ptr %post_ptr, align 1
  %post_digit = zext i8 %post_byte to i64
  br label %post_add
post_missing:
  br label %post_add
post_add:
  %post_from_input = phi i64 [ %post_digit, %post_read ], [ 0, %post_missing ]
  %post_product = mul i64 %post_from_input, {cp}
  br i1 %post_has_a, label %post_read_a, label %post_missing_a
post_read_a:
  %post_a_ptr = getelementptr i8, ptr %a, {size} %post_i
  %post_a_byte = load i8, ptr %post_a_ptr, align 1
  %post_a_digit = zext i8 %post_a_byte to i64
  %post_a_product = mul i64 %post_a_digit, {ca}
  br label %post_add_a
post_missing_a:
  br label %post_add_a
post_add_a:
  %post_from_a = phi i64 [ %post_a_product, %post_read_a ], [ 0, %post_missing_a ]
  %post_sum_a = add i64 %post_product, %post_from_a
  br i1 %post_has_b, label %post_read_b, label %post_missing_b
post_read_b:
  %post_b_ptr = getelementptr i8, ptr %b, {size} %post_i
  %post_b_byte = load i8, ptr %post_b_ptr, align 1
  %post_b_digit = zext i8 %post_b_byte to i64
  %post_b_product = mul i64 %post_b_digit, {cb}
  br label %post_add_b
post_missing_b:
  br label %post_add_b
post_add_b:
  %post_from_b = phi i64 [ %post_b_product, %post_read_b ], [ 0, %post_missing_b ]
  %post_sum_ab = add i64 %post_sum_a, %post_from_b
  %post_carry_byte = and i64 %post_carry, 255
  %post_sum = add i64 %post_sum_ab, %post_carry_byte
  %post_result = trunc i64 %post_sum to i8
  %post_overflow = lshr i64 %post_sum, 8
  %post_high = lshr i64 %post_carry, 8
  %post_next_carry = add i64 %post_high, %post_overflow
  br label %post_write
post_write:
  %post_dst = getelementptr i8, ptr %scratch, {size} %post_i
  store i8 %post_result, ptr %post_dst, align 1
  %post_next_i = add {size} %post_i, 1
  br label %post_loop
post_complete:"#
    )
}
