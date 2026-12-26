// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A checked affine or constant Nat expression over a caller-supplied Nat.
use super::*;

fn add_work(work: &mut BTreeMap<Id, u64>, id: Id, count: u64) -> Result<()> {
    let entry = work.entry(id).or_default();
    *entry = entry
        .checked_add(count)
        .ok_or_else(|| Diagnostic::unsupported("buffered Nat affine multiplicity exceeds U64"))?;
    Ok(())
}

fn affine(k: &mut Kernel, value: Id, input: Id) -> Result<Option<(u32, u64)>> {
    let mut work = BTreeMap::from([(value, 1)]);
    let (mut coefficient, mut offset) = (0u64, 0u64);
    // DECISION(2026-12-26): Visit affine terms by descending arena ID. Why: parents precede shared children, so each term is expanded once. Rejected: recursive traversal (deep compositions could exhaust the host stack).
    while let Some((id, count)) = work.pop_last() {
        k.spend(1)?;
        if id == input {
            coefficient = coefficient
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
            return Ok(None);
        }
    }
    let coefficient = u32::try_from(coefficient)
        .map_err(|_| Diagnostic::unsupported("buffered Nat coefficient exceeds U32"))?;
    Ok(Some((coefficient, offset)))
}

pub(crate) fn nat_ir(unit: &Checked, name: &str, target: Target) -> Result<String> {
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
    let (base, successors) = k.open_successors(value);
    let (input_end, source, carry, stride, constant) = if let Node::Natural(seed) = k.get(base) {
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
                .map_err(|_| Diagnostic::unsupported("buffered Nat seed exceeds U64"))?,
            1,
            (!bytes.is_empty()).then_some(bytes),
        )
    } else if let Some((stride, carry)) = affine(&mut k, value, input)? {
        (
            if stride == 0 { "0" } else { "%input_len" }.into(),
            "%input".into(),
            carry,
            stride,
            None,
        )
    } else {
        return Err(Diagnostic::unsupported(
            "a buffered Nat export currently supports only a constant or affine composition of fixed successor folds over its input",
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
    ir.push_str("  %last = load i8, ptr %last_ptr, align 1\n  %bad = icmp eq i8 %last, 0\n  br i1 %bad, label %invalid, label %start\ninvalid:\n  ret i32 1\nstart:\n  br label %loop\nloop:\n");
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
    ir.push_str("  %has_carry = icmp ne i64 %carry, 0\n  %more = or i1 %has_input, %has_carry\n  br i1 %more, label %need_space, label %complete\nneed_space:\n");
    writeln!(ir, "  %space = icmp ult {size} %index, %scratch_cap").unwrap();
    ir.push_str("  br i1 %space, label %select_byte, label %exhausted\nexhausted:\n  ret i32 2\nselect_byte:\n  br i1 %has_input, label %read, label %missing\nread:\n");
    writeln!(
        ir,
        "  %input_ptr = getelementptr i8, ptr {source}, {size} %index"
    )
    .unwrap();
    ir.push_str(
        "  %input_byte = load i8, ptr %input_ptr, align 1\n  %digit = zext i8 %input_byte to i64\n",
    );
    writeln!(ir, "  %product = mul i64 %digit, {stride}").unwrap();
    ir.push_str("  br label %add_byte\nmissing:\n  br label %add_byte\nadd_byte:\n  %from_input = phi i64 [ %product, %read ], [ 0, %missing ]\n  %carry_byte = and i64 %carry, 255\n  %sum = add i64 %from_input, %carry_byte\n  %result_byte = trunc i64 %sum to i8\n  %overflow = lshr i64 %sum, 8\n  %carry_high = lshr i64 %carry, 8\n  %next_carry = add i64 %carry_high, %overflow\n  br label %write\nwrite:\n");
    writeln!(
        ir,
        "  %scratch_ptr = getelementptr i8, ptr %scratch, {size} %index"
    )
    .unwrap();
    ir.push_str("  store i8 %result_byte, ptr %scratch_ptr, align 1\n");
    writeln!(ir, "  %next_index = add {size} %index, 1").unwrap();
    ir.push_str("  br label %loop\ncomplete:\n");
    writeln!(ir, "  %fits = icmp ule {size} %index, %output_cap").unwrap();
    ir.push_str("  br i1 %fits, label %copy_start, label %short_output\nshort_output:\n");
    writeln!(ir, "  store {size} %index, ptr %output_len, align 1").unwrap();
    ir.push_str("  ret i32 3\ncopy_start:\n  br label %copy\ncopy:\n");
    writeln!(
        ir,
        "  %copy_index = phi {size} [ 0, %copy_start ], [ %copy_next, %copy_byte ]"
    )
    .unwrap();
    writeln!(ir, "  %copy_more = icmp ult {size} %copy_index, %index").unwrap();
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
    writeln!(ir, "  store {size} %index, ptr %output_len, align 1").unwrap();
    ir.push_str("  ret i32 0\n}\nattributes #0 = { \"no-builtins\" }\n");
    Ok(ir)
}
