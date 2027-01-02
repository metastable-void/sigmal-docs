// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A small explicit evaluator for the checked List U8 term graph.
use super::*;

const TERM_CHUNK_SIZE: usize = 64;

pub(crate) fn program_ir(
    unit: &Checked,
    name: &str,
    arity: usize,
    target: Target,
) -> Result<String> {
    program_ir_prepared(Program::build_with_words(unit, arity)?, name, arity, target)
}

pub(crate) fn nat_program_ir(
    unit: &Checked,
    name: &str,
    arity: usize,
    target: Target,
) -> Result<String> {
    program_ir_prepared(Program::build_nat(unit, arity)?, name, 0, target)
}

pub(crate) fn int_program_ir(
    unit: &Checked,
    name: &str,
    arity: usize,
    target: Target,
) -> Result<String> {
    program_ir_prepared(Program::build_int(unit, arity)?, name, 0, target)
}

pub(crate) fn retained_program_ir(unit: &Checked, name: &str, target: Target) -> Result<String> {
    program_ir_prepared(Program::build_retained(unit)?, name, 0, target)
}

fn program_ir_prepared(
    mut program: Program,
    name: &str,
    arity: usize,
    target: Target,
) -> Result<String> {
    // DECISION(2026-12-27): Keep heap cells and continuation frames in caller scratch. Why: recursive checked programs can exhaust a declared buffer without consuming an unbounded target stack. Rejected: recursive LLVM calls (stack exhaustion has no entry status).
    let size = count_type(target);
    let nat_input = program.list_cons.is_none();
    let int_input = matches!(program.output, Output::Int(..));
    let mut params = String::new();
    // DECISION(2026-12-29): Place a second numeric input before the output as in the buffered arithmetic ABI. Why: callers can keep the input layout when selecting a VM export.
    if program.second_input.is_some() {
        write!(params, ", ptr %second, {size} %second_len").unwrap();
    }
    for i in 0..arity {
        write!(params, ", i32 %arg{i}").unwrap();
    }
    let resume_param = if program.retained.is_some() {
        "i32 %resume_mode, "
    } else {
        ""
    };
    let mut ir = format!(
        "define i32 @{name}({resume_param}ptr %input, {size} %input_len{params}, ptr %output, {size} %output_cap, ptr %output_len, ptr %scratch, {size} %scratch_words) #0 {{\nentry:\n"
    );
    if int_input {
        writeln!(ir, "  %int_nonempty = icmp ne {size} %input_len, 0\n  br i1 %int_nonempty, label %int_check, label %noncanonical\nint_check:\n  %int_input_tag = load i8, ptr %input, align 1\n  %int_tag_valid = icmp ult i8 %int_input_tag, 2\n  br i1 %int_tag_valid, label %int_valid, label %noncanonical\nint_valid:\n  %input_payload_len = sub {size} %input_len, 1\n  %input_payload = getelementptr i8, ptr %input, i64 1").unwrap();
        if program.second_input.is_some() {
            writeln!(ir, "  %int_second_nonempty = icmp ne {size} %second_len, 0\n  br i1 %int_second_nonempty, label %int_second_check, label %noncanonical\nint_second_check:\n  %int_second_tag = load i8, ptr %second, align 1\n  %int_second_tag_valid = icmp ult i8 %int_second_tag, 2\n  br i1 %int_second_tag_valid, label %int_second_valid, label %noncanonical\nint_second_valid:\n  %second_payload_len = sub {size} %second_len, 1\n  %second_payload = getelementptr i8, ptr %second, i64 1").unwrap();
        }
    }
    let input_len = if int_input {
        "%input_payload_len"
    } else {
        "%input_len"
    };
    let input_ptr = if int_input {
        "%input_payload"
    } else {
        "%input"
    };
    let second_len = if int_input {
        "%second_payload_len"
    } else {
        "%second_len"
    };
    let second_ptr = if int_input {
        "%second_payload"
    } else {
        "%second"
    };
    if nat_input {
        writeln!(ir, "  %input_nonempty = icmp ne {size} {input_len}, 0\n  br i1 %input_nonempty, label %input_check, label %input_valid\ninput_check:\n  %input_last_index = sub {size} {input_len}, 1\n  %input_last_ptr = getelementptr i8, ptr {input_ptr}, {size} %input_last_index\n  %input_last = load i8, ptr %input_last_ptr, align 1\n  %input_bad = icmp eq i8 %input_last, 0\n  br i1 %input_bad, label %noncanonical, label %input_valid\ninput_valid:").unwrap();
        if program.second_input.is_some() {
            writeln!(ir, "  %second_nonempty = icmp ne {size} {second_len}, 0\n  br i1 %second_nonempty, label %second_check, label %second_valid\nsecond_check:\n  %second_last_index = sub {size} {second_len}, 1\n  %second_last_ptr = getelementptr i8, ptr {second_ptr}, {size} %second_last_index\n  %second_last = load i8, ptr %second_last_ptr, align 1\n  %second_bad = icmp eq i8 %second_last, 0\n  br i1 %second_bad, label %noncanonical, label %second_valid\nsecond_valid:").unwrap();
        }
    }
    if size == "i32" {
        writeln!(ir, "  %input_size = zext i32 {input_len} to i64\n  %output_size = zext i32 %output_cap to i64\n  %scratch_size = zext i32 %scratch_words to i64").unwrap();
        if program.second_input.is_some() {
            writeln!(ir, "  %second_size = zext i32 {second_len} to i64").unwrap();
        }
    } else {
        writeln!(ir, "  %input_size = add i64 {input_len}, 0\n  %output_size = add i64 %output_cap, 0\n  %scratch_size = add i64 %scratch_words, 0").unwrap();
        if program.second_input.is_some() {
            writeln!(ir, "  %second_size = add i64 {second_len}, 0").unwrap();
        }
    }
    if size == "i32" {
        ir.push_str("  %wasm_scratch_start = ptrtoint ptr %scratch to i64\n  %wasm_scratch_span = shl i64 %scratch_size, 3\n  %wasm_scratch_end = add i64 %wasm_scratch_start, %wasm_scratch_span\n  %wasm_scratch_fits = icmp ule i64 %wasm_scratch_end, 4294967296\n  br i1 %wasm_scratch_fits, label %wasm_scratch_ready, label %exhausted\nwasm_scratch_ready:\n");
    }
    // A bare Wasm caller can place a writable range over a literal data segment.
    for (&id, expr) in &program.terms {
        if let Some(bytes) = expr.literal_bytes()
            && !bytes.is_empty()
        {
            writeln!(ir, "  %literal{id}_start = ptrtoint ptr @sigmal.program.literal{id} to i64\n  %literal{id}_end = add i64 %literal{id}_start, {}", bytes.len()).unwrap();
            for (range, pointer, count, scale) in [
                ("scratch", "%scratch", "%scratch_size", true),
                ("output", "%output", "%output_size", false),
                (
                    "length",
                    "%output_len",
                    if size == "i32" { "4" } else { "8" },
                    false,
                ),
            ] {
                let (op, operand) = if scale { ("shl", 3) } else { ("add", 0) };
                writeln!(ir, "  %literal{id}_{range}_start = ptrtoint ptr {pointer} to i64\n  %literal{id}_{range}_span = {op} i64 {count}, {operand}\n  %literal{id}_{range}_end = add i64 %literal{id}_{range}_start, %literal{id}_{range}_span\n  %literal{id}_{range}_before = icmp ult i64 %literal{id}_{range}_start, %literal{id}_end\n  %literal{id}_{range}_after = icmp ult i64 %literal{id}_start, %literal{id}_{range}_end\n  %literal{id}_{range}_nonempty = icmp ne i64 %literal{id}_{range}_span, 0\n  %literal{id}_{range}_both = and i1 %literal{id}_{range}_before, %literal{id}_{range}_after\n  %literal{id}_{range}_overlap = and i1 %literal{id}_{range}_nonempty, %literal{id}_{range}_both\n  br i1 %literal{id}_{range}_overlap, label %exhausted, label %literal{id}_{range}_ready\nliteral{id}_{range}_ready:").unwrap();
            }
        }
    }
    let memo = !program.memo.is_empty();
    let header = if program.retained.is_some() {
        8
    } else if memo {
        6
    } else {
        5
    };
    ir.push_str(
        r"  %heap_slot = getelementptr i64, ptr %scratch, i64 0
  %sp_slot = getelementptr i64, ptr %scratch, i64 1
  %pc_slot = getelementptr i64, ptr %scratch, i64 2
  %env_slot = getelementptr i64, ptr %scratch, i64 3
  %value_slot = getelementptr i64, ptr %scratch, i64 4
",
    );
    if memo {
        let slot = if program.retained.is_some() { 7 } else { 5 };
        writeln!(
            ir,
            "  %memo_head_slot = getelementptr i64, ptr %scratch, i64 {slot}"
        )
        .unwrap();
    }
    if program.retained.is_some() {
        ir.push_str("  %committed_heap_slot = getelementptr i64, ptr %scratch, i64 5\n  %state_slot = getelementptr i64, ptr %scratch, i64 6\n");
    }
    let start = if program.retained.is_some() {
        "retained_start"
    } else {
        "decode_start"
    };
    writeln!(ir, "  %enough = icmp uge i64 %scratch_size, {header}\n  br i1 %enough, label %{start}, label %exhausted\n").unwrap();
    if program.retained.is_some() {
        ir.push_str("retained_start:\n  %resume_flag = icmp ne i32 %resume_mode, 0\n  br i1 %resume_flag, label %retained_resume, label %retained_reset\nretained_resume:\n  %committed_heap = load i64, ptr %committed_heap_slot, align 1\n  %committed_low = icmp uge i64 %committed_heap, 8\n  %committed_high = icmp ule i64 %committed_heap, %scratch_size\n  %committed_valid = and i1 %committed_low, %committed_high\n  br i1 %committed_valid, label %retained_ready, label %exhausted\nretained_ready:\n  store i64 %committed_heap, ptr %heap_slot, align 1\n  br label %decode_start\nretained_reset:\n  store i64 8, ptr %heap_slot, align 1\n  store i64 0, ptr %committed_heap_slot, align 1\n  store i64 0, ptr %state_slot, align 1\n  br label %decode_start\ndecode_start:\n");
    } else {
        writeln!(
            ir,
            "decode_start:\n  store i64 {header}, ptr %heap_slot, align 1"
        )
        .unwrap();
    }
    if memo {
        ir.push_str("  store i64 0, ptr %memo_head_slot, align 1\n");
    }
    if nat_input {
        let next = if program.second_input.is_some() {
            "decode_second"
        } else {
            "decode_done"
        };
        write!(ir, "  store i64 %scratch_size, ptr %sp_slot, align 1\n  %nat_input = call i64 @sigmal.program.nat.bytes(ptr %scratch, ptr {input_ptr}, i64 %input_size)\n  %nat_input_nonzero = icmp ne i64 %nat_input, 0\n  %nat_input_empty = icmp eq i64 %input_size, 0\n  %nat_input_ok = or i1 %nat_input_nonzero, %nat_input_empty\n  br i1 %nat_input_ok, label %{next}, label %exhausted\n").unwrap();
        if program.second_input.is_some() {
            writeln!(ir, "decode_second:\n  %nat_second = call i64 @sigmal.program.nat.bytes(ptr %scratch, ptr {second_ptr}, i64 %second_size)\n  %nat_second_nonzero = icmp ne i64 %nat_second, 0\n  %nat_second_empty = icmp eq i64 %second_size, 0\n  %nat_second_ok = or i1 %nat_second_nonzero, %nat_second_empty\n  br i1 %nat_second_ok, label %decode_done, label %exhausted").unwrap();
        }
        ir.push_str("decode_done:\n");
        if let Output::Int(nonnegative, negative) = program.output {
            writeln!(ir, "  %int_is_negative = icmp eq i8 %int_input_tag, 1\n  %int_constructor = select i1 %int_is_negative, i64 {negative}, i64 {nonnegative}\n  %int_input = call i64 @sigmal.program.cons(ptr %scratch, i64 %nat_input, i64 0, i64 %int_constructor)\n  %int_input_ok = icmp ne i64 %int_input, 0\n  br i1 %int_input_ok, label %int_input_ready, label %exhausted\nint_input_ready:").unwrap();
            if program.second_input.is_some() {
                writeln!(ir, "  %int_second_is_negative = icmp eq i8 %int_second_tag, 1\n  %int_second_constructor = select i1 %int_second_is_negative, i64 {negative}, i64 {nonnegative}\n  %int_second = call i64 @sigmal.program.cons(ptr %scratch, i64 %nat_second, i64 0, i64 %int_second_constructor)\n  %int_second_ok = icmp ne i64 %int_second, 0\n  br i1 %int_second_ok, label %int_second_ready, label %exhausted\nint_second_ready:").unwrap();
            }
        }
    } else {
        ir.push_str(
            r"  store i64 %scratch_size, ptr %sp_slot, align 1
  br label %decode
decode:
  %di = phi i64 [ %input_size, %decode_start ], [ %di_next, %decode_more ]
  %dt = phi i64 [ 0, %decode_start ], [ %node, %decode_more ]
  %done = icmp eq i64 %di, 0
  br i1 %done, label %decode_done, label %decode_more
decode_more:
  %di_next = sub i64 %di, 1
  %input_ptr = getelementptr i8, ptr %input, i64 %di_next
  %byte = load i8, ptr %input_ptr, align 1
  %wide_byte = zext i8 %byte to i64
  %node = call i64 @sigmal.program.cons(ptr %scratch, i64 %wide_byte, i64 %dt, i64 PROGRAM_CONS_TAG)
  %decoded = icmp ne i64 %node, 0
  br i1 %decoded, label %decode, label %exhausted
decode_done:
"
            .replace("PROGRAM_CONS_TAG", &program.list_cons.unwrap().to_string())
            .as_str(),
        );
    }
    writeln!(
        ir,
        "  %input_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {}, i64 {}, i64 0)",
        program.input,
        if int_input {
            "%int_input"
        } else if nat_input {
            "%nat_input"
        } else {
            "%dt"
        },
    )
    .unwrap();
    let mut env = String::from("%input_env");
    if let Some(retained) = &program.retained {
        writeln!(ir, "  %retained_state_input = load i64, ptr %state_slot, align 1\n  %state_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {}, i64 %retained_state_input, i64 %input_env)", retained.state_input).unwrap();
        env = String::from("%state_env");
    }
    if let Some(second) = program.second_input {
        let value = if int_input {
            "%int_second"
        } else {
            "%nat_second"
        };
        writeln!(ir, "  %input_bound = icmp ne i64 %input_env, 0\n  br i1 %input_bound, label %second_bind, label %exhausted\nsecond_bind:\n  %second_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {second}, i64 {value}, i64 %input_env)").unwrap();
        env = String::from("%second_env");
    }
    for (i, &word) in program.word_inputs.iter().enumerate() {
        writeln!(ir, "  %arg{i}_bound = icmp ne i64 {env}, 0\n  br i1 %arg{i}_bound, label %arg{i}_start, label %exhausted\narg{i}_start:\n  %arg{i}_wide = zext i32 %arg{i} to i64\n  %arg{i}_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {word}, i64 %arg{i}_wide, i64 {env})").unwrap();
        env = format!("%arg{i}_env");
    }
    let root = if let Some(retained) = &program.retained {
        writeln!(
            ir,
            "  %run_root = select i1 %resume_flag, i64 {}, i64 {}",
            retained.resume_root, program.root
        )
        .unwrap();
        "%run_root".to_string()
    } else {
        program.root.to_string()
    };
    writeln!(
        ir,
        "  %bound = icmp ne i64 {env}, 0\n  br i1 %bound, label %run_start, label %exhausted\nrun_start:\n  store i64 {}, ptr %pc_slot, align 1\n  store i64 {env}, ptr %env_slot, align 1\n  br label %dispatch\ndispatch:\n  %pc = load i64, ptr %pc_slot, align 1",
        root
    )
    .unwrap();
    if memo {
        ir.push_str("  switch i64 %pc, label %term_dispatch [\n");
        for id in program.memo.keys() {
            writeln!(ir, "    i64 {id}, label %memo_probe").unwrap();
        }
        ir.push_str("  ]\nterm_dispatch:\n");
    }
    ir.push_str("  switch i64 %pc, label %invalid [\n");
    for (index, id) in program.terms.keys().enumerate() {
        writeln!(
            ir,
            "    i64 {id}, label %term_chunk{}",
            index / TERM_CHUNK_SIZE
        )
        .unwrap();
    }
    ir.push_str("  ]\n");
    for chunk in 0..program.terms.len().div_ceil(TERM_CHUNK_SIZE) {
        writeln!(ir, "term_chunk{chunk}:\n  %term_chunk{chunk}_result = call i32 @sigmal.program.terms{chunk}(ptr %scratch, i64 %pc)\n  switch i32 %term_chunk{chunk}_result, label %invalid [\n    i32 0, label %resume\n    i32 1, label %dispatch\n    i32 2, label %exhausted\n  ]").unwrap();
    }
    program.kernel.spend(ir.len())?;
    let mut charged = ir.len();
    if memo {
        emit_memo_probe(&mut ir);
    }
    emit_resume(&mut ir, &program);
    emit_cases(&mut ir, &program);
    if let Some(retained) = &program.retained {
        writeln!(ir, "retained_unpack:\n  %frame_ref = load i64, ptr %value_slot, align 1\n  %retained_state = call i64 @sigmal.program.lookup(ptr %scratch, i64 %frame_ref, i64 {})\n  %frame_output = call i64 @sigmal.program.lookup(ptr %scratch, i64 %frame_ref, i64 {})\n  store i64 %frame_output, ptr %value_slot, align 1\n  br label %output_count_start", retained.state_key, retained.output_key).unwrap();
    }
    match program.output {
        Output::Nat => emit_nat_output(&mut ir, size, "output_count_start", None),
        Output::Int(nonnegative, negative) => emit_nat_output(
            &mut ir,
            size,
            "output_count_start",
            Some((nonnegative, negative)),
        ),
        Output::List => emit_output(&mut ir, size, None, "output_count_start", "0", None),
        Output::Result(ok, err) => emit_output(
            &mut ir,
            size,
            Some((ok, err)),
            "output_count_start",
            "0",
            program
                .retained
                .as_ref()
                .map(|retained| retained.layouts.is_some()),
        ),
        Output::ResultNatList(ok, err) => {
            emit_mixed_result_dispatch(&mut ir, ok, err);
            emit_nat_output(&mut ir, size, "nat_output_start", None);
            emit_output(&mut ir, size, None, "list_output_start", "4", None);
        }
    }
    if nat_input {
        ir.push_str("noncanonical:\n  ret i32 1\n");
    }
    ir.push_str("exhausted:\n  ret i32 2\ninvalid:\n  call void @llvm.trap()\n  unreachable\n}\n");
    // DECISION(2026-12-29): Compile term blocks in bounded noinline functions. Why: Wasm code generation of one composed VM function did not finish within the build limit. Rejected: lowering optimization alone (the combined Wasm object still stalled).
    let mut next = program.terms.keys().next_back().copied().unwrap_or(0) + 1;
    let ids: Vec<_> = program.terms.keys().copied().collect();
    for (chunk, group) in ids.chunks(TERM_CHUNK_SIZE).enumerate() {
        writeln!(ir, "define internal i32 @sigmal.program.terms{chunk}(ptr %scratch, i64 %pc) #1 {{\nentry:\n  %pc_slot = getelementptr i64, ptr %scratch, i64 2\n  %env_slot = getelementptr i64, ptr %scratch, i64 3\n  %value_slot = getelementptr i64, ptr %scratch, i64 4\n  switch i64 %pc, label %invalid [").unwrap();
        for id in group {
            writeln!(ir, "    i64 {id}, label %term{id}").unwrap();
        }
        ir.push_str("  ]\n");
        for id in group {
            emit_term(
                &mut ir,
                *id,
                &program.terms[id],
                &mut program.kernel,
                &mut next,
            )?;
            program.kernel.spend(ir.len() - charged)?;
            charged = ir.len();
        }
        ir.push_str("resume:\n  ret i32 0\ndispatch:\n  ret i32 1\nexhausted:\n  ret i32 2\ninvalid:\n  call void @llvm.trap()\n  unreachable\n}\n");
    }
    emit_helpers(&mut ir, &program.memo, program.retained.is_some());
    if let Some(layouts) = program.retained.as_ref().and_then(|r| r.layouts.as_ref()) {
        retained_layout::emit_compactor(&mut ir, layouts);
    }
    if nat_input
        || matches!(
            program.output,
            Output::Nat | Output::Int(..) | Output::ResultNatList(_, _)
        )
        || program.terms.values().any(|expr| {
            matches!(
                expr,
                Expr::ClosedNat(_)
                    | Expr::NatAdd { .. }
                    | Expr::NatSum { .. }
                    | Expr::ClosedBytes { .. }
                    | Expr::WordNat { .. }
                    | Expr::Case { nat: Some(_), .. }
            )
        })
    {
        emit_nat_helper(&mut ir);
    }
    if program
        .terms
        .values()
        .any(|expr| matches!(expr, Expr::ClosedBytes { .. }))
    {
        emit_bytes_helper(&mut ir);
    }
    if program
        .terms
        .values()
        .any(|expr| matches!(expr, Expr::ClosedWords { .. }))
    {
        emit_words_helper(&mut ir);
    }
    for (&id, expr) in &program.terms {
        if let Some(bytes) = expr.literal_bytes() {
            write!(
                ir,
                "@sigmal.program.literal{id} = private constant [{} x i8] [",
                bytes.len()
            )
            .unwrap();
            for (index, byte) in bytes.iter().enumerate() {
                // DECISION(2026-12-29): Charge literal IR every 4096 bytes. Why: a rejected asset must not allocate its full IR first. Rejected: charging only after emission (it can exhaust host memory).
                if index % 4096 == 0 {
                    program.kernel.spend(ir.len() - charged)?;
                    charged = ir.len();
                }
                if index != 0 {
                    ir.push_str(", ");
                }
                write!(ir, "i8 {byte}").unwrap();
            }
            ir.push_str("]\n");
        }
    }
    ir.push_str("declare void @llvm.trap()\nattributes #0 = { \"no-builtins\" }\nattributes #1 = { noinline \"no-builtins\" }\n");
    program.kernel.spend(ir.len() - charged)?;
    Ok(ir)
}

fn emit_term(ir: &mut String, id: Id, expr: &Expr, k: &mut Kernel, next: &mut usize) -> Result<()> {
    writeln!(ir, "term{id}:").unwrap();
    match *expr {
        Expr::Var(var) => {
            writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1\n  %v{id} = call i64 @sigmal.program.lookup(ptr %scratch, i64 %env{id}, i64 {var})\n  store i64 %v{id}, ptr %value_slot, align 1\n  br label %resume").unwrap();
        }
        Expr::Word(bits) => {
            writeln!(
                ir,
                "  store i64 {bits}, ptr %value_slot, align 1\n  br label %resume"
            )
            .unwrap();
        }
        Expr::ClosedNat(ref bytes) => {
            writeln!(ir, "  %nat{id} = call i64 @sigmal.program.nat.bytes(ptr %scratch, ptr @sigmal.program.literal{id}, i64 {})\n  %nat{id}_ok = icmp ne i64 %nat{id}, 0\n  br i1 %nat{id}_ok, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %nat{id}, ptr %value_slot, align 1\n  br label %resume", bytes.len()).unwrap();
        }
        Expr::NatAdd { base, count } => emit_push(ir, id, 8, count, "0", base, 4),
        Expr::NatSum { subject, .. } => emit_push(ir, id, 3, id, "0", subject, 4),
        Expr::ClosedBytes {
            ref bytes,
            first,
            next,
            cons,
            wrap,
            octets,
        } => {
            writeln!(ir, "  %bytes{id} = call i64 @sigmal.program.bytes(ptr %scratch, ptr @sigmal.program.literal{id}, i64 {}, i64 {first}, i64 {next}, i64 {cons}, i64 {wrap}, i64 {octets})\n  %bytes{id}_ok = icmp ne i64 %bytes{id}, 0\n  br i1 %bytes{id}_ok, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %bytes{id}, ptr %value_slot, align 1\n  br label %resume", bytes.len()).unwrap();
        }
        Expr::ClosedWords { ref bytes, cons } => {
            writeln!(ir, "  %words{id} = call i64 @sigmal.program.words(ptr %scratch, ptr @sigmal.program.literal{id}, i64 {}, i64 {cons})\n  %words{id}_ok = icmp ne i64 %words{id}, 0\n  br i1 %words{id}_ok, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %words{id}, ptr %value_slot, align 1\n  br label %resume", bytes.len()).unwrap();
        }
        Expr::WordNat { var } => {
            writeln!(ir, "  %word{id}_env = load i64, ptr %env_slot, align 1\n  %word{id} = call i64 @sigmal.program.lookup(ptr %scratch, i64 %word{id}_env, i64 {var})\n  %word{id}_nat = call i64 @sigmal.program.nat.word(ptr %scratch, i64 %word{id})\n  %word{id}_zero = icmp eq i64 %word{id}, 0\n  %word{id}_ok = icmp ne i64 %word{id}_nat, 0\n  %word{id}_ready = or i1 %word{id}_zero, %word{id}_ok\n  br i1 %word{id}_ready, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %word{id}_nat, ptr %value_slot, align 1\n  br label %resume").unwrap();
        }
        Expr::Scalar {
            term,
            ty,
            ref inputs,
        } => {
            let mut scalar_inputs = Inputs::new();
            for &(var, input_ty) in inputs {
                let wide = format!("%scalar{id}_wide{var}");
                let value = format!("%scalar{id}_input{var}");
                writeln!(ir, "  %scalar{id}_env{var} = load i64, ptr %env_slot, align 1\n  {wide} = call i64 @sigmal.program.lookup(ptr %scratch, i64 %scalar{id}_env{var}, i64 {var})").unwrap();
                let width = scalar_width(input_ty);
                if width != "i64" {
                    writeln!(ir, "  {value} = trunc i64 {wide} to {width}").unwrap();
                }
                scalar_inputs.insert(var, (input_ty, if width == "i64" { wide } else { value }));
            }
            let value = emit_value(k, term, ty, &scalar_inputs, next, ir)?;
            let width = scalar_width(ty);
            if width == "i64" {
                writeln!(ir, "  store i64 {value}, ptr %value_slot, align 1").unwrap();
            } else {
                writeln!(ir, "  %scalar{id}_result = zext {width} {value} to i64\n  store i64 %scalar{id}_result, ptr %value_slot, align 1").unwrap();
            }
            ir.push_str("  br label %resume\n");
        }
        Expr::Construct {
            ref fields,
            nullary,
            ..
        } => {
            if let Some(rank) = nullary {
                writeln!(
                    ir,
                    "  store i64 -{rank}, ptr %value_slot, align 1\n  br label %resume"
                )
                .unwrap();
            } else {
                emit_push(
                    ir,
                    id,
                    5,
                    id * 64,
                    "0",
                    fields[0],
                    fields.len().saturating_add(2).max(4),
                );
            }
        }
        Expr::Lam(var, body) => {
            writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1\n  %v{id} = call i64 @sigmal.program.closure(ptr %scratch, i64 {var}, i64 {body}, i64 %env{id})\n  %ok{id} = icmp ne i64 %v{id}, 0\n  br i1 %ok{id}, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %v{id}, ptr %value_slot, align 1\n  br label %resume").unwrap();
        }
        Expr::App(function, arg) => emit_push(ir, id, 1, arg, "0", function, 4),
        Expr::Project(record, key) => emit_push(ir, id, 6, key, "0", record, 4),
        Expr::Case { subject, .. } | Expr::BoolCase { subject, .. } => {
            emit_push(ir, id, 3, id, "0", subject, 4)
        }
        Expr::Recur {
            subject,
            case,
            depth,
        } => {
            // The closure adds one binding per argument over its captured field.
            // Re-enter the case with the environment from before that field was bound.
            writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1").unwrap();
            let mut parent = format!("%env{id}");
            for step in 0..=depth {
                writeln!(ir, "  %recur{id}_index{step} = add i64 {parent}, 1\n  %recur{id}_ptr{step} = getelementptr i64, ptr %scratch, i64 %recur{id}_index{step}\n  %recur{id}_parent{step} = load i64, ptr %recur{id}_ptr{step}, align 1").unwrap();
                parent = format!("%recur{id}_parent{step}");
            }
            writeln!(ir, "  %recur{id}_pushed = call i1 @sigmal.program.push(ptr %scratch, i64 3, i64 {case}, i64 0, i64 {parent}, i64 4)\n  br i1 %recur{id}_pushed, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 {subject}, ptr %pc_slot, align 1\n  br label %dispatch").unwrap();
        }
    }
    Ok(())
}

fn emit_push(ir: &mut String, id: Id, tag: u8, a: Id, b: &str, next: Id, words: usize) {
    writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1\n  %pushed{id} = call i1 @sigmal.program.push(ptr %scratch, i64 {tag}, i64 {a}, i64 {b}, i64 %env{id}, i64 {words})\n  br i1 %pushed{id}, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 {next}, ptr %pc_slot, align 1\n  br label %dispatch").unwrap();
}

fn emit_nat_helper(ir: &mut String) {
    ir.push_str(include_str!("nat.ll"));
}

fn emit_words_helper(ir: &mut String) {
    ir.push_str(
        r"define internal i64 @sigmal.program.words(ptr %scratch, ptr %data, i64 %length, i64 %cons_tag) #0 {
entry:
  br label %loop
loop:
  %index = phi i64 [ %length, %entry ], [ %previous, %ready ]
  %tail = phi i64 [ 0, %entry ], [ %node, %ready ]
  %done = icmp eq i64 %index, 0
  br i1 %done, label %complete, label %more
more:
  %previous = sub i64 %index, 1
  %source = getelementptr i8, ptr %data, i64 %previous
  %byte = load i8, ptr %source, align 1
  %word = zext i8 %byte to i64
  %node = call i64 @sigmal.program.cons(ptr %scratch, i64 %word, i64 %tail, i64 %cons_tag)
  %ok = icmp ne i64 %node, 0
  br i1 %ok, label %ready, label %full
ready:
  br label %loop
complete:
  ret i64 %tail
full:
  ret i64 0
}
",
    );
}

fn emit_bytes_helper(ir: &mut String) {
    // DECISION(2026-12-28): Build the checked Fin and record constructors in scratch. Why: a byte literal can escape a runtime-selected option, where compile-time choice reduction cannot expose its octets.
    ir.push_str(
        r"define internal i64 @sigmal.program.bytes(ptr %scratch, ptr %data, i64 %length, i64 %first_tag, i64 %next_tag, i64 %cons_tag, i64 %wrap_tag, i64 %octets_key) #0 {
entry:
  br label %byte_loop
byte_loop:
  %index = phi i64 [ %length, %entry ], [ %previous, %cons_ready ]
  %tail = phi i64 [ 0, %entry ], [ %cons_ref, %cons_ready ]
  %finished = icmp eq i64 %index, 0
  br i1 %finished, label %row, label %byte_start
byte_start:
  %previous = sub i64 %index, 1
  %byte_ptr = getelementptr i8, ptr %data, i64 %previous
  %byte_narrow = load i8, ptr %byte_ptr, align 1
  %byte = zext i8 %byte_narrow to i64
  %start = sub i64 255, %byte
  %bound_first = call i64 @sigmal.program.nat.word(ptr %scratch, i64 %start)
  %zero_start = icmp eq i64 %start, 0
  %bound_ok = icmp ne i64 %bound_first, 0
  %start_ok = or i1 %zero_start, %bound_ok
  br i1 %start_ok, label %first, label %full
first:
  %first_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 2)
  %first_ok = icmp ne i64 %first_ref, 0
  br i1 %first_ok, label %first_ready, label %full
first_ready:
  %first_base = sub i64 %first_ref, 1
  %first_bound_index = add i64 %first_base, 1
  %first_tag_ptr = getelementptr i64, ptr %scratch, i64 %first_base
  %first_bound_ptr = getelementptr i64, ptr %scratch, i64 %first_bound_index
  store i64 %first_tag, ptr %first_tag_ptr, align 1
  store i64 %bound_first, ptr %first_bound_ptr, align 1
  br label %step_loop
step_loop:
  %step = phi i64 [ 0, %first_ready ], [ %step_next, %next_ready ]
  %bound = phi i64 [ %bound_first, %first_ready ], [ %bound_next, %next_ready ]
  %position = phi i64 [ %first_ref, %first_ready ], [ %next_ref, %next_ready ]
  %steps_done = icmp eq i64 %step, %byte
  br i1 %steps_done, label %cons, label %make_bound
make_bound:
  %bound_next = call i64 @sigmal.program.nat.add(ptr %scratch, i64 %bound, i64 1)
  %next_bound_ok = icmp ne i64 %bound_next, 0
  br i1 %next_bound_ok, label %bound_ready, label %full
bound_ready:
  %next_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 3)
  %next_ok = icmp ne i64 %next_ref, 0
  br i1 %next_ok, label %next_ready, label %full
next_ready:
  %next_base = sub i64 %next_ref, 1
  %next_bound_index = add i64 %next_base, 1
  %next_position_index = add i64 %next_base, 2
  %next_tag_ptr = getelementptr i64, ptr %scratch, i64 %next_base
  %next_bound_ptr = getelementptr i64, ptr %scratch, i64 %next_bound_index
  %next_position_ptr = getelementptr i64, ptr %scratch, i64 %next_position_index
  store i64 %next_tag, ptr %next_tag_ptr, align 1
  store i64 %bound_next, ptr %next_bound_ptr, align 1
  store i64 %position, ptr %next_position_ptr, align 1
  %step_next = add i64 %step, 1
  br label %step_loop
cons:
  %cons_ref = call i64 @sigmal.program.cons(ptr %scratch, i64 %position, i64 %tail, i64 %cons_tag)
  %cons_ok = icmp ne i64 %cons_ref, 0
  br i1 %cons_ok, label %cons_ready, label %full
cons_ready:
  br label %byte_loop
row:
  %row_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 3)
  %row_ok = icmp ne i64 %row_ref, 0
  br i1 %row_ok, label %row_ready, label %full
row_ready:
  %row_base = sub i64 %row_ref, 1
  %row_value_index = add i64 %row_base, 1
  %row_rest_index = add i64 %row_base, 2
  %row_key_ptr = getelementptr i64, ptr %scratch, i64 %row_base
  %row_value_ptr = getelementptr i64, ptr %scratch, i64 %row_value_index
  %row_rest_ptr = getelementptr i64, ptr %scratch, i64 %row_rest_index
  store i64 %octets_key, ptr %row_key_ptr, align 1
  store i64 %tail, ptr %row_value_ptr, align 1
  store i64 0, ptr %row_rest_ptr, align 1
  %wrap_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 2)
  %wrap_ok = icmp ne i64 %wrap_ref, 0
  br i1 %wrap_ok, label %wrap_ready, label %full
wrap_ready:
  %wrap_base = sub i64 %wrap_ref, 1
  %wrap_field_index = add i64 %wrap_base, 1
  %wrap_tag_ptr = getelementptr i64, ptr %scratch, i64 %wrap_base
  %wrap_field_ptr = getelementptr i64, ptr %scratch, i64 %wrap_field_index
  store i64 %wrap_tag, ptr %wrap_tag_ptr, align 1
  store i64 %row_ref, ptr %wrap_field_ptr, align 1
  ret i64 %wrap_ref
full:
  ret i64 0
}
",
    );
}

fn emit_memo_probe(ir: &mut String) {
    ir.push_str(
        r"memo_probe:
  %memo_env = load i64, ptr %env_slot, align 1
  %memo_key = call i64 @sigmal.program.memo.env(ptr %scratch, i64 %pc, i64 %memo_env)
  %memo_ref = call i64 @sigmal.program.memo.find(ptr %scratch, i64 %pc, i64 %memo_key)
  %memo_hit = icmp ne i64 %memo_ref, 0
  br i1 %memo_hit, label %memo_ready, label %memo_miss
memo_ready:
  %memo_base = sub i64 %memo_ref, 1
  %memo_value_index = add i64 %memo_base, 1
  %memo_value_ptr = getelementptr i64, ptr %scratch, i64 %memo_value_index
  %memo_value = load i64, ptr %memo_value_ptr, align 1
  store i64 %memo_value, ptr %value_slot, align 1
  br label %resume
memo_miss:
  %memo_pushed = call i1 @sigmal.program.push(ptr %scratch, i64 7, i64 %pc, i64 %memo_key, i64 %memo_env, i64 4)
  br i1 %memo_pushed, label %term_dispatch, label %exhausted
",
    );
}

fn emit_resume(ir: &mut String, program: &Program) {
    let output = if program.retained.is_some() {
        "retained_unpack"
    } else {
        "output_count_start"
    };
    ir.push_str(
        r"resume:
  %sp = load i64, ptr %sp_slot, align 1
  %empty_stack = icmp eq i64 %sp, %scratch_size
  br i1 %empty_stack, label %OUTPUT, label %resume_frame
resume_frame:
  %frame_tag_ptr = getelementptr i64, ptr %scratch, i64 %sp
  %frame_a_index = add i64 %sp, 1
  %frame_a_ptr = getelementptr i64, ptr %scratch, i64 %frame_a_index
  %frame_b_index = add i64 %sp, 2
  %frame_b_ptr = getelementptr i64, ptr %scratch, i64 %frame_b_index
  %frame_env_index = add i64 %sp, 3
  %frame_env_ptr = getelementptr i64, ptr %scratch, i64 %frame_env_index
  %frame_tag = load i64, ptr %frame_tag_ptr, align 1
  switch i64 %frame_tag, label %invalid [
    i64 1, label %after_function
    i64 2, label %after_argument
    i64 3, label %after_subject
    i64 4, label %after_child
    i64 5, label %after_construct
    i64 6, label %after_project
"
        .replace("OUTPUT", output)
        .as_str(),
    );
    if !program.memo.is_empty() {
        ir.push_str("    i64 7, label %after_memo\n");
    }
    let nat_add = program
        .terms
        .values()
        .any(|expr| matches!(expr, Expr::NatAdd { .. }));
    if nat_add {
        ir.push_str("    i64 8, label %after_nat_add\n");
    }
    let nat_sum = program
        .terms
        .values()
        .any(|expr| matches!(expr, Expr::NatSum { .. }));
    if nat_sum {
        ir.push_str("    i64 9, label %after_nat_sum\n");
    }
    ir.push_str(r"  ]
after_function:
  %function_value = load i64, ptr %value_slot, align 1
  %function_arg = load i64, ptr %frame_a_ptr, align 1
  %function_env = load i64, ptr %frame_env_ptr, align 1
  store i64 2, ptr %frame_tag_ptr, align 1
  store i64 %function_value, ptr %frame_b_ptr, align 1
  store i64 %function_arg, ptr %pc_slot, align 1
  store i64 %function_env, ptr %env_slot, align 1
  br label %dispatch
after_argument:
  %argument_value = load i64, ptr %value_slot, align 1
  %closure_ref = load i64, ptr %frame_b_ptr, align 1
  %closure_index = sub i64 %closure_ref, 1
  %closure_binder_index = add i64 %closure_index, 1
  %closure_body_index = add i64 %closure_index, 2
  %closure_env_index = add i64 %closure_index, 3
  %closure_binder_ptr = getelementptr i64, ptr %scratch, i64 %closure_binder_index
  %closure_body_ptr = getelementptr i64, ptr %scratch, i64 %closure_body_index
  %closure_env_ptr = getelementptr i64, ptr %scratch, i64 %closure_env_index
  %closure_binder = load i64, ptr %closure_binder_ptr, align 1
  %closure_body = load i64, ptr %closure_body_ptr, align 1
  %closure_env = load i64, ptr %closure_env_ptr, align 1
  %app_pop = add i64 %sp, 4
  store i64 %app_pop, ptr %sp_slot, align 1
  %app_env = call i64 @sigmal.program.bind(ptr %scratch, i64 %closure_binder, i64 %argument_value, i64 %closure_env)
  %app_ok = icmp ne i64 %app_env, 0
  br i1 %app_ok, label %app_ready, label %exhausted
app_ready:
  store i64 %closure_body, ptr %pc_slot, align 1
  store i64 %app_env, ptr %env_slot, align 1
  br label %dispatch
after_subject:
  %subject_case = load i64, ptr %frame_a_ptr, align 1
  %subject_env = load i64, ptr %frame_env_ptr, align 1
  %subject_pop = add i64 %sp, 4
  store i64 %subject_pop, ptr %sp_slot, align 1
  store i64 %subject_case, ptr %pc_slot, align 1
  store i64 %subject_env, ptr %env_slot, align 1
  br label %case_dispatch
after_child:
  %child_answer = load i64, ptr %value_slot, align 1
  %child_case = load i64, ptr %frame_a_ptr, align 1
  %child_cons = load i64, ptr %frame_b_ptr, align 1
  %child_env = load i64, ptr %frame_env_ptr, align 1
  %child_index_slot = add i64 %sp, 4
  %child_index_ptr = getelementptr i64, ptr %scratch, i64 %child_index_slot
  %child_index = load i64, ptr %child_index_ptr, align 1
  %child_answers_slot = add i64 %sp, 5
  %child_answers_ptr = getelementptr i64, ptr %scratch, i64 %child_answers_slot
  %child_answers = load i64, ptr %child_answers_ptr, align 1
  switch i64 %child_case, label %invalid [
");
    for (&id, expr) in &program.terms {
        if matches!(expr, Expr::Case { arms, .. } if arms.iter().any(|arm| !arm.children.is_empty()))
        {
            writeln!(ir, "    i64 {id}, label %child_case{id}").unwrap();
        }
    }
    ir.push_str("  ]\nafter_project:\n  %project_record = load i64, ptr %value_slot, align 1\n  %project_key = load i64, ptr %frame_a_ptr, align 1\n  %project_pop = add i64 %sp, 4\n  store i64 %project_pop, ptr %sp_slot, align 1\n  %project_value = call i64 @sigmal.program.lookup(ptr %scratch, i64 %project_record, i64 %project_key)\n  store i64 %project_value, ptr %value_slot, align 1\n  br label %resume\n");
    if nat_add {
        ir.push_str("after_nat_add:\n  %nat_add_input = load i64, ptr %value_slot, align 1\n  %nat_add_count = load i64, ptr %frame_a_ptr, align 1\n  %nat_add_pop = add i64 %sp, 4\n  store i64 %nat_add_pop, ptr %sp_slot, align 1\n  %nat_add_value = call i64 @sigmal.program.nat.add(ptr %scratch, i64 %nat_add_input, i64 %nat_add_count)\n  %nat_add_ok = icmp ne i64 %nat_add_value, 0\n  br i1 %nat_add_ok, label %nat_add_ready, label %exhausted\nnat_add_ready:\n  store i64 %nat_add_value, ptr %value_slot, align 1\n  br label %resume\n");
    }
    if nat_sum {
        ir.push_str("after_nat_sum:\n  %nat_sum_seed = load i64, ptr %value_slot, align 1\n  %nat_sum_subject = load i64, ptr %frame_a_ptr, align 1\n  %nat_sum_stride = load i64, ptr %frame_b_ptr, align 1\n  %nat_sum_pop = add i64 %sp, 4\n  store i64 %nat_sum_pop, ptr %sp_slot, align 1\n  %nat_sum_value = call i64 @sigmal.program.nat.sum(ptr %scratch, i64 %nat_sum_subject, i64 %nat_sum_seed, i64 %nat_sum_stride)\n  %nat_sum_ok = icmp ne i64 %nat_sum_value, 0\n  br i1 %nat_sum_ok, label %nat_sum_ready, label %exhausted\nnat_sum_ready:\n  store i64 %nat_sum_value, ptr %value_slot, align 1\n  br label %resume\n");
    }
    ir.push_str("after_construct:\n  %construct_state = load i64, ptr %frame_a_ptr, align 1\n  %construct_value = load i64, ptr %value_slot, align 1\n  switch i64 %construct_state, label %invalid [\n");
    for (&id, expr) in &program.terms {
        if let Expr::Construct { fields, .. } = expr {
            for index in 0..fields.len() {
                writeln!(
                    ir,
                    "    i64 {}, label %construct{id}_field{index}",
                    id * 64 + index
                )
                .unwrap();
            }
        }
    }
    ir.push_str("  ]\n");
    for (&id, expr) in &program.terms {
        let Expr::Construct { tag, fields, .. } = expr else {
            continue;
        };
        for (index, _) in fields.iter().enumerate() {
            writeln!(ir, "construct{id}_field{index}:").unwrap();
            if index + 1 < fields.len() {
                let slot = if index == 0 { 2 } else { index + 3 };
                writeln!(ir, "  %construct{id}_slot{index} = add i64 %sp, {slot}\n  %construct{id}_ptr{index} = getelementptr i64, ptr %scratch, i64 %construct{id}_slot{index}\n  store i64 %construct_value, ptr %construct{id}_ptr{index}, align 1\n  store i64 {}, ptr %frame_a_ptr, align 1\n  %construct{id}_env{index} = load i64, ptr %frame_env_ptr, align 1\n  store i64 %construct{id}_env{index}, ptr %env_slot, align 1\n  store i64 {}, ptr %pc_slot, align 1\n  br label %dispatch", id * 64 + index + 1, fields[index + 1]).unwrap();
                continue;
            }
            for saved in 0..index {
                let slot = if saved == 0 { 2 } else { saved + 3 };
                writeln!(ir, "  %construct{id}_saved_slot{saved} = add i64 %sp, {slot}\n  %construct{id}_saved_ptr{saved} = getelementptr i64, ptr %scratch, i64 %construct{id}_saved_slot{saved}\n  %construct{id}_saved{saved} = load i64, ptr %construct{id}_saved_ptr{saved}, align 1").unwrap();
            }
            let words = fields.len().saturating_add(2).max(4);
            writeln!(ir, "  %construct{id}_pop = add i64 %sp, {words}\n  store i64 %construct{id}_pop, ptr %sp_slot, align 1\n  %construct{id}_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 {})\n  %construct{id}_ok = icmp ne i64 %construct{id}_ref, 0\n  br i1 %construct{id}_ok, label %construct{id}_ready, label %exhausted\nconstruct{id}_ready:\n  %construct{id}_base = sub i64 %construct{id}_ref, 1\n  %construct{id}_tag_ptr = getelementptr i64, ptr %scratch, i64 %construct{id}_base\n  store i64 {tag}, ptr %construct{id}_tag_ptr, align 1", fields.len() + 1).unwrap();
            for field in 0..fields.len() {
                let value = if field == index {
                    "%construct_value".to_string()
                } else {
                    format!("%construct{id}_saved{field}")
                };
                writeln!(ir, "  %construct{id}_offset{field} = add i64 %construct{id}_base, {}\n  %construct{id}_field_ptr{field} = getelementptr i64, ptr %scratch, i64 %construct{id}_offset{field}\n  store i64 {value}, ptr %construct{id}_field_ptr{field}, align 1", field + 1).unwrap();
            }
            writeln!(
                ir,
                "  store i64 %construct{id}_ref, ptr %value_slot, align 1\n  br label %resume"
            )
            .unwrap();
        }
    }
    if !program.memo.is_empty() {
        let words = if program.retained.is_some() { 4 } else { 3 };
        writeln!(ir, "after_memo:").unwrap();
        ir.push_str(
            r"  %memo_done_id = load i64, ptr %frame_a_ptr, align 1
  %memo_done_env = load i64, ptr %frame_b_ptr, align 1
  %memo_done_value = load i64, ptr %value_slot, align 1
  %memo_done_pop = add i64 %sp, 4
  store i64 %memo_done_pop, ptr %sp_slot, align 1
",
        );
        writeln!(
            ir,
            "  %memo_done_ref = call i64 @sigmal.program.alloc(ptr %scratch, i64 {words})"
        )
        .unwrap();
        ir.push_str(
            r"  %memo_done_ok = icmp ne i64 %memo_done_ref, 0
  br i1 %memo_done_ok, label %memo_done_store, label %exhausted
memo_done_store:
  %memo_done_base = sub i64 %memo_done_ref, 1
",
        );
        if program.retained.is_some() {
            // DECISION(2026-12-29): Cache committed-environment misses in a call-local overlay. Why: failed retries cannot rewrite old heads. Rejected: skipping old-environment entries (repeated work can grow exponentially).
            ir.push_str("  %memo_committed_heap = load i64, ptr %committed_heap_slot, align 1\n  %memo_env_old = icmp ule i64 %memo_done_env, %memo_committed_heap\n  %memo_done_root_slot = getelementptr i64, ptr %scratch, i64 7\n  %memo_done_env_slot = call ptr @sigmal.program.memo.head(ptr %scratch, i64 %memo_done_env)\n  %memo_done_head_slot = select i1 %memo_env_old, ptr %memo_done_root_slot, ptr %memo_done_env_slot\n  %memo_done_env_index = add i64 %memo_done_base, 3\n  %memo_done_env_ptr = getelementptr i64, ptr %scratch, i64 %memo_done_env_index\n  store i64 %memo_done_env, ptr %memo_done_env_ptr, align 1\n");
        } else {
            ir.push_str("  %memo_done_head_slot = call ptr @sigmal.program.memo.head(ptr %scratch, i64 %memo_done_env)\n");
        }
        ir.push_str(
            r"  %memo_done_head = load i64, ptr %memo_done_head_slot, align 1
  %memo_done_id_ptr = getelementptr i64, ptr %scratch, i64 %memo_done_base
  %memo_done_value_index = add i64 %memo_done_base, 1
  %memo_done_value_ptr = getelementptr i64, ptr %scratch, i64 %memo_done_value_index
  %memo_done_next_index = add i64 %memo_done_base, 2
  %memo_done_next_ptr = getelementptr i64, ptr %scratch, i64 %memo_done_next_index
  store i64 %memo_done_id, ptr %memo_done_id_ptr, align 1
  store i64 %memo_done_value, ptr %memo_done_value_ptr, align 1
  store i64 %memo_done_head, ptr %memo_done_next_ptr, align 1
  store i64 %memo_done_ref, ptr %memo_done_head_slot, align 1
  br label %resume
",
        );
    }
}

fn emit_cases(ir: &mut String, program: &Program) {
    ir.push_str("case_dispatch:\n  %case_id = load i64, ptr %pc_slot, align 1\n  %case_value = load i64, ptr %value_slot, align 1\n  %case_env = load i64, ptr %env_slot, align 1\n  switch i64 %case_id, label %invalid [\n");
    for (&id, expr) in &program.terms {
        if matches!(
            expr,
            Expr::Case { .. } | Expr::BoolCase { .. } | Expr::NatSum { .. }
        ) {
            writeln!(ir, "    i64 {id}, label %case{id}").unwrap();
        }
    }
    ir.push_str("  ]\n");
    for (&id, expr) in &program.terms {
        if let Expr::NatSum { seed, stride, .. } = *expr {
            writeln!(ir, "case{id}:\n  %case{id}_positive = icmp ne i64 %case_value, 0\n  br i1 %case{id}_positive, label %case{id}_sum, label %case{id}_zero\ncase{id}_zero:\n  store i64 {seed}, ptr %pc_slot, align 1\n  br label %dispatch\ncase{id}_sum:\n  %case{id}_pushed = call i1 @sigmal.program.push(ptr %scratch, i64 9, i64 %case_value, i64 {stride}, i64 %case_env, i64 4)\n  br i1 %case{id}_pushed, label %case{id}_seed, label %exhausted\ncase{id}_seed:\n  store i64 {seed}, ptr %pc_slot, align 1\n  br label %dispatch").unwrap();
            continue;
        }
        if let Expr::BoolCase { no, yes, .. } = *expr {
            writeln!(ir, "case{id}:\n  %case{id}_no = icmp eq i64 %case_value, {}\n  br i1 %case{id}_no, label %case{id}_false, label %case{id}_true\ncase{id}_false:\n  store i64 {no}, ptr %pc_slot, align 1\n  br label %dispatch\ncase{id}_true:\n  store i64 {yes}, ptr %pc_slot, align 1\n  br label %dispatch", bool_index(false)).unwrap();
            continue;
        }
        let Expr::Case {
            ref arms,
            ref nullary,
            nat,
            ..
        } = *expr
        else {
            continue;
        };
        let case_value = if let Some(succ) = nat {
            // DECISION(2026-12-28): Unfold a packed Nat only inside its match. Why: the ordinary case machinery can read its predecessor while source bindings retain the packed value.
            writeln!(ir, "case{id}:\n  %case{id}_positive = icmp ne i64 %case_value, 0\n  br i1 %case{id}_positive, label %case{id}_unfold, label %case{id}_ready\ncase{id}_unfold:\n  %case{id}_wrapper = call i64 @sigmal.program.nat.unfold(ptr %scratch, i64 %case_value, i64 {succ})\n  %case{id}_ok = icmp ne i64 %case{id}_wrapper, 0\n  br i1 %case{id}_ok, label %case{id}_ready, label %exhausted\ncase{id}_ready:\n  %case{id}_value = phi i64 [ 0, %case{id} ], [ %case{id}_wrapper, %case{id}_unfold ]").unwrap();
            format!("%case{id}_value")
        } else {
            writeln!(ir, "case{id}:").unwrap();
            "%case_value".into()
        };
        writeln!(ir, "  %case{id}_is_cell = icmp sgt i64 {case_value}, 0\n  br i1 %case{id}_is_cell, label %case{id}_cell, label %case{id}_immediate\ncase{id}_cell:\n  %case{id}_base = sub i64 {case_value}, 1\n  %case{id}_tag_ptr = getelementptr i64, ptr %scratch, i64 %case{id}_base\n  %case{id}_tag = load i64, ptr %case{id}_tag_ptr, align 1\n  switch i64 %case{id}_tag, label %invalid [").unwrap();
        for (index, arm) in arms.iter().enumerate() {
            if !arm.fields.is_empty() {
                writeln!(ir, "    i64 {index}, label %case{id}_arm{index}").unwrap();
            }
        }
        writeln!(ir, "  ]\ncase{id}_immediate:\n  %case{id}_rank = sub i64 0, {case_value}\n  switch i64 %case{id}_rank, label %invalid [").unwrap();
        for (rank, index) in nullary.iter().enumerate() {
            writeln!(ir, "    i64 {rank}, label %case{id}_arm{index}").unwrap();
        }
        ir.push_str("  ]\n");
        for (index, arm) in arms.iter().enumerate() {
            writeln!(ir, "case{id}_arm{index}:").unwrap();
            if let Some((field, path)) = arm.children.first() {
                writeln!(ir, "  %case{id}_arm{index}_pushed = call i1 @sigmal.program.push(ptr %scratch, i64 4, i64 {id}, i64 {case_value}, i64 %case_env, i64 6)\n  br i1 %case{id}_arm{index}_pushed, label %case{id}_arm{index}_child, label %exhausted\ncase{id}_arm{index}_child:\n  %case{id}_arm{index}_sp = load i64, ptr %sp_slot, align 1\n  %case{id}_arm{index}_index_slot = add i64 %case{id}_arm{index}_sp, 4\n  %case{id}_arm{index}_index_ptr = getelementptr i64, ptr %scratch, i64 %case{id}_arm{index}_index_slot\n  store i64 0, ptr %case{id}_arm{index}_index_ptr, align 1\n  %case{id}_arm{index}_answers_slot = add i64 %case{id}_arm{index}_sp, 5\n  %case{id}_arm{index}_answers_ptr = getelementptr i64, ptr %scratch, i64 %case{id}_arm{index}_answers_slot\n  store i64 %case_env, ptr %case{id}_arm{index}_answers_ptr, align 1\n  %case{id}_arm{index}_child_index = add i64 %case{id}_base, {}\n  %case{id}_arm{index}_child_ptr = getelementptr i64, ptr %scratch, i64 %case{id}_arm{index}_child_index\n  %case{id}_arm{index}_child_value = load i64, ptr %case{id}_arm{index}_child_ptr, align 1", field + 1).unwrap();
                let value = emit_child_path(
                    ir,
                    &format!("case{id}_arm{index}"),
                    &format!("%case{id}_arm{index}_child_value"),
                    path,
                );
                writeln!(ir, "  store i64 {value}, ptr %value_slot, align 1\n  store i64 {id}, ptr %pc_slot, align 1\n  br label %case_dispatch").unwrap();
            } else {
                emit_case_arm(
                    ir,
                    &format!("case{id}_arm{index}"),
                    arm,
                    &case_value,
                    "%case_env",
                    "%case_env",
                );
            }
        }
        if arms.iter().any(|arm| !arm.children.is_empty()) {
            writeln!(ir, "child_case{id}:\n  %child_case{id}_base = sub i64 %child_cons, 1\n  %child_case{id}_tag_ptr = getelementptr i64, ptr %scratch, i64 %child_case{id}_base\n  %child_case{id}_tag = load i64, ptr %child_case{id}_tag_ptr, align 1\n  switch i64 %child_case{id}_tag, label %invalid [").unwrap();
            for (index, arm) in arms.iter().enumerate() {
                if !arm.children.is_empty() {
                    writeln!(ir, "    i64 {index}, label %child_case{id}_arm{index}").unwrap();
                }
            }
            ir.push_str("  ]\n");
            for (index, arm) in arms.iter().enumerate() {
                if arm.children.is_empty() {
                    continue;
                }
                writeln!(
                    ir,
                    "child_case{id}_arm{index}:\n  switch i64 %child_index, label %invalid ["
                )
                .unwrap();
                for child in 0..arm.children.len() {
                    writeln!(
                        ir,
                        "    i64 {child}, label %child_case{id}_arm{index}_answer{child}"
                    )
                    .unwrap();
                }
                ir.push_str("  ]\n");
                for (child, &binder) in arm.answers.iter().enumerate() {
                    let prefix = format!("child_case{id}_arm{index}_answer{child}");
                    if child + 1 == arm.answers.len() {
                        writeln!(ir, "{prefix}:\n  %child_case{id}_arm{index}_pop = add i64 %sp, 6\n  store i64 %child_case{id}_arm{index}_pop, ptr %sp_slot, align 1").unwrap();
                    } else {
                        writeln!(ir, "{prefix}:").unwrap();
                    }
                    writeln!(ir, "  %{prefix}_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {binder}, i64 %child_answer, i64 %child_answers)\n  %{prefix}_ok = icmp ne i64 %{prefix}_env, 0\n  br i1 %{prefix}_ok, label %{prefix}_ready, label %exhausted\n{prefix}_ready:").unwrap();
                    if let Some((next, path)) = arm.children.get(child + 1) {
                        writeln!(ir, "  store i64 %{prefix}_env, ptr %child_answers_ptr, align 1\n  store i64 {}, ptr %child_index_ptr, align 1\n  %{prefix}_next_index = add i64 %child_case{id}_base, {}\n  %{prefix}_next_ptr = getelementptr i64, ptr %scratch, i64 %{prefix}_next_index\n  %{prefix}_next_value = load i64, ptr %{prefix}_next_ptr, align 1", child + 1, next + 1).unwrap();
                        let value =
                            emit_child_path(ir, &prefix, &format!("%{prefix}_next_value"), path);
                        writeln!(ir, "  store i64 {value}, ptr %value_slot, align 1\n  store i64 {id}, ptr %pc_slot, align 1\n  store i64 %child_env, ptr %env_slot, align 1\n  br label %case_dispatch").unwrap();
                    } else {
                        emit_case_arm(
                            ir,
                            &prefix,
                            arm,
                            "%child_cons",
                            &format!("%{prefix}_env"),
                            "%child_env",
                        );
                    }
                }
            }
        }
    }
}

fn emit_child_path(ir: &mut String, prefix: &str, start: &str, path: &[usize]) -> String {
    let mut value = start.to_string();
    for (index, key) in path.iter().enumerate() {
        let next = format!("%{prefix}_path{index}");
        writeln!(
            ir,
            "  {next} = call i64 @sigmal.program.lookup(ptr %scratch, i64 {value}, i64 {key})"
        )
        .unwrap();
        value = next;
    }
    value
}

fn emit_case_arm(
    ir: &mut String,
    prefix: &str,
    arm: &CaseArm,
    value_ref: &str,
    parent_env: &str,
    case_env: &str,
) {
    let mut env = parent_env.to_string();
    if !arm.fields.is_empty() {
        writeln!(ir, "  %{prefix}_base = sub i64 {value_ref}, 1").unwrap();
    }
    for (index, &binder) in arm.fields.iter().enumerate() {
        writeln!(ir, "  %{prefix}_offset{index} = add i64 %{prefix}_base, {}\n  %{prefix}_field_ptr{index} = getelementptr i64, ptr %scratch, i64 %{prefix}_offset{index}\n  %{prefix}_field{index} = load i64, ptr %{prefix}_field_ptr{index}, align 1\n  %{prefix}_env{index} = call i64 @sigmal.program.bind(ptr %scratch, i64 {binder}, i64 %{prefix}_field{index}, i64 {env})\n  %{prefix}_ok{index} = icmp ne i64 %{prefix}_env{index}, 0\n  br i1 %{prefix}_ok{index}, label %{prefix}_ready{index}, label %exhausted\n{prefix}_ready{index}:", index + 1).unwrap();
        env = format!("%{prefix}_env{index}");
    }
    for (index, child) in arm.functions.iter().enumerate() {
        let field = arm.fields[child.field];
        let name = format!("{prefix}_function{index}");
        writeln!(ir, "  %{name}_slot = call i64 @sigmal.program.bind(ptr %scratch, i64 {field}, i64 %{prefix}_field{}, i64 {case_env})\n  %{name}_slot_ok = icmp ne i64 %{name}_slot, 0\n  br i1 %{name}_slot_ok, label %{name}_slot_ready, label %exhausted\n{name}_slot_ready:\n  %{name}_closure = call i64 @sigmal.program.closure(ptr %scratch, i64 {}, i64 {}, i64 %{name}_slot)\n  %{name}_closure_ok = icmp ne i64 %{name}_closure, 0\n  br i1 %{name}_closure_ok, label %{name}_closure_ready, label %exhausted\n{name}_closure_ready:\n  %{name}_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {}, i64 %{name}_closure, i64 {env})\n  %{name}_env_ok = icmp ne i64 %{name}_env, 0\n  br i1 %{name}_env_ok, label %{name}_ready, label %exhausted\n{name}_ready:", child.field, child.var, child.body, child.answer).unwrap();
        env = format!("%{name}_env");
    }
    writeln!(ir, "  store i64 {}, ptr %pc_slot, align 1\n  store i64 {env}, ptr %env_slot, align 1\n  br label %dispatch", arm.body).unwrap();
}

fn emit_mixed_result_dispatch(ir: &mut String, ok: usize, err: usize) {
    ir.push_str("output_count_start:\n  %result_ref = load i64, ptr %value_slot, align 1\n  %result_cell = icmp sgt i64 %result_ref, 0\n  br i1 %result_cell, label %result_read, label %invalid\nresult_read:\n  %result_base = sub i64 %result_ref, 1\n  %result_tag_ptr = getelementptr i64, ptr %scratch, i64 %result_base\n  %result_tag = load i64, ptr %result_tag_ptr, align 1\n  %result_payload_index = add i64 %result_base, 1\n  %result_payload_ptr = getelementptr i64, ptr %scratch, i64 %result_payload_index\n  %result_payload = load i64, ptr %result_payload_ptr, align 1\n  store i64 %result_payload, ptr %value_slot, align 1\n");
    writeln!(ir, "  switch i64 %result_tag, label %invalid [\n    i64 {ok}, label %nat_output_start\n    i64 {err}, label %list_output_start\n  ]").unwrap();
}

fn emit_nat_output(ir: &mut String, size: &str, start: &str, int_tags: Option<(usize, usize)>) {
    writeln!(ir, "{start}:").unwrap();
    if let Some((nonnegative, negative)) = int_tags {
        writeln!(ir, "  %int_result = load i64, ptr %value_slot, align 1\n  %int_result_valid = icmp sgt i64 %int_result, 0\n  br i1 %int_result_valid, label %int_output_read, label %invalid\nint_output_read:\n  %int_base = sub i64 %int_result, 1\n  %int_tag_ptr = getelementptr i64, ptr %scratch, i64 %int_base\n  %int_tag = load i64, ptr %int_tag_ptr, align 1\n  %int_positive = icmp eq i64 %int_tag, {nonnegative}\n  %int_negative = icmp eq i64 %int_tag, {negative}\n  %int_known = or i1 %int_positive, %int_negative\n  br i1 %int_known, label %int_output_ready, label %invalid\nint_output_ready:\n  %int_sign = zext i1 %int_negative to i8\n  %int_payload_ptr = getelementptr i64, ptr %int_tag_ptr, i64 1\n  %int_payload = load i64, ptr %int_payload_ptr, align 1\n  store i64 %int_payload, ptr %value_slot, align 1").unwrap();
    }
    ir.push_str(
        r"  %nat_result = load i64, ptr %value_slot, align 1
  %nat_base = sub i64 %nat_result, 1
  %nat_zero = icmp eq i64 %nat_result, 0
  br i1 %nat_zero, label %nat_empty, label %nat_positive
nat_empty:
  br label %nat_output_check
nat_positive:
  %nat_count_ptr = getelementptr i64, ptr %scratch, i64 %nat_base
  %nat_count = load i64, ptr %nat_count_ptr, align 1
  %nat_top_index = add i64 %nat_base, %nat_count
  %nat_top_ptr = getelementptr i64, ptr %scratch, i64 %nat_top_index
  %nat_top = load i64, ptr %nat_top_ptr, align 1
  br label %nat_trim
nat_trim:
  %nat_shift = phi i64 [ 56, %nat_positive ], [ %nat_next_shift, %nat_trim_more ]
  %nat_high = lshr i64 %nat_top, %nat_shift
  %nat_has_high = icmp ne i64 %nat_high, 0
  br i1 %nat_has_high, label %nat_length_ready, label %nat_trim_more
nat_trim_more:
  %nat_next_shift = sub i64 %nat_shift, 8
  br label %nat_trim
nat_length_ready:
  %nat_top_bytes = lshr i64 %nat_shift, 3
  %nat_top_length = add i64 %nat_top_bytes, 1
  %nat_lower_limbs = sub i64 %nat_count, 1
  %nat_lower_bytes = shl i64 %nat_lower_limbs, 3
  %nat_length = add i64 %nat_lower_bytes, %nat_top_length
  br label %nat_output_check
nat_output_check:
  %nat_payload_length = phi i64 [ 0, %nat_empty ], [ %nat_length, %nat_length_ready ]
",
    );
    writeln!(ir, "  %nat_output_length = add i64 %nat_payload_length, {}\n  %nat_short = icmp ugt i64 %nat_output_length, %output_size", usize::from(int_tags.is_some())).unwrap();
    ir.push_str(
        r"
  br i1 %nat_short, label %nat_output_short, label %nat_write_start
nat_output_short:
",
    );
    if size == "i32" {
        ir.push_str("  %nat_short_length = trunc i64 %nat_output_length to i32\n  store i32 %nat_short_length, ptr %output_len, align 1\n");
    } else {
        ir.push_str("  store i64 %nat_output_length, ptr %output_len, align 1\n");
    }
    ir.push_str("  ret i32 3\nnat_write_start:\n");
    if int_tags.is_some() {
        ir.push_str("  store i8 %int_sign, ptr %output, align 1\n");
    }
    ir.push_str(
        r"  br label %nat_write
nat_write:
  %nat_write_i = phi i64 [ 0, %nat_write_start ], [ %nat_write_next, %nat_write_byte ]
  %nat_write_done = icmp eq i64 %nat_write_i, %nat_payload_length
  br i1 %nat_write_done, label %nat_output_success, label %nat_write_byte
nat_write_byte:
  %nat_limb = lshr i64 %nat_write_i, 3
  %nat_limb_first = add i64 %nat_base, 1
  %nat_limb_index = add i64 %nat_limb_first, %nat_limb
  %nat_limb_ptr = getelementptr i64, ptr %scratch, i64 %nat_limb_index
  %nat_limb_value = load i64, ptr %nat_limb_ptr, align 1
  %nat_byte_offset = and i64 %nat_write_i, 7
  %nat_byte_shift = shl i64 %nat_byte_offset, 3
  %nat_byte_wide = lshr i64 %nat_limb_value, %nat_byte_shift
  %nat_byte = trunc i64 %nat_byte_wide to i8
",
    );
    writeln!(ir, "  %nat_write_offset = add i64 %nat_write_i, {}\n  %nat_output_ptr = getelementptr i8, ptr %output, i64 %nat_write_offset", usize::from(int_tags.is_some())).unwrap();
    ir.push_str(
        r"
  store i8 %nat_byte, ptr %nat_output_ptr, align 1
  %nat_write_next = add i64 %nat_write_i, 1
  br label %nat_write
nat_output_success:
",
    );
    if size == "i32" {
        ir.push_str("  %nat_written_length = trunc i64 %nat_output_length to i32\n  store i32 %nat_written_length, ptr %output_len, align 1\n");
    } else {
        ir.push_str("  store i64 %nat_output_length, ptr %output_len, align 1\n");
    }
    ir.push_str("  ret i32 0\n");
}

fn emit_output(
    ir: &mut String,
    size: &str,
    result_tags: Option<(usize, usize)>,
    start: &str,
    plain_status: &str,
    compaction: Option<bool>,
) {
    writeln!(ir, "{start}:").unwrap();
    if let Some((ok, err)) = result_tags {
        ir.push_str("  %result_ref = load i64, ptr %value_slot, align 1\n  %result_cell = icmp sgt i64 %result_ref, 0\n  br i1 %result_cell, label %result_read, label %invalid\nresult_read:\n  %result_base = sub i64 %result_ref, 1\n  %result_tag_ptr = getelementptr i64, ptr %scratch, i64 %result_base\n  %result_tag = load i64, ptr %result_tag_ptr, align 1\n");
        writeln!(ir, "  %result_ok = icmp eq i64 %result_tag, {ok}\n  %result_err = icmp eq i64 %result_tag, {err}").unwrap();
        ir.push_str("  %result_valid = or i1 %result_ok, %result_err\n  br i1 %result_valid, label %result_ready, label %invalid\nresult_ready:\n  %output_status = select i1 %result_err, i32 4, i32 0\n  %result_payload_index = add i64 %result_base, 1\n  %result_payload_ptr = getelementptr i64, ptr %scratch, i64 %result_payload_index\n  %output_result = load i64, ptr %result_payload_ptr, align 1\n  br label %output_count\n");
    } else {
        ir.push_str(
            "  %output_result = load i64, ptr %value_slot, align 1\n  br label %output_count\n",
        );
    }
    let predecessor = if result_tags.is_some() {
        "result_ready"
    } else {
        start
    };
    writeln!(ir, "output_count:\n  %count_ref = phi i64 [ %output_result, %{predecessor} ], [ %count_tail, %output_count_more ]\n  %count_i = phi i64 [ 0, %{predecessor} ], [ %count_next, %output_count_more ]").unwrap();
    ir.push_str(
        r"  %count_done = icmp eq i64 %count_ref, 0
  br i1 %count_done, label %output_check, label %output_count_more
output_count_more:
  %count_base = sub i64 %count_ref, 1
  %count_tail_index = add i64 %count_base, 2
  %count_tail_ptr = getelementptr i64, ptr %scratch, i64 %count_tail_index
  %count_tail = load i64, ptr %count_tail_ptr, align 1
  %count_next = add i64 %count_i, 1
  br label %output_count
output_check:
  %short_output = icmp ugt i64 %count_i, %output_size
  br i1 %short_output, label %output_short, label %output_write_start
",
    );
    if size == "i32" {
        ir.push_str("output_short:\n  %short_len = trunc i64 %count_i to i32\n  store i32 %short_len, ptr %output_len, align 1\n  ret i32 3\n");
    } else {
        ir.push_str("output_short:\n  store i64 %count_i, ptr %output_len, align 1\n  ret i32 3\n");
    }
    ir.push_str(
        r"output_write_start:
  br label %output_write
output_write:
  %write_ref = phi i64 [ %output_result, %output_write_start ], [ %write_tail, %output_write_more ]
  %write_i = phi i64 [ 0, %output_write_start ], [ %write_next, %output_write_more ]
  %write_done = icmp eq i64 %write_ref, 0
  br i1 %write_done, label %output_success, label %output_write_more
output_write_more:
  %write_base = sub i64 %write_ref, 1
  %write_byte_index = add i64 %write_base, 1
  %write_tail_index = add i64 %write_base, 2
  %write_byte_ptr = getelementptr i64, ptr %scratch, i64 %write_byte_index
  %write_tail_ptr = getelementptr i64, ptr %scratch, i64 %write_tail_index
  %write_byte_wide = load i64, ptr %write_byte_ptr, align 1
  %write_byte = trunc i64 %write_byte_wide to i8
  %write_tail = load i64, ptr %write_tail_ptr, align 1
  %output_ptr = getelementptr i8, ptr %output, i64 %write_i
  store i8 %write_byte, ptr %output_ptr, align 1
  %write_next = add i64 %write_i, 1
  br label %output_write
",
    );
    let status = if result_tags.is_some() {
        "%output_status"
    } else {
        plain_status
    };
    if let Some(compact) = compaction {
        // DECISION(2027-01-02): Reuse the committed heap for an unchanged returned state. Why: memo overlays keep old cells immutable, and the reply is already copied.
        ir.push_str("output_success:\n  %retained_heap = load i64, ptr %heap_slot, align 1\n  %same_state = icmp eq i64 %retained_state, %retained_state_input\n  %reuse_heap = and i1 %resume_flag, %same_state\n  %old_heap = load i64, ptr %committed_heap_slot, align 1\n");
        if compact {
            ir.push_str("  br i1 %reuse_heap, label %retain_reuse, label %retain_compact\nretain_compact:\n  %compact_ok = call i1 @sigmal.program.compact(ptr %scratch, i64 %retained_state, i64 %retained_heap, i64 %scratch_size)\n  br i1 %compact_ok, label %retain_compacted, label %retain_append\nretain_compacted:\n  %compact_state = load i64, ptr %value_slot, align 1\n  %compact_heap = load i64, ptr %heap_slot, align 1\n  store i64 %compact_state, ptr %state_slot, align 1\n  store i64 %compact_heap, ptr %committed_heap_slot, align 1\n  br label %retain_done\nretain_append:\n  store i64 %retained_state, ptr %state_slot, align 1\n  store i64 %retained_heap, ptr %committed_heap_slot, align 1\n  br label %retain_done\nretain_reuse:\n  store i64 %retained_state, ptr %state_slot, align 1\n  store i64 %old_heap, ptr %committed_heap_slot, align 1\n  br label %retain_done\nretain_done:\n");
        } else {
            ir.push_str("  %next_heap = select i1 %reuse_heap, i64 %old_heap, i64 %retained_heap\n  store i64 %retained_state, ptr %state_slot, align 1\n  store i64 %next_heap, ptr %committed_heap_slot, align 1\n");
        }
    }
    let label = if compaction.is_some() {
        ""
    } else {
        "output_success:\n"
    };
    if size == "i32" {
        writeln!(ir, "{label}  %written_len = trunc i64 %count_i to i32\n  store i32 %written_len, ptr %output_len, align 1\n  ret i32 {status}").unwrap();
    } else {
        writeln!(
            ir,
            "{label}  store i64 %count_i, ptr %output_len, align 1\n  ret i32 {status}"
        )
        .unwrap();
    }
}

fn emit_helpers(ir: &mut String, memo: &BTreeMap<Id, BTreeSet<Id>>, retained: bool) {
    // DECISION(2026-12-27): Keep a memo head beside each environment binding. Why: a global list makes recursive lookups quadratic when keys precede the calls. Rejected: one global chain with an allocation-order cutoff (old keys still scan every entry).
    let bind_words = if memo.is_empty() { "3" } else { "4" };
    let bind_head_init = if memo.is_empty() {
        ""
    } else {
        "  %memo_index = add i64 %base, 3\n  %memo_ptr = getelementptr i64, ptr %scratch, i64 %memo_index\n  store i64 0, ptr %memo_ptr, align 1\n"
    };
    ir.push_str(
        r"define internal i64 @sigmal.program.alloc(ptr %scratch, i64 %count) #0 {
entry:
  %heap_ptr = getelementptr i64, ptr %scratch, i64 0
  %sp_ptr = getelementptr i64, ptr %scratch, i64 1
  %heap = load i64, ptr %heap_ptr, align 1
  %sp = load i64, ptr %sp_ptr, align 1
  %ordered = icmp uge i64 %sp, %heap
  %free = sub i64 %sp, %heap
  %room = icmp uge i64 %free, %count
  %ok = and i1 %ordered, %room
  br i1 %ok, label %ready, label %full
ready:
  %next = add i64 %heap, %count
  store i64 %next, ptr %heap_ptr, align 1
  %reference = add i64 %heap, 1
  ret i64 %reference
full:
  ret i64 0
}
define internal i1 @sigmal.program.push(ptr %scratch, i64 %tag, i64 %a, i64 %b, i64 %env, i64 %words) #0 {
entry:
  %heap_ptr = getelementptr i64, ptr %scratch, i64 0
  %sp_ptr = getelementptr i64, ptr %scratch, i64 1
  %heap = load i64, ptr %heap_ptr, align 1
  %sp = load i64, ptr %sp_ptr, align 1
  %ordered = icmp uge i64 %sp, %heap
  %free = sub i64 %sp, %heap
  %room = icmp uge i64 %free, %words
  %ok = and i1 %ordered, %room
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %sp, %words
  store i64 %base, ptr %sp_ptr, align 1
  %a_index = add i64 %base, 1
  %b_index = add i64 %base, 2
  %env_index = add i64 %base, 3
  %tag_ptr = getelementptr i64, ptr %scratch, i64 %base
  %a_ptr = getelementptr i64, ptr %scratch, i64 %a_index
  %b_ptr = getelementptr i64, ptr %scratch, i64 %b_index
  %env_ptr = getelementptr i64, ptr %scratch, i64 %env_index
  store i64 %tag, ptr %tag_ptr, align 1
  store i64 %a, ptr %a_ptr, align 1
  store i64 %b, ptr %b_ptr, align 1
  store i64 %env, ptr %env_ptr, align 1
  ret i1 true
full:
  ret i1 false
}
define internal i64 @sigmal.program.bind(ptr %scratch, i64 %binder, i64 %value, i64 %parent) #0 {
entry:
  %reference = call i64 @sigmal.program.alloc(ptr %scratch, i64 BIND_WORDS)
  %ok = icmp ne i64 %reference, 0
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %reference, 1
  %value_index = add i64 %base, 1
  %parent_index = add i64 %base, 2
  %binder_ptr = getelementptr i64, ptr %scratch, i64 %base
  %value_ptr = getelementptr i64, ptr %scratch, i64 %value_index
  %parent_ptr = getelementptr i64, ptr %scratch, i64 %parent_index
  store i64 %binder, ptr %binder_ptr, align 1
  store i64 %value, ptr %value_ptr, align 1
  store i64 %parent, ptr %parent_ptr, align 1
BIND_HEAD_INIT  ret i64 %reference
full:
  ret i64 0
}
define internal i64 @sigmal.program.cons(ptr %scratch, i64 %byte, i64 %tail, i64 %tag) #0 {
entry:
  %reference = call i64 @sigmal.program.alloc(ptr %scratch, i64 3)
  %ok = icmp ne i64 %reference, 0
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %reference, 1
  %byte_index = add i64 %base, 1
  %tail_index = add i64 %base, 2
  %tag_ptr = getelementptr i64, ptr %scratch, i64 %base
  %byte_ptr = getelementptr i64, ptr %scratch, i64 %byte_index
  %tail_ptr = getelementptr i64, ptr %scratch, i64 %tail_index
  store i64 %tag, ptr %tag_ptr, align 1
  store i64 %byte, ptr %byte_ptr, align 1
  store i64 %tail, ptr %tail_ptr, align 1
  ret i64 %reference
full:
  ret i64 0
}
define internal i64 @sigmal.program.closure(ptr %scratch, i64 %binder, i64 %body, i64 %env) #0 {
entry:
  %reference = call i64 @sigmal.program.alloc(ptr %scratch, i64 4)
  %ok = icmp ne i64 %reference, 0
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %reference, 1
  %binder_index = add i64 %base, 1
  %body_index = add i64 %base, 2
  %env_index = add i64 %base, 3
  %tag_ptr = getelementptr i64, ptr %scratch, i64 %base
  %binder_ptr = getelementptr i64, ptr %scratch, i64 %binder_index
  %body_ptr = getelementptr i64, ptr %scratch, i64 %body_index
  %env_ptr = getelementptr i64, ptr %scratch, i64 %env_index
  store i64 -1, ptr %tag_ptr, align 1
  store i64 %binder, ptr %binder_ptr, align 1
  store i64 %body, ptr %body_ptr, align 1
  store i64 %env, ptr %env_ptr, align 1
  ret i64 %reference
full:
  ret i64 0
}
define internal i64 @sigmal.program.lookup(ptr %scratch, i64 %env, i64 %binder) #0 {
entry:
  br label %search
search:
  %current = phi i64 [ %env, %entry ], [ %parent, %next ]
  %empty = icmp eq i64 %current, 0
  br i1 %empty, label %invalid, label %compare
compare:
  %base = sub i64 %current, 1
  %binder_ptr = getelementptr i64, ptr %scratch, i64 %base
  %actual = load i64, ptr %binder_ptr, align 1
  %same = icmp eq i64 %actual, %binder
  br i1 %same, label %found, label %next
found:
  %value_index = add i64 %base, 1
  %value_ptr = getelementptr i64, ptr %scratch, i64 %value_index
  %value = load i64, ptr %value_ptr, align 1
  ret i64 %value
next:
  %parent_index = add i64 %base, 2
  %parent_ptr = getelementptr i64, ptr %scratch, i64 %parent_index
  %parent = load i64, ptr %parent_ptr, align 1
  br label %search
invalid:
  call void @llvm.trap()
  unreachable
}
"
        .replace("BIND_WORDS", bind_words)
        .replace("BIND_HEAD_INIT", bind_head_init)
        .as_str(),
    );
    if !memo.is_empty() {
        ir.push_str(
            r"define internal i64 @sigmal.program.memo.env(ptr %scratch, i64 %term, i64 %env) #0 {
entry:
  br label %search
search:
  %current = phi i64 [ %env, %entry ], [ %parent, %next ]
  %empty = icmp eq i64 %current, 0
  br i1 %empty, label %ready, label %compare
compare:
  %base = sub i64 %current, 1
  %binder_ptr = getelementptr i64, ptr %scratch, i64 %base
  %binder = load i64, ptr %binder_ptr, align 1
  switch i64 %term, label %ready [
",
        );
        for id in memo.keys() {
            writeln!(ir, "    i64 {id}, label %needed{id}").unwrap();
        }
        ir.push_str("  ]\n");
        for (id, vars) in memo {
            writeln!(ir, "needed{id}:").unwrap();
            if vars.is_empty() {
                ir.push_str("  br label %next\n");
            } else {
                ir.push_str("  switch i64 %binder, label %next [\n");
                for var in vars {
                    writeln!(ir, "    i64 {var}, label %ready").unwrap();
                }
                ir.push_str("  ]\n");
            }
        }
        ir.push_str(
            r"next:
  %parent_index = add i64 %base, 2
  %parent_ptr = getelementptr i64, ptr %scratch, i64 %parent_index
  %parent = load i64, ptr %parent_ptr, align 1
  br label %search
ready:
  ret i64 %current
}
",
        );
        ir.push_str(
            r"define internal ptr @sigmal.program.memo.head(ptr %scratch, i64 %env) #0 {
entry:
  %root = icmp eq i64 %env, 0
  br i1 %root, label %header, label %bound
header:
  %root_head = getelementptr i64, ptr %scratch, i64 ROOT_HEAD_SLOT
  ret ptr %root_head
bound:
  %base = sub i64 %env, 1
  %head_index = add i64 %base, 3
  %head = getelementptr i64, ptr %scratch, i64 %head_index
  ret ptr %head
}
"
            .replace("ROOT_HEAD_SLOT", if retained { "7" } else { "5" })
            .as_str(),
        );
        if retained {
            ir.push_str(r"define internal i64 @sigmal.program.memo.scan(ptr %scratch, i64 %head, i64 %term, i64 %env) #0 {
entry:
  br label %search
search:
  %current = phi i64 [ %head, %entry ], [ %next, %advance ]
  %empty = icmp eq i64 %current, 0
  br i1 %empty, label %miss, label %compare
compare:
  %base = sub i64 %current, 1
  %term_ptr = getelementptr i64, ptr %scratch, i64 %base
  %actual_term = load i64, ptr %term_ptr, align 1
  %env_index = add i64 %base, 3
  %env_ptr = getelementptr i64, ptr %scratch, i64 %env_index
  %actual_env = load i64, ptr %env_ptr, align 1
  %same_term = icmp eq i64 %actual_term, %term
  %same_env = icmp eq i64 %actual_env, %env
  %same = and i1 %same_term, %same_env
  br i1 %same, label %found, label %advance
found:
  ret i64 %current
advance:
  %next_index = add i64 %base, 2
  %next_ptr = getelementptr i64, ptr %scratch, i64 %next_index
  %next = load i64, ptr %next_ptr, align 1
  br label %search
miss:
  ret i64 0
}
define internal i64 @sigmal.program.memo.find(ptr %scratch, i64 %term, i64 %env) #0 {
entry:
  %head_ptr = call ptr @sigmal.program.memo.head(ptr %scratch, i64 %env)
  %head = load i64, ptr %head_ptr, align 1
  %found = call i64 @sigmal.program.memo.scan(ptr %scratch, i64 %head, i64 %term, i64 %env)
  %miss = icmp eq i64 %found, 0
  %nonroot = icmp ne i64 %env, 0
  %committed_ptr = getelementptr i64, ptr %scratch, i64 5
  %committed = load i64, ptr %committed_ptr, align 1
  %old = icmp ule i64 %env, %committed
  %overlay_needed = and i1 %miss, %nonroot
  %search_overlay = and i1 %overlay_needed, %old
  br i1 %search_overlay, label %overlay, label %done
overlay:
  %root_ptr = getelementptr i64, ptr %scratch, i64 7
  %root = load i64, ptr %root_ptr, align 1
  %overlay_found = call i64 @sigmal.program.memo.scan(ptr %scratch, i64 %root, i64 %term, i64 %env)
  br label %done
done:
  %result = phi i64 [ %found, %entry ], [ %overlay_found, %overlay ]
  ret i64 %result
}
");
        } else {
            ir.push_str(r"define internal i64 @sigmal.program.memo.find(ptr %scratch, i64 %term, i64 %env) #0 {
entry:
  %head_ptr = call ptr @sigmal.program.memo.head(ptr %scratch, i64 %env)
  %head = load i64, ptr %head_ptr, align 1
  br label %search
search:
  %current = phi i64 [ %head, %entry ], [ %next, %advance ]
  %empty = icmp eq i64 %current, 0
  br i1 %empty, label %miss, label %compare
compare:
  %base = sub i64 %current, 1
  %term_ptr = getelementptr i64, ptr %scratch, i64 %base
  %actual_term = load i64, ptr %term_ptr, align 1
  %same = icmp eq i64 %actual_term, %term
  br i1 %same, label %found, label %advance
found:
  ret i64 %current
advance:
  %next_index = add i64 %base, 2
  %next_ptr = getelementptr i64, ptr %scratch, i64 %next_index
  %next = load i64, ptr %next_ptr, align 1
  br label %search
miss:
  ret i64 0
}
");
        }
    }
}
