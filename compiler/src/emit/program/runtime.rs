// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A small explicit evaluator for the checked List U8 term graph.
use super::*;

pub(crate) fn program_ir(unit: &Checked, name: &str, target: Target) -> Result<String> {
    // DECISION(2026-12-27): Keep heap cells and continuation frames in caller scratch. Why: recursive checked programs can exhaust a declared buffer without consuming an unbounded target stack. Rejected: recursive LLVM calls (stack exhaustion has no entry status).
    let mut program = Program::build(unit)?;
    let size = count_type(target);
    let mut ir = format!(
        "define i32 @{name}(ptr %input, {size} %input_len, ptr %output, {size} %output_cap, ptr %output_len, ptr %scratch, {size} %scratch_words) #0 {{\nentry:\n"
    );
    if size == "i32" {
        ir.push_str("  %input_size = zext i32 %input_len to i64\n  %output_size = zext i32 %output_cap to i64\n  %scratch_size = zext i32 %scratch_words to i64\n");
    } else {
        ir.push_str("  %input_size = add i64 %input_len, 0\n  %output_size = add i64 %output_cap, 0\n  %scratch_size = add i64 %scratch_words, 0\n");
    }
    ir.push_str(
        r"  %heap_slot = getelementptr i64, ptr %scratch, i64 0
  %sp_slot = getelementptr i64, ptr %scratch, i64 1
  %pc_slot = getelementptr i64, ptr %scratch, i64 2
  %env_slot = getelementptr i64, ptr %scratch, i64 3
  %value_slot = getelementptr i64, ptr %scratch, i64 4
  %enough = icmp uge i64 %scratch_size, 5
  br i1 %enough, label %decode_start, label %exhausted
decode_start:
  store i64 5, ptr %heap_slot, align 1
  store i64 %scratch_size, ptr %sp_slot, align 1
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
  %node = call i64 @sigmal.program.cons(ptr %scratch, i64 %wide_byte, i64 %dt)
  %decoded = icmp ne i64 %node, 0
  br i1 %decoded, label %decode, label %exhausted
decode_done:
",
    );
    writeln!(
        ir,
        "  %input_env = call i64 @sigmal.program.bind(ptr %scratch, i64 {}, i64 %dt, i64 0)",
        program.input
    )
    .unwrap();
    writeln!(
        ir,
        "  %bound = icmp ne i64 %input_env, 0\n  br i1 %bound, label %run_start, label %exhausted\nrun_start:\n  store i64 {}, ptr %pc_slot, align 1\n  store i64 %input_env, ptr %env_slot, align 1\n  br label %dispatch\ndispatch:\n  %pc = load i64, ptr %pc_slot, align 1\n  switch i64 %pc, label %invalid [",
        program.root
    )
    .unwrap();
    for id in program.terms.keys() {
        writeln!(ir, "    i64 {id}, label %term{id}").unwrap();
    }
    ir.push_str("  ]\n");
    program.kernel.spend(ir.len())?;
    let mut charged = ir.len();
    let mut next = program.terms.keys().next_back().copied().unwrap_or(0) + 1;
    for (&id, expr) in &program.terms {
        emit_term(&mut ir, id, expr, &mut program.kernel, &mut next)?;
        program.kernel.spend(ir.len() - charged)?;
        charged = ir.len();
    }
    emit_resume(&mut ir, &program);
    emit_cases(&mut ir, &program);
    emit_output(&mut ir, size);
    ir.push_str("exhausted:\n  ret i32 2\ninvalid:\n  call void @llvm.trap()\n  unreachable\n}\n");
    emit_helpers(&mut ir);
    ir.push_str("declare void @llvm.trap()\nattributes #0 = { \"no-builtins\" }\n");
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
        Expr::Nil => ir.push_str("  store i64 0, ptr %value_slot, align 1\n  br label %resume\n"),
        Expr::Lam(var, body) => {
            writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1\n  %v{id} = call i64 @sigmal.program.closure(ptr %scratch, i64 {var}, i64 {body}, i64 %env{id})\n  %ok{id} = icmp ne i64 %v{id}, 0\n  br i1 %ok{id}, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 %v{id}, ptr %value_slot, align 1\n  br label %resume").unwrap();
        }
        Expr::App(function, arg) => emit_push(ir, id, 1, arg, "0", function),
        Expr::Cons(head, tail) => emit_push(ir, id, 5, tail, "0", head),
        Expr::Case { subject, .. } | Expr::BoolCase { subject, .. } => {
            emit_push(ir, id, 3, id, "0", subject)
        }
    }
    Ok(())
}

fn emit_push(ir: &mut String, id: Id, tag: u8, a: Id, b: &str, next: Id) {
    writeln!(ir, "  %env{id} = load i64, ptr %env_slot, align 1\n  %pushed{id} = call i1 @sigmal.program.push(ptr %scratch, i64 {tag}, i64 {a}, i64 {b}, i64 %env{id})\n  br i1 %pushed{id}, label %term{id}_ready, label %exhausted\nterm{id}_ready:\n  store i64 {next}, ptr %pc_slot, align 1\n  br label %dispatch").unwrap();
}

fn emit_resume(ir: &mut String, program: &Program) {
    ir.push_str(r"resume:
  %sp = load i64, ptr %sp_slot, align 1
  %empty_stack = icmp eq i64 %sp, %scratch_size
  br i1 %empty_stack, label %output_count_start, label %resume_frame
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
    i64 5, label %after_head
    i64 6, label %after_tail
  ]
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
  %child_pop = add i64 %sp, 4
  store i64 %child_pop, ptr %sp_slot, align 1
  switch i64 %child_case, label %invalid [
");
    for (&id, expr) in &program.terms {
        if matches!(
            expr,
            Expr::Case {
                answer: Some(_),
                ..
            }
        ) {
            writeln!(ir, "    i64 {id}, label %child_case{id}").unwrap();
        }
    }
    ir.push_str(
        r"  ]
after_head:
  %head_value = load i64, ptr %value_slot, align 1
  %head_tail = load i64, ptr %frame_a_ptr, align 1
  %head_env = load i64, ptr %frame_env_ptr, align 1
  store i64 6, ptr %frame_tag_ptr, align 1
  store i64 %head_value, ptr %frame_b_ptr, align 1
  store i64 %head_tail, ptr %pc_slot, align 1
  store i64 %head_env, ptr %env_slot, align 1
  br label %dispatch
after_tail:
  %tail_value = load i64, ptr %value_slot, align 1
  %saved_head = load i64, ptr %frame_b_ptr, align 1
  %tail_pop = add i64 %sp, 4
  store i64 %tail_pop, ptr %sp_slot, align 1
  %new_cons = call i64 @sigmal.program.cons(ptr %scratch, i64 %saved_head, i64 %tail_value)
  %cons_ok = icmp ne i64 %new_cons, 0
  br i1 %cons_ok, label %cons_ready, label %exhausted
cons_ready:
  store i64 %new_cons, ptr %value_slot, align 1
  br label %resume
",
    );
}

fn emit_cases(ir: &mut String, program: &Program) {
    ir.push_str("case_dispatch:\n  %case_id = load i64, ptr %pc_slot, align 1\n  %case_value = load i64, ptr %value_slot, align 1\n  %case_env = load i64, ptr %env_slot, align 1\n  switch i64 %case_id, label %invalid [\n");
    for (&id, expr) in &program.terms {
        if matches!(expr, Expr::Case { .. } | Expr::BoolCase { .. }) {
            writeln!(ir, "    i64 {id}, label %case{id}").unwrap();
        }
    }
    ir.push_str("  ]\n");
    for (&id, expr) in &program.terms {
        if let Expr::BoolCase { no, yes, .. } = *expr {
            writeln!(ir, "case{id}:\n  %case{id}_no = icmp eq i64 %case_value, {}\n  br i1 %case{id}_no, label %case{id}_false, label %case{id}_true\ncase{id}_false:\n  store i64 {no}, ptr %pc_slot, align 1\n  br label %dispatch\ncase{id}_true:\n  store i64 {yes}, ptr %pc_slot, align 1\n  br label %dispatch", bool_index(false)).unwrap();
            continue;
        }
        let Expr::Case { nil, answer, .. } = *expr else {
            continue;
        };
        writeln!(ir, "case{id}:\n  %case{id}_nil = icmp eq i64 %case_value, 0\n  br i1 %case{id}_nil, label %case{id}_empty, label %case{id}_filled\ncase{id}_empty:\n  store i64 {nil}, ptr %pc_slot, align 1\n  br label %dispatch\ncase{id}_filled:").unwrap();
        if answer.is_some() {
            writeln!(ir, "  %case{id}_pushed = call i1 @sigmal.program.push(ptr %scratch, i64 4, i64 {id}, i64 %case_value, i64 %case_env)\n  br i1 %case{id}_pushed, label %case{id}_child, label %exhausted\ncase{id}_child:\n  %case{id}_base = sub i64 %case_value, 1\n  %case{id}_tail_index = add i64 %case{id}_base, 2\n  %case{id}_tail_ptr = getelementptr i64, ptr %scratch, i64 %case{id}_tail_index\n  %case{id}_tail = load i64, ptr %case{id}_tail_ptr, align 1\n  store i64 %case{id}_tail, ptr %value_slot, align 1\n  store i64 {id}, ptr %pc_slot, align 1\n  br label %case_dispatch\nchild_case{id}:").unwrap();
            emit_cons_arm(
                ir,
                &format!("child{id}"),
                expr,
                "%child_cons",
                "%child_env",
                Some("%child_answer"),
            );
        } else {
            emit_cons_arm(
                ir,
                &format!("plain{id}"),
                expr,
                "%case_value",
                "%case_env",
                None,
            );
        }
    }
}

fn emit_cons_arm(
    ir: &mut String,
    prefix: &str,
    expr: &Expr,
    cons_ref: &str,
    parent_env: &str,
    answer_value: Option<&str>,
) {
    let Expr::Case {
        cons: body,
        byte,
        tail,
        answer,
        ..
    } = *expr
    else {
        unreachable!()
    };
    writeln!(ir, "  %{prefix}_base = sub i64 {cons_ref}, 1\n  %{prefix}_byte_index = add i64 %{prefix}_base, 1\n  %{prefix}_tail_index = add i64 %{prefix}_base, 2\n  %{prefix}_byte_ptr = getelementptr i64, ptr %scratch, i64 %{prefix}_byte_index\n  %{prefix}_tail_ptr = getelementptr i64, ptr %scratch, i64 %{prefix}_tail_index\n  %{prefix}_byte = load i64, ptr %{prefix}_byte_ptr, align 1\n  %{prefix}_tail = load i64, ptr %{prefix}_tail_ptr, align 1\n  %{prefix}_env_byte = call i64 @sigmal.program.bind(ptr %scratch, i64 {byte}, i64 %{prefix}_byte, i64 {parent_env})\n  %{prefix}_ok_byte = icmp ne i64 %{prefix}_env_byte, 0\n  br i1 %{prefix}_ok_byte, label %{prefix}_bind_tail, label %exhausted\n{prefix}_bind_tail:\n  %{prefix}_env_tail = call i64 @sigmal.program.bind(ptr %scratch, i64 {tail}, i64 %{prefix}_tail, i64 %{prefix}_env_byte)\n  %{prefix}_ok_tail = icmp ne i64 %{prefix}_env_tail, 0\n  br i1 %{prefix}_ok_tail, label %{prefix}_tail_ready, label %exhausted\n{prefix}_tail_ready:").unwrap();
    let final_env = if let (Some(answer), Some(value)) = (answer, answer_value) {
        writeln!(ir, "  %{prefix}_env_answer = call i64 @sigmal.program.bind(ptr %scratch, i64 {answer}, i64 {value}, i64 %{prefix}_env_tail)\n  %{prefix}_ok_answer = icmp ne i64 %{prefix}_env_answer, 0\n  br i1 %{prefix}_ok_answer, label %{prefix}_answer_ready, label %exhausted\n{prefix}_answer_ready:").unwrap();
        format!("%{prefix}_env_answer")
    } else {
        format!("%{prefix}_env_tail")
    };
    writeln!(ir, "  store i64 {body}, ptr %pc_slot, align 1\n  store i64 {final_env}, ptr %env_slot, align 1\n  br label %dispatch").unwrap();
}

fn emit_output(ir: &mut String, size: &str) {
    ir.push_str(
        r"output_count_start:
  %output_result = load i64, ptr %value_slot, align 1
  br label %output_count
output_count:
  %count_ref = phi i64 [ %output_result, %output_count_start ], [ %count_tail, %output_count_more ]
  %count_i = phi i64 [ 0, %output_count_start ], [ %count_next, %output_count_more ]
  %count_done = icmp eq i64 %count_ref, 0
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
    if size == "i32" {
        ir.push_str("output_success:\n  %written_len = trunc i64 %count_i to i32\n  store i32 %written_len, ptr %output_len, align 1\n  ret i32 0\n");
    } else {
        ir.push_str(
            "output_success:\n  store i64 %count_i, ptr %output_len, align 1\n  ret i32 0\n",
        );
    }
}

fn emit_helpers(ir: &mut String) {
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
define internal i1 @sigmal.program.push(ptr %scratch, i64 %tag, i64 %a, i64 %b, i64 %env) #0 {
entry:
  %heap_ptr = getelementptr i64, ptr %scratch, i64 0
  %sp_ptr = getelementptr i64, ptr %scratch, i64 1
  %heap = load i64, ptr %heap_ptr, align 1
  %sp = load i64, ptr %sp_ptr, align 1
  %ordered = icmp uge i64 %sp, %heap
  %free = sub i64 %sp, %heap
  %room = icmp uge i64 %free, 4
  %ok = and i1 %ordered, %room
  br i1 %ok, label %ready, label %full
ready:
  %base = sub i64 %sp, 4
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
  %reference = call i64 @sigmal.program.alloc(ptr %scratch, i64 3)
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
  ret i64 %reference
full:
  ret i64 0
}
define internal i64 @sigmal.program.cons(ptr %scratch, i64 %byte, i64 %tail) #0 {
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
  store i64 1, ptr %tag_ptr, align 1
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
",
    );
}
