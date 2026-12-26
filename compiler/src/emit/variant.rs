// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Lower a checked family fold over caller-owned, child-before-parent nodes.
// DECISION(2026-12-27): Use one node stream for flat and directly recursive variants. Why: a checked fold can use caller-owned storage without an allocator. Rejected: a separate flat variant ABI (it duplicates the boundary).
use super::*;
use crate::{
    VariantField,
    kernel::{Children, Symbol},
};

fn field_scalar(ty: Id) -> Option<(Scalar, u32)> {
    Some(match ty {
        BOOL => (Scalar::Bool, 1),
        U8 => (Scalar::U8, 8),
        I8 => (Scalar::I8, 8),
        U16 => (Scalar::U16, 16),
        I16 => (Scalar::I16, 16),
        U32 => (Scalar::U32, 32),
        I32 => (Scalar::I32, 32),
        FLOAT32 => (Scalar::Float32, 32),
        U64 => (Scalar::U64, 64),
        I64 => (Scalar::I64, 64),
        FLOAT64 => (Scalar::Float64, 64),
        _ => return None,
    })
}

enum ArmField {
    Scalar { slot: Id, scalar: Scalar, bits: u32 },
    Child { answer: Option<Id> },
}

struct Arm {
    fields: Vec<ArmField>,
    value: Id,
}

fn arms(k: &mut Kernel, unit: &Checked, cases: &[(&str, &[VariantField])]) -> Result<Vec<Arm>> {
    let Node::Pi {
        var,
        domain,
        result,
    } = *k.get(unit.result.ty)
    else {
        return Err(Diagnostic::unsupported(
            "variant export needs one family parameter",
        ));
    };
    let input = k.put(Node::Var)?;
    let result = k.replace(result, var, input, 0)?;
    if !k.equal(result, U32, 0)? {
        return Err(Diagnostic::unsupported("variant export must return U32"));
    }
    let action = k.apply(unit.result.value, input, 0)?;
    let (subject, elim) = match k.get(action) {
        Node::Cases { subject, elim } => (*subject, elim.clone()),
        _ => {
            return Err(Diagnostic::unsupported(
                "variant export needs one direct match on its input",
            ));
        }
    };
    let (head, params) = k.spine(domain)?;
    let (parameters, constructor_count) = match k.get(head) {
        Node::Family(def) => (def.parameters, def.constructors.len()),
        _ => {
            return Err(Diagnostic::unsupported(
                "variant parameter must be a family",
            ));
        }
    };
    if subject != input
        || !k.equal(elim.family, domain, 0)?
        || parameters != params.len()
        || constructor_count == 0
        || constructor_count != cases.len()
    {
        return Err(Diagnostic::unsupported(
            "variant tags must cover one closed, unindexed family",
        ));
    }

    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for &(tag, expected) in cases {
        let index = k
            .family(head)?
            .index(&Symbol::Text(tag.into()))
            .map_err(|_| Diagnostic::unsupported(format!("unknown variant constructor {tag}")))?;
        if !seen.insert(index) {
            return Err(Diagnostic::unsupported("duplicate variant constructor tag"));
        }
        let (constructor, fields) = k.open_constructor(head, &params, index)?;
        if !k.equal(constructor.ty, domain, 0)? {
            return Err(Diagnostic::unsupported(
                "variant constructor does not return the input family",
            ));
        }
        if fields.len() != expected.len() {
            return Err(Diagnostic::unsupported(format!(
                "variant constructor {tag} field count differs from export"
            )));
        }
        let field_ids: Vec<_> = fields.iter().map(|&(slot, _)| slot).collect();
        let mut child_ids = Vec::new();
        for (slot, shape) in k.children(domain, index, &field_ids, 0)? {
            match shape {
                Children::Leaf(child) if child.value == slot && k.equal(child.ty, domain, 0)? => {
                    child_ids.push(slot);
                }
                _ => {
                    return Err(Diagnostic::unsupported(
                        "variant export needs direct recursive fields",
                    ));
                }
            }
        }
        let mut arm_fields = Vec::new();
        for ((slot, ty), &required) in fields.into_iter().zip(expected) {
            if child_ids.contains(&slot) {
                if required != VariantField::Child {
                    return Err(Diagnostic::unsupported(format!(
                        "variant constructor {tag} field type differs from export"
                    )));
                }
                arm_fields.push(ArmField::Child { answer: None });
            } else {
                let (scalar, bits) = field_scalar(ty).ok_or_else(|| {
                    Diagnostic::unsupported(format!(
                        "variant constructor {tag} has a non-scalar field"
                    ))
                })?;
                if required != VariantField::Scalar(scalar) {
                    return Err(Diagnostic::unsupported(format!(
                        "variant constructor {tag} field type differs from export"
                    )));
                }
                arm_fields.push(ArmField::Scalar { slot, scalar, bits });
            }
        }
        let mut args = field_ids.clone();
        if elim.recursive {
            for child in child_ids {
                let child_ty = k.apply_motive(
                    elim.motive,
                    Item {
                        value: child,
                        ty: domain,
                    },
                    0,
                )?;
                if !k.equal(child_ty, U32, 0)? {
                    return Err(Diagnostic::unsupported(
                        "variant recursive answer must be U32",
                    ));
                }
                let answer = k.put(Node::Var)?;
                args.push(answer);
                let position = field_ids
                    .iter()
                    .position(|&id| id == child)
                    .expect("checked child field");
                let ArmField::Child {
                    answer: field_answer,
                } = &mut arm_fields[position]
                else {
                    unreachable!()
                };
                *field_answer = Some(answer);
            }
        }
        let value = k.apply_arguments(elim.arms[index], &args, 0)?;
        let value = k.replace(value, input, constructor.value, 0)?;
        result.push(Arm {
            fields: arm_fields,
            value,
        });
    }
    Ok(result)
}

pub(crate) fn variant_ir(
    unit: &Checked,
    name: &str,
    cases: &[(&str, &[VariantField])],
    target: Target,
) -> Result<String> {
    let mut k = unit.kernel.clone();
    let arms = arms(&mut k, unit, cases)?;
    let size = count_type(target);
    let mut ir = format!(
        "define i32 @{name}(ptr %nodes, {size} %word_count, ptr %scratch, {size} %scratch_cap, ptr %out) {{\n"
    );
    let mut body = Body::new(&mut ir, BTreeMap::new(), target);
    writeln!(
        body.ir,
        "  %variant_cursor_slot = alloca {size}
  %variant_ordinal_slot = alloca {size}
  store {size} 0, ptr %variant_cursor_slot
  store {size} 0, ptr %variant_ordinal_slot
  br label %variant_loop"
    )
    .unwrap();
    body.label("variant_loop".into());
    writeln!(
        body.ir,
        "  %variant_cursor = load {size}, ptr %variant_cursor_slot
  %variant_ordinal = load {size}, ptr %variant_ordinal_slot
  %variant_done = icmp eq {size} %variant_cursor, %word_count
  br i1 %variant_done, label %variant_finish, label %variant_read"
    )
    .unwrap();
    body.label("variant_finish".into());
    writeln!(
        body.ir,
        "  %variant_has_root = icmp ne {size} %variant_ordinal, 0
  br i1 %variant_has_root, label %variant_result, label %variant_invalid"
    )
    .unwrap();
    body.label("variant_result".into());
    writeln!(
        body.ir,
        "  %variant_last = sub {size} %variant_ordinal, 1
  %variant_last_ptr = getelementptr i64, ptr %scratch, {size} %variant_last
  %variant_last_word = load i64, ptr %variant_last_ptr, align 1
  %variant_last_value = trunc i64 %variant_last_word to i32
  store i32 %variant_last_value, ptr %out, align 1
  ret i32 0"
    )
    .unwrap();
    body.label("variant_read".into());
    writeln!(
        body.ir,
        "  %variant_tag_ptr = getelementptr i64, ptr %nodes, {size} %variant_cursor
  %variant_tag = load i64, ptr %variant_tag_ptr, align 1
  switch i64 %variant_tag, label %variant_invalid ["
    )
    .unwrap();
    for i in 0..arms.len() {
        writeln!(body.ir, "    i64 {i}, label %variant_arm{i}").unwrap();
    }
    body.ir.push_str("  ]\n");
    body.label("variant_invalid".into());
    body.ir.push_str("  ret i32 1\n");
    body.label("variant_exhausted".into());
    body.ir.push_str("  ret i32 2\n");

    for (i, arm) in arms.into_iter().enumerate() {
        body.label(format!("variant_arm{i}"));
        writeln!(
            body.ir,
            "  %variant_remaining{i} = sub {size} %word_count, %variant_cursor
  %variant_enough{i} = icmp uge {size} %variant_remaining{i}, {}
  br i1 %variant_enough{i}, label %variant_fields{i}, label %variant_invalid",
            arm.fields.len() + 1
        )
        .unwrap();
        body.label(format!("variant_fields{i}"));
        for (j, field) in arm.fields.iter().enumerate() {
            writeln!(
                body.ir,
                "  %variant_field_ptr{i}_{j} = getelementptr i64, ptr %variant_tag_ptr, i32 {}
  %variant_raw{i}_{j} = load i64, ptr %variant_field_ptr{i}_{j}, align 1",
                j + 1
            )
            .unwrap();
            match field {
                ArmField::Scalar { slot, scalar, bits } => {
                    if *bits < 64 {
                        writeln!(
                            body.ir,
                            "  %variant_field_ok{i}_{j} = icmp ule i64 %variant_raw{i}_{j}, {}
  br i1 %variant_field_ok{i}_{j}, label %variant_field{i}_{j}, label %variant_invalid",
                            (1u64 << bits) - 1
                        )
                        .unwrap();
                        body.label(format!("variant_field{i}_{j}"));
                    }
                    let value = if *bits == 64 {
                        format!("%variant_raw{i}_{j}")
                    } else {
                        let register = format!("%variant_value{i}_{j}");
                        writeln!(
                            body.ir,
                            "  {register} = trunc i64 %variant_raw{i}_{j} to {}",
                            scalar_width(scalar.ty())
                        )
                        .unwrap();
                        register
                    };
                    body.inputs.insert(*slot, (scalar.ty(), value));
                }
                ArmField::Child { answer } => {
                    let ordinal = if size == "i32" {
                        let widened = format!("%variant_ordinal64{i}_{j}");
                        writeln!(body.ir, "  {widened} = zext i32 %variant_ordinal to i64")
                            .unwrap();
                        widened
                    } else {
                        "%variant_ordinal".into()
                    };
                    writeln!(
                        body.ir,
                        "  %variant_child_ok{i}_{j} = icmp ult i64 %variant_raw{i}_{j}, {ordinal}
  br i1 %variant_child_ok{i}_{j}, label %variant_child{i}_{j}, label %variant_invalid"
                    )
                    .unwrap();
                    body.label(format!("variant_child{i}_{j}"));
                    if let Some(answer) = answer {
                        let index = if size == "i32" {
                            let narrowed = format!("%variant_child_index{i}_{j}");
                            writeln!(
                                body.ir,
                                "  {narrowed} = trunc i64 %variant_raw{i}_{j} to i32"
                            )
                            .unwrap();
                            narrowed
                        } else {
                            format!("%variant_raw{i}_{j}")
                        };
                        writeln!(
                            body.ir,
                            "  %variant_child_ptr{i}_{j} = getelementptr i64, ptr %scratch, {size} {index}
  %variant_child_word{i}_{j} = load i64, ptr %variant_child_ptr{i}_{j}, align 1
  %variant_child_value{i}_{j} = trunc i64 %variant_child_word{i}_{j} to i32"
                        )
                        .unwrap();
                        body.inputs
                            .insert(*answer, (U32, format!("%variant_child_value{i}_{j}")));
                    }
                }
            }
        }
        writeln!(
            body.ir,
            "  %variant_room{i} = icmp ult {size} %variant_ordinal, %scratch_cap
  br i1 %variant_room{i}, label %variant_compute{i}, label %variant_exhausted"
        )
        .unwrap();
        body.label(format!("variant_compute{i}"));
        let value = body.scalar_bits_with_folds(&mut k, arm.value, U32, 0)?;
        body.inputs.clear();
        writeln!(
            body.ir,
            "  %variant_answer{i} = zext i32 {value} to i64
  %variant_answer_ptr{i} = getelementptr i64, ptr %scratch, {size} %variant_ordinal
  store i64 %variant_answer{i}, ptr %variant_answer_ptr{i}, align 1
  %variant_cursor_next{i} = add {size} %variant_cursor, {}
  %variant_ordinal_next{i} = add {size} %variant_ordinal, 1
  store {size} %variant_cursor_next{i}, ptr %variant_cursor_slot
  store {size} %variant_ordinal_next{i}, ptr %variant_ordinal_slot
  br label %variant_loop",
            arm.fields.len() + 1
        )
        .unwrap();
    }
    body.finish();
    ir.push_str("}\n");
    Ok(ir)
}
