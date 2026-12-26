// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Open a checked constructor before lowering a scalar result.
use super::*;
use crate::kernel::Symbol;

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

struct Arm {
    fields: Vec<(Id, Scalar, u32)>,
    value: Id,
}

pub(crate) fn variant_ir(
    unit: &Checked,
    name: &str,
    cases: &[(&str, &[Scalar])],
    target: Target,
) -> Result<String> {
    let mut k = unit.kernel.clone();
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
    let (head, params) = k.spine(domain)?;
    let Node::Family(def) = k.get(head) else {
        return Err(Diagnostic::unsupported(
            "variant parameter must be a family",
        ));
    };
    if def.parameters != params.len()
        || def.constructors.is_empty()
        || def.constructors.len() != cases.len()
    {
        return Err(Diagnostic::unsupported(
            "variant tags must cover one closed, unindexed family",
        ));
    }
    let mut seen = BTreeSet::new();
    let mut arms = Vec::new();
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
        let mut slots = Vec::new();
        for ((slot, ty), &required) in fields.into_iter().zip(expected) {
            let (scalar, bits) = field_scalar(ty).ok_or_else(|| {
                Diagnostic::unsupported(format!("variant constructor {tag} has a non-scalar field"))
            })?;
            if scalar != required {
                return Err(Diagnostic::unsupported(format!(
                    "variant constructor {tag} field type differs from export"
                )));
            }
            slots.push((slot, scalar, bits));
        }
        let value = k.replace(action, input, constructor.value, 0)?;
        arms.push(Arm {
            fields: slots,
            value,
        });
    }

    let size = count_type(target);
    let mut ir =
        format!("define i32 @{name}(i32 %tag, ptr %fields, {size} %field_count, ptr %out) {{\n");
    let mut body = Body::new(&mut ir, BTreeMap::new(), target);
    writeln!(body.ir, "  switch i32 %tag, label %invalid [").unwrap();
    for i in 0..arms.len() {
        writeln!(body.ir, "    i32 {i}, label %arm{i}").unwrap();
    }
    writeln!(body.ir, "  ]").unwrap();
    body.label("invalid".into());
    body.ir.push_str("  ret i32 1\n");
    for (i, arm) in arms.into_iter().enumerate() {
        body.label(format!("arm{i}"));
        writeln!(
            body.ir,
            "  %length_ok{i} = icmp eq {size} %field_count, {}\n  br i1 %length_ok{i}, label %arm{i}_fields, label %invalid",
            arm.fields.len()
        )
        .unwrap();
        body.label(format!("arm{i}_fields"));
        for (j, (slot, scalar, bits)) in arm.fields.into_iter().enumerate() {
            writeln!(
                body.ir,
                "  %field_ptr{i}_{j} = getelementptr i64, ptr %fields, {size} {j}\n  %field_raw{i}_{j} = load i64, ptr %field_ptr{i}_{j}, align 1"
            )
            .unwrap();
            if bits < 64 {
                writeln!(
                    body.ir,
                    "  %field_ok{i}_{j} = icmp ule i64 %field_raw{i}_{j}, {}\n  br i1 %field_ok{i}_{j}, label %arm{i}_field{j}, label %invalid",
                    (1u64 << bits) - 1
                )
                .unwrap();
                body.label(format!("arm{i}_field{j}"));
            }
            let width = scalar_width(scalar.ty());
            let value = if bits == 64 {
                format!("%field_raw{i}_{j}")
            } else {
                let register = format!("%field_value{i}_{j}");
                writeln!(
                    body.ir,
                    "  {register} = trunc i64 %field_raw{i}_{j} to {width}"
                )
                .unwrap();
                register
            };
            body.inputs.insert(slot, (scalar.ty(), value));
        }
        let result = body.scalar_bits_with_folds(&mut k, arm.value, U32, 0)?;
        writeln!(
            body.ir,
            "  store i32 {result}, ptr %out, align 1\n  ret i32 0"
        )
        .unwrap();
        body.inputs.clear();
    }
    body.finish();
    ir.push_str("}\n");
    Ok(ir)
}
