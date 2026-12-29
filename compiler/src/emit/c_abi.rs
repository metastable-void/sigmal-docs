// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! C records on the x86-64 System V and wasm32 C boundaries.
use super::*;
use crate::{BoundCExport, CAbiType, Export, Target, word_pair};

#[derive(Clone, Copy)]
pub(super) enum Passing {
    Direct,
    ByValue,
    WordPair,
}

pub(super) fn record_align<K>(fields: &[(K, Scalar)]) -> usize {
    if word_pair(fields) { 4 } else { 8 }
}

pub(super) fn direct_result<K: AsRef<str>>(fields: &[(K, Scalar)]) -> String {
    if word_pair(fields) {
        String::from("i64")
    } else if fields.len() == 1 {
        fields[0].1.abi().to_string()
    } else {
        record_type(fields)
    }
}

pub(super) fn pack_word_pair(ir: &mut String, first: &str, second: &str, name: &str) -> String {
    writeln!(ir, "  %{name}_lo = zext i32 {first} to i64").unwrap();
    writeln!(ir, "  %{name}_hi = zext i32 {second} to i64").unwrap();
    writeln!(ir, "  %{name}_shift = shl i64 %{name}_hi, 32").unwrap();
    writeln!(ir, "  %{name} = or i64 %{name}_lo, %{name}_shift").unwrap();
    format!("%{name}")
}

pub(super) fn unpack_word_pair(ir: &mut String, source: &str, name: &str) -> [String; 2] {
    writeln!(ir, "  %{name}_lo = trunc i64 {source} to i32").unwrap();
    writeln!(ir, "  %{name}_shift = lshr i64 {source}, 32").unwrap();
    writeln!(ir, "  %{name}_hi = trunc i64 %{name}_shift to i32").unwrap();
    [format!("%{name}_lo"), format!("%{name}_hi")]
}

fn argument(k: &mut Kernel, ty: CAbiType<'_>, flat: &mut Vec<(Id, Scalar)>) -> Result<(Id, Id)> {
    match ty {
        CAbiType::Scalar(ty) => {
            let var = k.put(Node::Var)?;
            flat.push((var, ty));
            Ok((var, ty.ty()))
        }
        CAbiType::Record(fields) => {
            let expected = record_row(k, fields)?;
            let mut values = Vec::new();
            for &(key, ty) in fields {
                let var = k.put(Node::Var)?;
                flat.push((var, ty));
                values.push((key.into(), var));
            }
            Ok((k.put(Node::Record(values))?, expected))
        }
    }
}

fn output(k: &mut Kernel, item: Item, ty: CAbiType<'_>) -> Result<Vec<(Scalar, Id)>> {
    match ty {
        CAbiType::Scalar(scalar) => {
            if !k.equal(item.ty, scalar.ty(), 0)? {
                return Err(Diagnostic::unsupported(
                    "C ABI result type differs from source",
                ));
            }
            Ok(vec![(scalar, item.value)])
        }
        CAbiType::Record(fields) => {
            let (value, row) = crate::check::export_record(k, item)?;
            let expected = record_row(k, fields)?;
            let actual = k.put(Node::Row(row))?;
            if !k.equal(actual, expected, 0)? {
                return Err(Diagnostic::unsupported(
                    "C record result differs from source",
                ));
            }
            let mut outputs = Vec::new();
            for &(key, scalar) in fields {
                outputs.push((scalar, k.project(value, &key.into())?));
            }
            Ok(outputs)
        }
    }
}

fn helper_name(export: &str, number: usize) -> String {
    let mut name = format!("SigmalRecordOutput{number}");
    if name == export {
        name.push('_');
    }
    name
}

fn helper(
    k: &mut Kernel,
    flat: &[(Id, Scalar)],
    value: Id,
    ty: Scalar,
    number: usize,
    export: &str,
    target: Target,
) -> Result<String> {
    let mut body = value;
    let mut result = ty.ty();
    for &(var, scalar) in flat.iter().rev() {
        body = k.put(Node::Lam { var, body })?;
        result = k.put(Node::Pi {
            var,
            domain: scalar.ty(),
            result,
        })?;
    }
    let name = helper_name(export, number);
    let types: Vec<_> = flat.iter().map(|&(_, ty)| ty).collect();
    let bound = Export::new(&name, types.len()).with_scalars(&types, ty)?;
    let ir = calls::function(
        k,
        Item {
            value: body,
            ty: result,
        },
        &bound,
        &mut BTreeSet::new(),
        Some(target),
    )?;
    Ok(ir.replacen("define ", "define internal ", 1))
}

pub(super) fn indirect_result(fields: usize, target: Target) -> Result<bool> {
    match target {
        Target::Wasm32 => Ok(fields > 1),
        Target::X86_64 => Ok(fields > 2),
        Target::WindowsX86_64 => Err(Diagnostic::unsupported(
            "C records do not support the Windows x64 ABI",
        )),
        Target::AArch64 => Err(Diagnostic::unsupported(
            "C records do not support the AArch64 ABI yet",
        )),
    }
}

pub(super) fn passing(
    parameters: &[CAbiType<'_>],
    sret: bool,
    target: Target,
) -> Result<Vec<Passing>> {
    match target {
        Target::Wasm32 => {
            return Ok(parameters
                .iter()
                .map(|ty| match ty {
                    CAbiType::Record(fields) if fields.len() > 1 => Passing::ByValue,
                    _ => Passing::Direct,
                })
                .collect());
        }
        Target::X86_64 => (),
        Target::WindowsX86_64 => {
            return Err(Diagnostic::unsupported(
                "C records do not support the Windows x64 ABI",
            ));
        }
        Target::AArch64 => {
            return Err(Diagnostic::unsupported(
                "C records do not support the AArch64 ABI yet",
            ));
        }
    }
    let mut gpr = usize::from(sret);
    let mut xmm = 0;
    let mut modes = Vec::new();
    for &ty in parameters {
        match ty {
            CAbiType::Scalar(Scalar::Float32 | Scalar::Float64) => {
                xmm = (xmm + 1).min(8);
                modes.push(Passing::Direct);
            }
            CAbiType::Scalar(_) => {
                gpr = (gpr + 1).min(6);
                modes.push(Passing::Direct);
            }
            CAbiType::Record(fields) => {
                if word_pair(fields) {
                    gpr = (gpr + 1).min(6);
                    modes.push(Passing::WordPair);
                    continue;
                }
                let integers = fields
                    .iter()
                    .filter(|(_, ty)| !matches!(ty, Scalar::Float32 | Scalar::Float64))
                    .count();
                let floats = fields.len() - integers;
                if fields.len() <= 2 && gpr + integers <= 6 && xmm + floats <= 8 {
                    gpr += integers;
                    xmm += floats;
                    modes.push(Passing::Direct);
                } else {
                    modes.push(Passing::ByValue);
                }
            }
        }
    }
    Ok(modes)
}

pub(crate) fn c_abi_ir(unit: &Checked, bound: &BoundCExport<'_>, target: Target) -> Result<String> {
    if (unit.has_contracts || unit.package_evidence)
        && (bound
            .parameters
            .iter()
            .any(|ty| matches!(ty, CAbiType::Record(_)))
            || matches!(bound.result, CAbiType::Record(_)))
    {
        return Err(Diagnostic::unsupported(
            "C record export needs explicit ownership grants for contract or package evidence",
        ));
    }
    let mut k = unit.kernel.clone();
    let mut item = unit.result;
    let mut flat = Vec::new();
    for (i, &ty) in bound.parameters.iter().enumerate() {
        let Node::Pi {
            var,
            domain,
            result,
        } = *k.get(item.ty)
        else {
            return Err(Diagnostic::unsupported(format!(
                "C ABI export expects source parameter {}",
                i + 1
            )));
        };
        let (raw, expected) = argument(&mut k, ty, &mut flat)?;
        let arg = if k.equal(domain, expected, 0)? {
            Some(raw)
        } else if matches!(ty, CAbiType::Record(_)) {
            crate::check::import_record(
                &mut k,
                domain,
                Item {
                    value: raw,
                    ty: expected,
                },
            )?
        } else {
            None
        }
        .ok_or_else(|| {
            Diagnostic::unsupported(format!("C ABI parameter {} differs from source", i + 1))
        })?;
        item.ty = k.replace(result, var, arg, 0)?;
        item.value = k.apply(item.value, arg, 0)?;
    }
    let outputs = output(&mut k, item, bound.result)?;
    let mut ir = String::new();
    for (i, ty) in bound.parameters.iter().enumerate() {
        if let CAbiType::Record(fields) = ty {
            writeln!(ir, "%sigmal_arg{i} = type {}", record_type(fields)).unwrap();
        }
    }
    let sret = indirect_result(
        match bound.result {
            CAbiType::Record(fields) => fields.len(),
            CAbiType::Scalar(_) => 0,
        },
        target,
    )?;
    if let CAbiType::Record(fields) = bound.result {
        writeln!(ir, "%sigmal_result = type {}", record_type(fields)).unwrap();
    }
    // DECISION(2026-12-24): Compile each record result field through the scalar emitter. Why: pure projections need no runtime record representation. Rejected: adding aggregate SSA lowering here (a larger backend change).
    // shortcut: shared pure work may be repeated across fields, add aggregate SSA lowering if that cost becomes material.
    for (i, &(ty, value)) in outputs.iter().enumerate() {
        ir.push_str(&helper(
            &mut k,
            &flat,
            value,
            ty,
            i,
            bound.export.name,
            target,
        )?);
    }

    let result_type = match bound.result {
        CAbiType::Scalar(ty) => {
            let mut result = String::new();
            calls::abi_result(&mut result, ty, target);
            result
        }
        CAbiType::Record(fields) if !sret => direct_result(fields),
        CAbiType::Record(_) => String::from("void"),
    };
    write!(ir, "define {result_type} @{}(", bound.export.name).unwrap();
    let mut parameters = Vec::new();
    if sret {
        parameters.push(format!(
            "ptr sret(%sigmal_result) align {} %out",
            record_align(match bound.result {
                CAbiType::Record(fields) => fields,
                _ => unreachable!(),
            })
        ));
    }
    let modes = passing(&bound.parameters, sret, target)?;
    let mut index = 0;
    for (i, (&ty, mode)) in bound.parameters.iter().zip(&modes).enumerate() {
        match (ty, mode) {
            (CAbiType::Scalar(scalar), _) => {
                let mut parameter = String::new();
                calls::abi_parameter(&mut parameter, scalar, target);
                parameters.push(format!("{parameter} %flat{index}"));
                index += 1;
            }
            (CAbiType::Record(fields), Passing::Direct) => {
                for &(_, scalar) in fields.iter() {
                    parameters.push(format!("{} %flat{index}", scalar.abi()));
                    index += 1;
                }
            }
            (CAbiType::Record(_), Passing::WordPair) => {
                parameters.push(format!("i64 %arg{i}"));
                index += 2;
            }
            (CAbiType::Record(fields), Passing::ByValue) => {
                parameters.push(format!(
                    "ptr byval(%sigmal_arg{i}) align {} %arg{i}",
                    record_align(fields)
                ));
                index += fields.len();
            }
        }
    }
    ir.push_str(&parameters.join(", "));
    ir.push_str(") {\nentry:\n");
    index = 0;
    for (i, (&ty, mode)) in bound.parameters.iter().zip(&modes).enumerate() {
        match (ty, mode) {
            (CAbiType::Scalar(_), _) => index += 1,
            (CAbiType::Record(fields), Passing::Direct) => index += fields.len(),
            (CAbiType::Record(_), Passing::WordPair) => {
                let names = unpack_word_pair(&mut ir, &format!("%arg{i}"), &format!("arg{i}"));
                writeln!(ir, "  %flat{index} = add i32 {}, 0", names[0]).unwrap();
                writeln!(ir, "  %flat{} = add i32 {}, 0", index + 1, names[1]).unwrap();
                index += 2;
            }
            (CAbiType::Record(fields), Passing::ByValue) => {
                for (field, &(_, scalar)) in fields.iter().enumerate() {
                    writeln!(ir, "  %field{index} = getelementptr %sigmal_arg{i}, ptr %arg{i}, i32 0, i32 {field}").unwrap();
                    writeln!(
                        ir,
                        "  %flat{index} = load {}, ptr %field{index}, align {}",
                        scalar.abi(),
                        record_align(fields)
                    )
                    .unwrap();
                    index += 1;
                }
            }
        }
    }
    let inputs = flat
        .iter()
        .enumerate()
        .map(|(i, &(_, ty))| {
            let mut input = String::new();
            calls::abi_parameter(&mut input, ty, target);
            format!("{input} %flat{i}")
        })
        .collect::<Vec<_>>()
        .join(", ");
    for (i, &(ty, _)) in outputs.iter().enumerate() {
        let name = helper_name(bound.export.name, i);
        if ty == Scalar::Unit {
            writeln!(ir, "  call void @{name}({inputs})").unwrap();
        } else {
            write!(ir, "  %result{i} = call ").unwrap();
            calls::abi_result(&mut ir, ty, target);
            writeln!(ir, " @{name}({inputs})").unwrap();
        }
    }
    match bound.result {
        CAbiType::Scalar(Scalar::Unit) => ir.push_str("  ret void\n"),
        CAbiType::Scalar(ty) => writeln!(ir, "  ret {} %result0", ty.abi()).unwrap(),
        CAbiType::Record(fields) if word_pair(fields) && !sret => {
            let packed = pack_word_pair(&mut ir, "%result0", "%result1", "result_pair");
            writeln!(ir, "  ret i64 {packed}").unwrap();
        }
        CAbiType::Record(fields) if fields.len() == 1 => {
            writeln!(ir, "  ret {} %result0", fields[0].1.abi()).unwrap();
        }
        CAbiType::Record(fields) if fields.len() == 2 && !sret => {
            let ty = record_type(fields);
            writeln!(
                ir,
                "  %pair0 = insertvalue {ty} poison, {} %result0, 0",
                fields[0].1.abi()
            )
            .unwrap();
            writeln!(
                ir,
                "  %pair1 = insertvalue {ty} %pair0, {} %result1, 1",
                fields[1].1.abi()
            )
            .unwrap();
            writeln!(ir, "  ret {ty} %pair1").unwrap();
        }
        CAbiType::Record(fields) => {
            for (i, &(_, scalar)) in fields.iter().enumerate() {
                writeln!(
                    ir,
                    "  %out_field{i} = getelementptr %sigmal_result, ptr %out, i32 0, i32 {i}"
                )
                .unwrap();
                writeln!(
                    ir,
                    "  store {} %result{i}, ptr %out_field{i}, align {}",
                    scalar.abi(),
                    record_align(fields)
                )
                .unwrap();
            }
            ir.push_str("  ret void\n");
        }
    }
    ir.push_str("}\n");
    Ok(ir)
}
