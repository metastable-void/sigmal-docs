// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Command options shared by sigmalc and the freestanding test kernels.
//! The host supplies ordered object inputs and keeps its own storage handles.
extern crate alloc;

use self::alloc::{boxed::Box, vec::Vec};
use core::error::Error;
use sigmal::{
    BoundExport, Checked, Diagnostic, Export, FieldExport, Operation, ProviderResult,
    RecordExports, Scalar, Startup, Target,
};

pub fn digest(text: &str) -> Result<[u8; 32], &'static str> {
    let error = "expected 64 hex digits for a proof package digest";
    if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(error);
    }
    let mut hash = [0; 32];
    for (i, b) in hash.iter_mut().enumerate() {
        *b = u8::from_str_radix(&text[i * 2..i * 2 + 2], 16).map_err(|_| error)?;
    }
    Ok(hash)
}

fn scalar(name: &str) -> Result<Scalar, &'static str> {
    match name {
        "U8" => Ok(Scalar::U8),
        "U16" => Ok(Scalar::U16),
        "U32" => Ok(Scalar::U32),
        "U64" => Ok(Scalar::U64),
        "I8" => Ok(Scalar::I8),
        "I16" => Ok(Scalar::I16),
        "I32" => Ok(Scalar::I32),
        "I64" => Ok(Scalar::I64),
        "Bool" => Ok(Scalar::Bool),
        "Unit" => Ok(Scalar::Unit),
        "Float32" => Ok(Scalar::Float32),
        "Float64" => Ok(Scalar::Float64),
        _ => Err(
            "expected Bool, U8, U16, U32, U64, I8, I16, I32, I64, Float32, Float64 or result-only Unit in scalar signature",
        ),
    }
}

type VariantCases<'a> = Vec<(&'a str, Vec<sigmal::VariantField>)>;

fn variant_cases(keys: &str) -> Result<VariantCases<'_>, Box<dyn Error>> {
    let mut tags = Vec::new();
    for case in keys.split(',') {
        let (key, fields) = case.split_once(':').unwrap_or((case, ""));
        if key.is_empty() || (case.contains(':') && fields.is_empty()) {
            return Err("variant constructor needs a key and complete field types".into());
        }
        let fields = if fields.is_empty() {
            Vec::new()
        } else {
            fields
                .split('+')
                .map(|field| {
                    if field == "Self" {
                        Ok(sigmal::VariantField::Child)
                    } else {
                        scalar(field).map(sigmal::VariantField::Scalar)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        tags.push((key, fields));
    }
    if tags.len() > 64 {
        return Err("variant export needs 1 to 64 constructor keys".into());
    }
    Ok(tags)
}

#[derive(Clone, Copy)]
pub enum Format {
    Ir,
    SliceIr(Target),
    Object(Target),
    Link(Target),
    Executable(Target),
}

impl Format {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "ir" => Self::Ir,
            "wasm32-ir" => Self::SliceIr(Target::Wasm32),
            "x86_64-ir" => Self::SliceIr(Target::X86_64),
            "windows-x86_64-ir" => Self::SliceIr(Target::WindowsX86_64),
            "aarch64-ir" => Self::SliceIr(Target::AArch64),
            "wasm32-object" => Self::Object(Target::Wasm32),
            "x86_64-object" => Self::Object(Target::X86_64),
            "windows-x86_64-object" => Self::Object(Target::WindowsX86_64),
            "aarch64-object" => Self::Object(Target::AArch64),
            "wasm32" => Self::Link(Target::Wasm32),
            "x86_64" => Self::Link(Target::X86_64),
            "windows-x86_64" => Self::Link(Target::WindowsX86_64),
            "aarch64" => Self::Link(Target::AArch64),
            "x86_64-exe" => Self::Executable(Target::X86_64),
            "windows-x86_64-exe" => Self::Executable(Target::WindowsX86_64),
            "aarch64-exe" => Self::Executable(Target::AArch64),
            _ => return None,
        })
    }
}

enum Binding<'a> {
    Function(BoundExport<'a>),
    Record(RecordExports<'a>),
    Slice(Export<'a>),
    Nat(Export<'a>),
    NatProgram(Export<'a>),
    IntProgram(Export<'a>),
    List(Export<'a>),
    Program(Export<'a>),
    Retained(Export<'a>),
    Session(Export<'a>),
    Variant(Export<'a>, VariantCases<'a>, Scalar),
    VariantResult(Export<'a>, VariantCases<'a>),
    VariantMap(Export<'a>, VariantCases<'a>, VariantCases<'a>),
    Objects(Vec<&'a str>),
}

pub struct Build<'a> {
    format: Format,
    binding: Binding<'a>,
    startup: Option<Startup>,
    output_bytes: usize,
}

pub(crate) fn digits(text: &str, error: &'static str) -> Result<usize, &'static str> {
    if !text.bytes().all(|c| c.is_ascii_digit()) {
        return Err(error);
    }
    text.parse().map_err(|_| error)
}

fn buffered_target(
    format: Format,
    options: &[(&str, &str)],
) -> Result<(Target, usize), Box<dyn Error>> {
    let target = match format {
        Format::SliceIr(target) | Format::Object(target) | Format::Link(target) => target,
        _ => {
            return Err(
                "a buffered export needs target-specific IR, an object, or linked output".into(),
            );
        }
    };
    let limit = match options {
        [] => usize::MAX,
        [("--max-link-bytes", value)] if matches!(format, Format::Link(_)) => {
            digits(value, "invalid link size limit")?
        }
        _ if matches!(format, Format::Link(_)) => {
            return Err("a buffered link accepts only one --max-link-bytes option".into());
        }
        _ => return Err("a buffered IR or object export takes no options".into()),
    };
    Ok((target, limit))
}

fn operation<'a>(option: &str, value: &'a str) -> Result<(&'a str, Operation), &'static str> {
    Ok(match option {
        "--load-u8" => (value, Operation::LoadU8),
        "--read-register-u32" => (value, Operation::ReadRegisterU32),
        "--fold-u8" => (value, Operation::FoldU8),
        "--repeat" => (value, Operation::Repeat),
        "--store-u8" => (value, Operation::StoreU8),
        "--write-register-u32" => (value, Operation::WriteRegisterU32),
        "--call-u32" | "--callback-u32" => {
            let (name, count) = value.rsplit_once('/').ok_or("expected NAME/ARITY")?;
            let arity = digits(count, "invalid call arity")?;
            let op = if option == "--call-u32" {
                Operation::CallU32(arity)
            } else {
                Operation::CallbackU32(arity)
            };
            (name, op)
        }
        _ => return Err("unknown operation binding"),
    })
}

fn signature_types(parameters: &str, result: &str) -> Result<(Vec<Scalar>, Scalar), &'static str> {
    let mut types = Vec::new();
    if !parameters.is_empty() {
        for parameter in parameters.split(',') {
            types.push(scalar(parameter)?);
            if types.len() > 64 {
                return Err("signature arity exceeds 64");
            }
        }
    }
    Ok((types, scalar(result)?))
}

fn typed_export<'a>(
    name: &'a str,
    parameters: &str,
    result: &str,
) -> Result<BoundExport<'a>, Box<dyn Error>> {
    let (types, result) = signature_types(parameters, result)?;
    Ok(Export::new(name, types.len()).with_scalars(&types, result)?)
}

fn bind<'a>(
    export: BoundExport<'a>,
    option: &str,
    value: &'a str,
) -> Result<BoundExport<'a>, Box<dyn Error>> {
    if matches!(option, "--call" | "--callback") {
        let (key, signature) = value.rsplit_once('=').ok_or("expected NAME=SIGNATURE")?;
        let (parameters, result) = signature
            .split_once("->")
            .ok_or("expected a scalar signature")?;
        let (params, result) = signature_types(parameters, result)?;
        return Ok(if option == "--call" {
            export.with_call(key, &params, result)?
        } else {
            export.with_callback(key, &params, result)?
        });
    }
    let (key, operation) = operation(option, value)?;
    Ok(export.with_operation(key, operation)?)
}

fn fold_words(spec: &str) -> Result<Option<usize>, &'static str> {
    if spec == "bytes" {
        return Ok(Some(0));
    }
    spec.strip_prefix("bytes/")
        .map(|n| digits(n, "invalid byte fold arity"))
        .transpose()
}

fn record_field(spec: &str) -> Result<FieldExport<'_>, Box<dyn Error>> {
    let (name, sig) = spec
        .split_once('=')
        .ok_or("expected NAME=ARITY or NAME=SIGNATURE")?;
    if let Some(words) = fold_words(sig)? {
        return Ok(FieldExport::ByteFold { name, words });
    }
    if matches!(sig, "Nat->Nat" | "Nat,Nat->Nat") {
        return Ok(FieldExport::Nat {
            name,
            arity: if sig == "Nat->Nat" { 1 } else { 2 },
        });
    }
    if matches!(
        sig,
        "Nat->Nat@program" | "Nat,Nat->Nat@program" | "Int->Int@program" | "Int,Int->Int@program"
    ) {
        return Err("buffered program exports do not support record fields".into());
    }
    Ok(FieldExport::Scalar(
        if let Some((parameters, result)) = sig.split_once("->") {
            typed_export(name, parameters, result)?
        } else {
            Export::new(name, digits(sig, "invalid export arity")?).with_calls(&[])?
        },
    ))
}

impl<'a> Build<'a> {
    pub fn parse(
        format: Format,
        name: &'a str,
        spec: &'a str,
        options: &[(&str, &'a str)],
        has_objects: bool,
        usage: &'static str,
    ) -> Result<Self, Box<dyn Error>> {
        if name != "--export"
            && name != "--link-objects"
            && let Some((keys, result_family, map)) = spec
                .strip_prefix("variant-result/")
                .map(|keys| (keys, true, false))
                .or_else(|| {
                    spec.strip_prefix("variant/")
                        .map(|keys| (keys, false, false))
                })
                .or_else(|| {
                    spec.strip_prefix("variant-map/")
                        .map(|keys| (keys, true, true))
                })
        {
            let target = match format {
                Format::SliceIr(target) | Format::Object(target) => target,
                _ => return Err("a variant export needs target-specific IR or an object".into()),
            };
            if has_objects || !options.is_empty() {
                return Err("a variant export takes no options or objects".into());
            }
            let (keys, output, scalar_result, arity) = if map {
                let (input, output) = keys
                    .split_once("::")
                    .ok_or("variant map needs input and output case tables separated by ::")?;
                (input, Some(variant_cases(output)?), Scalar::U32, 0)
            } else if result_family {
                (keys, None, Scalar::U32, 0)
            } else {
                let (keys, result) = keys.split_once("::").unwrap_or((keys, "U32"));
                let (result, arity) = match result.split_once('/') {
                    Some((result, "1")) => (result, 1),
                    Some(_) => return Err("variant scalar argument must use ::RESULT/1".into()),
                    None => (result, 0),
                };
                let result = scalar(result)?;
                if result == Scalar::Unit {
                    return Err("variant scalar result cannot be Unit".into());
                }
                (keys, None, result, arity)
            };
            let tags = variant_cases(keys)?;
            let export = Export::new(name, arity);
            export.validate()?;
            if matches!(format, Format::Object(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: if let Some(output) = output {
                    Binding::VariantMap(export, tags, output)
                } else if result_family {
                    Binding::VariantResult(export, tags)
                } else {
                    Binding::Variant(export, tags, scalar_result)
                },
                startup: None,
                output_bytes: usize::MAX,
            });
        }
        if name != "--export"
            && name != "--link-objects"
            && (spec == "list" || spec.starts_with("list/"))
        {
            let words = if spec == "list" {
                0
            } else {
                digits(&spec[5..], "invalid list export arity")?
            };
            let (target, output_bytes) = buffered_target(format, options)?;
            if has_objects {
                return Err("a list export takes no objects".into());
            }
            let export = Export::new(name, words);
            export.validate_list()?;
            if matches!(format, Format::Object(_) | Format::Link(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: Binding::List(export),
                startup: None,
                output_bytes,
            });
        }
        if name != "--export"
            && name != "--link-objects"
            && (matches!(spec, "program" | "session") || spec.starts_with("program/"))
        {
            let session = spec == "session";
            let words = if let Some(count) = spec.strip_prefix("program/") {
                digits(count, "invalid program export arity")?
            } else {
                0
            };
            let mut startup = None;
            let mut limit = None;
            for &(option, value) in options {
                match option {
                    "--startup" if value == "linux" && startup.is_none() => {
                        startup = Some(Startup::Linux);
                    }
                    "--max-link-bytes" if limit.is_none() => {
                        limit = Some(digits(value, "invalid link size limit")?);
                    }
                    _ => {
                        return Err(
                            "a pure program accepts only Linux startup and one output limit".into(),
                        );
                    }
                }
            }
            if words != 0 && startup.is_some() {
                return Err("built-in Linux pure-program startup takes no U32 arguments".into());
            }
            let target = match format {
                Format::SliceIr(target) | Format::Object(target)
                    if !session && startup.is_none() && limit.is_none() => target,
                Format::Link(target) if !session && startup.is_none() => target,
                Format::Executable(Target::X86_64) if startup.is_some() && words == 0 => {
                    Target::X86_64
                }
                _ if session => return Err("a session needs x86-64 Linux executable startup".into()),
                _ => return Err("a pure program needs target-specific IR, an object, linked output, or Linux executable startup".into()),
            };
            if has_objects {
                return Err("a pure program takes no objects".into());
            }
            let export = Export::new(name, words);
            if session {
                export.validate()?;
            } else {
                export.validate_program()?;
            }
            if matches!(
                format,
                Format::Object(_) | Format::Link(_) | Format::Executable(_)
            ) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: if session {
                    Binding::Session(export)
                } else {
                    Binding::Program(export)
                },
                startup,
                output_bytes: limit.unwrap_or(usize::MAX),
            });
        }
        if name != "--export" && name != "--link-objects" && spec == "retained" {
            let (target, output_bytes) = buffered_target(format, options)?;
            if has_objects {
                return Err("a retained program takes no objects".into());
            }
            let export = Export::new(name, 0);
            export.validate()?;
            if matches!(format, Format::Object(_) | Format::Link(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: Binding::Retained(export),
                startup: None,
                output_bytes,
            });
        }
        if name != "--export" && (spec == "Nat->Nat@program" || spec == "Nat,Nat->Nat@program") {
            let (target, output_bytes) = buffered_target(format, options)?;
            if has_objects {
                return Err("a Nat program takes no objects".into());
            }
            let export = Export::new(name, if spec == "Nat->Nat@program" { 1 } else { 2 });
            export.validate_nat_program()?;
            if matches!(format, Format::Object(_) | Format::Link(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: Binding::NatProgram(export),
                startup: None,
                output_bytes,
            });
        }
        if name != "--export" && matches!(spec, "Int->Int@program" | "Int,Int->Int@program") {
            let (target, output_bytes) = buffered_target(format, options)?;
            if has_objects {
                return Err("an Int program takes no objects".into());
            }
            let export = Export::new(name, if spec == "Int->Int@program" { 1 } else { 2 });
            export.validate_int_program()?;
            if matches!(format, Format::Object(_) | Format::Link(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: Binding::IntProgram(export),
                startup: None,
                output_bytes,
            });
        }
        if name != "--export" && (spec == "Nat->Nat" || spec == "Nat,Nat->Nat") {
            let (target, output_bytes) = buffered_target(format, options)?;
            if has_objects {
                return Err("a Nat export takes no objects".into());
            }
            let export = Export::new(name, if spec == "Nat->Nat" { 1 } else { 2 });
            export.validate_nat()?;
            if matches!(format, Format::Object(_) | Format::Link(_)) {
                target.require_backend()?;
            }
            return Ok(Self {
                format,
                binding: Binding::Nat(export),
                startup: None,
                output_bytes,
            });
        }
        if name == "--link-objects" {
            let target = match format {
                Format::Link(t) => t,
                Format::Executable(t) => t,
                _ => return Err("--link-objects requires a linked output".into()),
            };
            if !has_objects {
                return Err("--link-objects requires an entry object".into());
            }
            let output_bytes = match options {
                [] => usize::MAX,
                [("--max-link-bytes", limit)] => digits(limit, "invalid link size limit")?,
                _ => return Err("a saved link accepts only objects and one output limit".into()),
            };
            target.require_backend()?;
            return Ok(Self {
                format,
                binding: Binding::Objects(spec.split(',').collect()),
                startup: None,
                output_bytes,
            });
        }
        let executable = matches!(format, Format::Executable(_));
        let mut startup = None;
        let mut limit = None;
        let mut import = None;
        let mut operations = Vec::new();
        let mut fields = Vec::new();
        if name == "--export" {
            fields.push(record_field(spec)?);
        }
        let slice = fold_words(spec)?;
        let signature = spec.split_once("->");
        if has_objects && !executable && (slice.is_some() || !matches!(format, Format::Link(_))) {
            return Err(usage.into());
        }
        for &(option, value) in options {
            if option == "--startup" {
                if startup.is_some()
                    || !matches!(format, Format::Executable(Target::X86_64))
                    || has_objects
                    || slice.is_some()
                    || !fields.is_empty()
                {
                    return Err(
                        "use one --startup on an x86_64-exe function without --object".into(),
                    );
                }
                startup = Some(match value {
                    "linux" => Startup::Linux,
                    "qemu-pvh" => Startup::QemuPvh,
                    "uefi" => Startup::Uefi,
                    _ => return Err("expected --startup linux, qemu-pvh or uefi".into()),
                });
            } else if option == "--max-link-bytes" {
                if limit.is_some() || !matches!(format, Format::Link(_) | Format::Executable(_)) {
                    return Err("expected one --max-link-bytes N on a link request".into());
                }
                limit = Some(digits(value, "invalid link size limit")?);
            } else if !fields.is_empty() {
                if option == "--export" {
                    fields.push(record_field(value)?);
                } else {
                    let field = match fields.pop() {
                        Some(FieldExport::Scalar(field)) => field,
                        Some(FieldExport::ByteFold { .. }) => {
                            return Err("a byte fold cannot take operation bindings".into());
                        }
                        Some(FieldExport::Nat { .. }) => {
                            return Err("a buffered Nat cannot take operation bindings".into());
                        }
                        None => unreachable!(),
                    };
                    fields.push(FieldExport::Scalar(bind(field, option, value)?));
                }
            } else if slice.is_some() {
                return Err(usage.into());
            } else if option == "--import-u32" {
                if signature.is_some() {
                    return Err("a scalar signature cannot use --import-u32".into());
                }
                if import.replace(value).is_some() {
                    return Err("duplicate --import-u32".into());
                }
            } else {
                operations.push((option, value));
            }
        }
        if executable && startup.is_none() && !has_objects {
            return Err(
                if matches!(format, Format::Executable(Target::WindowsX86_64)) {
                    "windows-x86_64-exe requires an object defining sigmal_entry"
                } else {
                    "an ELF executable requires an object defining _start (x86_64-exe also accepts --startup)"
                }
                .into(),
            );
        }
        let binding = if !fields.is_empty() {
            let record = RecordExports::from_fields(fields)?;
            if record.needs_target() && matches!(format, Format::Ir) {
                return Err("a byte fold or buffered Nat needs a target-specific IR format".into());
            }
            if record.has_byte_folds()
                && has_objects
                && matches!(format, Format::Link(Target::Wasm32))
            {
                return Err("a Wasm byte fold requires one self-contained object".into());
            }
            Binding::Record(record)
        } else if let Some(n) = slice {
            if matches!(format, Format::Ir) {
                return Err("a byte fold needs a target-specific IR format".into());
            }
            let export = Export::new(name, n);
            export.validate_byte_fold()?;
            Binding::Slice(export)
        } else {
            let mut export = if let Some((parameters, result)) = signature {
                typed_export(name, parameters, result)?
            } else {
                let mut export = Export::new(name, spec.parse().map_err(|_| "invalid arity")?);
                export.import_u32 = import;
                export.with_operations(&[])?
            };
            for (option, value) in operations {
                export = bind(export, option, value)?;
            }
            if let Some(adapter) = startup {
                adapter.validate(&export)?;
            }
            Binding::Function(export)
        };
        match format {
            Format::Object(t) | Format::Link(t) => t.require_backend()?,
            Format::Executable(t) => t.require_backend()?,
            _ => {}
        }
        Ok(Self {
            format,
            binding,
            startup,
            output_bytes: limit.unwrap_or(usize::MAX),
        })
    }

    pub fn objects_only(&self) -> bool {
        match &self.binding {
            Binding::Objects(names) => !names.is_empty(),
            _ => false,
        }
    }

    /// # Safety
    /// Every object returned by the reader must come from a trusted toolchain.
    pub unsafe fn emit<K: AsRef<str>, T>(
        &self,
        unit: Option<&Checked>,
        objects: &[(K, T)],
        read: impl Fn(&T, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Vec<u8>, Diagnostic> {
        use Binding::{
            Function, IntProgram, List, Nat, NatProgram, Program, Record, Retained, Session, Slice,
            Variant, VariantMap, VariantResult,
        };
        match (self.format, &self.binding, unit) {
            (Format::Ir, Record(fields), Some(unit)) => {
                return Ok(fields.llvm_ir(unit)?.into_bytes());
            }
            (Format::Ir, Function(f), Some(unit)) => return Ok(f.llvm_ir(unit)?.into_bytes()),
            (Format::SliceIr(t), Function(f), Some(unit)) => {
                return Ok(f.llvm_ir_for(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Record(fields), Some(unit)) => {
                return Ok(fields.llvm_ir_for(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Slice(f), Some(unit)) => {
                return Ok(f.byte_fold_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Nat(f), Some(unit)) => {
                return Ok(f.nat_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), NatProgram(f), Some(unit)) => {
                return Ok(f.nat_program_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), IntProgram(f), Some(unit)) => {
                return Ok(f.int_program_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), List(f), Some(unit)) => {
                return Ok(f.list_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Program(f) | Session(f), Some(unit)) => {
                return Ok(f.program_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Retained(f), Some(unit)) => {
                return Ok(f.retained_program_ir(unit, t)?.into_bytes());
            }
            (Format::SliceIr(t), Variant(f, tags, result), Some(unit)) => {
                let cases: Vec<_> = tags
                    .iter()
                    .map(|(key, types)| (*key, types.as_slice()))
                    .collect();
                return Ok(f.variant_scalar_ir(unit, &cases, *result, t)?.into_bytes());
            }
            (Format::SliceIr(t), VariantResult(f, tags), Some(unit)) => {
                let cases: Vec<_> = tags
                    .iter()
                    .map(|(key, types)| (*key, types.as_slice()))
                    .collect();
                return Ok(f.variant_result_ir(unit, &cases, t)?.into_bytes());
            }
            (Format::SliceIr(t), VariantMap(f, input, output), Some(unit)) => {
                let input: Vec<_> = input
                    .iter()
                    .map(|(key, types)| (*key, types.as_slice()))
                    .collect();
                let output: Vec<_> = output
                    .iter()
                    .map(|(key, types)| (*key, types.as_slice()))
                    .collect();
                return Ok(f.variant_map_ir(unit, &input, &output, t)?.into_bytes());
            }
            _ => {}
        }
        #[cfg(any(
            feature = "llvm",
            feature = "llvm-wasm",
            feature = "llvm-x86",
            feature = "llvm-aarch64"
        ))]
        {
            use Binding::Objects;
            use sigmal::{LinkInput, LinkOptions, ProviderError};
            match (self.format, &self.binding, unit) {
                (Format::Object(t), Record(fields), Some(u)) => return fields.object(u, t),
                (Format::Object(t), Function(f), Some(u)) => return f.object(u, t),
                (Format::Object(t), Slice(f), Some(u)) => return f.byte_fold_object(u, t),
                (Format::Object(t), Nat(f), Some(u)) => return f.nat_object(u, t),
                (Format::Object(t), NatProgram(f), Some(u)) => return f.nat_program_object(u, t),
                (Format::Object(t), IntProgram(f), Some(u)) => return f.int_program_object(u, t),
                (Format::Object(t), List(f), Some(u)) => return f.list_object(u, t),
                (Format::Object(t), Program(f), Some(u)) => return f.program_object(u, t),
                (Format::Object(t), Retained(f), Some(u)) => {
                    return f.retained_program_object(u, t);
                }
                (Format::Object(t), Variant(f, tags, result), Some(u)) => {
                    let cases: Vec<_> = tags
                        .iter()
                        .map(|(key, types)| (*key, types.as_slice()))
                        .collect();
                    return f.variant_scalar_object(u, &cases, *result, t);
                }
                (Format::Object(t), VariantResult(f, tags), Some(u)) => {
                    let cases: Vec<_> = tags
                        .iter()
                        .map(|(key, types)| (*key, types.as_slice()))
                        .collect();
                    return f.variant_result_object(u, &cases, t);
                }
                (Format::Object(t), VariantMap(f, input, output), Some(u)) => {
                    let input: Vec<_> = input
                        .iter()
                        .map(|(key, types)| (*key, types.as_slice()))
                        .collect();
                    let output: Vec<_> = output
                        .iter()
                        .map(|(key, types)| (*key, types.as_slice()))
                        .collect();
                    return f.variant_map_object(u, &input, &output, t);
                }
                _ => {}
            }
            // Repeated keys can supply different objects. Read in link order.
            let mut next = objects.iter();
            let mut provide = |key: &str, offer: &mut dyn FnMut(&[u8]) -> ProviderResult| {
                let (_, handle) = next
                    .next()
                    .filter(|(k, _)| k.as_ref() == key)
                    .ok_or(ProviderError::Failed)?;
                read(handle, offer)
            };
            let link = LinkOptions {
                provider: Some(&mut provide),
                output_bytes: self.output_bytes,
                ..Default::default()
            };
            let plan: Vec<_> = objects
                .iter()
                .map(|(key, _)| LinkInput {
                    key: key.as_ref(),
                    bytes: None,
                })
                .collect();
            // The caller vouches for each input in this plan.
            let image = match (self.format, &self.binding, unit) {
                (Format::Link(t), Objects(names), None) => unsafe {
                    link.link_object_exports(t, names, &plan)
                },
                (Format::Executable(t), Objects(names), None) => unsafe {
                    match t {
                        Target::WindowsX86_64 => link.link_windows_executable_objects(names, &plan),
                        Target::AArch64 => link.link_aarch64_executable_objects(names, &plan),
                        _ => link.link_executable_objects(names, &plan),
                    }
                },
                (Format::Link(t), Record(fields), Some(u)) => unsafe {
                    link.link_record_with(fields, u, t, &plan)
                },
                (Format::Link(t), Slice(f), Some(u)) => link.link_byte_fold(*f, u, t),
                (
                    Format::Link(t),
                    binding @ (List(_) | Nat(_) | NatProgram(_) | IntProgram(_) | Program(_)
                    | Retained(_)),
                    Some(u),
                ) => {
                    let (name, object) = match binding {
                        List(f) => (f.name, f.list_object(u, t)?),
                        Nat(f) => (f.name, f.nat_object(u, t)?),
                        NatProgram(f) => (f.name, f.nat_program_object(u, t)?),
                        IntProgram(f) => (f.name, f.int_program_object(u, t)?),
                        Program(f) => (f.name, f.program_object(u, t)?),
                        Retained(f) => (f.name, f.retained_program_object(u, t)?),
                        _ => unreachable!(),
                    };
                    let input = [LinkInput {
                        key: "sigmal.o",
                        bytes: Some(&object),
                    }];
                    // This object was emitted from checked source by this compiler.
                    unsafe { link.link_objects(t, name, &input) }
                }
                (Format::Link(t), Function(f), Some(u)) => unsafe { link.link(f, u, t, &plan) },
                (Format::Executable(t), binding, Some(u)) => {
                    use sigmal::ExecutableExports;
                    let exports = match binding {
                        Record(r) => ExecutableExports::Record(r),
                        Slice(f) => ExecutableExports::ByteFold(*f),
                        Program(f) if self.startup == Some(Startup::Linux) => {
                            return link.link_pure_program(f, u).map(sigmal::Artifact::into_vec);
                        }
                        Session(f) if self.startup == Some(Startup::Linux) => {
                            return link.link_pure_session(f, u).map(sigmal::Artifact::into_vec);
                        }
                        Nat(_) | NatProgram(_) | IntProgram(_) | List(_) | Program(_)
                        | Retained(_) | Session(_) | Variant(..) | VariantResult(..)
                        | VariantMap(..) => {
                            unreachable!("buffered exports accept object output only")
                        }
                        Function(f) => {
                            if let Some(startup) = self.startup {
                                return link
                                    .link_program(startup, f, u)
                                    .map(sigmal::Artifact::into_vec);
                            }
                            ExecutableExports::Function(f)
                        }
                        Objects(_) => unreachable!("a saved link has no source"),
                    };
                    match t {
                        Target::WindowsX86_64 => unsafe {
                            link.link_windows_executable(exports, u, &plan)
                        },
                        Target::AArch64 => unsafe {
                            link.link_aarch64_executable(exports, u, &plan)
                        },
                        _ => unsafe { link.link_executable(exports, u, &plan) },
                    }
                }
                _ => unreachable!("invalid build inputs"),
            }?;
            Ok(image.into_vec())
        }
        #[cfg(not(any(
            feature = "llvm",
            feature = "llvm-wasm",
            feature = "llvm-x86",
            feature = "llvm-aarch64"
        )))]
        {
            let _ = (objects, read, self.startup, self.output_bytes);
            unreachable!("require_backend rejected all native formats")
        }
    }
}
