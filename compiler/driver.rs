// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Command options shared by sigmalc and the freestanding test kernels.
//! The host supplies ordered object inputs and keeps its own storage handles.
extern crate alloc;

use self::alloc::{boxed::Box, vec::Vec};
use core::error::Error;
use sigmal::{
    BoundExport, Checked, Diagnostic, Export, Operation, ProviderResult, RecordExports, Scalar,
    Startup, Target,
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
        "Float32" => Ok(Scalar::Float32),
        "Float64" => Ok(Scalar::Float64),
        _ => Err(
            "expected U8, U16, U32, U64, I8, I16, I32, I64, Float32 or Float64 in scalar signature",
        ),
    }
}

#[derive(Clone, Copy)]
pub enum Format {
    Ir,
    SliceIr(Target),
    Object(Target),
    Link(Target),
    Executable,
}

impl Format {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "ir" => Self::Ir,
            "wasm32-ir" => Self::SliceIr(Target::Wasm32),
            "x86_64-ir" => Self::SliceIr(Target::X86_64),
            "wasm32-object" => Self::Object(Target::Wasm32),
            "x86_64-object" => Self::Object(Target::X86_64),
            "wasm32" => Self::Link(Target::Wasm32),
            "x86_64" => Self::Link(Target::X86_64),
            "x86_64-exe" => Self::Executable,
            _ => return None,
        })
    }
}

enum Binding<'a> {
    Function(BoundExport<'a>),
    Record(RecordExports<'a>),
    Slice(Export<'a>),
}

pub struct Build<'a> {
    format: Format,
    binding: Binding<'a>,
    startup: Option<Startup>,
    output_bytes: usize,
}

fn digits(text: &str, error: &'static str) -> Result<usize, &'static str> {
    if !text.bytes().all(|c| c.is_ascii_digit()) {
        return Err(error);
    }
    text.parse().map_err(|_| error)
}

fn operation<'a>(option: &str, value: &'a str) -> Result<(&'a str, Operation), &'static str> {
    Ok(match option {
        "--load-u8" => (value, Operation::LoadU8),
        "--fold-u8" => (value, Operation::FoldU8),
        "--store-u8" => (value, Operation::StoreU8),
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

fn record_field(spec: &str) -> Result<BoundExport<'_>, Box<dyn Error>> {
    let (name, sig) = spec
        .split_once('=')
        .ok_or("expected NAME=ARITY or NAME=SIGNATURE")?;
    if let Some((parameters, result)) = sig.split_once("->") {
        typed_export(name, parameters, result)
    } else {
        Ok(Export::new(name, digits(sig, "invalid export arity")?).with_calls(&[])?)
    }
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
        let executable = matches!(format, Format::Executable);
        let mut startup = None;
        let mut limit = None;
        let mut import = None;
        let mut operations = Vec::new();
        let mut fields = Vec::new();
        if name == "--export" {
            if (has_objects && !executable) || matches!(format, Format::SliceIr(_)) {
                return Err("record exports require scalar IR, object or link output without additional objects".into());
            }
            fields.push(record_field(spec)?);
        }
        let slice = spec == "bytes" || spec.starts_with("bytes/");
        let signature = spec.split_once("->");
        if has_objects && !executable && (slice || !matches!(format, Format::Link(_))) {
            return Err(usage.into());
        }
        for &(option, value) in options {
            if option == "--startup" {
                if startup.is_some() || !executable || has_objects || slice || !fields.is_empty() {
                    return Err(
                        "use one --startup on an x86_64-exe function without --object".into(),
                    );
                }
                startup = Some(match value {
                    "linux" => Startup::Linux,
                    "qemu-pvh" => Startup::QemuPvh,
                    _ => return Err("expected --startup linux or --startup qemu-pvh".into()),
                });
            } else if option == "--max-link-bytes" {
                if limit.is_some() || !matches!(format, Format::Link(_) | Format::Executable) {
                    return Err("expected one --max-link-bytes N on a link request".into());
                }
                limit = Some(digits(value, "invalid link size limit")?);
            } else if !fields.is_empty() {
                if option != "--export" {
                    return Err("record exports require pure scalar signatures".into());
                }
                fields.push(record_field(value)?);
            } else if slice {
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
            return Err("x86_64-exe requires --startup or an object defining _start".into());
        }
        let binding = if !fields.is_empty() {
            Binding::Record(RecordExports::new(fields)?)
        } else if slice {
            if matches!(format, Format::Ir) {
                return Err("a byte fold needs a target-specific IR format".into());
            }
            let n = digits(
                spec.strip_prefix("bytes/").unwrap_or("0"),
                "invalid byte fold arity",
            )?;
            let export = Export::new(name, n);
            export.validate_byte_fold()?;
            Binding::Slice(export)
        } else {
            if matches!(format, Format::SliceIr(_)) {
                return Err(usage.into());
            }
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
            Format::Executable => Target::X86_64.require_backend()?,
            _ => {}
        }
        Ok(Self {
            format,
            binding,
            startup,
            output_bytes: limit.unwrap_or(usize::MAX),
        })
    }

    /// # Safety
    /// Every object returned by the reader must come from a trusted toolchain.
    pub unsafe fn emit<K: AsRef<str>, T>(
        &self,
        unit: &Checked,
        objects: &[(K, T)],
        read: impl Fn(&T, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    ) -> Result<Vec<u8>, Diagnostic> {
        use Binding::{Function, Record, Slice};
        match (self.format, &self.binding) {
            (Format::Ir, Record(fields)) => return Ok(fields.llvm_ir(unit)?.into_bytes()),
            (Format::Ir, Function(f)) => return Ok(f.llvm_ir(unit)?.into_bytes()),
            (Format::SliceIr(t), Slice(f)) => return Ok(f.byte_fold_ir(unit, t)?.into_bytes()),
            _ => {}
        }
        #[cfg(any(feature = "llvm", feature = "llvm-wasm", feature = "llvm-x86"))]
        {
            use sigmal::{LinkInput, LinkOptions, ProviderError};
            let target = match self.format {
                Format::Object(t) => {
                    return match &self.binding {
                        Record(fields) => fields.object(unit, t),
                        Function(f) => f.object(unit, t),
                        Slice(f) => f.byte_fold_object(unit, t),
                    };
                }
                Format::Link(t) => t,
                Format::Executable => Target::X86_64,
                _ => unreachable!(),
            };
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
            let image = if let Some(startup) = self.startup {
                let Function(f) = &self.binding else {
                    unreachable!("startup requires a single function")
                };
                link.link_program(startup, f, unit)?
            } else if matches!(self.format, Format::Executable) {
                use sigmal::ExecutableExports;
                let exports = match &self.binding {
                    Record(r) => ExecutableExports::Record(r),
                    Slice(f) => ExecutableExports::ByteFold(*f),
                    Function(f) => ExecutableExports::Function(f),
                };
                unsafe { link.link_executable(exports, unit, &plan) }?
            } else {
                match &self.binding {
                    Record(fields) => link.link_record(fields, unit, target)?,
                    Slice(f) => link.link_byte_fold(*f, unit, target)?,
                    Function(f) => unsafe { link.link(f, unit, target, &plan) }?,
                }
            };
            Ok(image.into_vec())
        }
        #[cfg(not(any(feature = "llvm", feature = "llvm-wasm", feature = "llvm-x86")))]
        {
            let _ = (objects, read, self.startup, self.output_bytes);
            unreachable!("require_backend rejected all native formats")
        }
    }
}
