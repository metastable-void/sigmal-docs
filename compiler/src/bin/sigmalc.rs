// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Operation, Scalar};
use std::io::{self, Read, Write};

// The Rust standard library can introduce unwind references after the
// linker has scanned native libraries. Include the full static unwinder.
#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    any(target_env = "gnu", target_env = "musl"),
    not(target_feature = "crt-static")
))]
#[link(name = "gcc_eh", kind = "static", modifiers = "+whole-archive")]
unsafe extern "C" {}

const USAGE: &str = "Usage: sigmalc check [--unit KEY=PATH]...\n       sigmalc {ir|wasm32|x86_64|wasm32-object|x86_64-object} EXPORT ARITY [--unit KEY=PATH]... [--import-u32 NAME | OPERATION ...] [--object KEY=PATH]...\n       sigmalc {wasm32|x86_64}[-ir|-object] EXPORT bytes[/ARITY] [--unit KEY=PATH]...\nFor a pure scalar export, ARITY can be a quoted signature such as 'U32,Float64->Float64' or '->U64'. Types are U32, U64, Float32 and Float64.\nThe bytes form takes a pointer and length, then ARITY words (default 0, maximum 62).\nOPERATION is --call-u32 NAME/ARITY, --callback-u32 KEY/ARITY, --load-u8 KEY, --store-u8 KEY or --fold-u8 KEY.\nEach RAM operation adds one base pointer. Pointers precede word arguments in option order. Callers must supply valid RAM and callbacks.\nReads the entry source from stdin and writes generated output to stdout.\nObject and linked output require the llvm feature. Use only trusted relocatable object files.";

fn scalar(name: &str) -> Result<Scalar, &'static str> {
    match name {
        "U32" => Ok(Scalar::U32),
        "U64" => Ok(Scalar::U64),
        "Float32" => Ok(Scalar::Float32),
        "Float64" => Ok(Scalar::Float64),
        _ => Err("expected U32, U64, Float32 or Float64 in scalar signature"),
    }
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        eprintln!("{USAGE}");
        return Ok(());
    }
    let command = args.first().ok_or(USAGE)?;
    let bytes_arity = args.get(2).and_then(|arg| match arg.as_str() {
        "bytes" => Some("0"),
        spec => spec.strip_prefix("bytes/"),
    });
    let bytes_abi = bytes_arity.is_some() && command != "check";
    let mut signature = None;
    let (export, arity, mut pos) = match command.as_str() {
        "check" => ("", 0, 1),
        "wasm32-ir" | "x86_64-ir" | "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object"
            if bytes_abi =>
        {
            let name = args[1].as_str();
            let digits = bytes_arity.unwrap();
            if !digits.bytes().all(|c| c.is_ascii_digit()) {
                return Err("invalid byte fold arity".into());
            }
            let n = digits
                .parse::<usize>()
                .map_err(|_| "invalid byte fold arity")?;
            sigmal::Export::new(name, n).validate_byte_fold()?;
            (name, n, 3)
        }
        "ir" | "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            let name = args.get(1).ok_or(USAGE)?;
            let spec = args.get(2).ok_or(USAGE)?;
            let arity = if let Some((params, result)) = spec.split_once("->") {
                let mut types = Vec::new();
                if !params.is_empty() {
                    for parameter in params.split(',') {
                        types.push(scalar(parameter)?);
                        if types.len() > 64 {
                            return Err("export arity exceeds 64".into());
                        }
                    }
                }
                let count = types.len();
                signature = Some((types, scalar(result)?));
                count
            } else {
                spec.parse::<usize>().map_err(|_| "invalid arity")?
            };
            sigmal::validate_export(name, arity)?;
            (name.as_str(), arity, 3)
        }
        _ => return Err(USAGE.into()),
    };
    let mut compiler = sigmal::Compiler::new();
    let mut binding = sigmal::Export::new(export, arity);
    let mut operations = Vec::new();
    #[cfg(feature = "llvm")]
    let mut objects = Vec::new();
    while pos < args.len() {
        let value = args.get(pos + 1).ok_or(USAGE)?;
        let option = &args[pos];
        pos += 2;
        if signature.is_some() && !matches!(option.as_str(), "--unit" | "--object") {
            return Err("a scalar signature cannot have operation bindings".into());
        }
        if !bytes_abi && command != "check" {
            let operation = match option.as_str() {
                "--load-u8" => Some((value.as_str(), Operation::LoadU8)),
                "--fold-u8" => Some((value.as_str(), Operation::FoldU8)),
                "--store-u8" => Some((value.as_str(), Operation::StoreU8)),
                "--call-u32" | "--callback-u32" => {
                    let (name, count) = value.rsplit_once('/').ok_or("expected NAME/ARITY")?;
                    if count.is_empty() || !count.bytes().all(|c| c.is_ascii_digit()) {
                        return Err("invalid call arity".into());
                    }
                    let n = count.parse::<usize>().map_err(|_| "invalid call arity")?;
                    let op = if option == "--call-u32" {
                        Operation::CallU32(n)
                    } else {
                        Operation::CallbackU32(n)
                    };
                    Some((name, op))
                }
                _ => None,
            };
            if let Some(operation) = operation {
                operations.push(operation);
                continue;
            }
        }
        if option == "--import-u32"
            && !bytes_abi
            && command != "check"
            && binding.import_u32.is_none()
        {
            binding.import_u32 = Some(value);
            binding.validate()?;
            continue;
        }
        let (key, path) = value.split_once('=').ok_or("expected --unit KEY=PATH")?;
        if key.is_empty() || path.is_empty() {
            return Err("expected nonempty key and path in --unit KEY=PATH".into());
        }
        match option.as_str() {
            "--unit" => compiler.add_unit(key, &std::fs::read(path)?)?,
            #[cfg(feature = "llvm")]
            "--object" if !bytes_abi && matches!(command.as_str(), "wasm32" | "x86_64") => {
                let data = std::fs::read(path).map_err(|e| format!("{key}: {e}"))?;
                objects.push((key, data));
            }
            _ => return Err(USAGE.into()),
        }
    }
    let entry = if command == "check" {
        None
    } else if let Some((types, result)) = signature {
        Some(binding.with_scalars(&types, result)?)
    } else {
        Some(binding.with_operations(&operations)?)
    };
    let mut source = Vec::new();
    io::stdin().read_to_end(&mut source)?;
    let checked = compiler.check(&source)?;
    let Some(entry) = entry else {
        return Ok(());
    };
    let target = if command.starts_with("wasm32") {
        sigmal::Target::Wasm32
    } else {
        sigmal::Target::X86_64
    };
    let bytes = match command.as_str() {
        "wasm32-ir" | "x86_64-ir" => binding.byte_fold_ir(&checked, target)?.into_bytes(),
        #[cfg(feature = "llvm")]
        "wasm32-object" | "x86_64-object" if bytes_abi => {
            binding.byte_fold_object(&checked, target)?
        }
        #[cfg(feature = "llvm")]
        "wasm32" | "x86_64" if bytes_abi => binding.link_byte_fold(&checked, target)?,
        "ir" => entry.llvm_ir(&checked)?.into_bytes(),
        #[cfg(feature = "llvm")]
        "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            if command.ends_with("-object") {
                entry.object(&checked, target)?
            } else {
                let inputs: Vec<_> = objects
                    .iter()
                    .map(|(key, data)| sigmal::LinkInput {
                        key,
                        bytes: Some(data),
                    })
                    .collect();
                // The user explicitly selects these trusted objects for the link.
                unsafe { entry.link(&checked, target, &inputs)? }
            }
        }
        #[cfg(not(feature = "llvm"))]
        _ => return Err("this output requires the llvm feature".into()),
        #[cfg(feature = "llvm")]
        _ => unreachable!(),
    };
    io::stdout().lock().write_all(&bytes)?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("sigmalc: {error}");
        std::process::exit(1);
    }
}
