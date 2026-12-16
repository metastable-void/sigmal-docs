// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::Operation;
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

const USAGE: &str = "Usage: sigmalc check [--unit KEY=PATH]...\n       sigmalc {ir|wasm32|x86_64|wasm32-object|x86_64-object} EXPORT ARITY [--unit KEY=PATH]... [--import-u32 NAME | OPERATION ...] [--object KEY=PATH]...\n       sigmalc {wasm32|x86_64}[-ir|-object] EXPORT bytes [--unit KEY=PATH]...\nOPERATION is --call-u32 NAME/ARITY, --callback-u32 KEY/ARITY, --load-u8 KEY or --store-u8 KEY.\nPointers precede word arguments in option order. Callers must supply valid RAM and callbacks.\nReads the entry source from stdin and writes generated output to stdout.\nObject and linked output require the llvm feature. Use only trusted relocatable object files.";

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        eprintln!("{USAGE}");
        return Ok(());
    }
    let command = args.first().ok_or(USAGE)?;
    let bytes_abi = args.get(2).is_some_and(|arg| arg == "bytes") && command != "check";
    let (export, arity, mut pos) = match command.as_str() {
        "check" => ("", 0, 1),
        "wasm32-ir" | "x86_64-ir" | "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object"
            if bytes_abi =>
        {
            let name = args[1].as_str();
            sigmal::validate_export(name, 0)?;
            (name, 0, 3)
        }
        "ir" | "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            let name = args.get(1).ok_or(USAGE)?;
            let arity = args
                .get(2)
                .ok_or(USAGE)?
                .parse::<usize>()
                .map_err(|_| "invalid arity")?;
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
        if !bytes_abi && command != "check" {
            let operation = match option.as_str() {
                "--load-u8" => Some((value.as_str(), Operation::LoadU8)),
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
    let binding = if command == "check" {
        None
    } else {
        Some(binding.with_operations(&operations)?)
    };
    let mut source = Vec::new();
    io::stdin().read_to_end(&mut source)?;
    let checked = compiler.check(&source)?;
    let Some(binding) = binding else {
        return Ok(());
    };
    let target = if command.starts_with("wasm32") {
        sigmal::Target::Wasm32
    } else {
        sigmal::Target::X86_64
    };
    let bytes = match command.as_str() {
        "wasm32-ir" | "x86_64-ir" => checked.byte_fold_ir(export, target)?.into_bytes(),
        #[cfg(feature = "llvm")]
        "wasm32-object" | "x86_64-object" if bytes_abi => {
            checked.byte_fold_object(export, target)?
        }
        #[cfg(feature = "llvm")]
        "wasm32" | "x86_64" if bytes_abi => checked.link_byte_fold(export, target)?,
        "ir" => binding.llvm_ir(&checked)?.into_bytes(),
        #[cfg(feature = "llvm")]
        "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            if command.ends_with("-object") {
                binding.object(&checked, target)?
            } else {
                let inputs: Vec<_> = objects
                    .iter()
                    .map(|(key, data)| sigmal::LinkInput {
                        key,
                        bytes: Some(data),
                    })
                    .collect();
                // The user explicitly selects these trusted objects for the link.
                unsafe { binding.link(&checked, target, &inputs)? }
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
