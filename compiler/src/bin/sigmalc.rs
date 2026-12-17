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

const USAGE: &str = "Usage: sigmalc {check|prove} [--unit KEY=PATH]...\n       sigmalc replay EXPECTED.sigmal [--unit KEY=PATH]... [--package SHA256=PATH]...\n       sigmalc {ir|wasm32|x86_64|wasm32-object|x86_64-object} EXPORT ARITY [--unit KEY=PATH]... [--import-u32 NAME | OPERATION ...] [--object KEY=PATH]...\n       sigmalc {wasm32|x86_64}[-ir|-object] EXPORT bytes[/ARITY] [--unit KEY=PATH]...\nFor a pure scalar export, ARITY can be a quoted signature such as 'U32,Float64->Float64' or '->U64'. Types are U8, U16, U32, U64, I8, I16, I32, I64, Float32 and Float64.\nThe bytes form takes a pointer and length, then ARITY words (default 0, maximum 62).\nOPERATION is --call-u32 NAME/ARITY, --callback-u32 KEY/ARITY, --load-u8 KEY, --store-u8 KEY or --fold-u8 KEY.\nEach RAM operation adds one base pointer. Pointers precede word arguments in option order. Callers must supply valid RAM and callbacks.\nReads the entry source (binary proof package for replay) from stdin and writes generated output to stdout.\nFor linked outputs, --max-link-bytes N limits the final image to N bytes.\nObject and linked output require llvm-wasm (wasm32), llvm-x86 (x86_64) or llvm (both). Use only trusted relocatable object files.";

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

fn digest(text: &str) -> Result<[u8; 32], &'static str> {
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

fn offer_file(
    path: &str,
    offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult,
) -> sigmal::ProviderResult {
    use sigmal::ProviderError::{Failed, Missing};
    let mut file = std::fs::File::open(path).map_err(|e| match e.kind() {
        io::ErrorKind::NotFound => Missing,
        _ => Failed,
    })?;
    let mut chunk = [0; 8192];
    loop {
        match file.read(&mut chunk) {
            Ok(0) => return Ok(()),
            Ok(n) => offer(&chunk[..n])?,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return Err(Failed),
        }
    }
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        eprintln!("{USAGE}");
        return Ok(());
    }
    let command = args.first().ok_or(USAGE)?;
    let checking = matches!(command.as_str(), "check" | "prove" | "replay");
    let bytes_arity = args.get(2).and_then(|arg| match arg.as_str() {
        "bytes" => Some("0"),
        spec => spec.strip_prefix("bytes/"),
    });
    let bytes_abi = bytes_arity.is_some() && !checking;
    let mut signature = None;
    let (export, arity, mut pos) = match command.as_str() {
        "check" | "prove" => ("", 0, 1),
        "replay" if args.len() >= 2 => ("", 0, 2),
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
    let target = if command.starts_with("wasm32") {
        sigmal::Target::Wasm32
    } else {
        sigmal::Target::X86_64
    };
    let mut units = Vec::new();
    let mut packages = std::collections::BTreeMap::new();
    let mut binding = sigmal::Export::new(export, arity);
    let mut operations = Vec::new();
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
    let mut objects = Vec::new();
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
    let mut output_limit = None;
    while pos < args.len() {
        let value = args.get(pos + 1).ok_or(USAGE)?;
        let option = &args[pos];
        pos += 2;
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        if option == "--max-link-bytes" {
            if !matches!(command.as_str(), "wasm32" | "x86_64")
                || output_limit.is_some()
                || !value.bytes().all(|c| c.is_ascii_digit())
            {
                return Err("expected one --max-link-bytes N on a link request".into());
            }
            output_limit = Some(
                value
                    .parse::<usize>()
                    .map_err(|_| "invalid link size limit")?,
            );
            continue;
        }
        if signature.is_some() && !matches!(option.as_str(), "--unit" | "--object") {
            return Err("a scalar signature cannot have operation bindings".into());
        }
        if !bytes_abi && !checking {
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
        if command == "replay" && option == "--package" {
            let (key, path) = value
                .split_once('=')
                .filter(|(_, p)| !p.is_empty())
                .ok_or("expected --package SHA256=PATH")?;
            if packages.insert(digest(key)?, path).is_some() {
                return Err("duplicate proof package digest".into());
            }
            continue;
        }
        if option == "--import-u32" && !bytes_abi && !checking && binding.import_u32.is_none() {
            binding.import_u32 = Some(value);
            binding.validate()?;
            continue;
        }
        let (key, path) = value.split_once('=').ok_or("expected --unit KEY=PATH")?;
        if key.is_empty() || path.is_empty() {
            return Err("expected nonempty key and path in --unit KEY=PATH".into());
        }
        match option.as_str() {
            "--unit" => units.push((key, path)),
            #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
            "--object" if !bytes_abi && matches!(command.as_str(), "wasm32" | "x86_64") => {
                objects.push((key, path));
            }
            _ => return Err(USAGE.into()),
        }
    }
    let entry = if checking {
        None
    } else if let Some((types, result)) = signature {
        Some(binding.with_scalars(&types, result)?)
    } else {
        Some(binding.with_operations(&operations)?)
    };
    if matches!(
        command.as_str(),
        "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object"
    ) {
        target.require_backend()?;
    }
    let mut compiler = sigmal::Compiler::new();
    for (key, path) in units {
        compiler.add_unit(key, &std::fs::read(path)?)?;
    }
    let mut source = Vec::new();
    io::stdin().read_to_end(&mut source)?;
    if command == "replay" {
        compiler.replay_with(&source, &std::fs::read(&args[1])?, |hash, offer| {
            let path = packages.get(hash).ok_or(sigmal::ProviderError::Missing)?;
            offer_file(path, offer)
        })?;
        return Ok(());
    }
    let checked = compiler.check(&source)?;
    if command == "prove" {
        io::stdout()
            .lock()
            .write_all(&checked.into_proof_package()?)?;
        return Ok(());
    }
    let Some(entry) = entry else {
        return Ok(());
    };
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
    let mut paths = objects.iter();
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
    let mut load = |key: &str, offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
        // Occurrences, including repeated keys, follow command-line order.
        let (_, path) = paths
            .next()
            .filter(|(k, _)| *k == key)
            .ok_or(sigmal::ProviderError::Failed)?;
        offer_file(path, offer)
    };
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
    let link = sigmal::LinkOptions {
        provider: Some(&mut load),
        output_bytes: output_limit.unwrap_or(usize::MAX),
        ..Default::default()
    };
    let bytes = match command.as_str() {
        "wasm32-ir" | "x86_64-ir" => binding.byte_fold_ir(&checked, target)?.into_bytes(),
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        "wasm32-object" | "x86_64-object" if bytes_abi => {
            binding.byte_fold_object(&checked, target)?
        }
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        "wasm32" | "x86_64" if bytes_abi => {
            link.link_byte_fold(binding, &checked, target)?.into_vec()
        }
        "ir" => entry.llvm_ir(&checked)?.into_bytes(),
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            if command.ends_with("-object") {
                entry.object(&checked, target)?
            } else {
                let inputs: Vec<_> = objects
                    .iter()
                    .map(|(key, _)| sigmal::LinkInput { key, bytes: None })
                    .collect();
                // The user explicitly selects these trusted objects for the link.
                unsafe { link.link(&entry, &checked, target, &inputs)? }.into_vec()
            }
        }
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
