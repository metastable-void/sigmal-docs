// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use std::io::{self, Read, Write};

// The CLI uses std. Keep its unwinder in the executable on GNU/Linux.
#[cfg(all(feature = "llvm", target_env = "gnu"))]
#[link(name = "gcc_eh", kind = "static")]
unsafe extern "C" {}

const USAGE: &str = "Usage: sigmalc check [--unit KEY=PATH]...\n       sigmalc {ir|wasm32|x86_64|wasm32-object|x86_64-object} EXPORT ARITY [--unit KEY=PATH]...\nReads the entry source from stdin and writes generated output to stdout.\nObject and linked output require the llvm feature.";

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        eprintln!("{USAGE}");
        return Ok(());
    }
    let command = args.first().ok_or(USAGE)?;
    let (export, arity, mut pos) = match command.as_str() {
        "check" => ("", 0, 1),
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
    while pos < args.len() {
        if args[pos] != "--unit" {
            return Err(USAGE.into());
        }
        let value = args.get(pos + 1).ok_or(USAGE)?;
        let (key, path) = value.split_once('=').ok_or("expected --unit KEY=PATH")?;
        if key.is_empty() || path.is_empty() {
            return Err("expected nonempty key and path in --unit KEY=PATH".into());
        }
        compiler.add_unit(key, &std::fs::read(path)?)?;
        pos += 2;
    }
    let mut source = Vec::new();
    io::stdin().read_to_end(&mut source)?;
    let checked = compiler.check(&source)?;
    let bytes = match command.as_str() {
        "check" => return Ok(()),
        "ir" => checked.llvm_ir(export, arity)?.into_bytes(),
        #[cfg(feature = "llvm")]
        "wasm32" | "x86_64" | "wasm32-object" | "x86_64-object" => {
            let target = if command.starts_with("wasm32") {
                sigmal::Target::Wasm32
            } else {
                sigmal::Target::X86_64
            };
            if command.ends_with("-object") {
                checked.object(export, arity, target)?
            } else {
                checked.link(export, arity, target)?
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
