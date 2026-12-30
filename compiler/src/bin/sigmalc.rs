// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#[path = "../../driver.rs"]
mod driver;
use driver::{Build, Format, digest, digits};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{self, BufReader, Read, Seek, SeekFrom, Write};
use std::num::NonZeroUsize;
use std::sync::Mutex;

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

const USAGE: &str = "Usage: sigmalc {check|prove|prove-library|interface} [--unit KEY=PATH]...\n       sigmalc eval SOURCE.sigmal [--unit KEY=PATH]... [--word U32]... < input\n       sigmalc session SOURCE.sigmal [--unit KEY=PATH]... < input\n       sigmalc replay EXPECTED.sigmal [--unit KEY=PATH]... [--package SHA256=PATH]...\n       sigmalc proof-reference EXPECTED.sigmal [--unit KEY=PATH]...\n       sigmalc {ir|wasm32|x86_64|aarch64|windows-x86_64|windows-x86_64-exe|x86_64-exe|aarch64-exe|wasm32-object|x86_64-object|windows-x86_64-object|aarch64-object} EXPORT ARITY [--unit KEY=PATH]... [--import-u32 NAME | OPERATION ...] [--object KEY=PATH]...\n       sigmalc {wasm32|x86_64|aarch64|windows-x86_64|windows-x86_64-exe|x86_64-exe|aarch64-exe} --link-objects NAME[,NAME...] --object ENTRY=PATH [--object KEY=PATH]...\n       sigmalc {ir|wasm32|x86_64|aarch64|windows-x86_64|windows-x86_64-exe|x86_64-exe|aarch64-exe|wasm32-object|x86_64-object|windows-x86_64-object|aarch64-object|wasm32-ir|x86_64-ir|windows-x86_64-ir|aarch64-ir} --export NAME=SPEC [OPERATION ...] [--export NAME=SPEC [OPERATION ...]]... [--unit KEY=PATH]... [--object KEY=PATH]...\n       sigmalc {wasm32|x86_64|aarch64|windows-x86_64}[-ir|-object] EXPORT {bytes[/ARITY]|list[/ARITY]|program[/ARITY]|Nat->Nat|Nat,Nat->Nat|Nat->Nat@program|Nat,Nat->Nat@program|Int->Int@program|Int,Int->Int@program} [--unit KEY=PATH]...\nx86_64-exe run 0 --startup linux|qemu-pvh links a static ELF with an optional --call-u32 emitByte/1.\nx86_64-exe run program --startup linux links a checked pure byte-list function with bounded stdin, stdout, and stderr without libc.\nx86_64-exe run session --startup linux links a frame function or retained start-and-step record to a request adapter.\nx86_64-exe run 'U64->U64' --startup uefi links an EFI application (requires llvm-uefi) with optional --callback 'outputChar=U32->U64'.\nwindows-x86_64 links a PE32+ DLL without an entry point, SDK or implicit runtime (requires llvm-coff).\nwindows-x86_64-exe links a console PE with explicit sigmal_entry and import objects (requires llvm-coff).\nFor custom ELF startup supply --object KEY=PATH defining _start instead. For Windows supply an object defining sigmal_entry that exits the process explicitly. Custom startup also accepts record exports and byte folds.\nFor a scalar export, ARITY can be a quoted signature such as 'U32,Float64->Float64' or '->U64'. Types are Bool, U8, U16, U32, U64, I8, I16, I32, I64, Float32 and Float64. A Unit result corresponds to C void.\nEach field SPEC is an arity, a scalar signature, bytes[/ARITY], Nat->Nat or Nat,Nat->Nat. Operations apply to the preceding scalar field. Use target-specific IR for byte folds, list producers, and buffered Nat exports; linked output is also supported.\nInt->Int@program and Int,Int->Int@program use the same VM export with tagged signed bytes; Nat->Nat@program or Nat,Nat->Nat@program selects a separate pure-program VM export with scratch measured in 64-bit words.\nThe program object and linked forms run a checked List U8 function returning List U8, Nat, Result (List U8) (List U8), or Result Nat (List U8) with caller-supplied scratch and up to 57 trailing U32 words; the Linux executable form supplies bounded buffers and scratch. The list form exports List U8 or ByteString followed by up to 59 U32 words to a List U8 result in caller-owned output. The words follow the input length and precede the output pointer. A Nat payload uses shortest unsigned little-endian bytes; zero is empty.\nLinked standalone list, Nat, and program exports accept --max-link-bytes N. The variant/KEY[:TYPE+TYPE][,KEY...] form declares scalar or Self child fields for a checked scalar fold over caller nodes; append ::RESULT for a machine scalar other than Unit (default U32), or ::RESULT/1 for one runtime U32 argument. variant-result/ with the same cases writes a checked same-family result to caller nodes. variant-map/INPUT::OUTPUT uses separate case tables for a result in another family.\nThe bytes form takes a pointer and length, then ARITY words (default 0, maximum 62).\nOPERATION is --call NAME=SIGNATURE, --callback KEY=SIGNATURE, --call-u32 NAME/ARITY, --callback-u32 KEY/ARITY, --load-u8 KEY, --store-u8 KEY, --fold-u8 KEY, --read-register-u32 KEY, --write-register-u32 KEY or --repeat KEY.\nThe repeat field starts another step with all new scalar arguments and the same pointers.\nEach memory operation adds one base pointer. Pointers precede word arguments in option order. Callers must supply valid memory grants and callbacks.\nExcept for eval and session, reads the entry source (binary proof package for replay or proof-reference) from stdin and writes generated output to stdout.\neval reads source from SOURCE.sigmal and at most 65536 input bytes from stdin; --word supplies decimal trailing U32 arguments in order; the kernel budget may stop sooner. Ok writes raw bytes to stdout and exits 0; Err writes raw bytes to stderr and exits 4.\nsession starts with an empty list. A frame function returns Ok [1,len_lo,len_hi,request...,state...] and receives [1,reply] or [0] on EOF followed by state. A retained record returns Ok [1,len_lo,len_hi,request...] and keeps state internally between those inputs. Ok [0,final...] finishes. Err writes its payload to stderr and exits 4.\nprove-library exports its final definition. proof-reference checks its library and writes a pinned reference.\n--evidence ID=PATH supplies a proof package for --unit ID=CLAIM on source requests, including eval and session.\n--portable ID=PATH imports a proof package at its checked claim without a source unit.\n--interface ID=PATH checks a saved interface against --unit ID=SOURCE.\n--package SHA256=PATH supplies a pinned import of that package or the proof being replayed.\nReplay checks the type. Pin the bytes to select a particular implementation.\n--link-objects skips stdin. The first object must define all named exports.\nFor linked outputs, --max-link-bytes N limits the final image to N bytes.\nObject and linked output require llvm-wasm (wasm32), llvm-x86 (ELF x86_64), llvm-aarch64 (ELF AArch64), llvm-coff (Windows x86_64 PE) or llvm (Wasm and ELF for x86-64 and AArch64). Use only trusted relocatable object files.";

const RETAINED_USAGE: &str = "sigmalc {wasm32|x86_64|aarch64|windows-x86_64}[-ir|-object] EXPORT retained [--unit KEY=PATH]...\nThe retained export keeps a checked pure state in caller scratch across calls; see the book's retained program section.";
const LIMIT_USAGE: &str = "--source-bytes N (source and package limit), --check-nodes N (term limit), --check-steps N (checking step limit), and --resolver-bytes N (selected import bytes) set positive decimal allowances for source requests. Other fixed limits still apply.";
const RAW_USAGE: &str = "--raw ID=PATH imports raw bytes as an immutable ByteString value without parsing them as source. Regular files over 64 KiB use range reads; set --resolver-bytes N for selected large units.";

struct FileRawStore {
    file: Mutex<File>,
    len: u64,
}

impl sigmal::RawStore for FileRawStore {
    fn len(&self) -> u64 {
        self.len
    }

    fn read_at(
        &self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
        let mut file = self
            .file
            .lock()
            .map_err(|_| sigmal::ProviderError::Failed)?;
        loop {
            match file.seek(SeekFrom::Start(offset)) {
                Ok(_) => break,
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => return Err(sigmal::ProviderError::Failed),
            }
        }
        loop {
            match file.read(output) {
                Ok(count) => return Ok(NonZeroUsize::new(count)),
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => return Err(sigmal::ProviderError::Failed),
            }
        }
    }
}

// Keep one extra byte so the checker can reject an oversized input
// without waiting for EOF or accepting a truncated unit.
fn read_input(input: impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    input
        .take(limit.saturating_add(1) as u64)
        .read_to_end(&mut bytes)?;
    Ok(bytes)
}

enum SourceInput {
    Bytes(Vec<u8>),
    File {
        file: File,
        len: u64,
        modified: Option<std::time::SystemTime>,
    },
}

impl SourceInput {
    fn from_file(path: &str, limit: usize) -> io::Result<Self> {
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        if metadata.is_file() && metadata.len() > 64 * 1024 {
            Ok(Self::File {
                file,
                len: metadata.len(),
                modified: metadata.modified().ok(),
            })
        } else {
            Ok(Self::Bytes(read_input(file, limit)?))
        }
    }

    fn position(&self, start: usize) -> Option<(usize, usize)> {
        match self {
            Self::Bytes(bytes) => source_position(bytes.as_slice(), start),
            Self::File { file, .. } => {
                let mut view = file.try_clone().ok()?;
                view.seek(SeekFrom::Start(0)).ok()?;
                source_position(view, start)
            }
        }
    }

    fn len(&self) -> io::Result<u64> {
        match self {
            Self::Bytes(bytes) => Ok(bytes.len() as u64),
            Self::File { len, .. } => Ok(*len),
        }
    }

    fn read_at(
        &mut self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
        match self {
            Self::Bytes(bytes) => {
                let start = usize::try_from(offset).map_err(|_| sigmal::ProviderError::Failed)?;
                let remaining = bytes.get(start..).unwrap_or_default();
                let count = remaining.len().min(output.len());
                output[..count].copy_from_slice(&remaining[..count]);
                Ok(NonZeroUsize::new(count))
            }
            Self::File {
                file,
                len,
                modified,
            } => {
                let metadata = file.metadata().map_err(|_| sigmal::ProviderError::Failed)?;
                if metadata.len() != *len || metadata.modified().ok() != *modified || offset > *len
                {
                    return Err(sigmal::ProviderError::Failed);
                }
                file.seek(SeekFrom::Start(offset))
                    .map_err(|_| sigmal::ProviderError::Failed)?;
                loop {
                    match file.read(output) {
                        Ok(count) => {
                            let metadata =
                                file.metadata().map_err(|_| sigmal::ProviderError::Failed)?;
                            if metadata.len() != *len
                                || metadata.modified().ok() != *modified
                                || count as u64 > len.saturating_sub(offset)
                                || (count == 0 && offset < *len)
                            {
                                return Err(sigmal::ProviderError::Failed);
                            }
                            return Ok(NonZeroUsize::new(count));
                        }
                        Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                        Err(_) => return Err(sigmal::ProviderError::Failed),
                    }
                }
            }
        }
    }
}

impl sigmal::PinnedSource for SourceInput {
    fn read_at(
        &mut self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
        SourceInput::read_at(self, offset, output)
    }
}

fn entry_limit(
    source: &SourceInput,
    limit: usize,
    path: &str,
) -> Result<(), Box<dyn std::error::Error>> {
    if source.len()? <= limit as u64 {
        return Ok(());
    }
    let error = sigmal::Diagnostic {
        kind: sigmal::ErrorKind::Limit,
        unit: None,
        span: 0..0,
        message: "source byte limit exceeded".into(),
    };
    if path == "<stdin>" {
        Err(Box::new(error))
    } else {
        Err(format!("{path}: {}", error.message).into())
    }
}

fn check_source(
    compiler: &sigmal::Compiler,
    source: &mut SourceInput,
    proof: Option<&[u8]>,
    units: &mut BTreeMap<&str, (&str, SourceInput)>,
    packages: &BTreeMap<[u8; 32], &str>,
) -> Result<sigmal::Checked, sigmal::Diagnostic> {
    let keys: BTreeSet<&str> = units.keys().copied().collect();
    let resolve = |lookup: sigmal::Lookup<'_>,
                   offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
        match lookup {
            sigmal::Lookup::Text(key) if keys.contains(key) => offer(key.as_bytes()),
            _ => Err(sigmal::ProviderError::Missing),
        }
    };
    let read_unit = |id: &str, offset: u64, output: &mut [u8]| {
        units
            .get_mut(id)
            .ok_or(sigmal::ProviderError::Missing)?
            .1
            .read_at(offset, output)
    };
    let imports = |hash: &[u8; 32], offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
        let path = packages.get(hash).ok_or(sigmal::ProviderError::Missing)?;
        offer_file(path, offer)
    };
    if let Some(proof) = proof {
        compiler.replay_pinned(proof, source, None, resolve, read_unit, imports)
    } else {
        compiler.check_pinned(source, None, resolve, read_unit, imports)
    }
}

fn offer_file(
    path: &str,
    offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult,
) -> sigmal::ProviderResult {
    use sigmal::ProviderError::{Failed, Missing};
    let mut file = File::open(path).map_err(|e| match e.kind() {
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

fn source_result<T>(
    result: Result<T, sigmal::Diagnostic>,
    root: (&str, &SourceInput),
    units: &BTreeMap<&str, (&str, SourceInput)>,
) -> Result<T, Box<dyn std::error::Error>> {
    result.map_err(|diagnostic| {
        let source = match diagnostic.unit.as_deref() {
            Some(unit) => units.get(unit).map(|(path, source)| (*path, source)),
            None => Some(root),
        };
        let Some((path, source)) = source else {
            return Box::new(diagnostic) as Box<dyn std::error::Error>;
        };
        if diagnostic.span == (0..0) {
            return if path == "<stdin>" {
                Box::new(diagnostic) as Box<dyn std::error::Error>
            } else {
                format!("{path}: {}", diagnostic.message).into()
            };
        }
        let position = source.position(diagnostic.span.start);
        let Some((line, column)) = position else {
            return Box::new(diagnostic) as Box<dyn std::error::Error>;
        };
        format!("{path}:{line}:{column}: {}", diagnostic.message).into()
    })
}

fn source_position(source: impl Read, start: usize) -> Option<(usize, usize)> {
    let mut input = BufReader::new(source).bytes();
    let (mut line, mut column, mut index) = (1, 1, 0);
    let mut pending_cr = false;
    loop {
        let next = input.next();
        if index == start {
            if pending_cr && !matches!(next, Some(Ok(b'\n'))) {
                line += 1;
                column = 1;
            }
            return if next.is_none() || matches!(next, Some(Ok(_))) {
                Some((line, column))
            } else {
                None
            };
        }
        let byte = next?.ok()?;
        if pending_cr {
            line += 1;
            column = 1;
            pending_cr = false;
            if byte == b'\n' {
                index += 1;
                continue;
            }
        }
        match byte {
            b'\r' => pending_cr = true,
            b'\n' => {
                line += 1;
                column = 1;
            }
            _ => column += 1,
        }
        index += 1;
    }
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 1 && args[0] == "--help" {
        let limits = sigmal::Limits::default();
        eprintln!(
            "{USAGE}\n{RETAINED_USAGE}\n{LIMIT_USAGE}\n{RAW_USAGE}\nDefaults: {} source bytes, {} nodes, {} steps, {} resolver bytes.",
            limits.source_bytes, limits.nodes, limits.steps, limits.resolver_bytes
        );
        return Ok(());
    }
    let command = args.first().ok_or(USAGE)?;
    let session = command == "session";
    let evaluating = command == "eval" || session;
    let checking = matches!(
        command.as_str(),
        "check"
            | "prove"
            | "prove-library"
            | "interface"
            | "replay"
            | "proof-reference"
            | "eval"
            | "session"
    );
    let mut pos = match command.as_str() {
        "check" | "prove" | "prove-library" | "interface" => 1,
        "replay" | "proof-reference" | "eval" | "session" if args.len() >= 2 => 2,
        _ if !checking && args.len() >= 3 => 3,
        _ => return Err(USAGE.into()),
    };
    let mut units = Vec::new();
    let mut evidence = Vec::new();
    let mut packages = std::collections::BTreeMap::new();
    let mut objects = Vec::new();
    let mut options = Vec::new();
    let mut words = Vec::new();
    let mut check_nodes = None;
    let mut check_steps = None;
    let mut resolver_bytes = None;
    let mut source_bytes = None;
    while pos < args.len() {
        let option = args[pos].as_str();
        let value = args.get(pos + 1).ok_or(USAGE)?.as_str();
        pos += 2;
        match option {
            "--resolver-bytes" | "--source-bytes" => {
                let label = if option == "--resolver-bytes" {
                    "resolver byte"
                } else {
                    "source byte"
                };
                let expected = if option == "--resolver-bytes" {
                    "expected a positive decimal resolver byte allowance"
                } else {
                    "expected a positive decimal source byte allowance"
                };
                let amount = digits(value, expected)?;
                if amount == 0 {
                    return Err(format!("{label} allowance must be positive").into());
                }
                let slot = if option == "--resolver-bytes" {
                    &mut resolver_bytes
                } else {
                    &mut source_bytes
                };
                if slot.replace(amount).is_some() {
                    return Err(format!("duplicate {label} allowance").into());
                }
            }
            "--check-nodes" | "--check-steps" => {
                let amount = digits(value, "expected a positive decimal check allowance")?;
                if amount == 0 {
                    return Err("check allowance must be positive".into());
                }
                let slot = if option == "--check-nodes" {
                    &mut check_nodes
                } else {
                    &mut check_steps
                };
                if slot.replace(amount).is_some() {
                    return Err("duplicate check allowance".into());
                }
            }
            "--word" if command == "eval" => {
                if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
                    return Err("expected a decimal U32 after --word".into());
                }
                words.push(value.parse::<u32>().map_err(|_| "word exceeds U32")?);
            }
            "--package" => {
                let (key, path) = value
                    .split_once('=')
                    .filter(|(_, p)| !p.is_empty())
                    .ok_or("expected --package SHA256=PATH")?;
                if packages.insert(digest(key)?, path).is_some() {
                    return Err("duplicate proof package digest".into());
                }
            }
            "--unit" | "--object" | "--evidence" | "--portable" | "--interface" | "--raw" => {
                let (key, path) = value
                    .split_once('=')
                    .filter(|(k, p)| !k.is_empty() && !p.is_empty())
                    .ok_or("expected nonempty key and path in KEY=PATH")?;
                if option == "--unit" {
                    units.push((key, path));
                } else if matches!(
                    option,
                    "--evidence" | "--portable" | "--interface" | "--raw"
                ) {
                    evidence.push((key, path, option));
                } else if !checking {
                    objects.push((key, path));
                } else {
                    return Err(USAGE.into());
                }
            }
            _ if !checking => options.push((option, value)),
            _ => return Err(USAGE.into()),
        }
    }
    if command != "replay"
        && !packages.is_empty()
        && !evidence
            .iter()
            .any(|&(_, _, kind)| matches!(kind, "--evidence" | "--portable"))
    {
        return Err("--package requires replay, --evidence or --portable".into());
    }
    let build = if checking {
        None
    } else {
        Some(Build::parse(
            Format::parse(command).ok_or(USAGE)?,
            &args[1],
            &args[2],
            &options,
            !objects.is_empty(),
            USAGE,
        )?)
    };
    if let Some(build) = build.as_ref().filter(|b| b.objects_only()) {
        if !units.is_empty()
            || !evidence.is_empty()
            || check_nodes.is_some()
            || check_steps.is_some()
            || resolver_bytes.is_some()
            || source_bytes.is_some()
        {
            return Err("a saved link takes no source units or allowances".into());
        }
        // The caller selects trusted objects, including the entry.
        let image = unsafe { build.emit(None, &objects, |path, offer| offer_file(path, offer)) }?;
        io::stdout().lock().write_all(&image)?;
        return Ok(());
    }
    let mut compiler = sigmal::Compiler::new();
    if let Some(nodes) = check_nodes {
        compiler.limits.nodes = nodes;
    }
    if let Some(steps) = check_steps {
        compiler.limits.steps = steps;
    }
    if let Some(bytes) = resolver_bytes {
        compiler.limits.resolver_bytes = bytes;
    }
    if let Some(bytes) = source_bytes {
        compiler.limits.source_bytes = bytes;
    }
    let limit = compiler.limits.source_bytes;
    let mut validator = sigmal::Compiler::new();
    validator.limits.source_bytes = compiler.limits.source_bytes;
    validator.limits.resolver_bytes = compiler.limits.resolver_bytes;
    let mut unit_sources = BTreeMap::new();
    // shortcut: large units hold one descriptor each; pool handles if host descriptor limits become a problem.
    for (key, path) in units {
        validator.add_unit(key, &[])?;
        let source = SourceInput::from_file(path, limit)?;
        if source.len()? > limit as u64 {
            return Err(Box::new(sigmal::Diagnostic {
                kind: sigmal::ErrorKind::Limit,
                unit: Some(key.into()),
                span: 0..0,
                message: "source byte limit exceeded".into(),
            }));
        }
        unit_sources.insert(key, (path, source));
    }
    let mut raw_remaining = compiler.limits.resolver_bytes;
    for (id, path, kind) in evidence {
        match kind {
            "--raw" => validator.add_raw_unit(id, &[][..])?,
            "--portable" => validator.add_portable_package(id, &[][..])?,
            "--interface" => validator.add_interface(id, &[][..])?,
            _ => validator.add_evidence(id, &[][..])?,
        }
        if kind == "--raw" {
            let file = File::open(path)?;
            // DECISION(2026-12-29): Range-read large regular files and buffer smaller or nonregular inputs. Why: pseudo-files can report a regular-file length yet yield fewer bytes. Rejected: range reads for every raw path (they would lose pipe data).
            let stored_len = file
                .metadata()
                .ok()
                .filter(|metadata| metadata.is_file() && metadata.len() > 64 * 1024)
                .map(|metadata| metadata.len());
            if let Some(len) = stored_len {
                compiler.add_raw_store(
                    id,
                    FileRawStore {
                        file: Mutex::new(file),
                        len,
                    },
                )?;
            } else {
                let bytes = read_input(file, raw_remaining)?;
                if bytes.len() > raw_remaining {
                    return Err("raw units exceed the resolver byte allowance".into());
                }
                raw_remaining -= bytes.len();
                compiler.add_raw_unit(id, bytes)?;
            }
            continue;
        }
        let bytes = read_input(File::open(path)?, limit)?;
        match kind {
            "--interface" => compiler.add_interface(id, bytes)?,
            "--portable" => compiler.add_portable_package(id, bytes)?,
            _ => compiler.add_evidence(id, bytes)?,
        }
    }
    validator.check(b"")?;
    if matches!(command.as_str(), "replay" | "proof-reference") {
        let source = read_input(io::stdin().lock(), limit)?;
        let mut claim = SourceInput::from_file(&args[1], limit)?;
        entry_limit(&claim, limit, &args[1])?;
        if command == "replay" {
            source_result(
                check_source(
                    &compiler,
                    &mut claim,
                    Some(&source),
                    &mut unit_sources,
                    &packages,
                ),
                (&args[1], &claim),
                &unit_sources,
            )?;
        } else {
            let reference = source_result(
                check_source(&compiler, &mut claim, None, &mut unit_sources, &packages)
                    .and_then(|checked| checked.into_proof_reference(&source)),
                (&args[1], &claim),
                &unit_sources,
            )?;
            io::stdout().lock().write_all(&reference)?;
        }
        return Ok(());
    }
    let mut source = if evaluating {
        SourceInput::from_file(&args[1], limit)?
    } else {
        SourceInput::Bytes(read_input(io::stdin().lock(), limit)?)
    };
    let source_path = if evaluating { &args[1] } else { "<stdin>" };
    entry_limit(&source, limit, source_path)?;
    let checked = source_result(
        check_source(&compiler, &mut source, None, &mut unit_sources, &packages),
        (source_path, &source),
        &unit_sources,
    )?;
    if session {
        let mut runner = source_result(checked.session(), (source_path, &source), &unit_sources)?;
        let retained = runner.is_retained();
        // DECISION(2026-12-29): Forward frame state only for replay sessions. Why: a retained session already holds its checked state across calls. Rejected: a growing reply log (replays earlier work).
        let mut frame = Vec::new();
        let mut eof = false;
        let mut input = io::stdin().lock();
        loop {
            match source_result(runner.step(&frame), (source_path, &source), &unit_sources)? {
                Ok(bytes) if bytes.len() <= 65_536 => match bytes.split_first() {
                    Some((&0, final_bytes)) => {
                        io::stdout().lock().write_all(final_bytes)?;
                        return Ok(());
                    }
                    Some((&1, _)) => {
                        if bytes.len() < 3 {
                            return Err("session request needs a two-byte length".into());
                        }
                        let request_len = usize::from(u16::from_le_bytes([bytes[1], bytes[2]]));
                        let request_end = 3 + request_len;
                        if request_end > bytes.len() {
                            return Err("session request length exceeds its frame".into());
                        }
                        if retained && request_end != bytes.len() {
                            return Err("retained session request has trailing bytes".into());
                        }
                        if eof {
                            return Err("session requested input after EOF".into());
                        }
                        let request = &bytes[3..request_end];
                        let state = &bytes[request_end..];
                        let mut output = io::stdout().lock();
                        output.write_all(request)?;
                        output.flush()?;
                        let mut reply = [0];
                        match input.read_exact(&mut reply) {
                            Ok(()) => {
                                frame.clear();
                                frame.extend_from_slice(&[1, reply[0]]);
                            }
                            Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => {
                                eof = true;
                                frame.clear();
                                frame.push(0);
                            }
                            Err(error) => return Err(error.into()),
                        }
                        if !retained {
                            frame.extend_from_slice(state);
                        }
                    }
                    _ => return Err("session program needs a 0 or 1 result tag".into()),
                },
                Ok(_) => return Err("session result exceeds 65536 bytes".into()),
                Err(bytes) => {
                    if bytes.len() > 65_536 {
                        return Err("session result exceeds 65536 bytes".into());
                    }
                    io::stderr().lock().write_all(&bytes)?;
                    std::process::exit(4);
                }
            }
        }
    }
    if evaluating {
        let input = read_input(io::stdin().lock(), 65_536)?;
        if input.len() > 65_536 {
            return Err("program input exceeds 65536 bytes".into());
        }
        match source_result(
            checked.eval_program_with_words(&input, &words),
            (source_path, &source),
            &unit_sources,
        )? {
            Ok(bytes) => io::stdout().lock().write_all(&bytes)?,
            Err(bytes) => {
                io::stderr().lock().write_all(&bytes)?;
                std::process::exit(4);
            }
        }
        return Ok(());
    }
    drop(source);
    drop(unit_sources);
    drop(compiler);
    if matches!(command.as_str(), "prove" | "prove-library" | "interface") {
        let bytes = match command.as_str() {
            "interface" => checked.into_interface()?,
            "prove-library" => checked.into_proof_library()?,
            _ => checked.into_proof_package()?,
        };
        io::stdout().lock().write_all(&bytes)?;
        return Ok(());
    }
    if let Some(build) = build {
        // The caller explicitly selects these trusted input files.
        let bytes = unsafe {
            build.emit(Some(&checked), &objects, |path, offer| {
                offer_file(path, offer)
            })
        }?;
        io::stdout().lock().write_all(&bytes)?;
    }
    Ok(())
}
fn main() {
    if let Err(error) = run().and_then(|()| io::stdout().flush().map_err(Into::into)) {
        eprintln!("sigmalc: {error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_only_one_byte_past_the_limit() {
        for len in [0, 3, 4, 5, 100] {
            let bytes = vec![42; len];
            let mut input = bytes.as_slice();
            let got = read_input(&mut input, 4).unwrap();
            assert_eq!(got, &bytes[..len.min(5)]);
            assert_eq!(input, &bytes[len.min(5)..]);
        }
    }

    #[test]
    fn truncated_source_file_does_not_confirm_end() {
        let path = std::env::temp_dir().join(format!(
            "sigmal-pinned-source-{}-{:?}.sigmal",
            std::process::id(),
            std::thread::current().id()
        ));
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        file.write_all(&vec![b' '; 65_537]).unwrap();
        file.write_all(b"7").unwrap();
        drop(file);
        let mut source = SourceInput::from_file(path.to_str().unwrap(), 1_000_000).unwrap();
        assert!(matches!(source, SourceInput::File { .. }));
        std::fs::write(&path, b"7").unwrap();
        assert_eq!(
            source.read_at(0, &mut [0; 8192]),
            Err(sigmal::ProviderError::Failed)
        );
        drop(source);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn variant_binding_requires_complete_field_types() {
        let parse = |spec| {
            Build::parse(
                Format::SliceIr(sigmal::Target::Wasm32),
                "score",
                spec,
                &[],
                false,
                USAGE,
            )
        };
        assert!(parse("variant/Red,Green:U8,Blue:U32+Bool").is_ok());
        assert!(parse("variant/Lit:U32,Sub:Self+Self").is_ok());
        assert!(parse("variant/Leaf:U64,Pair:Self+Self::U64").is_ok());
        assert!(parse("variant/Off,On::Bool").is_ok());
        assert!(parse("variant/Leaf:U32,Fork:Self+U32+Self::Bool/1").is_ok());
        assert!(parse("variant-result/Lit:U32,Sub:Self+Self").is_ok());
        assert!(parse("variant-map/Leaf:U32,Wrap:Self::Item:U32+Self,Nil,Spare").is_ok());
        for spec in [
            "variant/",
            "variant/Red,",
            "variant/Red:",
            "variant/Red:U8+",
            "variant/Red:Other",
            "variant/Sub:Selfish",
            "variant/Leaf:U64::Unit",
            "variant/Leaf:U64::",
            "variant/Leaf:U64::Unknown",
            "variant/Leaf::Bool/0",
            "variant/Leaf::Bool/2",
            "variant/Leaf::Bool/U32",
            "variant-map/Leaf:U32,Wrap:Self",
            "variant-map/Leaf:U32::",
            "variant-map/::Nil",
        ] {
            assert!(parse(spec).is_err(), "{spec}");
        }
    }
}
