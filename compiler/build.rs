// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use std::{
    env,
    ffi::OsStr,
    path::{Path, PathBuf},
    process::Command,
};

// Each hook must match an undefined reference in each listed LLD archive.
const HOOKS: &[(&str, &str, &[&str])] = &[
    ("getenv", "sigmal_lld_getenv", &["Wasm", "ELF", "COFF"]),
    (
        "_ZN4llvm12MemoryBuffer7getFileERKNS_5TwineEbbbSt8optionalINS_5AlignEE",
        "sigmal_lld_read",
        &["Wasm", "ELF", "COFF"],
    ),
    (
        "_ZN4llvm16FileOutputBuffer6createENS_9StringRefEmj",
        "sigmal_lld_output",
        &["Wasm", "ELF", "COFF", "Common"],
    ),
    (
        "_ZN4llvm3sys2fs6accessERKNS_5TwineENS1_10AccessModeE",
        "sigmal_lld_probe_input",
        &["Wasm", "ELF", "COFF", "Common"],
    ),
    (
        "_ZN3lld13tryCreateFileEN4llvm9StringRefE",
        "sigmal_lld_probe_output",
        &["Wasm", "ELF", "COFF"],
    ),
    (
        "_ZN4llvm3sys2fs11getUniqueIDENS_5TwineERNS1_8UniqueIDE",
        "sigmal_lld_file_id",
        &["COFF"],
    ),
    (
        "_ZN3lld11unlinkAsyncEN4llvm9StringRefE",
        "sigmal_lld_remove",
        &["ELF"],
    ),
];

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let mut supported = Vec::new();
    let mut drivers = Vec::new();
    if cfg!(feature = "llvm-wasm") {
        supported.push("WebAssembly");
        drivers.push("Wasm");
    }
    if cfg!(feature = "llvm-x86") {
        supported.push("X86");
        drivers.push("ELF");
    }
    if cfg!(feature = "llvm-aarch64") {
        supported.push("AArch64");
        if !drivers.contains(&"ELF") {
            drivers.push("ELF");
        }
    }
    if cfg!(feature = "llvm-coff") {
        drivers.push("COFF");
    }
    if supported.is_empty() {
        return;
    }
    supported.sort_unstable();
    drivers.push("Common");
    for variable in ["LLVM_CONFIG", "LLD_PREFIX", "CXX", "LIBRARY_PATH"] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    println!("cargo:rerun-if-changed=native/adapter.cpp");
    let host = env::var("HOST").unwrap();
    let target = env::var("TARGET").unwrap();
    let bare = target == "x86_64-unknown-none";
    let musl = target == "x86_64-unknown-linux-musl";
    let dynamic_gnu = target == "x86_64-unknown-linux-gnu"
        && !env::var("CARGO_CFG_TARGET_FEATURE")
            .unwrap_or_default()
            .split(',')
            .any(|f| f == "crt-static");
    assert!(
        host.starts_with("x86_64-unknown-linux-") && (host == target || musl || bare),
        "build the LLVM backend on x86-64 Linux for the host, x86_64-unknown-linux-musl or x86_64-unknown-none"
    );

    let config = env::var_os("LLVM_CONFIG").unwrap_or_else(|| "llvm-config-20".into());
    let version = config_value(&config, "--version");
    assert!(
        version.starts_with("20.1."),
        "expected LLVM 20.1, found {version}"
    );
    if musl {
        let triple = config_value(&config, "--host-target");
        assert!(
            triple.starts_with("x86_64-") && triple.ends_with("-linux-musl"),
            "the compiler target {target} needs LLVM built for x86-64 musl, found {triple}"
        );
    }
    let bin = PathBuf::from(config_value(&config, "--bindir"));
    let lld = env::var_os("LLD_PREFIX").map_or_else(
        || PathBuf::from(config_value(&config, "--prefix")),
        PathBuf::from,
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));

    let cxx = env::var_os("CXX").unwrap_or_else(|| "c++".into());
    if cfg!(feature = "llvm-x86") {
        // Assemble once. The compiler can link either object from memory.
        println!("cargo:rerun-if-changed=native/boot.S");
        for name in ["linux", "linux-program", "linux-session", "qemu-pvh"] {
            println!("cargo:rerun-if-changed=native/{name}.S");
            run(Command::new(&cxx)
                .args(["-c", "-g0", "-x", "assembler-with-cpp"])
                .arg(format!("native/{name}.S"))
                .arg("-o")
                .arg(out.join(format!("{name}.o"))));
        }
        run(Command::new(&cxx)
            .args(["-c", "-g0", "-x", "assembler-with-cpp", "-DRETAINED"])
            .arg("native/linux-session.S")
            .arg("-o")
            .arg(out.join("linux-retained-session.o")));
    }
    // The registration functions in llvm-c/Target.h have signature void(void).
    let targets = config_value(&config, "--targets-built");
    for &arch in &supported {
        assert!(
            targets.split_whitespace().any(|t| t == arch),
            "LLVM lacks {arch}"
        );
    }
    let mut registrations = std::collections::BTreeMap::new();
    let parts = [
        "TargetInfo",
        "Target",
        "TargetMC",
        "AsmPrinter",
        "AsmParser",
    ];
    for arch in targets.split_whitespace() {
        for part in parts {
            registrations.insert(
                format!("LLVMInitialize{arch}{part}"),
                supported.contains(&arch),
            );
        }
    }

    let mut compile = Command::new(&cxx);
    for arch in &supported {
        compile.arg(format!("-DSIGMAL_{}", arch.to_ascii_uppercase()));
    }
    if cfg!(feature = "llvm-coff") {
        compile.arg("-DSIGMAL_COFF");
    }
    if cfg!(feature = "llvm-uefi") {
        compile.arg("-DSIGMAL_UEFI");
    }
    if config_value(&config, "--has-rtti") == "NO" {
        compile.arg("-fno-rtti");
    }
    let includes = PathBuf::from(config_value(&config, "--includedir"));
    compile
        .args(["-std=c++17", "-fPIC", "-fno-exceptions", "-DNDEBUG", "-I"])
        .arg(&includes)
        .arg("-I")
        .arg(lld.join("include"));
    if cfg!(feature = "llvm-coff") {
        build_coff_writer(&compile, &bin, &out, &includes);
    }
    run(compile
        .args(["-c", "native/adapter.cpp", "-o"])
        .arg(out.join("adapter.o")));

    // Redirect the listed references in the copies bundled by this crate.
    for &driver in &drivers {
        let archive = format!("liblld{driver}.a");
        let input = lld.join("lib").join(&archive);
        println!("cargo:rerun-if-changed={}", input.display());
        let input = if driver == "COFF" {
            replace_coff_writer(&bin, &out, &input)
        } else {
            input
        };
        let original = undefined_symbols(&bin, &input);
        let mut objcopy = Command::new(bin.join("llvm-objcopy"));
        for (symbol, &enabled) in &registrations {
            if !enabled && original.lines().any(|line| line == symbol) {
                objcopy.arg(format!("--redefine-sym={symbol}=sigmal_lld_skip_target"));
            }
        }
        for (symbol, hook, drivers) in HOOKS {
            let required = drivers.contains(&driver);
            assert_eq!(
                original.lines().any(|line| line == *symbol),
                required,
                "unexpected reference set for {symbol} in {}",
                input.display()
            );
            if required {
                objcopy.arg(format!("--redefine-sym={symbol}={hook}"));
            }
        }
        let patched = out.join(archive);
        run(objcopy.arg(&input).arg(&patched));
        let references = undefined_symbols(&bin, &patched);
        for name in references
            .lines()
            .filter(|s| s.starts_with("LLVMInitialize"))
        {
            assert_eq!(
                registrations.get(name),
                Some(&true),
                "unexpected registration {name} in {driver}"
            );
        }
        for (symbol, hook, drivers) in HOOKS {
            assert!(
                !references.lines().any(|line| line == *symbol)
                    && references.lines().any(|line| line == *hook) == drivers.contains(&driver),
                "could not verify redirection from {symbol} to {hook} in {}",
                patched.display()
            );
        }
    }

    // Resolve the archive cycle here so downstream Rust and C callers
    // need no LLVM installation.
    let libdir = PathBuf::from(config_value(&config, "--libdir"));
    // An unrelated archive can supply a C++ template before libstdc++
    // and pull in its entire target. Request only the selected targets,
    // LLVM's LTO implementation and the drivers' option parser.
    let mut components = vec!["lto", "option"];
    if cfg!(feature = "llvm-coff") {
        components.extend([
            "libdriver",
            "windowsdriver",
            "windowsmanifest",
            "debuginfopdb",
        ]);
    }
    let libraries = |what: &str| {
        stdout(
            Command::new(&config)
                .args(["--link-static", what])
                .args(supported.iter().map(|arch| arch.to_ascii_lowercase()))
                .args(&components),
        )
    };
    let components = libraries("--libnames");
    let system = libraries("--system-libs");
    let mut link = Command::new(&cxx);
    // Resolve COMDAT duplicates before localizing. Otherwise the final link
    // could discard a private definition in favor of a caller's C++ template.
    link.current_dir(&out).args([
        "-nostdlib",
        "-no-pie",
        "-r",
        "-o",
        "combined.o",
        "adapter.o",
        "-Wl,--force-group-allocation,-Bstatic,--start-group",
    ]);
    for driver in &drivers {
        link.arg(format!("liblld{driver}.a"));
    }
    let mut add = |name: &str| {
        let mut path = libdir.join(name);
        if !path.is_file() {
            // The C++ toolchain also searches split packages in LIBRARY_PATH.
            path = PathBuf::from(config_value(&cxx, &format!("-print-file-name={name}")));
        }
        assert!(path.is_file(), "missing static archive {name}");
        let path = path.canonicalize().expect("resolve static archive");
        println!("cargo:rerun-if-changed={}", path.display());
        link.arg(&path);
        path
    };
    for archive in components.split_whitespace() {
        add(archive);
    }
    add("libstdc++.a");
    for flag in system.split_whitespace() {
        match flag {
            "-lrt" | "-ldl" | "-lm" | "-lpthread" => (),
            _ => {
                let name = flag
                    .strip_prefix("-l")
                    .unwrap_or_else(|| panic!("expected -lNAME from llvm-config, found {flag}"));
                let archive = add(&format!("lib{name}.a"));
                // The COFF manifest code can pull in a libxml2 built with
                // XZ support even though an EFI image has no manifest.
                if cfg!(feature = "llvm-coff")
                    && name == "xml2"
                    && undefined_symbols(&bin, &archive)
                        .lines()
                        .any(|s| s.starts_with("lzma_"))
                {
                    add("liblzma.a");
                }
            }
        }
    }
    // DECISION(2026-12-28): Bundle bare backend math. Why: freestanding C archives need no external libm.
    if dynamic_gnu || bare {
        add("libquadmath.a");
    }
    add("libgcc_eh.a");
    add("libgcc.a");
    if dynamic_gnu || bare {
        println!("cargo:rerun-if-env-changed=SIGMAL_MUSL_LIBC");
        add_embedded_math(&mut link, &bin, &out);
    }
    run(link.arg("-Wl,--end-group"));

    // Keep the backend's C++ symbols private even when the caller uses LLVM.
    run(Command::new(bin.join("llvm-objcopy"))
        .current_dir(&out)
        .args([
            "--keep-global-symbol=sigmal_emit_object",
            "--keep-global-symbol=sigmal_link_objects",
            "--keep-global-symbol=sigmal_link_uefi",
            "combined.o",
            "backend.o",
        ]));
    let definitions = stdout(Command::new(bin.join("llvm-nm")).current_dir(&out).args([
        "--defined-only",
        "--just-symbol-name",
        "backend.o",
    ]));
    let mut registered: Vec<_> = definitions
        .lines()
        .filter_map(|f| f.strip_prefix("LLVMInitialize")?.strip_suffix("TargetInfo"))
        .collect();
    registered.sort_unstable();
    assert_eq!(registered, supported, "unexpected embedded LLVM targets");

    let symbols = stdout(Command::new(bin.join("llvm-nm")).current_dir(&out).args([
        "--extern-only",
        "--format=posix",
        "backend.o",
    ]));
    for line in symbols.lines() {
        let mut columns = line.split_whitespace();
        let name = columns.next().unwrap();
        match columns.next().unwrap() {
            "T" if matches!(name, "sigmal_emit_object" | "sigmal_link_objects") => (),
            "T" if cfg!(feature = "llvm-uefi") && name == "sigmal_link_uefi" => (),
            "w" | "v" => (), // Optional weak references.
            "U" if !["_Z", "LLVM", "lld", "ZSTD_", "xml", "lzma_"]
                .iter()
                .any(|prefix| name.starts_with(prefix)) => {}
            _ => panic!("unexpected external backend symbol: {line}"),
        }
    }
    std::fs::remove_file(out.join("combined.o")).expect("remove intermediate object");
    run(Command::new(bin.join("llvm-ar")).current_dir(&out).args([
        "rcs",
        "libsigmal_embedded.a",
        "backend.o",
    ]));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=sigmal_embedded");
    if !bare {
        if musl || target.ends_with("-gnu") {
            let unwind = PathBuf::from(config_value(&cxx, "-print-file-name=libgcc_eh.a"));
            println!(
                "cargo:rustc-link-search=native={}",
                unwind.parent().unwrap().display()
            );
        }
        if !dynamic_gnu {
            println!("cargo:rustc-link-lib=m");
        }
    }
}

// A static glibc libm can refer to private CPU dispatch data that the
// dynamic loader does not export. Bare clients also need no external libm.
// Extract only math and fenv objects from musl, never libc or startup objects.
fn add_embedded_math(link: &mut Command, bin: &Path, out: &Path) {
    let archive = env::var_os("SIGMAL_MUSL_LIBC")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/usr/lib/x86_64-linux-musl/libc.a"));
    let archive = archive.canonicalize().unwrap_or_else(|err| {
        panic!(
            "{}: {err}. Install x86-64 musl-dev or set SIGMAL_MUSL_LIBC to its libc.a",
            archive.display()
        )
    });
    println!("cargo:rerun-if-changed={}", archive.display());
    let members: Vec<_> = "
        acos asin atan atan2 ceil cos cosh erf exp expm1 fabs fenv floor fmod ilogb
        log log10 log1p log2 log2f logb logl modf nextafter pow rint round
        scalbn sin sinh sqrt tan tanh trunc
        exp_data log_data log2_data log2f_data pow_data
        __cos __expo2 __rem_pio2 __rem_pio2_large __sin __tan
        __math_divzero __math_divzerof __math_invalid __math_invalidf
        __math_oflow __math_uflow __math_xflow"
        .split_whitespace()
        .map(|name| format!("{name}.lo"))
        .collect();
    run(Command::new(bin.join("llvm-ar"))
        .current_dir(out)
        .arg("x")
        .arg(archive)
        .args(&members));
    // LLVM can fold binary128 logarithms. On x86-64 GNU, logq and
    // logf128 share the binary128 ABI. Keep both names private below.
    link.args(&members).arg("-Wl,-u,logq,--defsym=logf128=logq");
}

// FAILED(2026-12-18): Refusing the COFF buffer -> LLD exited the caller. Now: report an ordinary link error before writing the image.
fn build_coff_writer(compile: &Command, bin: &Path, out: &Path, includes: &Path) {
    println!("cargo:rerun-if-env-changed=LLD_SOURCE");
    println!("cargo:rerun-if-env-changed=LLVM_TABLEGEN");
    let coff = PathBuf::from(
        env::var_os("LLD_SOURCE")
            .expect("llvm-coff needs LLD_SOURCE pointing to the matching LLD source directory"),
    )
    .join("COFF");
    println!("cargo:rerun-if-changed={}", coff.display());
    let writer = std::fs::read_to_string(coff.join("Writer.cpp")).expect("read COFF/Writer.cpp");
    let open = "    openFile(ctx.config.outputFile);";
    let allocate = r#"  buffer = CHECK(
      FileOutputBuffer::create(path, fileSize, FileOutputBuffer::F_executable),
      "failed to open " + path);"#;
    for fragment in [open, allocate] {
        assert_eq!(
            writer.matches(fragment).count(),
            1,
            "unexpected LLD COFF writer"
        );
    }
    let writer = writer.replace(open, "    openFile(ctx.config.outputFile);\n    if (!buffer) return;")
        .replace(allocate, r#"  auto output = FileOutputBuffer::create(path, fileSize, FileOutputBuffer::F_executable);
  if (!output) {
    Err(ctx) << toString(output.takeError());
    return;
  }
  buffer = std::move(*output);"#);
    let source = out.join("Writer.cpp");
    std::fs::write(&source, writer).expect("write private COFF writer");
    let tblgen =
        env::var_os("LLVM_TABLEGEN").map_or_else(|| bin.join("llvm-tblgen"), PathBuf::from);
    run(Command::new(tblgen)
        .arg("-I")
        .arg(includes)
        .arg("-gen-opt-parser-defs")
        .arg(coff.join("Options.td"))
        .arg("-o")
        .arg(out.join("Options.inc")));
    run(Command::new(compile.get_program())
        .args(compile.get_args())
        .args(["-O2", "-I"])
        .arg(out)
        .arg("-I")
        .arg(coff)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(out.join("Writer.o")));
}

fn replace_coff_writer(bin: &Path, out: &Path, input: &Path) -> PathBuf {
    let ar = bin.join("llvm-ar");
    let members = stdout(Command::new(&ar).arg("t").arg(input));
    let mut writers = members
        .lines()
        .filter(|s| matches!(*s, "Writer.o" | "Writer.cpp.o"));
    let original = writers.next().expect("missing COFF writer");
    assert!(writers.next().is_none(), "multiple COFF writers");
    let private = out.join("coff.a");
    std::fs::copy(input, &private).expect("copy COFF archive");
    run(Command::new(&ar).arg("d").arg(&private).arg(original));
    run(Command::new(&ar)
        .arg("rs")
        .arg(&private)
        .arg(out.join("Writer.o")));
    private
}

fn config_value(config: &OsStr, option: &str) -> String {
    stdout(Command::new(config).arg(option)).trim().into()
}

fn undefined_symbols(bin: &Path, archive: &Path) -> String {
    stdout(
        Command::new(bin.join("llvm-nm"))
            .args(["--undefined-only", "--just-symbol-name"])
            .arg(archive),
    )
}

fn stdout(command: &mut Command) -> String {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("run {command:?}: {error}"));
    assert!(
        output.status.success(),
        "{command:?} failed with {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("LLVM tool output is UTF-8")
}

fn run(command: &mut Command) {
    let status = command
        .status()
        .unwrap_or_else(|error| panic!("run {command:?}: {error}"));
    assert!(status.success(), "{command:?} failed with {status}");
}
