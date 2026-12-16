// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use std::{
    env,
    ffi::OsStr,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

// Each hook must match an undefined reference in each listed LLD archive.
const HOOKS: &[(&str, &str, &[&str])] = &[
    ("getenv", "sigmal_lld_getenv", &["Wasm", "ELF"]),
    (
        "_ZN4llvm12MemoryBuffer7getFileERKNS_5TwineEbbbSt8optionalINS_5AlignEE",
        "sigmal_lld_read",
        &["Wasm", "ELF"],
    ),
    (
        "_ZN4llvm16FileOutputBuffer6createENS_9StringRefEmj",
        "sigmal_lld_output",
        &["Wasm", "ELF", "Common"],
    ),
    (
        "_ZN4llvm3sys2fs6accessERKNS_5TwineENS1_10AccessModeE",
        "sigmal_lld_probe_input",
        &["Wasm", "ELF", "Common"],
    ),
    (
        "_ZN3lld13tryCreateFileEN4llvm9StringRefE",
        "sigmal_lld_probe_output",
        &["Wasm", "ELF"],
    ),
    (
        "_ZN3lld11unlinkAsyncEN4llvm9StringRefE",
        "sigmal_lld_remove",
        &["ELF"],
    ),
];

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if env::var_os("CARGO_FEATURE_LLVM").is_none() {
        return;
    }
    for variable in ["LLVM_CONFIG", "LLD_PREFIX", "CXX"] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    println!("cargo:rerun-if-changed=native/adapter.cpp");
    assert!(
        env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
            && env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
            && env::var_os("HOST") == env::var_os("TARGET"),
        "the LLVM feature requires a native x86-64 Linux build"
    );

    let config = env::var_os("LLVM_CONFIG").unwrap_or_else(|| "llvm-config-20".into());
    let version = config_value(&config, "--version");
    assert!(
        version.starts_with("20.1."),
        "expected LLVM 20.1, found {version}"
    );
    let bin = PathBuf::from(config_value(&config, "--bindir"));
    let lld = env::var_os("LLD_PREFIX").map_or_else(
        || PathBuf::from(config_value(&config, "--prefix")),
        PathBuf::from,
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));

    let cxx = env::var_os("CXX").unwrap_or_else(|| "c++".into());
    run(Command::new(cxx)
        .args(["-std=c++17", "-fPIC", "-fno-exceptions", "-DNDEBUG", "-I"])
        .arg(config_value(&config, "--includedir"))
        .arg("-I")
        .arg(lld.join("include"))
        .args(["-c", "native/adapter.cpp", "-o"])
        .arg(out.join("adapter.o")));

    // Redirect the listed references in the copies bundled by this crate.
    for driver in ["Wasm", "ELF", "Common"] {
        let archive = format!("liblld{driver}.a");
        let input = lld.join("lib").join(&archive);
        println!("cargo:rerun-if-changed={}", input.display());
        let original = undefined_symbols(&bin, &input);
        let mut objcopy = Command::new(bin.join("llvm-objcopy"));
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
        for (symbol, hook, drivers) in HOOKS {
            assert!(
                !references.lines().any(|line| line == *symbol)
                    && references.lines().any(|line| line == *hook) == drivers.contains(&driver),
                "could not verify redirection from {symbol} to {hook} in {}",
                patched.display()
            );
        }
    }

    // Cargo bundles this archive in the rlib for downstream link steps.
    let mut ar = Command::new(bin.join("llvm-ar"))
        .arg("-M")
        .current_dir(&out)
        .stdin(Stdio::piped())
        .spawn()
        .expect("start llvm-ar");
    ar.stdin
        .take()
        .expect("llvm-ar stdin")
        .write_all(b"create libsigmal_backend.a\naddmod adapter.o\naddlib liblldWasm.a\naddlib liblldELF.a\naddlib liblldCommon.a\nsave\nend\n")
        .expect("send llvm-ar archive script");
    assert!(
        ar.wait().expect("wait for llvm-ar").success(),
        "llvm-ar failed"
    );

    println!("cargo:rustc-link-search=native={}", out.display());
    println!(
        "cargo:rustc-link-search=native={}",
        config_value(&config, "--libdir")
    );
    println!("cargo:rustc-link-lib=static=sigmal_backend");
    for library in ["LLVM-20", "stdc++", "z", "zstd"] {
        println!("cargo:rustc-link-lib=dylib={library}");
    }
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
