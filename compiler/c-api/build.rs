// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("linux") {
        return;
    }
    println!("cargo:rustc-cdylib-link-arg=-Wl,-soname,libsigmal_c_api.so");
    if std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("gnu") {
        // DECISION(2026-12-29): Resolve Rust's -lgcc_s through the static GCC unwinder. Why: the shared C API should depend only on libc and its loader.
        let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").expect("build output"));
        std::fs::write(out.join("libgcc_s.so"), b"INPUT(-lgcc_eh)\n").expect("unwinder shim");
        println!("cargo:rustc-link-search=native={}", out.display());
    }
}
