// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("gnu")
    {
        // FAILED(2026-12-23): -static-libgcc left Rust's explicit -lgcc_s dynamic -> libgcc_s.so.1 remained needed. Now: resolve that request to the static GCC unwinder.
        let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").expect("build output"));
        std::fs::write(out.join("libgcc_s.so"), b"INPUT(-lgcc_eh)\n").expect("unwinder shim");
        println!("cargo:rustc-link-search=native={}", out.display());
    }
}
