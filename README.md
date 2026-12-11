# Sigmal

Sigmal is a total formal language for systems programming. It aims for a minimal language core that uses the same rules to check programs and proofs. Its design brings dependent types and proof checking to programs that can also address memory directly, call foreign code, and run without an operating system.

The planned Rust reference compiler will expose Rust and C interfaces. A freestanding host can supply source and object bytes from memory and receive native or WebAssembly artifacts through embedded LLVM and LLD.

In a Sigmal driver, the function that decodes a byte is pure. A program can prove a property of that decoder for every possible input. Reading the byte from a device requires an explicit capability, and the read happens when the target executes the operation. The same decoder can serve in the driver and in its proof.

This repository contains the language specification and its design decisions. [Read the published book](https://www.sigmal.org/) or [browse its chapters on GitHub](book/src/SUMMARY.md).

## Working on the specification

Edit chapters under `book/src/` and list new chapters in `book/src/SUMMARY.md`. From the repository root, use [mdBook 0.5.4](https://github.com/rust-lang/mdBook/releases/tag/v0.5.4) to preview your changes.

```sh
mdbook serve book
```

Run `mdbook build book` for a static build in `book/html/`. GitHub Actions builds pull requests and publishes the book when changes land on `main`.

## Licensing

The Sigmal specification and its fixtures are dedicated to the public domain under `CC0-1.0`. [CC0 dedication](LICENSE)

The Rust reference implementation will be dual-licensed under `Apache-2.0 OR MPL-2.0`. Users may choose either license. [Apache License 2.0](https://spdx.org/licenses/Apache-2.0.html) · [Mozilla Public License 2.0](https://spdx.org/licenses/MPL-2.0.html)

Apache 2.0 gives open source projects a permissive option and follows the Free Software Foundation’s guidance for substantial programs choosing such a license. MPL 2.0 lets GPLv2-only projects reuse the compiler code under its terms for larger works. [Licensing rationale and sources](book/src/index.md#licensing)
