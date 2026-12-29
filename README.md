# Sigmal

Sigmal is a total formal language for systems programming. It aims for a minimal language core that uses the same rules to check programs and proofs. Its design brings dependent types and proof checking to programs that can also address memory directly, call foreign code, and run without an operating system.

The [Rust reference compiler](compiler/) checks a subset of Sigmal. Its Rust and C interfaces take source from memory and return bare WebAssembly modules, x86-64 or AArch64 ELF objects and shared libraries, PE DLLs, or [static executables](book/src/design/running-compiler.md#linking-a-static-executable). [AArch64 objects](book/src/design/running-compiler.md#aarch64-elf-for-linux-and-freestanding-callers) can serve Linux or freestanding callers with an explicit entry and load layout. An optional [x86-64 UEFI target](book/src/design/running-compiler.md#building-an-x86-64-uefi-application) builds firmware applications that can [write to the console](book/src/design/running-compiler.md#writing-to-the-firmware-console) and return the status to their caller. The Rust library uses `core` and `alloc`.

A [small Rust kernel](book/src/design/running-compiler.md#booting-the-compiler-without-a-c-runtime) boots in QEMU with 16 MiB of RAM. It checks a proof and emits LLVM IR without a C runtime. Both compiler kernels can also [boot through UEFI](book/src/design/running-compiler.md#booting-the-compiler-through-uefi) and run after firmware boot services shut down. Build it with `sh compiler/check-minimal.sh`, then [send it a function at boot](book/src/design/running-compiler.md#supplying-source-at-boot).

```sh
printf '.machine.wrapAdd 7\n' | sh compiler/run-guest.sh ir
```

The same image can [export a proof and check it on a fresh boot](book/src/design/running-compiler.md#checking-a-proof-across-boots). The second guest gets a claim chosen by the caller.

```sh
sh compiler/run-guest.sh prove < book/src/examples/closed-identity.sigmal |
    sh compiler/run-guest.sh replay book/src/examples/identity-claim.sigmal
```

The [three-unit example](book/src/design/running-compiler.md#supplying-compile-units-at-boot) passes two dependencies with `--unit`. The kernel resolves them on demand through the same Rust interface a host can use with its own storage. Both kernels accept the CLI’s [scalar signatures, callbacks and byte folds](book/src/design/running-compiler.md#choosing-an-export-at-boot). The [flag example](book/src/design/running-compiler.md#passing-a-boolean-or-checking-a-word) shows why a driver should check a full register before converting its value to a Boolean.

A [byte writer](book/src/design/running-compiler.md#calling-a-writer-that-returns-void) calls a C function or a callback, then flushes once. Its Sigmal proof covers both paths for every byte. The compiler kernel links the writer with a C caller, and a fresh VM runs all 512 cases.

The checker and IR generator also [run inside a 32-bit Wasm module](book/src/design/running-compiler.md#running-the-compiler-inside-bare-webassembly) with no host imports. Run `sh compiler/check-wasm-host.sh` to compare its proof and LLVM IR with the native CLI’s output.

A [second kernel](book/src/design/running-compiler.md#booting-a-rust-kernel-in-qemu) embeds the compiler, LLVM, LLD and their native runtimes. It compiles, links and runs Sigmal code without a filesystem. You can build it with static glibc or [static musl](book/src/design/running-compiler.md#booting-with-musl). It can build the [same Sigmal program for Linux and for a fresh QEMU guest](book/src/design/running-compiler.md#running-one-program-on-linux-and-qemu) using the startup code in the library. Both programs print `OK` and return 42. You can [save the caller and relink it in later boots](book/src/design/running-compiler.md#relinking-a-saved-entry) to try different implementations of a foreign function.

One example [sums a byte range before and after a write](book/src/design/running-compiler.md#folding-a-range-before-and-after-a-store) to show how a store through one pointer affects reads through another. A [data logger](book/src/design/running-compiler.md#calling-c-with-different-scalar-types) reads a `double` from a linked C function and sends it to a callback. Both kernels check [which sample each path sends](book/src/design/running-compiler.md#checking-a-proof-across-boots). Changing the live path to read the cached sample makes replay fail. Another example [computes a CRC-32 across buffers](book/src/design/running-compiler.md#updating-a-crc-32-across-buffers) by [folding over borrowed bytes](book/src/design/running-compiler.md#folding-a-borrowed-byte-slice). A [word decoder](book/src/design/running-compiler.md#reading-a-word-in-either-byte-order) reads either byte order and reports errors to Rust.

On x86-64 Linux, the static CLI has no shared dependencies. The dynamic CLI uses [musl libc](book/src/design/running-compiler.md#building-the-compiler-for-musl) or [glibc and its ELF loader](book/src/design/running-compiler.md#building-the-compiler-for-glibc). Use the [Cargo features](book/src/design/running-compiler.md#choosing-an-output-target) `llvm-wasm`, `llvm-x86` or `llvm-aarch64` to embed one code generator and its linker. `llvm` includes all three.

In a Sigmal driver, the function that decodes a byte is pure. A program can prove a property of that decoder for every possible input. Reading the byte from a device requires an explicit capability, and the read happens when the target executes the operation. The same decoder can serve in the driver and in its proof.

[Read the specification](https://www.sigmal.org/) or [browse the book on GitHub](book/src/SUMMARY.md).

## Release status

Sigmal is an unreleased prototype. The `0.1.0` in the Cargo manifests is the target for the first complete release. Every feature the book still identifies as open blocks that release. We follow [semantic versioning](book/src/index.md#versioning). A release such as `0.2.0` may break compatibility. We’ll release `1.0.0` when the language and public compiler interfaces are stable.

## Try the compiler

With a recent stable Rust toolchain, compile the example to LLVM IR from the repository root.

```sh
cargo run --offline -p sigmal --features cli --bin sigmalc -- ir answer 0 < book/src/examples/answer.sigmal
```

The example applies a function twice. The compiler reduces the result to `42` and emits a zero-argument function. To [export several functions together](book/src/design/running-compiler.md#exporting-several-functions-together), return a record and select its fields with `--export`.

To evaluate a checked byte-list program without LLVM, give `eval` a source path and pipe the input bytes to it. This example prints `aabdc` without a newline.

```sh
printf 'abc' | target/debug/sigmalc eval book/src/examples/program-free-bind.sigmal \
    --unit free=book/src/examples/free.sigmal
```

The same compiler can [check an identity proof](book/src/design/running-compiler.md#checking-an-identity-proof) and [a proof by induction](book/src/design/running-compiler.md#checking-a-proof-by-induction). Use `prove` to [export the checked result](book/src/design/running-compiler.md#exporting-a-proof-from-source) and `replay` to check it against a separate claim. A [list example](book/src/design/running-compiler.md#proving-that-the-copy-preserves-every-element) proves that a recursive copy preserves every element. The compiler can also [read the proof’s dependencies by digest](book/src/design/running-compiler.md#supplying-a-proof-import). The last command compiles a function that proves it recovers its input from a box.

```sh
target/debug/sigmalc prove < book/src/examples/closed-identity.sigmal |
    target/debug/sigmalc replay book/src/examples/identity-claim.sigmal
target/debug/sigmalc check < book/src/examples/zero-left.sigmal
target/debug/sigmalc ir addTwo 1 < book/src/examples/checked-unpack.sigmal
```

The compiler checks two versions of Euclid’s algorithm. [One version](book/src/examples/proved-euclid.sigmal) proves that each remainder is smaller than its divisor. The [other](book/src/examples/bounded-euclid.sigmal) bounds the number of steps in advance. A [three-unit example](book/src/design/running-compiler.md#computing-a-bound-before-code-generation) uses the second version to compute how many times to increment a word at runtime. See [Running the compiler](book/src/design/running-compiler.md) for the supported language features and native build requirements.

The [generic addition example](book/src/design/running-compiler.md#selecting-a-local-addition-function) uses a local default to supply an implementation of `+`. The QEMU kernel compiles that example through both library interfaces. It also checks that a [typed stack](book/src/design/running-compiler.md#a-stack-whose-type-records-each-element) and an [imported list copy function](book/src/design/running-compiler.md#exporting-a-local-family) produce the same Wasm and ELF bytes as the addition example, then calls the generated x86-64 function and checks that `addTwo(40)` returns `42`.

The [two-byte codec](book/src/design/option-wire.md#running-the-reference-compiler) proves that decoding a value after encoding it recovers the original. C and Wasm callers also check every possible byte pair, including malformed inputs the encoder never produces.

The [checked buffer size example](book/src/design/running-compiler.md#choosing-an-overflow-policy) uses `.std.low.u64.checked` to catch overflow in both the payload size and the sum with the header. The same library supplies wrapping and saturating operations for signed and unsigned machine integers.

Try [compiling a complex product](book/src/design/running-compiler.md#compiling-a-complex-product) to see how the compiler turns a generic operation on two nominal structs into a function on four machine words. The [binary32 example](book/src/design/running-compiler.md#multiplying-complex-binary32-values) uses that same generic function with floating-point operations written in Sigmal. The [exact division example](book/src/design/running-compiler.md#dividing-complex-numbers-exactly) checks that `1 / (1 + 2i)` equals `1/5 − 2i/5` and uses that result to [generate a function for x86-64 and Wasm](book/src/design/running-compiler.md#using-an-exact-quotient-in-machine-code).

## Working on the specification

Edit chapters under `book/src/` and list new chapters in `book/src/SUMMARY.md`. From the repository root, use [mdBook 0.5.4](https://github.com/rust-lang/mdBook/releases/tag/v0.5.4) to preview your changes.

```sh
mdbook serve book
```

Run `mdbook build book` for a static build in `book/html/`. GitHub Actions builds pull requests and publishes the book when changes land on `main`.

## Licensing

The Sigmal specification and its fixtures are dedicated to the public domain under `CC0-1.0`. [CC0 dedication](LICENSE)

The reference implementation in `compiler/` is dual-licensed under `Apache-2.0 OR MPL-2.0`. Users may choose either license. [Apache License 2.0](compiler/LICENSE-APACHE) · [Mozilla Public License 2.0](compiler/LICENSE-MPL)

Apache 2.0 gives open source projects a permissive option and follows the Free Software Foundation’s guidance for substantial programs choosing such a license. MPL 2.0 lets GPLv2-only projects reuse the compiler code under its terms for larger works. [Licensing rationale and sources](book/src/index.md#licensing)

The lexer includes character tables derived from the Unicode Character Database. See the [Unicode license](compiler/LICENSE-UNICODE).
