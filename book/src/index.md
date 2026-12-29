# Sigmal

<img src="sigmal-logo.png" alt="Sigmal logo" width="112" height="112">

Sigmal is a total formal language for systems programming. Evaluating a well-typed Sigmal term terminates. An explicit effect system can describe a computation such as an HTTP server that accepts connections indefinitely. A compile unit can evaluate to a function, a type, a proof, or any other value. The pure core defines how to check and evaluate that value. The target and its execution environment determine how compiled code interacts with memory, an operating system, or foreign code.

Sigmal’s ambition is to be more Haskell than Haskell about purity, more Coq than Coq about proof, and lower-level than Rust.

## A first compile unit

```sigmal
{{#include examples/signal-value.sigmal}}
```

The first line binds `Signal` to a type with two constructors. The semicolon ends that definition. The last line is an expression, so the whole compile unit returns the value `Signal.Ready`. [Source](examples/signal-value.sigmal)

Suppose a resolver supplies that value at `.signal`. A second unit can use it directly.

```sigmal
^ .signal { Idle => 0; Ready => 1; }
```

This unit returns the natural number 1. The match looks up `Idle` and `Ready` in the type of `.signal`. The name `Signal` was local to the first unit. Neither unit needs to open the prelude. If the producer returns `Signal.Idle` instead, the same consumer returns 0. [Compile units and imports](design/compile-units.md) · [Constructor patterns](design/core/matches.md#referring-to-constructors)

The two-byte decoder uses the same match syntax. Its compile unit returns an encoder, a decoder, and a proof that decoding recovers the encoded value. A C caller tests every byte pair, including malformed input. [A two-byte format and its proof](design/option-wire.md)

In a [bare Wasm test](design/embedded-backend-tests.md#checking-a-proof-without-a-backend), Rust and C callers check a proof that applying the identity function to zero gives zero. Change the claimed result to one and the checker rejects the proof. With too small a work allowance, it reports an unfinished check. An independent Agda checker verifies the same examples on the development host. A [Rust kernel in QEMU](design/running-compiler.md#booting-a-rust-kernel-in-qemu) compiles Sigmal source into Wasm and ELF with the compiler, LLVM and LLD linked into the boot image. [Language overview](design/index.md) · [Replay the proof from Sigmal source](design/core/kernel.md#reading-the-proof-from-sigmal-source) · [Run the backends without a filesystem](design/embedded-backend-tests.md#running-the-backends-in-a-guest-without-a-filesystem)

The [Rust compiler](design/running-compiler.md) checks the two `Signal` units above together and computes `1`. Its integration tests also check the [universe-generic identity function](examples/level-identity.sigmal) across three compile units. It can [check a proof of identity](design/running-compiler.md#checking-an-identity-proof) and [compile a function that uses an equality witness](design/running-compiler.md#from-a-proof-to-a-machine-operation). Separate fixtures exercise parts of the design beyond the compiler’s current subset.

We plan to provide [editing features and syntax highlighting](design/index.md#editor-support) in common editors through one shared Sigmal language server.

## Versioning

Sigmal follows [Semantic Versioning](https://semver.org/). The prototype is unreleased. Its Cargo manifests already name `0.1.0`, the version we plan to give the first complete release. Every feature this book still identifies as open blocks that release.

While the major version is zero, a new minor release such as `0.2.0` may break compatibility. We’ll release `1.0.0` when the language and public compiler interfaces are stable. From then on, incompatible changes require a new major version.

## Licensing

The specification and its fixtures are dedicated to the public domain under `CC0-1.0`. The Rust reference implementation uses `Apache-2.0 OR MPL-2.0`, at the user’s choice. [CC0 dedication](https://spdx.org/licenses/CC0-1.0.html) · [Apache License 2.0](https://spdx.org/licenses/Apache-2.0.html) · [Mozilla Public License 2.0](https://spdx.org/licenses/MPL-2.0.html)

We want open source projects that prefer permissive terms to be able to reuse the compiler. The Free Software Foundation recommends Apache 2.0 for substantial programs whose authors choose a permissive license, citing its patent termination provision. The FSF also identifies a conflict between Apache 2.0 and GPLv2. [FSF guidance on Apache 2.0](https://www.gnu.org/licenses/license-list.html#apache2)

Sigmal offers MPL 2.0 so that projects using `GPL-2.0-only` can reuse the compiler code. The implementation uses standard MPL 2.0 with secondary licensing available. Exhibit B is the optional notice that would disable it. When a distributor combines covered compiler files with GPLv2 code in a larger work, section 3.3 permits distribution of those files under GPLv2 as well as MPL 2.0. [MPL 2.0, section 3.3](https://www.mozilla.org/en-US/MPL/2.0/#distribution-of-a-larger-work) · [Mozilla’s guide to combining MPL and GPL code](https://www.mozilla.org/en-US/MPL/2.0/combining-mpl-and-gpl/)

The [lexer tables](design/running-compiler.md#checking-the-unicode-tables) use data from the Unicode Character Database. The compiler includes the [Unicode license](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/LICENSE-UNICODE).
