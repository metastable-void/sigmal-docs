# Contributing to Sigmal

The language specification lives in `book/src/`. When a rule changes, update its examples and the chapters that rely on it. Add new chapters to [the table of contents](book/src/SUMMARY.md). From the repository root, run `mdbook build book` to check the book or `mdbook serve book` to preview it.

## Design principles

Keep Sigmal small, focused, and expressive enough for both systems code and proofs. Its pure core is total. Machine access, ownership, and observable effects belong to explicit layers with stated contracts; an upper layer can be implemented in lower layers or supplied by the environment. Do not make an implicit effect or an unchecked assumption part of pure evaluation.

Prefer ordinary values, functions, and expansions into existing core terms over a new language mechanism. Keep dependencies and choices local or explicit: there is no global registry of implementations, defaults, or compiler rules. Start a proposal with a program or proof someone needs to write, and explain why any new rule is necessary. A working compiler and checked examples are the strongest tests of the design. [Design rationale](book/src/design/index.md#design-rationale)

Keep the source grammar uniform. Give each token and delimiter a stable structural role across contexts; context may determine how the resulting phrase elaborates. Let grouping enclose one phrase, and omit it when the surrounding syntax already marks that phrase's boundary. Reserve no alphanumeric keywords. Use as few precedence rules as possible. Whitespace and indentation must not group expressions or end items; semicolons separate items. Do not add a delimiter or separator to work around a case the existing grammar can express clearly.

Treat compile units, imports, and target facilities as abstract inputs. The core language and compiler interfaces must not require a filesystem, an operating system, or a particular development host. Keep machine facilities distinct from optional OS libraries, and let freestanding programs supply only the facilities they use.

## Working on the compiler

The Rust implementation lives in `compiler/`. When you add a feature, update [Running the compiler](book/src/design/running-compiler.md) and the [remaining gaps](book/src/design/implementation-gaps.md). Test a program that uses it and one that should fail. Reuse examples from `book/src/examples/` where possible so changes to the book reach the tests.

When a checker change constructs or rewrites a pure term, export an open example with `into_proof_package` and replay it with a fresh `Compiler` at its declared type. A closed evaluation can hide an ill-typed branch.

Run `cargo fmt --all -- --check`, `cargo clippy --locked --offline --workspace --features cli --all-targets -- -D warnings`, and `sh compiler/check.sh` from the repository root. For changes to code generation or linking, also run `sh compiler/check.sh --llvm` on a supported host. Run `sh compiler/check-guest.sh` when changing the bare backend or C archive. Run `sh compiler/check.sh --musl-core` with a [musl toolchain](book/src/design/running-compiler.md#building-the-compiler-for-musl) to check static and dynamic Rust tools and C clients; use `--musl` for the embedded backends. Add `--release` to check optimized builds. The [build instructions](book/src/design/running-compiler.md#building-the-embedded-backends) list the tools you need.

For C API changes, install the Rust `x86_64-unknown-none` target and run `cargo check --locked --offline --target x86_64-unknown-none -p sigmal-c-api`. This catches code that compiles on a hosted target but fails when the C API is embedded in a bare kernel.

Run `sh compiler/check-minimal-c-api.sh` on x86-64 Linux with QEMU to link and boot the bare C API without LLVM or libc. Its C host evaluates a checked byte-list program in memory.

For the C pure-program evaluator, run `sh compiler/tests/check-eval-program.sh`. It builds the C library, compiles a small C caller and runs it without LLVM.

After changing the Sigmal-written source checker, retained item checker, token seed, expression parser seed, proof replay, or program emitter, run `sh compiler/check-selfhost-seed.sh` on x86-64 Linux with `llc-20`, a C compiler, and several GiB of free memory. The source-checking caller alone reserves 1 GiB of scratch. The gate checks the whole token seed, `closeBodies` with typed dependency stubs, and `closeBinders` with its actual type declarations. It replays their proofs, compares the native scanner with the Rust-built scanner, and checks the seed item by item against the whole-unit proof.

For changes to the language server, run `cargo test --offline -p sigmal-lsp`. The server keeps editor documents in memory and uses LSP over standard input and output.

## Checking examples and proofs

Run `sh book/src/examples/check-rust-tests.sh` from the repository root to check the Rust unit tests, including the examples that call C. The book lists the [tools and separate integration tests](book/src/design/implementation-gaps.md#running-the-rust-fixtures).

Run the Agda fixtures when you change a proof or a rule they model. Use `sh book/src/examples/check-agda.sh` from the repository root or [check one file at a time](book/src/design/implementation-gaps.md#replaying-the-proof-fixtures) to use less memory.

## Committing and syncing

Use `./commit.sh` to create a signed, signed-off commit. List the paths that belong to your change. To commit what you have already staged, omit the paths. Use `./sync.sh` to fetch from the remote, rebase the current branch onto its upstream, and push.

```sh
./commit.sh -m "Clarify record field scope" book/src/design/core/syntax.md
./sync.sh
```

## Coding agents

Use one branch per topic. Before switching topics, verify the changes and merge the finished branch into `main`. Start the next topic on a fresh branch from the updated `main`.

Keep the design and the work simple. When several approaches satisfy the same rule, choose the one that gets the specification finished sooner and is easiest to check for correctness.

Design and describe Sigmal from its own principles. Other languages can suggest examples, but familiar syntax alone is no reason to copy a rule. Keep a token's structural role consistent across contexts, even when the enclosed code has different meanings. Check each proposal against Sigmal's small core, explicit lower layers, purity, and independence from a particular host.

Both the main agent and its subagents should use scripts to route routine work and automate mechanical tasks. For example, a script can select the checks for each changed file or update a repeated link across chapters. Review the resulting diff and verify the changes before committing.

Prefer a smaller model for delegated work. In Codex, use `gpt-6.2-terra` when available, or a comparable lightweight model. Choose a more capable model when a difficult task needs it. Give each subagent a bounded scope and a concrete result to check.

For every important or difficult decision, the coding agent leading the work **MUST** consult a coding agent from another provider before settling the decision. Give the reviewer the goal, proposal, and assumptions. Ask the reviewer to raise objections and explain what they would change or drop, including the whole proposal if it does not fit the goal. Ask them to look for faulty assumptions, missing requirements, and cases the proposal fails to handle.

For compiler changes, the lead agent **MUST** also ask a coding agent from another provider to review the implementation. Give the reviewer the code and relevant tests. Ask for concrete inputs that expose bugs, including programs the compiler might accept, reject, or compile incorrectly. Reproduce reported bugs and add regression tests for confirmed cases.

Check the proposal and the reviewer’s objections against the specification, a primary source, or a test. Revise the proposal when the evidence warrants it. If no reviewer from another provider is available, leave the decision open and continue work that can proceed independently.

When writing English, use any available natural-language writing skills to make the prose read naturally and explain the technical details clearly.
