# Sigmal specification

Sigmal uses one typed core across four layers: machine access, checked ownership, explicit effects, and pure computation and proofs. The layers add operations and obligations without changing how terms evaluate. Even code that works directly with memory follows pure, total evaluation rules; a handler executes its operation descriptions on a target. A program depends only on the facilities it uses.

| Layer | Responsibility |
| --- | --- |
| 1. [Unsafe machine access](machine-and-memory.md) | Describe operations on explicitly supplied memory, CPU facilities, and devices. The caller upholds each operation’s safety conditions. |
| 2. [Ownership and allocation](ownership.md) | Manage storage and check moves and borrows on the ordinary typed term. Each safe interface publishes the obligations that its callers must satisfy. |
| 3. [Typed capabilities and effects](effects.md) | Supply the operations a caller can request, specify their result types, and sequence them. A handler interprets requests in a model or on a target. |
| 4. [Pure computation and reasoning](core/index.md) | Compute with values and types, and express proofs. A function can operate directly on supplied data without acquiring it from a device. |

Each upper layer can be written in Sigmal using one or more lower layers, or the host environment can supply its implementation directly. Both implementations must satisfy the same interface and semantics. Host code is [opaque to the type checker by default](core/index.md#host-implementations-and-definitional-equality). For example, a freestanding allocator can manage a region of raw memory, while a host can supply an allocator backed by its own memory manager. In either case, code that allocates receives the allocator explicitly.

Consider an [HTTP server](effects.md#unbounded-repetition) on a freestanding target. Its driver describes reads from a network device. The ownership layer keeps the receive buffer live while it is borrowed, and a network handler sequences the reads. The parser takes the resulting bytes and returns a request or a parse error. A proof about how the parser handles malformed input refers to the very function the server calls. Checking that proof requires no device or network handler.

## Design rationale

Sigmal aims to keep the language small and focused while giving programmers enough expressive power to write a device driver and prove properties of the code it runs. The design favors library definitions and surface forms that expand into existing core terms. A function with several parameters expands into nested single-argument functions. A binding such as `Wrap row = id;` lets a caller unpack a branded struct directly. It expands into one exhaustive match, so the ordinary coverage rule applies. [Function bindings](core/function-expressions.md#expanding-a-function-with-several-binders) · [Destructuring bindings](core/syntax.md#destructuring-bindings)

The language should be expressive enough for a future compiler written in Sigmal. Source and raw byte units, parsing, checking, artifact construction, and target services must be expressible through its value and effect interfaces. Self-hosting is a design test, not a requirement that the first reference compiler be written in Sigmal.

### A self-hosting test

A future Sigmal compiler should receive a pinned source revision, a resolver, a versioned kernel profile, a finite checking allowance, storage, and a target description through explicit interfaces. Its Sigmal code should decode and parse source, resolve units, check terms, and either report a justified rejection, report that the allowance was exhausted, or produce checked output. A failed or incomplete read must remain distinct from a rejected source. The same interfaces must work with memory and external storage on a freestanding host; no part of the compiler may assume a host filesystem or a global registry. A flat arena of nodes with checked offsets can represent syntax within the first profile's inductive restrictions; the compiler need not depend on a nested `List Term` declaration.

The compiler's pure functions can process finite data under a finite allowance. An effect handler can serve repeated requests, acquire more storage, or retry an incomplete check. LLVM may initially be an explicit capability that turns IR emitted by Sigmal lowering into objects; LLD may link explicitly supplied objects. The Sigmal frontend, checker, and lowering remain written in Sigmal. A compiler that merely calls the Rust frontend or checker would not satisfy the test. [Check outcomes](compiler-library.md#what-a-request-returns) · [Explicit effects](effects.md)

For a later bootstrap test, use the Rust reference compiler to build a Sigmal compiler from a pinned set of its source, standard, and profile units. Have that compiler build a second copy from the same inputs, then have the second build a third. Compare their completed source judgments with the Rust compiler on valid, malformed, and ill-typed inputs; have Rust replay checked proof packages from accepted pure cases. An exhausted checking allowance must remain incomplete, and an unrecovered or changed source read must report provider failure. Compare the second and third compilers' behavior on the same inputs. Exact artifact bytes need to agree only in [reproducible mode](compilation.md#reproducible-builds). This tests an executable, fuel-bounded checker, not a proof of its soundness.

The [byte-list program](../examples/list-byte-tidy.sigmal) is a small executable seed for source scanning. A [Sigmal token seed](../examples/program-token-seed.sigmal) keeps an open token across chunks, emits 64-bit byte ranges, and distinguishes a failed read from EOF. An [explicit-state wrapper](../examples/program-token-replay.sigmal) runs the same scanner as a native program over 1 MiB of generated input with fixed scratch. The native scanner also tokenizes its own Sigmal source and the wrapper's source, checking their token records against Rust lexer snapshots. The first release still needs the full source grammar, Unicode, and bounded compile-unit storage. Completing the frontend, checker, and lowering in Sigmal belongs to the later self-hosting milestone. The core, storage, and target contracts they need remain within the first release scope.

The [Sigmal item outline](../examples/program-item-outline.sigmal) consumes those tokens, matches parentheses and braces, and locates top-level item ranges across chunks. A [pure Sigmal program](../examples/program-token-outline.sigmal) composes the scanner and outline with explicit state. Its native caller also checks the stages separately. This is an executable outline seed; it does not yet validate Sigmal expressions or resolve names.

A [Sigmal expression parser seed](../examples/program-item-parse.sigmal) consumes scanner records for one complete expression. It uses ordinary records, lists, and total recursion to build typed tree entries before encoding the result. It matches the Rust parser on tested names, whole numerals, grouping, application, right-associative function types, and named one-parameter lambdas. It reports unsupported syntax explicitly. The full grammar and type checking remain separate work.

A [unit resolver seed](../examples/program-unit-resolve.sigmal) composes that scanner and parser. It resolves references to earlier bindings in a complete ASCII source unit and rejects duplicates, forward references, and unbound names. It resolves lambda parameters lexically, including shadowing and capture, and drops each local name when its lambda closes. It does not typecheck expressions or fetch imports. A separate [storage-backed binding seed](../examples/program-unit-store.sigmal) reads scanner records and name ranges on demand and writes binding rows through a host-supplied store. It tests the explicit storage path that a self-hosted frontend needs. Its restricted grammar and sequential duplicate search are still far from a compiler.

A [small type checker written in Sigmal](../examples/program-simple-check.sigmal) checks an arena of simple types and typed terms. Its native caller tests function formation, application, lexical capture, and distinct invalid, malformed, exhausted, and failed-read outcomes. This is the first executable typing seed. It takes a prebuilt arena rather than the resolver's source records, and it does not check dependent types, universes beyond the small-type marker, or Sigmal source text.

A [source checker seed](../examples/program-source-check.sigmal) composes the Sigmal scanner and item parser, then checks one expression with simple function types and lexical binders. Its caller supplies an explicit source name for `Nat`. The native program checks typed lambdas, application, shadowing, and distinct syntax, name, and type failures. Dependent checking and storage-backed items remain open.

- **Leave words available to programs.** Sigmal intentionally reserves no alphanumeric keywords. A library can bind `default` or `module` just as it can bind `add`. Punctuation marks the language’s binding forms, so recognizing a definition requires no list of reserved words. [Names and tokens](core/source-tokens.md#source-text-and-bare-names)
- **Make the structure visible in the tokens.** Braces delimit blocks. Semicolons terminate local definitions and match arms and separate record fields. A block’s final expression supplies its value. Moving `{ x = 7; x }` onto three lines preserves its meaning. Indentation and line breaks never insert a semicolon or open or close a scope. [Block grammar](core/syntax.md#parsing-a-block-or-compile-unit)
- **Keep token roles consistent.** Braces enclose semicolon-separated items. Parentheses group exactly one phrase, including a typed phrase used as a binder. Omit grouping when the surrounding syntax already marks the phrase's boundary. Use few precedence rules and give a token the same structural role in each context. The context may determine how a phrase elaborates. A surface form needs a reason in Sigmal beyond copying another language's syntax. [Typed phrases](core/syntax.md#typed-phrases)
- **Reuse ordinary values and types.** A finite universe expression takes a `Nat`. A field or constructor key can come from any const-normalizable expression of type `Sym`, such as `NatSym 7`, `BytesSym b"tag"`, a text-derived name, or a locally introduced symbol. A typeclass is a record type, and an implementation is one of its values. Each feature can use the same functions, binding rules, and conversion checks as the rest of the language. [Universes](core/universes.md#universes) · [Symbols](core/symbols.md#symbols-and-static-keys) · [Typeclasses](typeclasses.md)
- **Keep choices local or explicit.** The language has no global registry. A caller can supply an implementation as an argument or select a lexical default. A resolver supplies the import root, and a versioned kernel profile identifies the trusted rules for a check. Importing one unit cannot install an instance, a symbol, or a reduction rule for unrelated units. [Lexical defaults](typeclasses.md#lexical-defaults) · [Kernel profiles](core/index.md#trusted-reduction-rules)
- **Leave the development environment to the implementation.** A compile unit is a value-producing unit of input. A resolver can supply it from a file, an object store, a database row, or memory. Even the development host can lack a filesystem. The same program can be checked wherever its logical inputs and selected profile are available. A target supplies the facilities its entry point requires. Rust and LLVM are choices for the first reference implementation. [Resolution](compile-units.md#resolver) · [Compilation](compilation.md)

## Editor support

The first Sigmal language server uses the Language Server Protocol (LSP) to provide diagnostics, semantic tokens for syntax highlighting, an outline, and navigation to mapped compile units. The goal is one server for common editors, with completion and broader go to definition support added as the compiler grows. Editors choose how to display the tokens.

The server reuses the compiler’s [token rules](core/source-tokens.md) and [resolver](compile-units.md). That way, every editor treats `default` as an ordinary name and `!!` as one identifier. A client can map import keys to open buffers, so the server can check unsaved units without reading a filesystem.

## Language reference

- [Type system](core/type-system.md) covers dependent functions, structural records, and inductive families.
- [Universes](core/universes.md) gives the rules for exact finite levels, explicit lifts, and symbolic bounds.
- [Numbers and arithmetic](core/numbers.md) covers exact numbers, fixed-width arithmetic, checked conversions, and complex numbers over a caller’s component type.
- [Surface syntax](core/syntax.md) defines notation and its expansion.
- [Compile units and imports](compile-units.md) describes unit values and resolver-supplied imports.
- [Typeclasses](typeclasses.md) defines explicit dictionaries for library abstractions.
- [Collections](collections.md) covers lists, length-indexed vectors, owned buffers, borrowed slices, and ordered folds.
- [Errors and abort](errors.md) covers recoverable error values and explicit abort capabilities.

## Targets and external interfaces

[OS-specific libraries](operating-systems.md) can implement capabilities on a hosted target. A freestanding target can supply its own implementations. Either can use the [foreign function interface](ffi.md) to call code outside Sigmal. [Compilation and artifacts](compilation.md) describes how LLVM emits native and WebAssembly objects and how each target links them.

The [decision history](open-questions.md#decision-history) records the agreed rules. The [implementation gaps](implementation-gaps.md) describe the remaining work and its conformance cases.
