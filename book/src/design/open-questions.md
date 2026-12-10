# Open design questions

These are proposals for review. The linked specification pages record the decisions already made. The examples below are cases a future checker or backend should be able to distinguish.

The [specification gaps for implementers](implementation-gaps.md) include questions that arise when two settled rules interact.

## Where to start

| Review order | Decision | What depends on it |
| --- | --- | --- |
| 1 (settled) | [Can a compile unit return a universe-generic function?](core/type-system.md#functions-over-finite-universe-levels) | A unit can return bare `identity`. Its type lives at level ω. |
| 2 (settled) | [Which recursive definitions can the kernel check?](core/type-system.md#structural-recursion-and-induction) | Structural recursion and induction use a generated recursor, including for children selected by a continuation. |
| 3 (settled) | [How does a theorem expose a host assumption?](core/type-system.md#host-supplied-evidence) | Each undischarged premise appears as a parameter, directly or in a record. Imports preserve it. |
| 4 (settled) | [Which borrowed actions can be copied?](machine-and-memory.md#moving-and-running-a-borrowed-action) | A handle that captures a mutable borrow moves between holders and supports successive exclusive runs. |
| 5 (settled) | [How does a build export a function?](ffi.md#selecting-a-foreign-export) | A target-specific export description binds a function to an external name and an ABI for scalars and borrowed buffers. |
| 6 (settled) | [How does a record cross a foreign interface directly?](ffi.md#foreign-record-layout) | The interface selects a target layout that fixes the field representations and offsets, size, and alignment. |
| 7 (settled) | [What does a published ABI version fix?](ffi.md#published-abi-versions) | Callers can rely on field mappings, record size, and alignment for that target and version. |
| 8 (settled) | [How does a foreign import select a version?](ffi.md#binding-a-foreign-import) | An import can require a version or use the ordinary target lookup for a C ABI symbol. |
| 9 (settled) | [How does a program receive memory at entry?](machine-and-memory.md#memory-at-entry) | Each entry declares its memory source and access grant. A binding can be established per instance or supplied per call. |
| 10 (settled) | [What happens when a raw access violates its preconditions?](machine-and-memory.md#raw-memory-access) | The target contract governs execution. Checked regions provide portable bounds errors. |
| 11 (settled) | [How does the first compiler emit bare Wasm?](compilation.md#bare-webassembly) | LLVM emits relocatable Wasm objects, and LLD links the callable module. |
| 12 (settled) | [When must two builds produce identical bytes?](compilation.md#reproducible-builds) | Reproducible mode covers the complete linked bare Wasm module for identical logical inputs and a pinned toolchain. |
| 13 (settled) | [Where does the native reproducibility guarantee end?](compilation.md#native-linker-output) | It covers every byte the linker writes, starting with x86-64 ELF shared libraries. |
| 14 (settled) | [Can libraries define macros?](core/syntax.md#one-form-for-each-construct) | Sigmal has no macros. Libraries provide values, and the language specifies how each shorthand expands. |
| 15 (settled) | [How are adjacent ordinary symbol characters read?](core/syntax.md#symbolic-identifiers) | A maximal run forms one identifier. For example, `[`, `]`, and `[]` can each have their own binding. |
| 16 (settled) | [How are comments delimited and formatted?](core/syntax.md#comments) | Colon runs introduce line comments or bracketed blocks with matching fences. Parsers accept compact spellings, and the default formatter separates comments and text with whitespace. |
| 17 (settled) | [Which comments carry documentation?](core/syntax.md#documentation-comments) | `::: text` and `::[[ text ]]::` retain text and source location for documentation tools. |
| 18 (settled) | [How can an identifier mix letters and symbols or use a reserved spelling?](core/syntax.md#quoted-identifiers) | A quoted name expands to a symbol injection, e.g. `` `->` `` expands to `@{ .std.core.TextSym "->" }`. |
| 19 (settled) | [How are binary, octal, and hexadecimal numerals, byte strings, and C strings interpreted?](core/syntax.md#literals) | A numeral takes its expected numeric type. A standalone whole-number literal defaults to `Nat`. Byte strings preserve the exact payload. C strings reject zero bytes in the payload and append one terminator. |
| 20 (settled) | [What does `-1` call?](typeclasses.md#negation) | `-1` applies the lexical binding of `-` to `1`. A caller can bind `-` to a specific operation or pass a dictionary to a generic `-`. |
| 21 (settled) | [Can an expression introduce a nested scope?](core/syntax.md#block-expressions) | `{ ... }` uses compile-unit binding rules and yields its final expression or the unit value. Local names can shadow outer bindings. |
| 22 (settled) | [How can one algorithm traverse an inductive sequence or a borrowed slice?](collections.md#ordered-folds) | `List` and `Vec` support induction. `Buffer` owns contiguous storage and lends slices. An explicit ordered fold lets callers share the same step. |
| 23 (settled) | [Which 2-adic bit expansions belong to `Nat` and `Int`?](core/type-system.md#natural-and-signed-integers) | The high bits of a `Nat` are eventually zero. For `Int`, the high bits are eventually zero or eventually one. |
| 24 (settled) | [How does a value cross integer types?](core/type-system.md#integer-conversions) | Exact widening returns the destination value directly. A conversion that can fail returns `Result`. Low-bit extraction explicitly selects an unsigned residue. |
| 25 (settled) | [How does fixed-width arithmetic handle overflow?](core/type-system.md#fixed-width-arithmetic) | Callers select checked, wrapping, or saturating addition, subtraction, multiplication, and negation through ordinary bindings. |
| 26 (settled) | [How does a caller request a default argument?](core/syntax.md#lexical-defaults) | A bare `_` requests an argument. Ordinary inference runs first. If the argument is still undetermined and its expected type is known, the checker uses the nearest default for that type. |
| 27 (settled) | [What does an underscore mean in a binding?](core/syntax.md#underscores-in-bindings-and-arguments) | `_ = expr;` discards the value and binds no name. An underscore-prefixed name remains usable and suppresses the unused-binding warning. |
| 28 (settled) | [How does a scope register a default value?](core/syntax.md#lexical-defaults) | For any type `T`, `_ (T) = value;` registers the checked value from that declaration to the end of the scope. An inner registration can shadow it. |
| 29 (settled) | [How are dependent `_` arguments resolved?](core/syntax.md#resolving-argument-holes) | Infer across the whole call, fill the leftmost eligible hole from its lexical default, then infer again. Report any holes left when progress stops. |
| 30 (settled) | [When does an untyped whole-number literal take type `Nat`?](core/syntax.md#whole-number-fallback) | Whole-call constraints and defaults for eligible `_` arguments take priority. If a numeral’s type is still unconstrained, it takes type `Nat` and inference runs again. |
| 31 (settled) | [What can ordinary inference recover from a dependent argument?](core/type-system.md#inferring-dependent-arguments) | Reduce the type constraints and match injective constructor arguments. A stuck function constraint is checked again once its input is supplied. |
| 32 (settled) | [When may an indexed match omit a constructor?](core/type-system.md#coverage-for-indexed-matches) | An index equality that would identify distinct constructors discharges the arm. A stuck comparison alone still requires coverage. |

The first thirty-two decisions are settled. Reproducibility for other native artifacts, packaging, and signing remains open.

## Core and proof checking

### Universe-generic definitions

Decision 1 settled the status of an unapplied universe-generic function. It is a first-class value. The [type system](core/type-system.md#functions-over-finite-universe-levels) gives the level of its type, and the [compile-unit example](compile-units.md) shows a consumer calling the same imported field at two finite levels. Agda’s `Setω` provides a precedent for a sort above the finite universes. [Agda universe levels](https://agda.readthedocs.io/en/latest/language/universe-levels.html)

Two questions remain. Should source code be able to name ω and its successors? Should a type at one finite level be implicitly usable at a higher one (cumulativity), or should that require an explicit lift? To distinguish the latter choices, try passing `Nat` where a type in `$ { 1 }` is expected.

### Recursion and induction

Decision 2 adopts [generated recursors](core/type-system.md#structural-recursion-and-induction). The [effect interpreter](effects.md#interpretation) shows how a branch uses the recursive result for a child selected by a continuation.

Direct syntax for recursion by a proved measure remains open. In Euclid’s algorithm the recursive call from `gcd a b` to `gcd b (a mod b)` for positive `b` relies on the proof that `a mod b < b`. [Lean recursive definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)

### Assumptions and proof replay

Decision 3 adopts [explicit premises](core/type-system.md#host-supplied-evidence). A theorem can travel through several compile units with its conditions intact. The [import example](compile-units.md#importing-a-theorem) shows both discharging a premise and passing it on to another caller.

How should a compiled interface carry enough information to check a proof again on another host? One option is to store the core proof term, its type, its dependencies, and the kernel rules needed to check it. Another is a checkable certificate. In either case, try replaying the dictionary example on a host that has only the executable implementation of the field. The conditional theorem should check on either host. Applying it at `1` with that dictionary must fail.

Who may introduce a trusted reduction rule? A fixed, versioned kernel list makes the trust boundary auditable. An extensible mechanism would also need a way to check type preservation, termination, and agreement where rules overlap. I would start with the fixed list. A host can already accelerate an existing Sigmal definition. Ask what a checker should report if two proposed rules reduce the same closed key to distinct symbols. Agda’s rewriting documentation treats confluence separately from termination. [Agda rewriting](https://agda.readthedocs.io/en/latest/language/rewriting.html)

### Structural equality, dependent fields, and erasure

The [record rules](core/type-system.md#records-and-dependent-fields) equate reorderings of independent fields. Decide whether a record reconstructed from *all* its projections is definitionally equal to the original even when the original is a variable (record eta). Both choices agree on projections of known literals. Eta simplifies some proofs but puts another rule in conversion. Agda exposes this choice for record types. Before deciding, compare `d : HasDefault` and `&{ A = d.A; default = d.default; }` in a context where `d` is unknown. [Agda record types](https://agda.readthedocs.io/en/latest/language/record-types.html)

For recursive inductives, decide how the checker compares two structural descriptions without unfolding their self-references forever. One approach compares paired declarations under a correspondence for their recursive binders. Another elaborates both into a canonical finite description and compares those. Use two separately imported copies of `Vec` with renamed local binders as the positive case, and a change to the result index of `Cons` as the negative case. Either option must retain Sigmal’s structural identity.

Decide separately what survives compilation. An ordinary dependent pair can carry data used by a running program. Calling a field a “proof” is insufficient grounds for discarding it. One option is to retain computationally used fields and erase only values established irrelevant by analysis. Another is to expose a checked erased-argument discipline. Idris 2 uses multiplicities to distinguish erased, linear, and unrestricted arguments. I would prototype explicit erasure for proof-only inputs. Accept a bounds proof used only during checking, and reject a computation that branches at runtime on an erased input. Verify that the `default` payload of `HasDefault` survives when projected. [Idris 2 multiplicities](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)

### Symbols, binders, and imports

Decision 17 settles the [doc-comment delimiters](core/syntax.md#documentation-comments). How should a tool determine which binding, field, constructor, or final expression a doc comment describes?

[Field keys](core/type-system.md#symbols-and-static-keys) are structural `Sym` values. Decide what equality means across independently compiled units, especially when a computed key and a literal key coincide. I would start with one specified text constructor, compare its canonical content across units, and keep interned integers private to an implementation. Choose byte-exact spelling or a named Unicode normalization form. Rust uses NFC for identifiers. If Sigmal chooses NFC, specify how `TextSym` on explicit text agrees with key sugar. A second occurrence of the same normalized record key should produce a duplicate-key diagnostic. [Rust identifier normalization](https://doc.rust-lang.org/reference/identifiers.html)

Decision 15 settles tokenization for runs of [ordinary symbol characters](core/syntax.md#symbolic-identifiers). The arrows `->` and `=>` each form a single token. Which other characters belong to the ordinary symbol alphabet? How should mixed runs such as `>=` or `->>` tokenize? How does the resolver obtain `.std.core.TextSym` for name and key expansion while resolving `.std.core` itself? [Surface syntax](core/syntax.md) · [Wildcard bindings](compile-units.md#bringing-record-fields-into-scope)

The [resolver](compile-units.md#resolver) must already be deterministic and storage-independent. Decide what happens when A imports B and B imports A. Rejecting cycles allows a simple dependency order. Supporting recursive groups across units requires rules for checking the whole group and its termination. I suggest resolving against one input snapshot and reporting cycles with their chain of names. Pins could identify source bytes or normalized content. Source pins are simpler to compute, while semantic pins can survive a change in formatting. Dhall specifies import-cycle errors and semantic integrity checks. Test the same dependency graph from files and database rows, including an update to one row partway through resolution. [Dhall import standard](https://github.com/dhall-lang/dhall-lang/blob/master/standard/imports.md)

## Ownership and execution

### Borrows in functions and effect descriptions

Decision 4 gives a deferred action that captures a mutable borrow a [movable, reusable handle](machine-and-memory.md#moving-and-running-a-borrowed-action). Each run borrows the handle exclusively. The same copy restriction applies through closures, records, and generic functions.

How should safe function signatures express lifetime relationships and copy requirements so a separately checked caller can enforce them? I would start with explicit requirements at safe API boundaries and infer local moves and borrows. A useful test is importing a generic function that puts its argument into two fields. Its signature must let the caller reject an action holding a mutable borrow and accept an otherwise copyable shared read. Rust’s mutable closures and Idris 2’s usage annotations illustrate different ways to expose these constraints. [Rust mutable closures](https://doc.rust-lang.org/std/ops/trait.FnMut.html) · [Idris 2 multiplicities](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)

**Rust cross-check.** The Rust type checker accepted two successive calls to a moved closure that increments a byte. It also accepted copying a closure that shares a read borrow. A generic helper requiring `Copy` rejected a tuple containing the mutable closure (`E0277`), using the original binding after moving it failed (`E0382`), and keeping two futures that mutably borrow the same closure failed (`E0499`). Dropping the backing vector while a closure could still read it failed (`E0505`).

### Range evidence, release, and pending work

How should two ranges of dynamic size be shown disjoint? A checked `split` operation can establish adjacent subregions in one bounds check. An alternative accepts a proof supplied by the caller, which can express more general partitions. The Rustonomicon uses slice splitting to illustrate the difference between two arbitrary indexed borrows and a safe interface that establishes disjointness. I would specify the checked split first. For a four-byte region try split points 0, 4, and 5, then try a length calculation that would wrap in target arithmetic. A failed split should grant no new authority. [Rust on splitting borrows](https://doc.rust-lang.org/nomicon/borrow-splitting.html)

What happens when an outstanding request owns the final borrow? Dropping an unstarted description and dropping a handle to a device transfer that has already started have different consequences. I would treat completion or confirmed cancellation as the event that ends the device’s use. Require the owner to stay live while that use is pending. An alternative transfers ownership of the buffer to the operation and returns it on completion. Decide normal scope-exit cleanup separately from explicit abort and from reference-count cycles. Rust documents that safety cannot rely on every destructor running and that strong reference cycles can keep allocations live. As a test, drop the last user-visible handle while the device still owns a pending write. Reusing those bytes must remain impossible. [Rust destructors](https://doc.rust-lang.org/reference/destructors.html) · [Rust reference counting](https://doc.rust-lang.org/std/rc/index.html)

### Effect interfaces and optimization

`Free Op A` in the [effect draft](effects.md#the-free-construction) returns a type in `$ { 1 }` for `A : $ { 0 }`. The `Monad` example expects a constructor from `$ { 0 }` to `$ { 0 }`. Decide whether the first sequencing interface should expose separate input and output levels, or whether users specialize a signature whose operation codes live in a smaller universe. I would write the signatures of `pure`, `bind`, and the handler for the documented frame before standardizing a dictionary. Keep capability records usable directly. A separate question is whether to track the complete set of effects in function types. One option keeps the capabilities as the complete interface. Another lets the type carry a row, a collection of allowed effects. This makes effect combinations visible to callers at the cost of rules for row equality and composition. Koka gives a worked example of row-typed effects. [Sigmal typeclasses](typeclasses.md) · [Koka effect types](https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types-2/)

Which laws may a compiler exploit? The current spec allows ordinary operation dictionaries without proofs. A dictionary named `Monad` is insufficient evidence for reassociating calls to its `bind`. I suggest keeping the operation dictionaries small and packaging law proofs in a separate interface for clients that need them. Inline a known projection or fuse a particular implementation when its semantics justify it. Rewriting by an algebraic law would require checked evidence or a separately justified compiler rule. Publishing specialization material for separate compilation can improve performance but adds a versioned interface and invalidation costs. GHC documents cross-module specialization and rewrite rules as distinct mechanisms. Test with two explicit dictionaries for the same carrier that sequence requests differently. The optimized program must preserve the selected dictionary and its observable requests. [GHC specialization pragmas](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/pragmas.html) · [GHC rewrite rules](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/rewrite_rules.html)

### Failure and scoped control flow

The [error convention](errors.md) already uses `Result` and an explicit abort capability. The open syntax choice is whether explicit matching is sufficient or a shorthand merits a place in the grammar. If `?` is proposed, decide its propagation boundary inside a nested lambda, its interaction with `M (Result A E)`, and its interaction with symbolic names. Rust’s `?` on `Result` can convert the error using `From`. Sigmal requires explicit conversions. I would retain the agreed match expansion and defer a new spelling until an example with two different error types has an unambiguous expansion. Test an error in an effect continuation and verify the outer computation’s following step is skipped exactly where intended. [Rust propagation semantics](https://doc.rust-lang.org/reference/expressions/operator-expr.html#the-try-propagation-expression)

**Abort policy.** An abort-only first target is compatible with the current capability. Adding unwind across frames requires a cleanup policy and a calling convention understood by both sides of an FFI call. A decision for native targets need not apply to firmware or bare Wasm. First decide what an external caller observes on abort. One option lets recoverable failures to cross the boundary through an explicitly represented result. Defer cross-language unwinding until a target contract specifies its cleanup behavior. [Rust on unwinding across FFI](https://doc.rust-lang.org/nomicon/ffi.html#ffi-and-unwinding)

### Executing a repeating effect

An execution interface also needs an answer for unbounded repetition. The [HTTP example](effects.md#unbounded-repetition) is already permitted through explicit effects. A target could implement a dedicated server operation, or offer a general loop that calls a total step function returning “continue” or “stop.” The first keeps the interface small for a particular device or service. The second supports more protocols but needs a contract for state and resources retained between steps. I would specify one step and its observable requests in a pure model, then choose the public interface. Test a server that completes two requests and then waits. Normalizing its description should do no I/O, and running two modeled steps should consume exactly those two inputs.

## Targets, artifacts, and verification

### Memory at entry and observable machine operations

Decision 9 requires an [explicit memory contract for each entry point](machine-and-memory.md#memory-at-entry). A native check called one reader with two different buffers. A bare Wasm check ran the same reader in two instances with distinct linear memories. Reading the first byte in the order A, B, A returned `17`, `42`, `17` in both checks. Two instances bound to the same imported memory both observed an update to `91`, while the instance bound to the other memory still read `42`. The syntax for declaring an entry contract and the bindings for particular startup interfaces remain open. For example, UEFI supplies an image handle and a system table at entry. [WebAssembly module instances](https://webassembly.github.io/spec/core/exec/runtime.html#module-instances) · [UEFI image entry point](https://uefi.org/sites/default/files/resources/UEFI_Spec_Final_2.11.pdf#page=171)

Decision 10 leaves invalid [raw memory accesses](machine-and-memory.md#raw-memory-access) to the target contract. Native C and bare Wasm checks modeled a 16-byte region with `42` in its last byte. Each returned `42` at offset 15 and took the bounds-error branch at offset 16. A counter confirmed that the second call issued no load. In the Wasm check, region offset 16 was the first address past linear memory. A direct raw byte load at that address trapped.

An ordinary RAM read, a consuming device read, and a synchronization operation have different obligations. LLVM preserves the count and relative order of volatile operations but volatile alone does not synchronize threads. I would describe observations per operation and defer a concurrency memory model until there is a concrete shared-memory use. The existing examples give two checks. Overlapping RAM views observe the successful store of 42. A consuming device read requested twice consumes two bytes even if the first result is unused. Only lower an exclusivity guarantee to LLVM alias information when it is justified for that use. [Sigmal overlapping views](machine-and-memory.md#storage-identity-and-overlapping-regions) · [LLVM volatile memory accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses)

### Foreign calls and layout

Decision 5 adopts a [build-supplied export description](ffi.md#selecting-a-foreign-export) for explicitly represented scalars and borrowed buffers. The concrete syntax for export descriptions remains open.

The [checksum example](ffi.md#exporting-a-checksum) was exercised with a Rust implementation compiled for a native C caller and a bare wasm32 caller. Both returned `314` for all three bytes, `297` for the last two, and `0` for empty input. The native caller passed a null pointer for the empty input. The Wasm caller passed the end offset of the exported memory. These runs checked the calling conventions independently of a Sigmal compiler.

Decision 6 requires an [explicit target layout](ffi.md#foreign-record-layout) for a record exposed directly. How an interface spells or references that layout remains open, as does the representation of inductive values, including constructor tags and payloads. [Rust type layout](https://doc.rust-lang.org/reference/type-layout.html)

A native C caller passed and received the example header by value through a Rust function using the x86-64 System V C ABI. Both sides checked the size, alignment, and offsets. Reversing the C fields still passed the size and alignment checks and failed both offset checks.

Decision 7 fixes the [record layout within a published ABI version](ffi.md#published-abi-versions). A native test linked the same compiled C caller against the original Rust implementation and then against a version 1 adapter over version 2. Both returned the expected field values. With only the version 2 symbol present, the old caller failed to link. A version 2 caller worked with either build that exported its symbol.

Decision 8 puts an optional version requirement in the [foreign import description](ffi.md#binding-a-foreign-import). An existing C ABI symbol needs only the usual declaration on the caller’s side. A native check called the unversioned `checksum` from C into Rust and from Rust into C. Both callers got `314` for bytes `17, 42, 255` and `0` for an empty input. In the distinct-symbol versioning example, a caller requesting `checksum_v1` failed to link against a library exporting only `checksum`. Per-target version bindings and the spelling of the import description remain open.

### Bare WebAssembly and reproducibility

Decision 11 selects [LLVM and LLD for bare WebAssembly](compilation.md#bare-webassembly). A freestanding Rust implementation of `checksum` exercised this toolchain independently of a Sigmal frontend. LLVM emitted a wasm32 object. LLD linked it with `--no-entry`, and the resulting module exported only `checksum` and `memory`. It had no imports or start function. A host called the linked binary and got `314` for bytes `17, 42, 255`, `297` for the last two, and `0` for an empty range at the end of memory.

Decision 12 adopts [reproducible mode for bare Wasm](compilation.md#reproducible-builds). A toolchain check retrieved the same two Rust source units first from files and then from PostgreSQL rows. Each build ran in its own working directory with the same compiler, LLVM backend, LLD linker, and options. The complete modules compared byte for byte, including the `name`, `producers`, and `target_features` custom sections. The `checksum` export returned `314` for the three test bytes.

Decision 13 covers the [native linker’s output](compilation.md#native-linker-output), starting with x86-64 ELF shared libraries. A Rust checksum was compiled through LLVM and linked with LLD in two different directories using the same logical source path. The complete `.so` files compared byte for byte with debug information and a build ID present. The same C caller loaded each library and got `314` for all three bytes, `297` for the last two, and `0` for empty input.

Which native artifact should gain the guarantee next? A package or a signed image would need its own specification of inputs and a comparison of the final bytes produced by that step. [Reproducible Builds definition](https://reproducible-builds.org/docs/definition/)

### What should be verified first?

A replayable core proof, a verified type checker, and a semantics-preserving backend provide different assurances. MetaRocq studies verified checking and erasure. CompCert states its compiler guarantee in terms of observable behavior between particular source and target representations. I would start with a small checkable core format, its judgments, and positive and negative examples. A tactic or an external proof tool could emit this format without becoming part of the trusted checker. Independent replay would cover elaborator output and transitive assumptions. Verifying erasure or lowering would additionally need a semantics of observable target operations. A proof of an application parser by itself cannot certify its LLVM, ABI, or device implementation. [MetaRocq on verified checking and erasure](https://metarocq.github.io/coqcoqcorrect) · [CompCert’s verification scope](https://compcert.org/man/manual001.html)

One end-to-end test would connect these decisions. Import a verified byte parser through two resolver backends, supply a borrowed buffer through an explicit target entry, check the same proof, and compare its result under a pure model, a native caller, and bare Wasm. The type and proof decisions can be reviewed before a compiler exists. The ABI and code-generation claims require actual artifacts.
