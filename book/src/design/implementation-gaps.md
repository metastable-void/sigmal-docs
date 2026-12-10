# Specification gaps for implementers

Decisions 1 through 32 are the baseline for this audit. This audit asks where two implementations following them could still disagree about a token, a type, a proof, a memory access, or a linked artifact. Each entry gives a case that a completed rule should settle. Examples with names such as `f`, `r`, or `xs` assume the indicated bindings. The [decision history](open-questions.md#where-to-start) records the agreements behind them.

## What to settle first

| To implement | First dependency | A result we could check |
| --- | --- | --- |
| An independent core checker | [Core judgments, primitives, and universes](#k1-a-checkable-core) | Check a closed identity and equality proof. Reject a proof equating zero and one. |
| Source elaboration | [Source grammar and elaboration](#source-text-and-elaboration), then [resolution](#u1-resolver-contract) | Two frontends produce equivalent checkable terms for the same source, including across compile units. |
| The unsafe execution layer | [Target primitives and memory](#m1-machine-primitives-and-authority), plus [execution](#e1-running-a-description) | A model and a target handler agree on the result of a read through an overlapping view and the trace of two consuming reads. |
| The safe libraries | [Ownership contracts](#o1-enforcing-safe-authority) and the lifetime of pending requests | A separately checked client cannot duplicate an exclusive action or free bytes while a device can still use them. |
| A distributable compiler | [Foreign bindings, lowering, and build inputs](#foreign-interfaces-lowering-and-artifacts) | An ordinary caller can call Sigmal's checksum. Repeating a reproducible build yields the same linked bytes. |

The pure checker can be specified independently of LLVM. The raw target can be exercised before the safe libraries exist. Optional features and later targets are listed at the end.

## Source text and elaboration

### S1. Source units and tokens

Specify the input encoding, valid Unicode characters in bare names, whitespace and line endings, and what happens on malformed input. Complete the symbol alphabet and the priority between ordinary runs, reserved tokens, and introducers such as `&{`. Give token streams for `a>=b`, `A->>B`, `x!-1`, `% ^ & * /`, and a colon comment ending at CRLF. Tokenization must work before name lookup. [Symbolic identifiers](core/syntax.md#symbolic-identifiers) · [Comments](core/syntax.md#comments)

### S2. Text, quoted names, and literals

Give the grammar and result types of plain text, bytes, and terminated C strings. Specify the escapes in each, including how to spell a backtick in a name, whether newlines are allowed, and what an unknown escape does. Complete numeral boundaries and the supported expected types. For example, classify `1a`, `1_000`, and `1.0`, and give the type and bytes of `b""`, `c""`, and `c"\xff"`. The existing radix, range, and terminator rules already constrain the answers. [Literals](core/syntax.md#literals) · [Quoted identifiers](core/syntax.md#quoted-identifiers)

### S3. Expression grammar

Give productions for an entire unit, including binding lookahead, application, projection, both arrows, annotations, blocks, and match arms. Specify precedence, associativity, whitespace sensitivity, and required separators. In a scope containing `f` and a root field `x`, how do `f.x`, `f .x`, and `f (.x)` parse? Also give the trees for `A -> B -> C` and a lambda returning a lambda. Publish one parse or one error for each case. [Surface forms](core/syntax.md#one-form-for-each-construct) · [Block delimiters](core/syntax.md#block-expressions)

### S4. Names and declarations

Specify how a family binds its own name, how its constructors enter scope, and how to qualify or disambiguate them. The examples use `Nil` and `Cons` for both lists and vectors. Put both families in one block and resolve a constructor in a value, a pattern, and a partial application. Define which declarations may refer to later names or to themselves, including inside a block, and how an escaping local type is represented. Ordinary value bindings already have sequential scope. [Bindings](core/syntax.md#bindings-and-functions) · [Collections](collections.md)

### S5. Record syntax and scope

Give a meaning or an error for `&{}` in expression and type positions, mixed `:` and `=` fields, and extra or missing fields against an expected record type. Specify whether a value initializer can refer to a sibling, which name it sees on shadowing, whether record checking permits width subtyping, and how to check a literal that supplies a dependent field before the value determining its type. Test a local `A` alongside the fields of `HasDefault`. Check duplicate computed keys after normalization. [Records](core/type-system.md#records-and-dependent-fields) · [Record notation](core/syntax.md#records-inductives-and-matching)

### S6. Symbol identity and bootstrap

Specify equality of text-derived symbols across resolvers, spelling normalization and escapes, and the status of symbols with no text spelling. State how the implementation identifies the keys of `.std.core.TextSym` before that very function is available for key expansion. Test a bare, quoted, and computed spelling of the same key in separately checked units, and a wildcard over a record containing a reserved-looking or unspellable key. Give the expansion or error without consulting a filesystem or a global symbol table. [Static keys](core/type-system.md#symbols-and-static-keys) · [Wildcard binding](compile-units.md#bringing-record-fields-into-scope)

### S7. Constraints and defaults

Define where a whole call begins and ends for nested calls, partial applications, blocks, and projections. Specify where expected types propagate, which metavariables inference can solve, its scope and occurs checks, and the outcome for incompatible or still-stuck constraints. Give closed elaborations or errors for a nested identity passed to a function expecting `U8`, and for a polymorphic call with two dependent holes and conflicting evidence. The agreed leftmost eligible default and final numeral fallback must give the same result in every implementation. A dictionary or proof inserted by lookup is still a use of its binding. [Argument holes](core/syntax.md#resolving-argument-holes) · [Dependent inference](core/type-system.md#inferring-dependent-arguments) · [Typeclasses](typeclasses.md#lexical-defaults)

## Kernel, universes, and proofs

### K1. A checkable core

Publish the abstract grammar of terms, types, binders, declarations, and contexts, and the rules for well-formedness, typing, substitution, and conversion. Identify the core form of every surface construct and where checking still needs an expected type. State the invariants these rules must preserve. Reduction must preserve types and terminate, conversion must be decidable, and the account of closed normal forms must explain where an opaque application can remain stuck. A fresh binder introduced by shorthand must not capture a free variable. Check the core expansion of a curried dependent function and a block returning a local type alias, without a resolver, surface parser, or lexical-default search. [Pure core](core/index.md) · [Surface expansions](core/syntax.md#one-form-for-each-construct)

### K2. Primitive environment

List the kernel primitives and their formation, introduction, elimination, and computation rules. Give the definitions or interfaces used to obtain `Nat`, `Int`, `Sym`, text, `Unit`, and numeric literals. Specify how a literal such as `4` compares with four successors, and what type and value an empty unit returns when no prelude has been opened. Distinguish a standard-library alias from a primitive the kernel must recognize. [Numbers](core/type-system.md#natural-and-signed-integers) · [Standard names](compile-units.md#standard-library-names)

### K3. Universe formation

Give a decidable level language and its equality, ordering, successor, and product, record, and inductive formation rules. Cover levels depending on a bound `Nat`, constant or bounded level expressions, ω and successors, cumulativity or lifting, and any limits on forming higher types. Classify a record containing the unapplied universe-generic identity and a function taking that record. Decide whether `Nat` checks where a type in `$ { 1 }` is expected. Preserve predicativity and keep finite source level arguments distinct from ω. [Universe-generic functions](core/type-system.md#functions-over-finite-universe-levels) · [Universe questions](open-questions.md#universe-generic-definitions)

### K4. Static arguments under binders

Define what obligation a generic declaration establishes and which use must discharge it. Specify how key evaluation depends on the typing and resolution of names it mentions, including a cycle. Cover forwarding an open parameter, partial application, storage in a record, import, and final specialization. For `r` with a single field named `size`, can a function over `k : Sym` return `r.@{ k }`? How is its result typed when the key is still unknown? Contrast the valid and absent closed keys. An opaque host-produced level and a device result must never become a numeral merely because code generation knows the target. [Compile-time normalization](core/index.md#compile-time-normalization) · [Unit values](compile-units.md)

### K5. Definitional equality

Complete the reduction and congruence rules for open and closed terms, local definitions, opaque constants, records, recursors, and primitives. Specify eta rules, proof comparison, and exactly which positions are injective for conversion and inference. Can a variable equal a record reconstructed from its projections? Can a function equal its eta expansion? Decide the cases without assuming extensionality or searching for proofs. Distinguish an implementation running out of resources from a judgment that two terms are unequal. [Conversion](core/type-system.md#conversion-and-proofs) · [Structural equality](open-questions.md#structural-equality-dependent-fields-and-erasure)

### K6. Structural type identity

Define equality of dependent field lists up to permitted reordering, and of recursive families under a correspondence between their self references, parameters, indices, and constructor keys. Determine how primitive types compare with structural look-alikes. Independently elaborate two copies of `Vec` with renamed binders and reordered constructors, then change one constructor's index. Give the equality result in each case without infinite unfolding. Two ordinary records with identical fields give a control case for the [ownership question](#o1-enforcing-safe-authority). [Record equality](core/type-system.md#records-and-dependent-fields) · [Inductive families](core/type-system.md#inductive-families-and-elimination)

### K7. Admissible inductives

Specify how parameters and indices are declared or inferred. In the displayed `Vec` and `Eq`, some arguments stay fixed across constructors while others vary. Give the rules for uniform parameters, constructor results, universes, and strict positivity through records, products, aliases, and nested or mutual families. State which forms the first checker accepts. Derive the continuation child of `Free`, reject `Bad -> Nat` even through an alias, and check that storing a type in a constructor cannot place the family in too small a universe. [Inductive families](core/type-system.md#inductive-families-and-elimination) · [Free](effects.md#the-free-construction)

### K8. Recursors and termination

Write the type, universe bounds, argument order, and reduction equations of each generated eliminator, including elimination from an empty family and into a universe. Define how source syntax names recursive calls or invokes a recursor and which subterms supply recursive hypotheses. Elaborate a vector fold and the `Free` interpreter to kernel terms. Reject a call on the original parent and recursion disguised by a local alias. Apply the same termination check to type-level programs. [Structural recursion](core/type-system.md#structural-recursion-and-induction) · [Interpretation](effects.md#interpretation)

### K9. Patterns and equality evidence

Specify constructor selection, field binders, admissible patterns, duplicate or overlapping arms, motive inference, and how branch refinements propagate into the result context. Define the exact kernel derivation justifying an omitted impossible arm. Give complete terms for `first` on `Vec A (S n)`, transport by `Refl`, and elimination from an empty family. A kernel should check each result without trusting the frontend's coverage verdict. A stuck index such as `double n` still requires both arms. [Coverage](core/type-system.md#coverage-for-indexed-matches) · [Equality](core/type-system.md#conversion-and-proofs)

### K10. Trusted code and proof replay

Identify the trusted primitives and reduction rules, their version and admissibility conditions (including type preservation, termination, and agreement between overlapping rules), and the evidence a consumer needs for transitive imports. Specify how an opaque declaration whose *result* could discharge an arbitrary premise is kept out of closed proofs, including through ordinary functions and records. Try importing `Unit -> Eq Nat 0 1` backed only by executable host code, then applying it. Replay a conditional theorem from its core dependencies with host execution disabled. Choose a portable certificate format only if compiled proof exchange is part of the profile. [Host implementations](core/index.md#host-implementations-and-definitional-equality) · [Proof replay](open-questions.md#assumptions-and-proof-replay)

## Compile units and libraries

### U1. Resolver contract

Define the inputs and outcomes of resolution in terms of logical identities, typed values, dependencies, and failures. Explain how to check a root projection even if other root fields belong to higher universes or have yet to be resolved. Specify when resolution takes place, how aliases and cycles behave, and whether one build observes a single snapshot. Test a unit reached at two keys, a missing field, a cycle, and a database row changed halfway through a build. A function, proof, or universe-generic value returned by a unit needs the same checking as a locally constructed value. [Resolver](compile-units.md#resolver) · [Import questions](open-questions.md#symbols-binders-and-imports)

### U2. Separate checking

Specify what a consumer needs to know about an imported value for conversion, specialization, proofs, and ownership. Define the observable difference, if any, between checking the producer's source again and using its checked interface. Change a transparent definition used in a public type while keeping its name and machine signature. A consumer must either check against the new dependency or identify that its input still names the old one. The cache layout can be private. [Importing a theorem](compile-units.md#importing-a-theorem) · [Host opacity](core/index.md#host-implementations-and-definitional-equality)

### U3. Standard interfaces and numerics

List the bindings, types, constructors, and reduction behavior guaranteed by each library profile, including the prelude content an example must open explicitly. Distinguish illustrative dictionary names from required APIs. Name supported machine widths and target-sized types, conversion and overflow errors, and the type of a low-bit extraction at a width with no named machine type. If floats are provided, define supported formats, literal conversion, rounding, and exceptional values. Typecheck a complete unit that widens an `I8`, checks an out-of-range `Int`, and chooses saturating addition. [Integer conversions](core/type-system.md#integer-conversions) · [Arithmetic](core/type-system.md#fixed-width-arithmetic) · [Typeclasses](typeclasses.md)

## Execution, ownership, and memory

### E1. Running a description

Give a typed entry from a checked description and an explicit handler to target execution. Specify what a completed request, a pending request, a failure, and an abort do to the continuation. The count and order of observations must follow the supplied sequencing dictionary. Specify what a host must establish to expose a routine as pure. A clock read exposed as an opaque pure function would still violate repeatability at execution. Define the levels of the `pure` and `bind` operations used with `Free Op A`, whose output lives in `$ { 1 }`. Can a supplied handler or sequencing dictionary retain a continuation, discard it, or invoke it twice when it captures an exclusive borrow? Give the allowed trace and resource state. Run the two-read example under a queue model and a consuming device. Normalizing its description must leave both bytes available. [Effects](effects.md#interpretation) · [Dictionary laws](typeclasses.md#laws-and-optimization)

### E2. Unbounded effects and errors

Specify at least one target contract for repetition if the profile offers it. Give the type of a total step, the state and resources it carries, and what happens on waiting, completion, recoverable failure, or abort. Trace two connections followed by a wait without asking the core evaluator to run an infinite computation. Separately trace `M (Result A E)` with an error, and an abort before a continuation holding a borrow. Identify the returned value, skipped operations, and any observed cleanup for each. [Repetition](effects.md#unbounded-repetition) · [Recoverable errors and abort](errors.md)

### M1. Machine primitives and authority

Give each supported target a precise inventory of scalar types, memory identities, address spaces, access grants, CPU or device facilities, and primitive request signatures. For supported arithmetic beyond the three overflow policies, specify edge cases such as division by zero or a shift by the word width. Describe how an entry point acquires each grant, how a subregion preserves storage identity, and where an operation requires unsafe authority. As well as entry descriptions for two Wasm instances and a native pointer argument, give one CPU-specific operation with its explicit inputs, outputs, and effects. State how a target reports an unsupported operation. An ordinary integer equal to an address must confer only the authority its declared interface allows. [Memory at entry](machine-and-memory.md#memory-at-entry) · [OS boundary](operating-systems.md)

### M2. Valid memory accesses

Define widths, byte order, alignment, initialization, storage lifetime, address arithmetic and overflow, pointer derivation, and the meaning of zero-length ranges. For each primitive distinguish the obligations of a raw caller from checks performed by a safe wrapper. Test a two-byte access at the last byte of a grant, an unaligned access, a stale pointer after storage reuse, and an empty range at the end. A failed checked range must issue no machine access. Invalid raw operations retain the guarantees of their target. [Raw access](machine-and-memory.md#raw-memory-access) · [Bounded reads](machine-and-memory.md#bounded-region-reads)

### M3. Observable operations

Define what a compiler must preserve for ordinary RAM, device registers, and any supported atomics, fences, or shared memory. Specify aliasing across parameters, external writes, and the target assumptions under which optimization can combine or reorder accesses. An overlapping RAM view sees a completed store. Two consuming reads in sequence consume two bytes. If threads or interrupts can touch the same storage, state the synchronization contract or exclude that use from the profile. [Storage identity](machine-and-memory.md#storage-identity-and-overlapping-regions) · [Machine operations](machine-and-memory.md#machine-operations)

### O1. Enforcing safe authority

Define how safe interfaces express lifetime, ownership, copyability, and exclusive use, and how their implementation is checked or trusted above the unsafe layer. In particular, explain what prevents safe clients from fabricating an owner out of a structural record, projecting a protected raw grant, or calling an unrestricted pure function that duplicates a mutable handle. Test a legitimate shared read and each forbidden use through an imported abstraction. Describe how a host-supplied wrapper is held to the same call and lifetime contract as a wrapper written in Sigmal. State the boundary at which a raw caller assumes responsibility. [Four layers](index.md) · [Ownership](machine-and-memory.md#unsafe-access-and-ownership)

### O2. Moves, borrows, and scope

Specify how use propagates through function signatures, application, record construction and projection, pattern matching, closures, branches, and lexical defaults. Define reborrowing, partial moves, joins after branches, and when borrow lifetimes end. Try moving one field out of a record and using a different field, using a moved handle in just one branch, and inserting the same noncopyable default twice. Include erased uses in types or proofs so type checking a mention of a resource does not accidentally grant another runtime use. [Borrowed actions](machine-and-memory.md#moving-and-running-a-borrowed-action) · [Defaults](core/syntax.md#resolving-argument-holes)

### O3. Pending work and cleanup

Give the ownership transitions for start, completion, cancellation, dropping a handle, normal scope exit, and target abort. Specify which party owns the resource if the last user-visible handle disappears while a device still has access. Include cleanup order where it is observable, and what happens on failed initialization or a reference cycle if the library provides reference counting. Test a pending write, an unstarted write, and a completed write followed by reuse of the buffer. [Deferred borrows](machine-and-memory.md#borrows-in-deferred-computations) · [Release and pending work](open-questions.md#range-evidence-release-and-pending-work)

### O4. Allocation and collections

Give the allocator, buffer, and slice interfaces, including construction from granted memory, fallible allocation and growth, element layout, alignment, zero-sized elements, initialized length, index bounds, and release. Decide how to establish disjointness for dynamic ranges and how a fold lends a noncopyable element. Specify the state of an existing buffer and its elements after failed growth. Exercise a split at each endpoint and past the end, capacity arithmetic that would wrap, and a borrowed traversal over an empty slice with no allocator. [Collections](collections.md) · [Shared and mutable ranges](machine-and-memory.md#shared-and-mutable-byte-ranges)

### O5. Hosted and freestanding interfaces

For each OS or firmware profile claimed, specify the entry adapter and the actual capability signatures it supplies, including handle validity, failure, and ownership on return. Identify what happens when a required service is absent. Build the same pure consumer with an explicitly supplied hosted reader and a freestanding model reader. Neither the target CPU nor the means of resolving its source units can imply a filesystem or an OS service. [Operating systems](operating-systems.md) · [Machine objects](compilation.md#machine-objects)

## Foreign interfaces, lowering, and artifacts

### F1. Describing a binding

Define an input representation and validation rules for foreign imports, exports, memory grants, and layouts. Specify how to select a checked function, instantiate its static parameters, choose an adapter or handler, identify a symbol, and detect duplicates or unsupported signatures. Give complete descriptions for both checksum exports and the inverse native import using an existing C library. Test a misspelled selector, duplicate external name, and a proof-only value selected as a scalar export. [Selecting an export](ffi.md#selecting-a-foreign-export) · [Binding an import](ffi.md#binding-a-foreign-import)

### F2. What can cross each ABI

Publish the supported signature and data mappings per target, including scalar widths and extension, calling convention, by-value aggregates versus pointers, padding, and any supported tags and payloads. State requirements on lifetime, `null`, mutability, and retained pointers, including pointers obtained from C strings. Define the status of callbacks, function pointers, variadics, and foreign unwinding for each claimed profile. Pass and return the example header from C and Rust, and compare field offsets as well as size. Give a validation failure or an adapter for an unrepresentable type. [ABI contract](ffi.md#abi-contract) · [Foreign record layout](ffi.md#foreign-record-layout)

### F3. Linking and failure

Specify version selection and ordinary unversioned lookup on each target, when binding errors surface, and how the build handles missing or incompatible imports. A linker cannot discover a foreign provider's incorrect field offsets from a matching symbol name. Distinguish what the build checks from what the foreign caller or provider promises. Define whether a change to calling convention, borrow duration, or argument interpretation requires a new published version. Try a version-1 caller with only version 2 available, a Wasm host with a mismatched function type, and an abort across an ordinary C call. [Published ABI versions](ffi.md#published-abi-versions) · [Abort](errors.md#abort)

### B1. Erasure and executable representations

Specify which type, proof, index, dictionary, and closure data must survive lowering, what can be erased, and when a generic value can be compiled unspecialized. Give lowering obligations for record projection, inductive tags, pattern matching, recursion, and exact integer operations. A record returned by a unit can contain both a universe-generic function and a payload used at runtime. Project and call the function at two finite levels and observe the payload. Erasing a type argument must preserve any runtime representation choice that depends on it. A level parameter of type `Nat` may also be returned as an ordinary number. That use still needs a value. [Code generation](compilation.md#code-generation) · [Erasure questions](open-questions.md#structural-equality-dependent-fields-and-erasure)

### B2. Resources and LLVM behavior

Explain how generated code obtains storage for escaping closures, inductive values, and unbounded integers on a target with no implicit allocator. State what a target promises if finite stack or storage is exhausted. Define the preconditions for using LLVM arithmetic, pointer, and alias assumptions, and the observations that lowering must preserve. Compile arithmetic at a signed boundary under all three policies, a store followed by an aliased load, and a consuming read whose result is discarded. Compare the defined source observations with optimized output. [Allocation](machine-and-memory.md#allocation-and-representation) · [Fixed-width arithmetic](core/type-system.md#fixed-width-arithmetic) · [Code generation](compilation.md#code-generation)

### B3. Target profiles and startup

Name the first concrete target configurations, supported artifacts, required features, linker inputs, and entry conventions. For bare wasm32, specify memory ownership, limits and growth, stack/data regions, imports, exports, and possible startup code. In the checksum example, specify which bytes the host may fill without overwriting compiler storage. For the x86-64 ELF shared library, fix the ABI, loader assumptions, symbol visibility, and external dependencies. Produce an export and import listing for the Wasm example and load the ELF export from an ordinary C caller. State separately what implementation of an OS executable or EFI application would require. [Bare WebAssembly](compilation.md#bare-webassembly) · [Checksum contract](ffi.md#exporting-a-checksum) · [Native output](compilation.md#native-linker-output)

### B4. Reproducible input and output

Define how a builder captures logical unit identity and contents, dependency closure, target settings, trusted rules, toolchain and external link inputs, and any debug paths, ordering, or timestamps. “Same value” alone is insufficient as an input comparison procedure for arbitrary functions. Supply two concrete snapshots with different physical locations that count as the same logical input, and one containing a changed dependency. Rebuild the same snapshot via a database and a file resolver in different directories. Compare the *entire* linked Wasm and ELF files in reproducible mode and run both checksums. [Reproducible builds](compilation.md#reproducible-builds) · [Resolver](compile-units.md#resolver)

## Conformance and scope

These four fixtures exercise rules from several chapters at once.

| Fixture | What to supply | What to observe |
| --- | --- | --- |
| Universe-generic unit | A resolver root, a producer returning identity, and a consumer applying it at levels 0 and 1 | Both applications check. A runtime-only level fails during checking. |
| Conditional proof | The `fromFacts` producer, consumer, and their core declarations | Replay the conditional proof with host code disabled. Accept checked evidence at zero and reject an executable-only claim at one. |
| Borrowed action | A consuming device model, an owned buffer, and separately checked producer and consumer interfaces | Two successive runs issue two requests. An overlapping exclusive run or premature buffer release is rejected. |
| Foreign checksum | Complete Sigmal units and build descriptions for bare wasm32 and the x86-64 shared library, plus ordinary foreign callers | Observe 314 for bytes 17, 42, 255 and zero for an empty input. Compare each target's repeated linked output byte for byte. |

Record each fixture's bindings, inputs, expected result or rejection phase, and any target grants it assumes. Existing C and Rust checks establish that the example calling conventions work. The corresponding Sigmal source, elaborated terms, and compiled artifacts would test Sigmal itself. [Existing verification](open-questions.md#what-should-be-verified-first)

A first profile can explicitly defer measure-based recursion syntax, proof-assistant tactics, effect rows, error-propagation shorthand, cross-language unwinding, additional artifact formats, and reproducibility of packaging or signing. Documentation tools still need an attachment rule for a doc comment between two declarations. Formatter tests should show which declaration it documents and whether reformatting preserves the attachment and token stream. Implementation choices such as internal symbol numbering, resolver storage, or the kernel's choice of normalization algorithm can remain private wherever the observable rules above determine the result.
