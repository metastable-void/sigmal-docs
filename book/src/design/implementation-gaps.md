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

The [source profile](core/syntax.md#source-text-and-bare-names) fixes UTF-8 validity, CR/LF handling, and the Unicode XID properties. The [run rules](core/syntax.md#classifying-a-symbolic-run) specify the ASCII and Unicode operator alphabet, delimiter priority, and examples including `A->>B` and `x!-1`. The remaining issue is a closed whitespace definition.

### S2. Text, quoted names, and literals

Give the grammar and result types of plain text, bytes, and terminated C strings. Specify the escapes in each, including how to spell a backtick in a name, whether newlines are allowed, and what an unknown escape does. Complete numeral boundaries and the supported expected types. [Literal contents](core/syntax.md#literal-contents) now specify empty text, bytes and C strings and the raw-byte versus UTF-8 decoding examples. Numeral boundaries such as `1a`, `1_000`, and `1.0` still need rules. The existing radix, range, and terminator rules already constrain the answers. [Literals](core/syntax.md#literals) · [Quoted identifiers](core/syntax.md#quoted-identifiers)

### S3. Expression grammar

The [projection and application rules](core/syntax.md#projection-and-application) distinguish `f .x` from `f (.x)` and fix the associativity of calls and arrows. The [body grammar](core/syntax.md#parsing-a-block-or-compile-unit) covers definition lookahead, annotation delimiters, and a lambda returning another lambda. Match-arm grammar and coverage are tracked in [K9](#k9-patterns-and-equality-evidence).

### S4. Names and declarations

[Constructor lookup](core/syntax.md#referring-to-constructors) covers a lexical `Nil`, a pattern in another family, and partial application of `Vec.Cons`. A family expression introduces no constructor bindings in the enclosing scope. [Inductive self-reference](core/syntax.md#scope-of-an-inductive-self-reference) gives the family its checked header in constructor signatures. The general treatment of recursive function bodies and escaping local definitions still needs a source-to-core rule. Ordinary value bindings already have sequential scope. [Bindings](core/syntax.md#bindings-and-functions) · [Collections](collections.md)

### S5. Record syntax and scope

The [surface record rules](core/syntax.md#scope-of-record-initializers) fix initializer scope, exact key sets, field reordering under a dependent expectation, and duplicate keys. [Synthesis](core/syntax.md#inferring-a-record-values-type) substitutes earlier values to obtain concrete field types. [Empty record notation](core/syntax.md#empty-record-notation) covers type and value contexts and excludes mixed field kinds.

### S6. Symbol identity and bootstrap

[Text-derived symbol identity](core/type-system.md#text-derived-symbol-identity) now fixes cross-unit comparisons. The [bootstrap key contract](compile-units.md#bootstrapping-key-notation) resolves `.std.core.TextSym`, and wildcard bindings preserve reserved-looking text keys as ordinary names. [Numeric and byte keys](core/type-system.md#other-symbol-constructors) compare by tag and payload across units and require explicit projection when brought into scope. [Local unique symbols](core/type-system.md#identity-of-a-local-symbol) retain the producer's declaration identity on import and reuse. The declaration [`key = @{};`](core/syntax.md#declaring-a-local-unique-symbol) and its successful and failing cross-unit projections are specified. Source escaping belongs to S2.

### S7. Constraints and defaults

[Nested-call inference](core/syntax.md#nested-calls-and-expected-types) now specifies expected-type propagation before defaults, lexical lookup at the hole, scope and occurs checks, and failures from contradictory or stuck constraints. It gives the inner `U8` identity and conflicting-argument examples. [Local definitions](core/syntax.md#inference-at-a-local-definition) finish inference at the initializer. [Constructor lookup](core/syntax.md#referring-to-constructors) resolves qualified values and family-directed patterns. The agreed leftmost eligible default and final numeral fallback must give the same result in every implementation. A dictionary or proof inserted by lookup is still a use of its binding. [Argument holes](core/syntax.md#resolving-argument-holes) · [Dependent inference](core/type-system.md#inferring-dependent-arguments) · [Typeclasses](typeclasses.md#lexical-defaults)

## Kernel, universes, and proofs

### K1. A checkable core

The [kernel rules for functions and local definitions](core/kernel.md) now cover contexts, binding, substitution, and typing for the concrete finite-universe fragment. Worked judgments cover curried identity, a local type alias, and capture avoidance. The [record judgments](core/kernel-records.md) add structural record types, typed literals, and projections at concrete keys. [Constructor checking and elimination](core/kernel-inductives.md) cover directly positive shapes. K1 remains open for general open and higher-level formation, generic keys, and a complete term grammar covering these extensions. The complete calculus also needs a surface-to-core mapping and an account of type preservation, termination, decidable conversion, and closed normal forms in the presence of opaque declarations.

### K2. Primitive environment

List the kernel primitives and their formation, introduction, elimination, and computation rules. Give the definitions or interfaces used to obtain `Nat`, `Int`, `Sym`, text, `Unit`, and numeric literals. [Natural-number elimination](core/kernel-inductives.md#natural-numbers) now identifies `4` with four successors and specifies its computation. [Unit](core/kernel-inductives.md#unit) now has its checked declaration, constructor, implicit block result, and recursor. [Expected-carrier checking](core/syntax.md#recognizing-the-expected-carrier) fixes literal meaning under type aliases and gives signed magnitudes a canonical numerical comparison. The profile still needs the checked declarations or primitive definitions underpinning these interfaces. Distinguish a standard-library alias from a primitive the kernel must recognize. [Numbers](core/type-system.md#natural-and-signed-integers) · [Standard names](compile-units.md#standard-library-names)

### K3. Universe formation

Give a decidable level language and its equality, ordering, successor, and product, record, and inductive formation rules. Cover levels depending on a bound `Nat`, constant or bounded level expressions, ω and successors, and any limits on forming higher types. [The generic identity record](core/type-system.md#storing-a-universe-generic-function) and a function from that record to `Nat` both have level ω under the fixed maximum rule. The case where a binder changes the codomain's level still needs a general rule. [Decision 33](core/type-system.md#crossing-finite-universe-levels) settles finite-level checking. Passing `Nat` directly at `$ { 1 }` fails and passing its explicit lift succeeds. Preserve predicativity and keep finite source level arguments distinct from ω. [Universe-generic functions](core/type-system.md#functions-over-finite-universe-levels) · [Universe questions](open-questions.md#universe-generic-definitions)

### K4. Static arguments under binders

[Decision 35](core/index.md#generic-projection-keys) requires a generic function to justify a projection at declaration. Its equality-based example covers an unapplied selector, partial application, and valid and invalid concrete keys. [Computed-key collisions](core/kernel-records.md#collisions-between-computed-keys) cover two keys that become equal through normalization or import. Remaining questions include generic record formation with evidence of distinctness, dependencies in key expressions, and the static obligations on forwarding universe levels. A device result or opaque host call cannot supply a concrete level or key by execution.

### K5. Definitional equality

[Decision 34](core/type-system.md#conversion-and-proofs) excludes function and record eta. [Program equality](typeclasses.md#equality-dictionaries) accepts any well-typed implementation. [Conversion in the finite fragment](core/kernel.md#conversion-in-this-fragment) specifies normalization, binding correspondence, neutral terms, and an incomplete check on resource exhaustion. Remaining work includes the treatment of proof terms, primitive computation rules, injectivity for inference, and conversion across all supported family and universe forms.

### K6. Structural type identity

[Record comparison](core/kernel-records.md#structural-comparison) matches keys and compares field types under the corresponding binders. [Singly recursive family comparison](core/kernel-inductives.md#comparing-separately-declared-families) now covers the two imported copies of `Vec` and the changed constructor index. [Nominal type expressions](core/kernel-inductives.md#nominal-type-expressions) desugar via a uniform identity parameter, including for records. Opaque primitive identity still needs rules. The first profile excludes mutual declaration groups. An [example with a local constructor key](core/type-system.md#a-type-constructor-with-a-unique-identity) distinguishes two otherwise identical `Box` families while preserving alias identity. Two ordinary records with identical fields give a control for the [ownership question](#o1-enforcing-safe-authority). [Record equality](core/type-system.md#records-and-dependent-fields) · [Inductive families](core/type-system.md#inductive-families-and-elimination)

### K7. Admissible inductives

The [parameter-prefix rule](core/kernel-inductives.md#inferring-the-parameter-prefix) gives the source split for `Vec`, `Eq`, `ConsoleOp`, and `Free`. The checked declaration carries both telescopes. The [direct positivity checker](core/kernel-inductives.md#checking-a-directly-recursive-declaration) specifies canonical children, constructor-result checking, finite-level storage bounds, and rejection of nested or mutual recursion. Higher result-level formation remains open. [Inductive families](core/type-system.md#inductive-families-and-elimination) · [Free](effects.md#the-free-construction)

### K8. Recursors and termination

The [core eliminators](core/kernel-inductives.md) specify branch types, finite motive levels, and computation for the example families, including a vector fold and the `Free` interpreter. [Branch hypothesis generation](core/kernel-inductives.md#generating-the-branch-hypotheses) gives the field order and recursive results for the supported shapes. Remaining work concerns higher motive levels and surface syntax for invoking recursive hypotheses. A call on the original parent or a local alias for it must fail in type-level and value-level programs.

### K9. Patterns and equality evidence

[Constructor lookup](core/syntax.md#referring-to-constructors) selects the key in the scrutinee's family. Specify admissible field patterns, duplicate or overlapping arms, motive inference, and how branch refinements propagate into the result context. Define the exact kernel derivation justifying an omitted impossible arm. The [nonempty vector head](core/kernel-inductives.md#vectors), [transport, and empty elimination](core/kernel-inductives.md#equality-and-empty-elimination) now have kernel derivations. Arbitrary indexed omissions still need a general elaboration rule. A kernel should check each result without trusting the frontend's coverage verdict. A stuck index such as `double n` still requires both arms. [Coverage](core/type-system.md#coverage-for-indexed-matches) · [Equality](core/type-system.md#conversion-and-proofs)

### K10. Trusted code and proof replay

The [versioned kernel profile](core/index.md#trusted-reduction-rules) owns all trusted rules and must justify type preservation, termination, and agreement between overlapping reductions. Its first primitive inventory and rule equations remain to be written. [Proof replay](core/index.md#checking-an-imported-declaration-again) now requires transitive checked evidence and explains the executable-only `Unit -> Eq Nat 0 1` case. Replay checks the implication when its premise is abstracted and rejects a claim that the executable alone discharges it. Choose a portable certificate format only if compiled proof exchange is part of the profile. [Host implementations](core/index.md#host-implementations-and-definitional-equality) · [Proof replay](open-questions.md#assumptions-and-proof-replay)

## Compile units and libraries

### U1. Resolver contract

The [resolver contract](compile-units.md#requests-dependencies-and-cycles) specifies typed input, missing keys, dependencies of projections, aliases, and rejection of cycles with their logical chain. [Snapshot consistency](compilation.md#comparing-build-inputs) applies in reproducible mode. A filesystem, storage protocol, and cache layout remain implementation choices.

### U2. Separate checking

[Separate checking](compile-units.md#checking-a-separately-supplied-value) specifies what a consumer needs for conversion, specialization, family constructors, proof replay, and ownership. Source and checked interfaces for the same inputs must agree. The two-alias nominal record example tests that an interface preserves local identities. The [proof-dependency fixture](core/index.md#checking-an-imported-declaration-again) specifies invalidation for a transparent definition used in a public type and the outcome with either pinned input. The cache layout can be private. [Importing a theorem](compile-units.md#importing-a-theorem) · [Host opacity](core/index.md#host-implementations-and-definitional-equality)

### U3. Standard interfaces and numerics

List the bindings, types, constructors, and reduction behavior guaranteed by each library profile, including the prelude content an example must open explicitly. All [standard names are ASCII](compile-units.md#ascii-names-in-the-standard-library). Distinguish illustrative dictionary names from required APIs. Name supported machine widths and target-sized types, conversion and overflow errors, and the type of a low-bit extraction at a width with no named machine type. If floats are provided, define supported formats, literal conversion, rounding, and exceptional values. Typecheck a complete unit that widens an `I8`, checks an out-of-range `Int`, and chooses saturating addition. [Integer conversions](core/type-system.md#integer-conversions) · [Arithmetic](core/type-system.md#fixed-width-arithmetic) · [Typeclasses](typeclasses.md)

## Execution, ownership, and memory

### E1. Running a description

The [Free dictionary](effects.md#sequencing-across-two-universes) and [reference execution](effects.md#a-reference-execution-for-a-repeating-handler) specify distinct carrier levels, completion and waiting, and the borrow constraints on retaining a continuation. What remains is the general entry contract connecting a target handler to execution and the conditions under which a host routine may implement a declared pure operation. Test the overlap and consuming-read traces under each supported lowering. [Device model](machine-and-memory.md#machine-operations)

### E2. Unbounded effects and errors

The [sequential server model](effects.md#a-reference-execution-for-a-repeating-handler) specifies the handler type, state, wait, completion, recoverable failure, and abort. It gives traces for two connections and a pending accept. Concrete target bindings must still specify external resource reclamation on abort and cancellation of pending work. [Repetition](effects.md#unbounded-repetition) · [Recoverable errors and abort](errors.md)

### M1. Machine primitives and authority

Give each supported target a precise inventory of scalar types, memory identities, address spaces, access grants, CPU or device facilities, and primitive request signatures. For supported arithmetic beyond the three overflow policies, specify edge cases such as division by zero or a shift by the word width. Describe how an entry point acquires each grant, how a subregion preserves storage identity, and where an operation requires unsafe authority. The [CPU request example](machine-and-memory.md#a-processor-operation-with-an-explicit-handler) gives the inputs, outputs, and missing-capability outcome for x86 `CPUID`. Individual target inventories and complete ordering contracts remain open. An ordinary integer equal to an address must confer only the authority its declared interface allows. [Memory at entry](machine-and-memory.md#memory-at-entry) · [OS boundary](operating-systems.md)

### M2. Valid memory accesses

Define widths, byte order, alignment, initialization, storage lifetime, address arithmetic and overflow, pointer derivation, and the meaning of zero-length ranges. For each primitive distinguish the obligations of a raw caller from checks performed by a safe wrapper. [Checked ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions) now give the no-wrap test, including empty and past-end cases. Unaligned typed access and stale pointers after storage reuse still need target rules. A failed checked range must issue no machine access. Invalid raw operations retain the guarantees of their target. [Raw access](machine-and-memory.md#raw-memory-access) · [Bounded reads](machine-and-memory.md#bounded-region-reads)

### M3. Observable operations

Define what a compiler must preserve for ordinary RAM, device registers, and any supported atomics, fences, or shared memory. Specify aliasing across parameters, external writes, and the target assumptions under which optimization can combine or reorder accesses. An overlapping RAM view sees a completed store. Two consuming reads in sequence consume two bytes. If threads or interrupts can touch the same storage, state the synchronization contract or exclude that use from the profile. [Storage identity](machine-and-memory.md#storage-identity-and-overlapping-regions) · [Machine operations](machine-and-memory.md#machine-operations)

### O1. Enforcing safe authority

[Safe-interface obligations](machine-and-memory.md#what-a-safe-interface-must-preserve) distinguish kernel typing from authority to copy a handle, fabricate a grant, or use a raw address. The rules apply to separately checked and host-supplied interfaces. The [upper-layer ownership checker](machine-and-memory.md#ownership-at-a-compile-unit-boundary) checks the producer, publishes usage and borrow obligations, and checks calls through separately supplied interfaces. Formal representation of the judgments, source notation, and the encoding of trusted raw boundaries remain open. [Four layers](index.md) · [Ownership](machine-and-memory.md#unsafe-access-and-ownership)

### O2. Moves, borrows, and scope

Specify how use propagates through function signatures, application, record construction and projection, pattern matching, closures, branches, and lexical defaults. [Safe-interface rules](machine-and-memory.md#what-a-safe-interface-must-preserve) cover unconditional uses after a branch join and duplicated default references. Reborrowing, partial moves, cleanup of remaining fields, and the concrete signature and capture notation remain open. Try moving one field out of a record and using a different field, using a moved handle in just one branch, and inserting the same noncopyable default twice. Include erased uses in types or proofs so type checking a mention of a resource does not accidentally grant another runtime use. [Borrowed actions](machine-and-memory.md#moving-and-running-a-borrowed-action) · [Defaults](core/syntax.md#resolving-argument-holes)

### O3. Pending work and cleanup

Give the ownership transitions for start, completion, cancellation, dropping a handle, normal scope exit, and target abort. [Pending-operation transitions](machine-and-memory.md#when-a-pending-operation-releases-a-borrow) specify the executor's obligation when the last user-visible handle disappears and distinguish a cancellation request from confirmed completion. Include cleanup order where it is observable, and what happens on failed initialization or a reference cycle if the library provides reference counting. Test a pending write, an unstarted write, and a completed write followed by reuse of the buffer. [Deferred borrows](machine-and-memory.md#borrows-in-deferred-computations) · [Release and pending work](open-questions.md#range-evidence-release-and-pending-work)

### O4. Allocation and collections

Give the allocator, buffer, and slice interfaces, including construction from granted memory, fallible allocation and growth, element layout, alignment, zero-sized elements, initialized length, index bounds, and release. [Checked splitting](machine-and-memory.md#checked-ranges-and-disjoint-subregions) establishes disjoint subranges at runtime. [Fallible reserve](collections.md#reserving-space-without-losing-the-buffer) specifies the buffer's state after growth or failure. The representation of the allocator interface, zero-sized elements, and lending a noncopyable element to a fold still need rules. Exercise a split at each endpoint and past the end, capacity arithmetic that would wrap, and a borrowed traversal over an empty slice with no allocator. [Collections](collections.md) · [Shared and mutable ranges](machine-and-memory.md#shared-and-mutable-byte-ranges)

### O5. Hosted and freestanding interfaces

For each OS or firmware profile claimed, specify the entry adapter and the actual capability signatures it supplies, including handle validity, failure, and ownership on return. The [reader contract](operating-systems.md#a-reader-shared-between-two-environments) specifies the handle borrow, success, EOF, pending and error outcomes, absent-service failure, and a cross-environment trace. Named OS and firmware startup profiles and executable fixtures remain open. Neither the target CPU nor the means of resolving its source units can imply a filesystem or an OS service. [Operating systems](operating-systems.md) · [Machine objects](compilation.md#machine-objects)

## Foreign interfaces, lowering, and artifacts

### F1. Describing a binding

The [logical binding description](ffi.md#logical-binding-description) gives endpoint selection, ABI arguments and result, grants, handler, and validation for both checksum exports and the inverse native import. Portable serialization and detailed layout descriptors remain open. Test a misspelled selector, duplicate external name, and a proof-only value selected as a scalar export. [Selecting an export](ffi.md#selecting-a-foreign-export) · [Binding an import](ffi.md#binding-a-foreign-import)

### F2. What can cross each ABI

Publish the supported signature and data mappings per target, including scalar widths and extension, calling convention, by-value aggregates versus pointers, padding, and any supported tags and payloads. State requirements on lifetime, `null`, mutability, and retained pointers, including pointers obtained from C strings. Define the status of callbacks, function pointers, variadics, and foreign unwinding for each claimed profile. Pass and return the example header from C and Rust, and compare field offsets as well as size. Give a validation failure or an adapter for an unrepresentable type. [ABI contract](ffi.md#abi-contract) · [Foreign record layout](ffi.md#foreign-record-layout)

### F3. Linking and failure

Specify version selection and ordinary unversioned lookup on each target, when binding errors surface, and how the build handles missing or incompatible imports. A linker cannot discover a foreign provider's incorrect field offsets from a matching symbol name. Distinguish what the build checks from what the foreign caller or provider promises. [Published contracts](ffi.md#published-abi-versions) now require compatibility with existing calling and lifetime guarantees, including when scalar widths stay the same. Try a version-1 caller with only version 2 available, a Wasm host with a mismatched function type, and the [abort outcome at an ordinary C boundary](errors.md#executing-an-abort-at-a-boundary). [Published ABI versions](ffi.md#published-abi-versions) · [Abort](errors.md#abort)

### B1. Erasure and executable representations

[Erasure obligations](compilation.md#erasure-and-storage-at-an-entry-point) now cover observable uses of type, proof, index, dictionary, and closure data. A checked erasure discipline for general dependent programs and a representation strategy for unspecialized generic calls remain open. Give lowering obligations for record projection, inductive tags, pattern matching, recursion, and exact integer operations. A record returned by a unit can contain both a universe-generic function and a payload used at runtime. Project and call the function at two finite levels and observe the payload. Erasing a type argument must preserve any runtime representation choice that depends on it. A level parameter of type `Nat` may also be returned as an ordinary number. That use still needs a value. [Code generation](compilation.md#code-generation) · [Erasure questions](open-questions.md#structural-equality-dependent-fields-and-erasure)

### B2. Resources and LLVM behavior

[Entry storage](compilation.md#erasure-and-storage-at-an-entry-point) now requires grants for retained values. [LLVM lowering](compilation.md#lowering-selected-arithmetic-and-memory-operations) specifies the signed boundary, no-wrap assumptions, aliased RAM, and consuming device reads. Concrete target storage limits, failure contracts, and the full pointer model remain open. Compile arithmetic at a signed boundary under all three policies, a store followed by an aliased load, and a consuming read whose result is discarded. Compare the defined source observations with optimized output. [Allocation](machine-and-memory.md#allocation-and-representation) · [Fixed-width arithmetic](core/type-system.md#fixed-width-arithmetic) · [Code generation](compilation.md#code-generation)

### B3. Target profiles and startup

Name the first concrete target configurations, supported artifacts, required features, linker inputs, and entry conventions. For bare wasm32, specify memory ownership, limits and growth, stack/data regions, imports, exports, and possible startup code. In the checksum example, specify which bytes the host may fill without overwriting compiler storage. For the x86-64 ELF shared library, fix the ABI, loader assumptions, symbol visibility, and external dependencies. Produce an export and import listing for the Wasm example and load the ELF export from an ordinary C caller. State separately what implementation of an OS executable or EFI application would require. [Bare WebAssembly](compilation.md#bare-webassembly) · [Checksum contract](ffi.md#exporting-a-checksum) · [Native output](compilation.md#native-linker-output)

### B4. Reproducible input and output

The [build snapshot contract](compilation.md#comparing-build-inputs) defines input agreement, order-sensitive inputs, and the outcome if pinned contents become unavailable. The three-snapshot `id32` fixture covers identical inputs from different stores and a changed dependency. The byte comparison covers the complete linked Wasm module or ELF shared library. Running this fixture on Sigmal awaits a compiler and the concrete target profiles in B3.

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
