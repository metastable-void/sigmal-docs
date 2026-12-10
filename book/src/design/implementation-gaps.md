# Specification gaps for implementers

This chapter tracks where two implementations could still disagree about a token, a type, a proof, a memory access, or a linked artifact. Links to settled rules identify cases an implementation can already check. Each entry gives a case that a completed rule should settle. Examples with names such as `f`, `r`, or `xs` assume the indicated bindings. The [decision history](open-questions.md#decision-history) records the agreements behind them.

## What to settle first

| To implement | First dependency | A result we could check |
| --- | --- | --- |
| An independent core checker | [Core judgments, primitives, and universes](#k1-a-checkable-core) | Check a closed identity and equality proof. Reject a proof equating zero and one. |
| Source elaboration | [Source grammar and elaboration](#source-text-and-elaboration), then [resolution](#u1-resolver-contract) | Two frontends produce equivalent checkable terms for the same source, including across compile units. |
| The unsafe execution layer | [Target primitives and memory](#m1-machine-primitives-and-authority), plus [execution](#e1-running-a-description) | A model and a target handler agree on the result of a read through an overlapping view and the trace of two consuming reads. |
| The safe libraries | [Ownership contracts](#o1-enforcing-safe-authority) and the lifetime of pending requests | A separately checked client cannot duplicate an exclusive action or free bytes while a device can still use them. |
| A distributable compiler | [Foreign bindings, lowering, and build inputs](#foreign-interfaces-lowering-and-artifacts) | A Rust or C kernel host obtains linked bytes in memory. A target caller invokes the checksum export. |

The pure checker can be specified independently of LLVM. The raw target can be exercised before the safe libraries exist. Optional features and later targets are listed at the end.

## Source text and elaboration

### S1. Source units and tokens

The [source profile](core/syntax.md#source-text-and-bare-names) fixes UTF-8 decoding, Unicode whitespace, line endings, and bare names. Check that U+2028 separates names in code and stays in the text of a line comment. Run the initial U+FEFF cases on both bytes and decoded scalars. [Source partitions](core/syntax.md#checking-a-source-delivered-in-pieces) exercise byte boundaries and distinguish provider failure from ordinary end of source. The [symbolic run rules](core/syntax.md#classifying-a-symbolic-run) cover characters with overlapping Unicode properties. The [comment formatter examples](core/syntax.md#formatting-comments) show where adjacent colons change a comment fence. The [general formatter example](core/syntax.md#default-formatter) preserves token boundaries and numeral inference.

### S2. Text, quoted names, and literals

The [numeral grammar](core/source-literals.md#numeral-tokens) distinguishes `1a` (a malformed numeral), `1_000` (a whole number), and `1.0` (a decimal fraction). [Whole-number checking](core/source-literals.md#checking-a-whole-number) includes a finite universe whose successor exceeds 64 bits. Check [decimal rounding](core/source-literals.md#exact-decimals-and-floating-point-rounding) directly at the expected format, including the two decimals that binary64 rounds to the same value but binary32 distinguishes. The [format boundaries](core/source-literals.md#rounding-at-the-limits-of-a-format) give exact ties and neighbors at zero, the smallest normal, and overflow for both formats. [Literal contents](core/source-literals.md#literal-contents) give the `Text`, `ByteString`, and `CString` types and their payloads. The [escape rules](core/source-literals.md#escapes-and-line-endings) distinguish raw bytes from encoded scalars and preserve raw CR LF in all four quoted forms. Compare the keys of a raw CR LF and an escaped `\r\n`, then check that a lone LF gives a different key.

### S3. Expression grammar

The [projection and application rules](core/syntax.md#projection-and-application) distinguish `f .x` from `f (.x)` and fix the associativity of calls and arrows. The [body grammar](core/syntax.md#parsing-a-block-or-compile-unit) covers definition lookahead, annotation delimiters, and a lambda returning another lambda. Match-arm grammar and coverage are tracked in [K9](#k9-patterns-and-equality-evidence).

### S4. Names and declarations

[Constructor lookup](core/syntax.md#referring-to-constructors) covers a lexical `Nil`, a pattern in another family, and partial application of `Vec.Cons`. A family expression introduces no constructor bindings in the enclosing scope. [Inductive self-reference](core/syntax.md#scope-of-an-inductive-self-reference) gives the family its checked header in constructor signatures. [Recursive calls in a defining match](core/type-system.md#a-recursive-call-in-a-match-arm) use the branch's recursive hypotheses. [Returning a local type](compile-units.md#returning-a-locally-defined-type) closes the checked declaration over its dependencies and supplies its captured arguments across units. Ordinary value bindings already have sequential scope. [Bindings](core/syntax.md#bindings-and-functions) · [Collections](collections.md)

### S5. Record syntax and scope

The [surface record rules](core/syntax.md#scope-of-record-initializers) fix initializer scope, exact key sets, field reordering under a dependent expectation, and duplicate keys. [Synthesis](core/syntax.md#inferring-a-record-values-type) substitutes earlier values to obtain concrete field types. [Empty record notation](core/syntax.md#empty-record-notation) covers type and value contexts and excludes mixed field kinds.

### S6. Symbol identity and bootstrap

[Text-derived symbol identity](core/type-system.md#text-derived-symbol-identity) now fixes cross-unit comparisons. The [bootstrap key contract](compile-units.md#bootstrapping-key-notation) resolves `.std.core.TextSym`, and wildcard bindings preserve reserved-looking text keys as ordinary names. [Numeric and byte keys](core/type-system.md#other-symbol-constructors) compare by tag and payload across units and require explicit projection when brought into scope. [Local unique symbols](core/type-system.md#identity-of-a-local-symbol) retain their normalized declaration sites across formatting, unrelated sibling edits, import, and reuse. The declaration [`key = @{};`](core/syntax.md#declaring-a-local-unique-symbol) and its successful and failing cross-unit projections are specified. Every text key has a quoted spelling, including the [empty name](compile-units.md#bringing-record-fields-into-scope).

### S7. Constraints and defaults

[Nested-call inference](core/lexical-defaults.md#nested-calls-and-expected-types) now specifies expected-type propagation before defaults, lexical lookup at the hole, scope and occurs checks, and failures from contradictory or stuck constraints. It gives the inner `U8` identity and conflicting-argument examples. [Local definitions](core/lexical-defaults.md#inference-at-a-local-definition) finish inference at the initializer. [Constructor lookup](core/syntax.md#referring-to-constructors) resolves qualified values and family-directed patterns. After eligible defaults, [numeric fallback](core/lexical-defaults.md#resolving-argument-holes) chooses `Rat` or `Nat` per shared unresolved carrier. [Generic defaults](core/lexical-defaults.md#defaults-under-type-parameters) distinguish an abstract type from an inference variable and preserve the selected binding through specialization. A dictionary or proof inserted by lookup is still a use of its binding. [Argument holes](core/lexical-defaults.md#resolving-argument-holes) · [Dependent inference](core/type-system.md#inferring-dependent-arguments) · [Typeclasses](typeclasses.md#lexical-defaults)

[Decision 65](core/lexical-defaults.md#when-a-match-arm-makes-defaults-ambiguous) fixes lookup after branch refinement. Multiple matching registrations in the nearest matching scope make a new hole ambiguous. The diagnostic identifies the registrations, and a nearer explicit default can resolve the call.

## Kernel, universes, and proofs

### K1. A checkable core

The [kernel rules for functions and local definitions](core/kernel.md) now cover contexts, binding, substitution, and typing for the concrete finite-universe fragment. The [substitution argument](core/kernel.md#substitution-in-a-dependent-context) covers the principal application and let reductions, including a dependent context tail. A [checked confluence proof](core/kernel.md#what-conversion-of-two-products-tells-the-checker) establishes product injectivity for raw β and let conversion. [Local-definition expansion](core/kernel.md#comparing-terms-under-local-definitions) extends the comparison to a finite context of assumptions and definitions. The [termination argument for concrete finite function types](core/finite-normalization.md) includes reductions under binders, type annotations, and local initializers. A [checked simulation](../examples/ContextNormalization.agda) covers every contextual β, let, and lookup step, including nested lets, and constructively transfers target reduction accessibility to the source. The typed target premise still comes from the typing translation and a published theorem.

A [checked typing proof](core/kernel.md#preservation-under-every-reduction) establishes preservation at every position and uniqueness of types for the finite function fragment. [Inference on raw input](core/kernel.md#checking-raw-input) now has an executable checker for that grammar. Its unbounded form takes the termination property as a premise. Given an accessible reduction path, the bounded normalizer reaches the unrestricted answer at a finite allowance and preserves it at larger allowances. Completed inference and replay judgments on identical input cannot disagree.

The [record judgments](core/kernel-records.md) give structural record types, typed literals, and a [preservation argument for projection](core/kernel-records.md#why-literal-projection-preserves-types). [Constructor checking and elimination](core/kernel-inductives.md) cover directly positive shapes. The [natural-number normal-form proof](core/kernel-inductives.md#when-a-natural-number-normal-form-is-a-numeral) covers a simply typed fragment and an explicit opaque input. For the same simple types, a [checked evaluation proof](core/kernel-inductives.md#evaluating-closed-natural-number-programs) establishes termination and determinism of closed natural-number evaluation.

K1 remains open for general open and higher-level formation, generic keys, and a complete term grammar covering these extensions. The complete calculus also needs a surface-to-core mapping and an account of type preservation, termination, decidable conversion, and closed normal forms in the presence of opaque declarations.

### K2. Primitive environment

The [closed literal rules](core/kernel-literals.md) specify how a checker validates compact payloads and compares them with ordinary terms. Replay covers signed and rational magnitudes, exact bits, text, bytes, and terminated strings. [Natural-number elimination](core/kernel-inductives.md#natural-numbers) supplies the reference equations for a compressed numeral. [Unit](core/kernel-inductives.md#unit) has a checked declaration, constructor, implicit block result, and recursor. The first profile still needs a complete inventory of the carrier declarations and construction functions behind its abbreviations, including any primitive operations. [Numbers](core/type-system.md#natural-and-signed-integers) · [Standard names](compile-units.md#standard-library-names)

### K3. Universe formation

The [finite and symbolic level rules](core/type-system.md#checking-a-symbolic-product-level) handle exact finite levels, fixed maxima, successors, and a natural-number binder with a pointwise finite body level. The [specialization test](core/type-system.md#a-level-that-changes-after-specialization) reduces the same checked level to 1 or ω. Independent checkers must preserve the binder and its dependencies on replay. [Explicit lifts](core/type-system.md#crossing-finite-universe-levels) remain necessary across distinct finite levels. [Record formation](core/kernel-records.md#a-universe-level-stored-in-a-record) closes a finite field level over the earlier selectors it needs. A [nonempty finite enumeration](core/type-system.md#a-symbolic-bound-over-a-finite-enumeration) also supports a symbolic bound, without kernel case enumeration. [Joint bounds](core/kernel-records.md#a-level-depending-on-two-stored-fields) cover several independent natural or enumeration fields. Selectors with dependent domains, general inductive formation, other binder domains with varying levels, and a metatheory for the whole level language remain open.

### K4. Static arguments under binders

[Decision 35](core/index.md#generic-projection-keys) requires a generic function to justify a projection at declaration. Its equality-based example covers an unapplied selector, partial application, and valid and invalid concrete keys. [Computed-key collisions](core/kernel-records.md#collisions-between-computed-keys) cover two keys that become equal through normalization or import. [Decision 84](core/kernel-records.md#forwarding-a-stored-level) permits forwarding a checked static level through a generic call. An argument at a specified concrete universe must still match by conversion. Generic record formation with evidence of distinctness and dependencies in key expressions remain open. A device result or opaque host call cannot supply a concrete level or key by execution.

### K5. Definitional equality

[Decision 34](core/type-system.md#conversion-and-proofs) excludes function and record eta. [Program equality](typeclasses.md#equality-dictionaries) accepts any well-typed implementation. [Conversion in the finite fragment](core/kernel.md#conversion-in-this-fragment) specifies normalization, binding correspondence, neutral terms, and an incomplete check on resource exhaustion. [Product injectivity](core/kernel.md#what-conversion-of-two-products-tells-the-checker) covers β, let, and unfolding the definitions in a finite local context. Remaining work includes the treatment of proof terms, primitive computation rules, injectivity for inference, and conversion across all supported family and universe forms.

### K6. Structural type identity

[Record comparison](core/kernel-records.md#structural-comparison) matches keys and compares field types under the corresponding binders. A [checked field exchange](core/kernel-records.md#exchanging-independent-fields) preserves the type and value of every projection when two adjacent independent fields trade places. [Singly recursive family comparison](core/kernel-inductives.md#comparing-separately-declared-families) covers separately declared copies of `Vec`, a changed constructor index, and a [stored external family](core/kernel-inductives.md#why-the-self-binder-must-stay-distinct) whose eliminator supplies fewer branch arguments. [Nominal type expressions](core/kernel-inductives.md#nominal-type-expressions) desugar via a uniform identity parameter, including for records. [Opaque primitive heads](core/index.md#comparing-opaque-primitive-declarations) use checked declaration identities within the selected profile, including on replay through aliases. The first profile excludes mutual declaration groups. An [example with a local constructor key](core/type-system.md#a-type-constructor-with-a-unique-identity) distinguishes two otherwise identical `Box` families while preserving alias identity. Two ordinary records with identical fields give a control for the [ownership question](#o1-enforcing-safe-authority). [Record equality](core/type-system.md#records-and-dependent-fields) · [Inductive families](core/type-system.md#inductive-families-and-elimination)

### K7. Admissible inductives

The [parameter-prefix rule](core/kernel-inductives.md#inferring-the-parameter-prefix) gives the source split for `Vec`, `Eq`, `ConsoleOp`, and `Free`. The checked declaration carries both telescopes. The [direct positivity checker](core/kernel-inductives.md#checking-a-directly-recursive-declaration) specifies canonical children, constructor-result checking, finite-level storage bounds, and rejection of nested or mutual recursion. Higher result-level formation remains open. [Inductive families](core/type-system.md#inductive-families-and-elimination) · [Free](effects.md#the-free-construction)

### K8. Recursors and termination

The [core eliminators](core/kernel-inductives.md) specify branch types, finite motive levels, and computation for the example families, including a vector fold and the `Free` interpreter. [Branch hypothesis generation](core/kernel-inductives.md#generating-the-branch-hypotheses) gives the field order and recursive results for the supported shapes. The [source right fold](core/type-system.md#a-recursive-call-in-a-match-arm) elaborates a call on a child to its hypothesis and rejects a call on the parent. A [tree indexed by child choices](core/kernel-inductives.md#a-tree-with-no-finite-bound-on-branch-length) shows why a function-valued child can support structural recursion even when no natural number bounds every branch length. The [constructor-step derivation](core/kernel-inductives.md#why-a-constructor-step-preserves-its-motive) checks that the branch returns the motive at the parent after receiving recursive results at the child indices. A [left fold](core/type-system.md#a-recursive-call-with-a-changing-accumulator) uses an explicit function result for a changing seed. A [vector reversal](core/kernel-inductives.md#an-accumulator-with-a-dependent-type) does the same for a length-indexed accumulator. Automatically generalizing other arguments and admitting motives at inferred infinite levels remain open. The [decrease-proof example](core/well-founded-recursion.md) gives both spellings of well-founded recursion and their single library meaning.

### K9. Patterns and equality evidence

[Constructor lookup](core/syntax.md#referring-to-constructors) and [pattern binders](core/syntax.md#binding-constructor-fields) fix field arity, scope, and dependent field types. A [nominal pattern](core/syntax.md#destructuring-nominal-values) gets its brand from the scrutinee. [Match result checking](core/type-system.md#checking-a-match-result) covers explicit motives and common result types.

The [vector head](core/kernel-inductives.md#vectors), [vector tail](core/kernel-inductives.md#returning-a-tail-at-a-refined-index), and [two-index match](core/kernel-inductives.md#eliminating-at-two-dependent-indices) each have a complete kernel branch map. [Packing the index telescope](core/kernel-inductives.md#carrying-equality-through-dependent-indices) gives a motive for refinements at fixed finite levels, including when the result depends on the scrutinee. A [checked search for natural-number index clashes](core/kernel-inductives.md#finding-a-contradiction-in-natural-number-indices) supplies replayable evidence under any finite prefix of successors. An explicit arm can eliminate `Eq Nat n (S n)` by [induction on the shared natural number](core/kernel-inductives.md#when-a-number-would-equal-its-own-successor). A [flat match](core/syntax.md#matching-a-field-with-a-second-match) has at most one arm per normalized constructor key. A second `^` can inspect a bound field. Synthesizing general branch proofs and forming motives at inferred infinite levels remain open. A checker must justify every omitted arm. [Coverage](core/type-system.md#coverage-for-indexed-matches)

### K10. Trusted code and proof replay

The [versioned kernel profile](core/index.md#trusted-reduction-rules) owns all trusted rules and must justify type preservation, termination, and agreement between overlapping reductions. Its first primitive inventory and rule equations remain to be written. [Proof replay](core/index.md#checking-an-imported-declaration-again) now requires transitive checked evidence and explains the executable-only `Unit -> Eq Nat 0 1` case. Replay checks the implication when its premise is abstracted and rejects a claim that the executable alone discharges it. Choose a portable certificate format only if compiled proof exchange is part of the profile. [Host implementations](core/index.md#host-implementations-and-definitional-equality) · [Proof replay](open-questions.md#assumptions-and-proof-replay)

## Compile units and libraries

### U1. Resolver contract

The [resolver contract](compile-units.md#requests-dependencies-and-cycles) specifies typed input, missing keys, dependencies of projections, aliases, and rejection of cycles with their logical chain. [Snapshot consistency](compilation.md#comparing-build-inputs) applies in reproducible mode. [Two resolver roots in one compiler](compile-units.md#using-two-resolver-roots-in-one-compiler) exercise independent defaults, missing keys, and cache reuse. A filesystem, storage protocol, and cache layout remain implementation choices.

### U2. Separate checking

[Separate checking](compile-units.md#checking-a-separately-supplied-value) specifies what a consumer needs for conversion, specialization, family constructors, proof replay, and ownership. Source and checked interfaces for the same inputs must agree. The two-alias nominal record example tests that an interface preserves local identities. The [proof-dependency fixture](core/index.md#checking-an-imported-declaration-again) specifies invalidation for a transparent definition used in a public type and the outcome with either pinned input. [Finite-kernel replay](compile-units.md#replaying-a-function-with-a-transparent-type-dependency) checks the original dependency, a changed body at the same universe, an opaque assumption, and an invalid declaration. The cache layout can be private. [Importing a theorem](compile-units.md#importing-a-theorem) · [Host opacity](core/index.md#host-implementations-and-definitional-equality)

### U3. Standard interfaces and numerics

List the bindings, types, constructors, and reduction behavior guaranteed by each library profile, including the prelude content an example must open explicitly. All [standard names are ASCII](compile-units.md#ascii-names-in-the-standard-library). Distinguish illustrative dictionary names from required APIs. Name supported machine widths and target-sized types, and conversion and overflow errors. [Low-bit extraction](core/type-system.md#extracting-a-chosen-number-of-bits) yields `Fin (2^k)` at positive width `k`. Binary32 and binary64 have [source literal rounding rules](core/source-literals.md#exact-decimals-and-floating-point-rounding). The library profile still needs to identify its floating-point operations and specify their exceptional results. The [signed-byte conversion unit](core/type-system.md#widening-narrowing-and-saturating-in-one-call) specifies these operations together with the failures to reproduce in a Sigmal frontend. Its model proves both value-preserving conversion laws. [Integer conversions](core/type-system.md#integer-conversions) · [Arithmetic](core/type-system.md#fixed-width-arithmetic) · [Typeclasses](typeclasses.md)

## Execution, ownership, and memory

### E1. Running a description

The [Free dictionary](effects.md#sequencing-across-two-universes) and [reference execution](effects.md#a-reference-execution-for-a-repeating-handler) specify distinct carrier levels, completion and waiting, and the borrow constraints on retaining a continuation. [Execution at an entry point](effects.md#executing-a-computation-at-an-entry-point) specifies the handler, grants, continuation behavior, and observable outcomes. [Host replacements](core/index.md#host-implementations-and-definitional-equality) must preserve checked pure behavior, including exact arithmetic. Individual target handlers still need contracts for their operations. Test the overlap and consuming-read traces under each supported lowering. [Device model](machine-and-memory.md#machine-operations)

### E2. Unbounded effects and errors

The [sequential server model](effects.md#a-reference-execution-for-a-repeating-handler) specifies the handler type, state, wait, completion, recoverable failure, and abort. It gives traces for two connections and a pending accept. Concrete target bindings must still specify external resource reclamation on abort and cancellation of pending work. [Repetition](effects.md#unbounded-repetition) · [Recoverable errors and abort](errors.md)

### M1. Machine primitives and authority

Give each supported target a precise inventory of scalar types, memory identities, address spaces, access grants, CPU or device facilities, and primitive request signatures. For supported arithmetic beyond the three overflow policies, specify edge cases such as division by zero or a shift by the word width. Describe how an entry point acquires each grant, how a subregion preserves storage identity, and where an operation requires unsafe authority. The [CPU request example](machine-and-memory.md#a-processor-operation-with-an-explicit-handler) gives the inputs, outputs, and missing-capability outcome for x86 `CPUID`. Individual target inventories and complete ordering contracts remain open. An ordinary integer equal to an address must confer only the authority its declared interface allows. [Memory at entry](machine-and-memory.md#memory-at-entry) · [OS boundary](operating-systems.md)

### M2. Valid memory accesses

[Checked ranges](machine-and-memory.md#checked-ranges-and-disjoint-subregions) define width and bounds without wraparound. [Typed loads](machine-and-memory.md#width-alignment-and-byte-order) cover an unaligned RAM view, opposite byte orders, and a device register requiring a single access. [Storage reuse](machine-and-memory.md#reuse-of-released-storage) distinguishes the current grant from an old numeric address. The [raw Wasm probe](machine-and-memory.md#a-discarded-wasm-load-that-can-trap) and [LLVM lowering](compilation.md#preserving-a-wasm-trap) cover a promised trap even when the loaded result is discarded. Other raw operations still need their supported representations and preconditions specified per target. [Raw access](machine-and-memory.md#raw-memory-access)

### M3. Observable operations

The [RAM observation rules](machine-and-memory.md#what-a-ram-optimization-must-preserve) cover overlapping and disjoint views and calls that may modify a grant. The [consuming read](machine-and-memory.md#machine-operations) has an observable access count. A [shared counter](machine-and-memory.md#sharing-an-atomic-counter) gives a per-location atomic contract. Ordering across locations, external writers, interrupts, and fences still need target-specific contracts. A target that admits those actors must specify which observations a compiled program can make.

### O1. Enforcing safe authority

[Safe-interface obligations](ownership.md#what-a-safe-interface-must-preserve) distinguish kernel typing from authority to copy a handle, fabricate a grant, or use a raw address. The rules apply to separately checked and host-supplied interfaces. The [upper-layer ownership checker](ownership.md#ownership-at-a-compile-unit-boundary) checks the producer, publishes usage and borrow obligations, and checks calls through separately supplied interfaces. The [combined judgment](ownership.md#one-typing-judgment-with-usage-information) attaches these facts to the ordinary typed term. A [checked transfer example](ownership.md#two-uses-of-the-same-handle) distinguishes two convertible programs by inspecting ownership on the original typed occurrences. The [callback example](ownership.md#a-callback-with-the-right-type-and-the-wrong-permissions) checks an imported argument against its caller’s usage contract. The full usage rules, their interface encoding, and source notation remain open. [Four layers](index.md) · [Ownership](machine-and-memory.md#unsafe-access-and-ownership)

### O2. Moves, borrows, and scope

[Safe-interface rules](ownership.md#what-a-safe-interface-must-preserve) cover unconditional uses after a branch join and duplicated default references. [Reborrowing](machine-and-memory.md#reborrowing-a-range) covers permissions, containment, overlapping parent accesses, and pending children. [Partial moves](ownership.md#moving-one-field-of-a-record) specify sibling access, cleanup on each branch, and when a whole-record obligation requires a checked split. A type-only reference to a resource confers no runtime authority. [Cleanup after destructuring](ownership.md#cleanup-after-destructuring) gives the expected transfers and closes for each constructor arm, including the rejection of a borrow that would outlive its owner. [Closure capture](ownership.md#capturing-one-owned-field-in-a-closure) applies the same usage judgment at formation and invocation. It covers independently moved fields, uncalled environments, and a caller requiring two invocations. An [explicit library call](ownership.md#returning-a-closure-that-borrows-an-owner) can transfer an owner into a returned closure. Full rules for inferring capture modes, spelling usage contracts, and checking pattern binders remain open. [Borrowed actions](machine-and-memory.md#moving-and-running-a-borrowed-action) · [Defaults](core/lexical-defaults.md#resolving-argument-holes)

### O3. Pending work and cleanup

[Pending-operation transitions](machine-and-memory.md#when-a-pending-operation-releases-a-borrow) specify the executor's obligation when the last user-visible handle disappears and distinguish a cancellation request from confirmed completion. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) covers successful and failed acquisition, normal and recoverable returns, and a transfer of ownership. The [handler's documented order and the API's failure policy](ownership.md#cleanup-order-and-failure) determine the observable result for multiple resources. Abort-time reclamation and reference-count cycles still need rules. Test a pending write, an unstarted write, and a completed write followed by reuse of the buffer. [Deferred borrows](machine-and-memory.md#borrows-in-deferred-computations) · [Release and pending work](open-questions.md#range-evidence-release-and-pending-work)

### O4. Allocation and collections

Give the allocator, buffer, and slice interfaces, including construction from granted memory, fallible allocation and growth, element layout, alignment, zero-sized elements, initialized length, index bounds, and release. [Checked splitting](machine-and-memory.md#checked-ranges-and-disjoint-subregions) establishes disjoint subranges at runtime. [Bounded positions](collections.md#checking-an-element-index-or-a-split-point) use `Fin n` for element positions and `Fin (S n)` for split points, including the final split. [Fallible reserve](collections.md#reserving-space-without-losing-the-buffer) specifies the buffer's state after growth or failure. A [fold over borrowed handles](collections.md#lending-an-element-to-a-fold-step) specifies the callback’s grant and rejects a move or escape of the temporary loan. [Zero-stride elements](collections.md#elements-with-zero-storage-stride) retain their logical length, bounds, and ownership obligations. The allocator interface and each target’s capacity and pointer representation for these layouts remain open. Exercise a split at each endpoint and past the end, capacity arithmetic that would wrap, and a borrowed traversal over an empty slice with no allocator. [Collections](collections.md) · [Shared and mutable ranges](machine-and-memory.md#shared-and-mutable-byte-ranges)

### O5. Hosted and freestanding interfaces

For each OS or firmware profile claimed, specify the entry adapter and the actual capability signatures it supplies, including handle validity, failure, and ownership on return. The [reader contract](operating-systems.md#a-reader-shared-between-two-environments) specifies the handle borrow, success, EOF, pending and error outcomes, absent-service failure, and a cross-environment trace. The [static x86-64 Linux executable](operating-systems.md#a-static-x86-64-linux-executable) takes its argument count from the process entry stack and exits through an OS-specific adapter. The [x86-64 UEFI application](operating-systems.md#an-x86-64-uefi-application-loaded-from-memory) has an entry and memory-loading fixture. Other startup profiles and the Sigmal firmware binding remain open. Neither the target CPU nor the means of resolving its source units can imply a filesystem or an OS service. [Operating systems](operating-systems.md) · [Machine objects](compilation.md#machine-objects)

## Foreign interfaces, lowering, and artifacts

### F1. Describing a binding

The [logical binding description](ffi.md#logical-binding-description) gives endpoint selection, ABI arguments and result, grants, handler, and validation for both checksum exports and the inverse native import. Portable serialization and detailed layout descriptors remain open. Test a misspelled selector, duplicate external name, and a proof-only value selected as a scalar export. [Selecting an export](ffi.md#selecting-a-foreign-export) · [Binding an import](ffi.md#binding-a-foreign-import)

### F2. What can cross each ABI

[Foreign record layout](ffi.md#foreign-record-layout) maps field keys to external offsets. The [x86-64 System V calls](ffi.md#passing-records-by-value-on-x86-64-system-v) exercise a mixed floating-point and integer record, exhaustion of the integer argument registers, and a result returned through caller-provided storage. The [tagged-value decoder](ffi.md#encoding-constructor-values-at-a-foreign-boundary) checks valid and invalid representations and the range of an unbounded integer at a scalar boundary. The [callback contract](ffi.md#callbacks-and-captured-values) covers synchronous and retained captures. Remaining work includes complete per-target scalar and aggregate tables, variadics, target callback support, and any supported foreign unwinding.

### F3. Linking and failure

[Binding failures](ffi.md#when-a-foreign-binding-fails) distinguish adapter checking, unresolved native symbols, Wasm instantiation, and foreign promises that a linker cannot check. [Published contracts](ffi.md#published-abi-versions) now require compatibility with existing calling and lifetime guarantees, including when scalar widths stay the same. Try a version-1 caller with only version 2 available, a Wasm host with a mismatched function type, and the [abort outcome at an ordinary C boundary](errors.md#executing-an-abort-at-a-boundary). [Published ABI versions](ffi.md#published-abi-versions) · [Abort](errors.md#abort)

### B1. Erasure and executable representations

[Erasure obligations](compilation.md#erasure-and-storage-at-an-entry-point) now cover observable uses of type, proof, index, dictionary, and closure data. A checked erasure discipline for general dependent programs and a representation strategy for unspecialized generic calls remain open. [Projection and match lowering](compilation.md#preserving-projections-and-matches) covers cross-unit field order, constructor tags, and nominal payloads. General recursion lowering and executable representations for exact integers still need rules. A record returned by a unit can contain both a universe-generic function and a payload used at runtime. Project and call the function at two finite levels and observe the payload. Erasing a type argument must preserve any runtime representation choice that depends on it. A level parameter of type `Nat` may also be returned as an ordinary number. That use still needs a value. [Code generation](compilation.md#code-generation) · [Erasure questions](open-questions.md#structural-equality-dependent-fields-and-erasure)

### B2. Resources and LLVM behavior

The [LLVM fixture and caller](compilation.md#checking-the-optimized-operations) exercise all signed-byte additions under all three policies, overlapping and disjoint RAM views, a discarded consuming read, and [bit-preserving floating-point calls](compilation.md#passing-floating-point-bit-patterns) on native and bare Wasm targets. A [shared counter fixture](compilation.md#checking-a-shared-counter) exercises two concurrent callers and a discarded atomic result. These fixtures run against LLVM input today. A Sigmal backend must reproduce these observations from checked source. Concrete target storage limits, failure contracts, and the full pointer model remain open. [Entry storage](compilation.md#erasure-and-storage-at-an-entry-point) · [Allocation](machine-and-memory.md#allocation-and-representation)

### B3. Target profiles and startup

The [bare wasm32 checksum fixture](compilation.md#a-memory-contract-for-the-checksum-fixture) fixes the exports, memory limits, ownership split, lack of imports and startup code, and host call sequence. The [shared checksum unit](ffi.md#exporting-a-checksum) gives the source and resolver inputs for both ABIs. The Wasm test script initializes the exchange buffer and checks three calls. Produce an export/import listing and execute the script against the linked Sigmal artifact when a compiler is available. The [native fixture](compilation.md#calling-the-native-checksum) supplies the ELF loader and dependency contract and the ordinary C caller. The [UEFI fixture](operating-systems.md#an-x86-64-uefi-application-loaded-from-memory) exercises a separate firmware entry contract.

### B4. Reproducible input and output

The [build snapshot contract](compilation.md#comparing-build-inputs) defines input agreement, order-sensitive inputs, and the outcome if pinned contents become unavailable. The [archive-order case](compilation.md#when-both-archives-define-the-requested-function) changes the result by exchanging two arguments. The [Wasm companion-list case](compiler-library.md#optional-import-lists-for-wasm-archives) also checks that the provider controls optional-input discovery. The three-snapshot `id32` fixture covers identical inputs from different stores and a changed dependency. The [thin archive case](compilation.md#when-an-archive-refers-to-an-external-member) changes a linked dependency while the archive bytes stay constant. The byte comparison covers the complete linked Wasm module or ELF shared library. Running this fixture on Sigmal awaits a compiler for the two [target configurations](#b3-target-profiles-and-startup).

### B5. Embedding in a freestanding host

The [compiler-library fixture](compiler-library.md#acceptance-test) covers startup, resolution, LLVM object emission, LLD linking, and error returns on a single-threaded host without a filesystem. A [hosted backend test](compiler-library.md#what-the-backend-tests-cover) now carries LLVM IR through both linkers using only memory for the objects and linked artifacts. The [byte-range cases](compiler-library.md#reading-exactly-the-supplied-bytes) cover a nonterminated input, an empty unit, and a missing key. A [one-CPU guest](compiler-library.md#running-the-backends-in-a-guest-without-a-filesystem) boots both backends, calls them from Rust and C, and measures the static image, allocations, and touched stack on the two-unit example. A [Wasm-only build](compiler-library.md#including-only-the-wasm-target) completed the backend fixture in 56 MiB of guest RAM. The Sigmal frontend and public embedding APIs, C buffer-lifetime contract, backend failure policy, and measurements on larger inputs remain open.

## Conformance and scope

These five fixtures exercise rules from several chapters at once.

| Fixture | What to supply | What to observe |
| --- | --- | --- |
| Universe-generic unit | A resolver root, a producer returning identity, and a consumer applying it at levels 0 and 1 | Both applications check. A runtime-only level fails during checking. |
| Conditional proof | The `fromFacts` producer, consumer, and their core declarations | Replay the conditional proof with host code disabled. Accept checked evidence at zero and reject an executable-only claim at one. |
| Borrowed action | A consuming device model, an owned buffer, and separately checked producer and consumer interfaces | Two successive runs issue two requests. An overlapping exclusive run or premature buffer release is rejected. |
| Foreign checksum | Complete Sigmal units and build descriptions for bare wasm32 and the x86-64 shared library, plus ordinary foreign callers | Expect `314` for `[17, 42, 255]`, `297` for `[42, 255]`, and `0` for empty input. Compare each target's repeated linked output byte for byte. |
| Two-byte option | The producer and its proof, a borrowed two-byte range, and the native or Wasm adapter | Every encoded value decodes to itself. Exactly 257 of 65,536 pairs are accepted. Incorrect lengths return before accessing memory. [Source and target tests](option-wire.md) |

Record each fixture's bindings, inputs, expected result or rejection phase, and any target grants it assumes. The C caller and Wasm script passed against a freestanding Rust implementation built through LLVM. The remaining checksum test is to elaborate the Sigmal unit, link it for each target, and run those same callers against both builds of each artifact. [Checksum verification results](open-questions.md#bare-webassembly-and-reproducibility)

A first profile can explicitly defer proof-assistant tactics, effect rows, error-propagation shorthand, cross-language unwinding, additional artifact formats, and reproducibility of packaging or signing. Documentation tools still need an attachment rule for a doc comment between two declarations. Formatter tests should show which declaration it documents and whether reformatting preserves the attachment and token stream. Implementation choices such as internal symbol numbering, resolver storage, or the kernel's choice of normalization algorithm can remain private wherever the observable rules above determine the result.

## Replaying the proof fixtures

`mdbook build book` renders the chapters and copies the examples into `book/html/examples/`. To check the proofs, copy all the `.agda` files from that directory or from `book/src/examples/` into one empty directory. Some fixtures import their neighbors. From the copy, run this loop with Agda 2.8.0 and its built-in modules. It stops at the first error or warning and keeps generated `.agdai` files out of the book sources.

```sh
(
    for proof in ./*.agda; do
        agda --no-libraries -Werror "$proof" || exit 1
    done
)
```

For a quick check of what the proof establishes, open `VectorLookup.agda` in the scratch directory. Its two-element table contains `17` followed by `42`. Change `lastElement : readTable 1 ≡′ ok 42` to claim `ok 17`, leaving its proof by reflexivity in place. Running `agda --no-libraries -Werror VectorLookup.agda` now fails because position one computes to `42`. Restoring the expected value makes the proof check again. [Bounded lookup fixture](../examples/VectorLookup.agda)

Each fixture checks the definitions it imports. The [finite kernel checker](core/kernel.md#checking-raw-input) works on elaborated terms. To check the Sigmal frontend against it, an implementation must also parse the source, elaborate it, and reproduce the specified judgments. The native and Wasm examples have their own build and execution commands. [Two-byte adapter tests](option-wire.md#checking-the-foreign-callers-observations)
