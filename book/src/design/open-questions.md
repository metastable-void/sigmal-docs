# Design decisions and open questions

The numbered decisions link to the chapters that define the rules. The sections below the history explain the examples behind those decisions.

<a id="where-to-start"></a>

## Questions still open

| Topic | What the first profile settles | What remains open |
| --- | --- | --- |
| Universe levels | A record can store independent selectors. Two counts [represent a length and a bounded position](core/kernel-records.md#computing-a-level-from-a-bounded-position) and can jointly select a carrier’s level. | Can a level depend on both `n : Nat` and `i : Fin n`, where the second selector’s type depends on the first? [Universe formation](implementation-gaps.md#k3-universe-formation) |
| Proof exchange | A consumer checks the term at its claimed type with its transitive dependencies and the selected kernel profile. | How should producers encode that material so an independent checker can read it? [Proof replay](implementation-gaps.md#k10-trusted-code-and-proof-replay) |
| Ownership | A checked interface can say that a function returns a shared view into either of two inputs. Both owners must stay live while the view can be used. | How should authors write usage contracts, and how should a producer encode them for a separately checked caller? [Safe interfaces](implementation-gaps.md#o1-enforcing-safe-authority) |
| Foreign layouts | An explicit mapping describes ordinary C struct members, their offsets, and the target alignment. | How should a binding describe a packed struct or a bit-field? [Foreign bindings](implementation-gaps.md#f1-describing-a-binding) |

The [implementation gaps](implementation-gaps.md) track the remaining cases by topic. For a first independent checker, start with the [closed identity proof](#what-should-be-verified-first).

## Decision history

| ID | Question | Adopted rule |
| --- | --- | --- |
| 1 (settled) | [Can a compile unit return a universe-generic function?](core/universes.md#functions-over-finite-universe-levels) | A unit can return bare `identity`. Its type lives at level ω. |
| 2 (settled) | [Which recursive definitions can the kernel check?](core/type-system.md#structural-recursion-and-induction) | Structural recursion and induction use a generated recursor, including for children selected by a continuation. |
| 3 (settled) | [How does a theorem expose a host assumption?](core/type-system.md#host-supplied-evidence) | Each undischarged premise appears as a parameter, directly or in a record. Imports preserve it. |
| 4 (settled) | [Which borrowed actions can be copied?](region-borrows.md#moving-and-running-a-borrowed-action) | A handle that captures a mutable borrow moves between holders and supports successive exclusive runs. |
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
| 15 (settled) | [How are adjacent ordinary symbol characters read?](core/source-tokens.md#symbolic-identifiers) | A maximal run forms one identifier. For example, `[`, `]`, and `[]` can each have their own binding. |
| 16 (settled) | [How are comments delimited and formatted?](core/source-tokens.md#comments) | Colon runs introduce line comments or bracketed blocks with matching fences. Parsers accept compact spellings, and the default formatter separates comments and text with whitespace. |
| 17 (settled) | [Which comments carry documentation?](core/source-tokens.md#documentation-comments) | `::: text` and `::[[ text ]]::` retain text and source location for documentation tools. |
| 18 (settled) | [How can an identifier mix letters and symbols or use a reserved spelling?](core/source-tokens.md#quoted-identifiers) | A quoted name expands to a symbol injection, e.g. `` `->` `` expands to `@{ .std.core.TextSym "->" }`. |
| 19 (settled) | [How are binary, octal, and hexadecimal numerals, byte strings, and C strings interpreted?](core/source-literals.md) | A numeral takes its expected numeric type. A standalone whole-number literal defaults to `Nat`. Byte strings preserve the exact payload. C strings reject zero bytes in the payload and append one terminator. |
| 20 (settled) | [What does `-1` call?](typeclasses.md#negation) | `-1` applies the lexical binding of `-` to `1`. A caller can bind `-` to a specific operation or pass a dictionary to a generic `-`. |
| 21 (settled) | [Can an expression introduce a nested scope?](core/syntax.md#block-expressions) | `{ ... }` uses compile-unit binding rules and yields its final expression or the unit value. Local names can shadow outer bindings. |
| 22 (settled) | [How can one algorithm traverse an inductive sequence or a borrowed slice?](collections.md#ordered-folds) | `List` and `Vec` support induction. `Buffer` owns contiguous storage and lends slices. An explicit ordered fold lets callers share the same step. |
| 23 (settled) | [Which 2-adic bit expansions belong to `Nat` and `Int`?](core/numbers.md#natural-and-signed-integers) | The high bits of a `Nat` are eventually zero. For `Int`, the high bits are eventually zero or eventually one. |
| 24 (settled) | [How does a value cross integer types?](core/numbers.md#integer-conversions) | Exact widening returns the destination value directly. A conversion that can fail returns `Result`. Low-bit extraction explicitly selects an unsigned residue. |
| 25 (settled) | [How does fixed-width arithmetic handle overflow?](core/numbers.md#fixed-width-arithmetic) | Callers select checked, wrapping, or saturating addition, subtraction, multiplication, and negation through ordinary bindings. |
| 26 (settled) | [How does a caller request a default argument?](core/lexical-defaults.md#lexical-defaults) | A bare `_` requests an argument. Ordinary inference runs first. If the argument is still undetermined and its expected type is known, the checker uses the unique match in the nearest scope containing a match (see decision 65). |
| 27 (settled) | [What does an underscore mean in a binding?](core/syntax.md#underscores-in-bindings-and-arguments) | `_ = expr;` discards the value and binds no name. An underscore-prefixed name remains usable and suppresses the unused-binding warning. |
| 28 (settled) | [How does a scope register a default value?](core/lexical-defaults.md#lexical-defaults) | For any type `T`, `_ (T) = value;` registers the checked value from that declaration to the end of the scope. An inner registration can shadow it. |
| 29 (settled) | [How are dependent `_` arguments resolved?](core/lexical-defaults.md#resolving-argument-holes) | Infer across the whole call, fill the leftmost eligible hole from its lexical default, then infer again. Report any holes left when progress stops. |
| 30 (settled) | [When does an untyped whole-number literal take type `Nat`?](core/lexical-defaults.md#numeric-literal-fallback) | Whole-call constraints and defaults for eligible `_` arguments take priority. A group of whole-number literals sharing an unconstrained type takes `Nat`. Decision 71 covers groups containing a decimal point or exponent. |
| 31 (settled) | [What can ordinary inference recover from a dependent argument?](core/type-system.md#inferring-dependent-arguments) | Reduce the type constraints and match injective constructor arguments. A stuck function constraint is checked again once its input is supplied. |
| 32 (settled) | [When may an indexed match omit a constructor?](core/type-system.md#coverage-for-indexed-matches) | An index equality that would identify distinct constructors discharges the arm. A stuck comparison alone still requires coverage. |
| 33 (settled) | [Can a lower finite universe be used implicitly at a higher one?](core/universes.md#crossing-finite-universe-levels) | Finite universe checking is exact. Crossing levels requires an explicit lift. |
| 34 (settled) | [Who chooses equality?](typeclasses.md#equality-dictionaries) | Programs can use any well-typed comparison dictionary. Kernel conversion uses reduction and structural comparison without function or record eta. |
| 35 (settled) | [Can specialization validate an otherwise untyped field projection?](core/index.md#generic-projection-keys) | A generic signature must justify the field. Eliminating equality evidence refines its key to the known field. |
| 36 (settled) | [Who can add a trusted reduction rule?](core/index.md#trusted-reduction-rules) | Only a versioned kernel profile can supply or change a trusted rule. |
| 37 (settled) | [When are text-derived keys equal?](core/symbols.md#text-derived-symbol-identity) | Compare the decoded Unicode scalars exactly, including in imported keys and `TextSym`. |
| 38 (settled) | [What does an empty block return?](core/kernel-inductives.md#unit) | The sole nullary constructor of the ordinary inductive `Unit`, independently of lexical bindings. |
| 39 (settled) | [Which nontext keys can a program use?](core/symbols.md#other-symbol-constructors) | The first profile includes local unique symbols, `Nat` symbols, and finite byte-array symbols, each distinct from text keys. |
| 40 (settled) | [Can a local symbol leave its unit?](core/symbols.md#identity-of-a-local-symbol) | Each declaration site has stable identity across replay, specialization, and export. |
| 41 (settled) | [How does source introduce a local symbol?](core/syntax.md#declaring-a-local-unique-symbol) | A named definition with whole initializer `@{}` binds the symbol belonging to that site. |
| 42 (settled) | [Which scalars can appear in bare alphanumeric names?](core/source-tokens.md#source-text-and-bare-names) | Use Unicode `XID_Start` or leading underscore followed by `XID_Continue`, preserving the original scalars. |
| 43 (settled) | [Does whitespace change a projection?](core/function-expressions.md#projection-and-application) | `f .x` projects from `f`. Passing a root field uses `f (.x)`. |
| 44 (settled) | [How do arrows and equals interact with longer symbolic names?](core/source-tokens.md#classifying-a-symbolic-run) | Classify the whole maximal run. Only the exact `=`, `->`, and `=>` spellings have their reserved roles. |
| 45 (settled) | [Can an expression use bare `^` as a function name?](core/source-tokens.md#classifying-a-symbolic-run) | Bare `^` starts a match. Quoting it gives an ordinary name, and `^^` is ordinary without quotes. |
| 46 (settled) | [Can Unicode symbols be ordinary operator names?](core/source-tokens.md#classifying-a-symbolic-run) | Unicode symbol categories extend the ASCII alphabet. Identifier characters and delimiters have priority. |
| 47 (settled) | [What does `&{}` denote?](core/syntax.md#empty-record-notation) | It denotes the empty record type in a type or expected-universe position and the empty record value by default. |
| 48 (settled) | [Which names can a record initializer use?](core/syntax.md#scope-of-record-initializers) | Each field binds a name in subsequent initializers in source order. |
| 49 (settled) | [Can a larger record pass as a smaller one?](core/syntax.md#scope-of-record-initializers) | Compatibility requires the same field set. Construct a smaller record explicitly. |
| 50 (settled) | [Which names may `.std` expose?](compile-units.md#ascii-names-in-the-standard-library) | Standard names are ASCII throughout the interface. Symbol and text data can carry Unicode. |
| 51 (settled) | [What type does an unannotated record literal have?](core/syntax.md#inferring-a-record-values-type) | Infer concrete field types from earlier values. An expected record type can specify dependent fields. |
| 52 (settled) | [May a unit depend on itself through other units?](compile-units.md#requests-dependencies-and-cycles) | Reject cycles with their logical chain. Reuse of one completed dependency through several aliases is valid. |
| 53 (settled) | [Can two types have distinct identities despite the same structure?](core/kernel-inductives.md#nominal-type-expressions) | Opt-in nominal type values desugar to structural families applied to an identity parameter. |
| 54 (settled) | [What do `&@ Id { … }` and `#@ Id { … }` produce?](core/syntax.md#nominal-type-expressions) | Each expression returns a type value. Only a surrounding binding introduces a name. |
| 55 (settled) | [Can source name ω in the first profile?](core/universes.md#functions-over-finite-universe-levels) | Higher levels are inferred internally. `$ { e }` continues to require a finite `Nat`. |
| 56 (settled) | [Which recursive shapes does the first kernel admit?](core/kernel-inductives.md#checking-a-directly-recursive-declaration) | Check direct children, products with nonrecursive domains, and structural record fields. Diagnose nested and mutual recursive declarations. |
| 57 (settled) | [How does an expression request its own nominal identity?](core/syntax.md#nominal-type-expressions) | `&@{} { … }` and `#@{} { … }` abbreviate an explicit `@{}` identity. Supply the same key at different sites when their identities should agree. |
| 58 (settled) | [Which family arguments are parameters?](core/kernel-inductives.md#inferring-the-parameter-prefix) | Infer the longest leading prefix passed unchanged at every constructor result and recursive occurrence. Record the parameters and remaining indices explicitly in checked core. |
| 59 (settled) | [How does a bare constructor name resolve?](core/matches.md#referring-to-constructors) | Expressions use lexical lookup. Match patterns select the key from the scrutinee's family. Qualifying a constructor gives a value that can be bound or partially applied. |
| 60 (settled) | [Who enforces ownership across compile units?](ownership.md#ownership-at-a-compile-unit-boundary) | An upper-layer checker verifies moves and borrows at compile time. Each safe interface publishes checked usage and borrow information. |
| 61 (settled) | [What closes an owned OS handle at scope exit?](ownership.md#scope-exit-cleanup) | Normal exit arranges cleanup through the function's explicit effect handler. Moving the handle transfers the obligation. |
| 62 (settled) | [Who chooses the order of cleanups in a scope?](ownership.md#cleanup-order-and-failure) | The enclosing resource handler chooses and documents the observable order, respecting outstanding uses. |
| 63 (settled) | [How are body and cleanup failures reported?](ownership.md#cleanup-order-and-failure) | The resource API declares the policy. It receives the body outcome and the cleanup outcomes. |
| 64 (settled) | [When may a caller move one record field?](owned-fields.md#moving-one-field-of-a-record) | Independently owned fields can move separately. A whole-record obligation requires a checked splitting operation. |
| 65 (settled) | [What if branch refinement makes two defaults match?](core/lexical-defaults.md#when-a-match-arm-makes-defaults-ambiguous) | Report ambiguity at a new hole if several registrations match in the nearest matching scope. An explicit argument or an inner registration selects the value. |
| 66 (settled) | [Which whitespace separates tokens?](core/source-tokens.md#source-text-and-bare-names) | Use Unicode 17.0.0 `White_Space`. Only CR and LF terminate line comments before end of input. |
| 67 (settled) | [How does the lexer handle an initial U+FEFF?](core/source-tokens.md#source-text-and-bare-names) | Ignore one at the start of each unit, whether the resolver supplies UTF-8 bytes or decoded scalars. |
| 68 (settled) | [What can touch a numeral?](core/source-literals.md#numeral-tokens) | Use ASCII digits and lowercase radix prefixes. Allow a single underscore between valid digits. Reject an identifier suffix joined to a numeral. |
| 69 (settled) | [Can a decimal point be part of a numeral?](core/source-literals.md#numeral-tokens) | Digits on both sides of an adjacent decimal point form a fractional literal. A dot before a field name still starts a projection. |
| 70 (settled) | [How are decimals and scientific notation interpreted?](core/source-literals.md#exact-decimals-and-floating-point-rounding) | A decimal point or `e`/`E` exponent denotes an exact rational. At an expected integer type the value must be integral and fit. Binary32 and binary64 round once to nearest, ties to even, including subnormals. Report overflow if rounding would give infinity. |
| 71 (settled) | [What if several literals share an unknown type?](core/lexical-defaults.md#resolving-argument-holes) | After inference and eligible lexical defaults, use `Rat` if any spelling has a decimal point or exponent. Use `Nat` if all are whole-number spellings. |
| 72 (settled) | [How do strings and quoted names decode escapes and line endings?](core/source-literals.md#escapes-and-line-endings) | All four forms preserve raw CR and LF. Byte and C strings admit byte escapes. Text, names, and C strings admit scalar escapes. Decode once, then check the C terminator invariant. |
| 73 (settled) | [Can a wildcard open an empty text key?](compile-units.md#bringing-record-fields-into-scope) | Yes. Empty backticks name `TextSym ""`. A wildcard binds that name just as it would any other text key. |
| 74 (settled) | [What types do the string literals have?](core/source-literals.md#literal-contents) | Text, byte, and C-string literals have types `Text`, `ByteString`, and `CString` respectively, independent of length. Conversion to a length-indexed vector and obtaining a target pointer are explicit. |
| 75 (settled) | [What does a compact literal in a checked interface mean?](core/kernel-literals.md#replaying-a-payload) | The versioned profile must specify validation and expansion to an ordinary checked value. Both forms have the same typing, conversion, and elimination judgments. |
| 76 (settled) | [Can replay normalize a noncanonical rational payload?](core/kernel-literals.md#rational-examples) | Reject it. A canonical literal carries a reduced pair with positive denominator. Zero has denominator one. |
| 77 (settled) | [How does the kernel compare closed floating-point values?](core/kernel-literals.md#floating-point-conversion) | Preserve every binary32 and binary64 bit pattern. Conversion compares the format and bits, including zero signs and NaN payloads. Program equality uses an ordinary dictionary. |
| 78 (settled) | [When does a local nominal identity survive an edit?](core/symbols.md#identity-of-a-local-symbol) | Calculate the site after desugaring and normalization. Reformatting, equivalent shorthand, and an edit to an unrelated declaration preserve an unchanged site in the same logical unit. |
| 79 (settled) | [How does a recursive call supply a decrease proof?](core/well-founded-recursion.md) | The function-value shorthand binds a callback that accepts the smaller input and its proof. It expands to the ordinary checked accessibility recursor. |
| 80 (settled) | [Does the ownership layer need a second type system?](ownership.md#one-typing-judgment-with-usage-information) | Use the ordinary typed term and its conversion rules. Safe checking also accounts for moves, loans, captures, and cleanup at each relevant occurrence. |
| 81 (settled) | [What if a product over `Nat` has an unknown level?](core/universes.md#checking-a-symbolic-product-level) | Carry its level symbolically through checking and replay. Specialization simplifies it. A use at a particular level still requires conversion. |
| 82 (settled) | [May a record store a level along with a type at that level?](core/kernel-records.md#a-universe-level-stored-in-a-record) | Yes. Close the finite field level over the stored `Nat` with the same symbolic supremum used for products. Projecting the item retains its dependent type. |
| 83 (settled) | [Does the checker enumerate constructor choices to compute a universe level?](core/universes.md#a-symbolic-bound-over-a-finite-enumeration) | Keep a varying bound symbolic for a nonempty enumeration. An application or record initializer checks its dependent type at the constructor actually supplied. |
| 84 (settled) | [Must a generic caller turn a stored level into a numeral to forward it?](core/kernel-records.md#forwarding-a-stored-level) | A matching static level expression suffices. A call at a specified concrete level still needs conversion to that numeral. |
| 85 (settled) | [May a record field’s universe depend jointly on its row and column?](core/kernel-records.md#a-level-depending-on-two-stored-fields) | Close the level over its independent selectors in one symbolic bound. Their declaration order has no effect on the bound. |
| 86 (settled) | [What does a closure capture when it only moves `p.left`?](owned-fields.md#capturing-one-owned-field-in-a-closure) | Capture the independently owned field. Its sibling stays available. A whole-record obligation still requires a checked split. |
| 87 (settled) | [May an escaping closure silently acquire an owner it borrows?](owned-fields.md#returning-a-closure-that-borrows-an-owner) | The loan keeps its lifetime. Pass the owner to a checked ownership-library function to transfer it into the closure. Ordinary lambda syntax suffices. |
| 88 (settled) | [Can a freestanding kernel host the reference compiler?](compiler-library.md) | The Rust library and its C ABI must accept caller-supplied storage and return linked bytes through embedded LLVM and LLD, with no filesystem or subprocess. |
| 89 (settled) | [How does a match inspect a constructor field?](core/matches.md#matching-a-field-with-a-second-match) | Each arm names one constructor and binds its fields. Use a second explicit `^` match to inspect a field. A match has at most one arm per normalized constructor key. |
| 90 (settled) | [What type holds a chosen number of low bits?](core/numbers.md#extracting-a-chosen-number-of-bits) | At positive width `k`, extracting low bits from `Int` yields `Fin (2^k)`. Convert `Fin 256` explicitly to `U8` at eight bits. |
| 91 (settled) | [May a strong cycle retain a handle whose close is owed?](ownership.md#reference-cycles-and-an-owed-close) | Safe shared ownership requires a separate cleanup owner or checked evidence that the cycle will be broken in time to perform the promised close. |
| 92 (settled) | [Does exchanging independent record initializers change their anonymous brands?](core/symbols.md#exchanging-fields-that-introduce-nominal-types) | Preserve each brand by its resolved public field key when the initializers and their dependencies remain the same after resolution. |
| 93 (settled) | [May a lambda supply an unparenthesized argument?](core/function-expressions.md#a-lambda-as-an-argument) | Yes. Its body extends to the enclosing delimiter. Parenthesize the lambda to pass a further argument to the outer call. |
| 94 (settled) | [Can `&` name the projected field immediately before match arms?](core/matches.md#where-a-match-header-ends) | Yes. After a dot it supplies the key. At the start of an operand, `&` followed by a brace introduces a record. |
| 95 (settled) | [Which `=` starts the initializer when the annotation is a match with a lambda in its header?](core/matches.md#a-lambda-inside-the-header-of-an-annotated-definition) | The unfinished match consumes its header and arms. The lambda can have its own body, and the `=` after the complete annotation starts the initializer. |
| 96 (settled) | [Which binding does a leading doc comment describe?](core/source-tokens.md#which-binding-a-doc-comment-describes) | It describes the following named definition, including when the comment starts on the previous definition’s line. |
| 97 (settled) | [Can a later field constrain the type of an earlier initializer?](core/syntax.md#when-a-later-field-determines-an-earlier-fields-type) | Yes. Use the later call’s argument type and ordinary reduction, then emit well-scoped local bindings in written order. |
| 98 (settled) | [May `&@ x` call a function named `&@`?](core/syntax.md#nominal-markers-in-operand-and-key-positions) | Quote `&@` or `#@` to call a binding with that name. At the start of an operand the bare markers introduce nominal types. After a dot they name fields. |
| 99 (settled) | [Can callers construct and match a nominal record through its wrapper?](core/kernel-inductives.md#expansion-of-a-nominal-record) | Yes. The public `Wrap` constructor takes the structural payload. A hand-written copy of the exact family compares equal at the same brand and payload. |
| 100 (settled) | [In what order does ownership checking process `f x`?](owned-fields.md#passing-an-owned-argument-before-the-last-call) | Check the function position first, then its argument. If `saved h` moves `h`, bind the result of `tag h` before applying `saved h` to it. |
| 101 (settled) | [Which standard types have nominal identities?](compile-units.md#identity-of-standard-structs-and-enums) | Each distinct standard struct or enum, including `Bool` and dictionary types, has its own brand. Aliases preserve it. Records grouping exports stay structural. |
| 102 (settled) | [Which destructuring patterns may bind locals?](core/syntax.md#destructuring-bindings) | Select record fields by key, or bind the fields of the sole possible constructor using the ordinary match coverage rules. |
| 103 (settled) | [May a shared view keep its source private?](ownership.md#a-shared-view-with-either-of-two-sources) | Its contract may name two possible inputs. The producer justifies the source on each return, and the caller keeps both possible owners live while the view can be used. |

## Core and proof checking

### Universe-generic definitions

Decision 1 settled the status of an unapplied universe-generic function. It is a first-class value. The [universe rules](core/universes.md#functions-over-finite-universe-levels) give the level of its type, and the [compile-unit example](compile-units.md) shows a consumer calling the same imported field at two finite levels. Agda’s `Setω` provides a precedent for a sort above the finite universes. [Agda universe levels](https://agda.readthedocs.io/en/latest/language/universe-levels.html)

Decision 33 requires an [explicit lift between distinct finite levels](core/universes.md#crossing-finite-universe-levels). The first profile keeps ω and its successors internal to the checker. The [specialization example](core/universes.md#a-level-that-changes-after-specialization) checks decision 81 by specializing one symbolic level to 1 and to ω.

### Recursion and induction

Decision 2 adopts [generated recursors](core/type-system.md#structural-recursion-and-induction). The [effect interpreter](effects.md#interpretation) shows how a branch uses the recursive result for a child selected by a continuation.

Decision 79 adopts [surface shorthand for well-founded recursion](core/well-founded-recursion.md#surface-shorthand). Euclid’s algorithm passes the remainder and its strict bound to the callback. Its checked term eliminates an ordinary accessibility witness.

### Assumptions and proof replay

Decision 3 adopts [explicit premises](core/type-system.md#host-supplied-evidence). A theorem can travel through several compile units with its conditions intact. The [import example](checked-interfaces.md#importing-a-theorem) shows both discharging a premise and passing it on to another caller.

[Proof replay](core/index.md#checking-an-imported-declaration-again) requires the claim, checkable evidence, its dependencies, and the selected kernel rules. With only an executable implementation of the evidence field, the consumer can check the theorem with its premise still explicit. At `n = 0`, `Eq.Refl Nat 0` discharges the premise. At `n = 1`, the executable alone cannot produce checked evidence of `Eq Nat 0 1`. The portable encoding for exchanging this material remains open.

Decision 36 gives the versioned kernel profile authority over trusted reduction. A profile must also justify the entire signature available to closed proofs. For opaque additions to the finite function fragment, supplying checked witnesses in dependency order preserves proofs of claims in the original core. The first profile still needs its complete list of primitives, the justification for that particular list, and the equations and metatheory for its computation rules. [Trusted reduction rules](core/index.md#trusted-reduction-rules) · [Justifying an opaque declaration](core/index.md#justifying-an-opaque-declaration)

### Structural equality, dependent fields, and erasure

Decision 34 settles [record and function eta](core/type-system.md#conversion-and-proofs). Rebuilding an unknown record from its projections or expanding an unknown function into a lambda gives no automatic conversion. Literal projections and applied lambdas still reduce. Program comparisons use the caller's chosen dictionary.

The [family comparison](core/kernel-inductives.md#comparing-separately-declared-families) for separately declared singly recursive families pairs their recursive binders and compares all constructor keys, field types, and result indices. If mutual families are admitted, their declaration groups will need a corresponding rule.

The [erasure rules](compilation.md#erasure-and-storage-at-an-entry-point) require lowering to preserve every runtime use. An equality proof used only to check transport can disappear. The `default` payload of `HasDefault` must survive when the program returns it. The [argument translation](argument-erasure.md#checking-which-arguments-a-residual-function-needs) checks when a natural argument can be omitted or replaced by its known value in a pure function body. Source annotations that would require a proof or argument to be erased remain an open design choice.

### Symbols, binders, and imports

Decision 17 settles the [doc-comment delimiters](core/source-tokens.md#documentation-comments). Decision 96 specifies [attachment to a named definition](core/source-tokens.md#which-binding-a-doc-comment-describes) in a block or compile unit. Attachment to a record field, constructor, or final expression remains open.

Decision 37 specifies [text-derived symbol identity](core/symbols.md#text-derived-symbol-identity) across independently compiled units. Bare, quoted, and computed names agree on their decoded Unicode scalars. [Decision 39](core/symbols.md#other-symbol-constructors) adds local unique, numeric, and byte-array symbols. [Decision 40](core/symbols.md#identity-of-a-local-symbol) fixes the identity of a local declaration site across scope and export.

Decision 15 settles tokenization for runs of [ordinary symbol characters](core/source-tokens.md#symbolic-identifiers). The arrows `->` and `=>` each form a single token. The [symbol alphabet](core/source-tokens.md#classifying-a-symbolic-run) includes ASCII operators and the Unicode symbol categories. [Mixed runs](core/source-tokens.md#classifying-a-symbolic-run) such as `>=` and `->>` are single identifiers. The resolver uses the [bootstrap key contract](compile-units.md#bootstrapping-key-notation) for `.std.core.TextSym`. [Surface syntax](core/syntax.md) · [Wildcard bindings](compile-units.md#bringing-record-fields-into-scope)

[Decision 52](compile-units.md#requests-dependencies-and-cycles) rejects a cycle in the reachable checking dependencies. Reuse and parallel requests for the same completed logical unit do not constitute a cycle. The [snapshot contract](compilation.md#comparing-build-inputs) records the inputs needed for reproducible builds.

## Ownership and execution

### Borrows in functions and effect descriptions

Decision 4 gives a deferred action that captures a mutable borrow a [movable, reusable handle](region-borrows.md#moving-and-running-a-borrowed-action). Each run borrows the handle exclusively. The same copy restriction applies through closures, records, and generic functions.

Decision 60 requires [checked ownership information at each safe boundary](ownership.md#ownership-at-a-compile-unit-boundary). Decision 80 places this information on the ordinary typing judgment. Its source notation remains open. A generic function that puts its argument into two fields needs a copyable argument, including when called from a separately checked unit. Rust’s mutable closures and Idris 2’s usage annotations illustrate ways to express such constraints. [Rust mutable closures](https://doc.rust-lang.org/std/ops/trait.FnMut.html) · [Idris 2 multiplicities](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)

**Rust cross-check.** The Rust type checker accepted two successive calls to a moved closure that increments a byte. It also accepted copying a closure that shares a read borrow. A generic helper requiring `Copy` rejected a tuple containing the mutable closure (`E0277`), using the original binding after moving it failed (`E0382`), and keeping two futures that mutably borrow the same closure failed (`E0499`). Dropping the backing vector while a closure could still read it failed (`E0505`).

### Range evidence, release, and pending work

A [checked runtime split](machine-and-memory.md#checked-ranges-and-disjoint-subregions) establishes disjointness for adjacent ranges, including at the endpoints. For two arbitrary byte ranges in one live grant, an [ordinary proof record](region-borrows.md#passing-a-proof-for-two-exclusive-loans) carries containment and disjointness across compile units. The caller checks current access at the point of use.

The [pending-operation rules](region-borrows.md#when-a-pending-operation-releases-a-borrow) distinguish dropping an unstarted description from abandoning a pending device transfer. Decision 61 arranges [normal scope-exit cleanup](ownership.md#scope-exit-cleanup) for owned handles through an explicit handler. Decisions 62 and 63 give the handler responsibility for [cleanup order](ownership.md#cleanup-order-and-failure) and the resource API responsibility for reporting failures. Decision 91 requires a [separate cleanup owner or a checked teardown](ownership.md#reference-cycles-and-an-owed-close) when reference-counted ownership can form a cycle around an owed handle. Abort-time reclamation remains open.

### Effect interfaces and optimization

`Free Op A` in the [effect draft](effects.md#the-free-construction) returns a type in `$ { 1 }` for `A : $ { 0 }`. The `Monad` example expects a constructor from `$ { 0 }` to `$ { 0 }`. The [two-universe sequencing interface](effects.md#sequencing-across-two-universes) supplies both operations for this encoding. A library can still choose smaller operation codes or direct capability records. A separate question is whether to track the complete set of effects in function types. One option keeps the capabilities as the complete interface. Another lets the type carry a row, a collection of allowed effects. This makes effect combinations visible to callers at the cost of rules for row equality and composition. Koka gives a worked example of row-typed effects. [Sigmal typeclasses](typeclasses.md) · [Koka effect types](https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types-2/)

The [dictionary rules](typeclasses.md#laws-and-optimization) require optimizations to preserve the implementation chosen by the caller. The two `Monad Option` dictionaries in that chapter disagree on a closed call. Neither the carrier nor the dictionary type licenses a rewrite by a monad law. Which specialization information an implementation publishes remains open. Its [checked interface](checked-interfaces.md#checking-a-separately-supplied-value) must preserve the same judgments across units.

### Failure and scoped control flow

Propagation currently uses an exhaustive match. Any proposed shorthand must expand to it and preserve explicit error conversion. Rust’s `?` can convert a `Result` error with `From`. In Sigmal the example supplies that conversion as an ordinary function. The open question is whether a shorter spelling helps when a match is inside a nested effect continuation. In the read-and-store example, a read error skips the store and still reaches the audit. A proposal using `?` would also need to explain how the parser distinguishes it from an ordinary symbolic name. [Where propagation stops](errors.md#where-propagation-stops) · [Symbolic identifiers](core/source-tokens.md#symbolic-identifiers) · [Rust propagation semantics](https://doc.rust-lang.org/reference/expressions/operator-expr.html#the-try-propagation-expression)

**Abort at a foreign boundary.** A target with a nonreturning abort handler delivers no ordinary result on that path. A recoverable failure can cross a foreign boundary through an explicitly represented return value. The [boundary contract](errors.md#executing-an-abort-at-a-boundary) gives the two outcomes for a read followed by a continuation. Cross-language unwinding still requires a target-specific calling convention and cleanup policy.

### Executing a repeating effect

The [server execution model](effects.md#a-reference-execution-for-a-repeating-handler) specifies steps and traces for success, waiting, recoverable error, and abort. Which targets should supply this capability and whether a general loop interface should also be standardized remain open.

## Targets, artifacts, and verification

### Memory at entry and observable machine operations

Decision 9 requires an [explicit memory contract for each entry point](machine-and-memory.md#memory-at-entry). A native check called one reader with two different buffers. A bare Wasm check ran the same reader in two instances with distinct linear memories. Reading the first byte in the order A, B, A returned `17`, `42`, `17` in both checks. Two instances bound to the same imported memory both observed an update to `91`, while the instance bound to the other memory still read `42`. The syntax for declaring an entry contract and the bindings for particular startup interfaces remain open. For example, UEFI supplies an image handle and a system table at entry. [WebAssembly module instances](https://webassembly.github.io/spec/core/exec/runtime.html#module-instances) · [UEFI image entry point](https://uefi.org/sites/default/files/resources/UEFI_Spec_Final_2.11.pdf#page=171)

Decision 10 leaves invalid [raw memory accesses](machine-and-memory.md#raw-memory-access) to the target contract. Native C and bare Wasm checks modeled a 16-byte region with `42` in its last byte. Each returned `42` at offset 15 and took the bounds-error branch at offset 16. A counter confirmed that the second call issued no load. In the Wasm check, region offset 16 was the first address past linear memory. A direct raw byte load at that address trapped.

The [LLVM lowering rules](compilation.md#lowering-selected-arithmetic-and-memory-operations) spell out the observations for RAM and consuming device reads. Overlapping RAM views see the completed store of 42. Two consuming reads in sequence each take a byte, even if the first result is unused. Volatile alone supplies no interthread synchronization. [LLVM volatile memory accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses)

A shared counter gives each completed atomic increment the previous value of that word. A separate example has one publisher and one reader. The publisher writes the payload once. If the reader sees zero in the flag, it returns `NotReady`. If its acquire load observes the publisher’s release store, it can read the payload. Reusing the slot would require a contract that accounts for reads still in progress. [Atomic counter](machine-and-memory.md#sharing-an-atomic-counter) · [One-use publisher](machine-and-memory.md#publishing-one-word-to-another-caller)

### Foreign calls and layout

Decision 5 adopts a [build-supplied export description](ffi.md#selecting-a-foreign-export) for explicitly represented scalars and borrowed buffers. The [logical binding description](ffi.md#logical-binding-description) gives the fields and three instances. Its serialization remains open.

The [checksum example](ffi.md#exporting-a-checksum) was exercised with a Rust implementation compiled for a native C caller and a bare wasm32 caller. Both returned `314` for all three bytes, `297` for the last two, and `0` for empty input. The native caller passed a null pointer for the empty input. The Wasm caller passed the end offset of the exported memory. These runs checked the calling conventions independently of a Sigmal compiler.

Decision 6 requires an [explicit target layout](ffi.md#foreign-record-layout) for a record exposed directly. The [tagged-value example](ffi.md#encoding-constructor-values-at-a-foreign-boundary) fixes the bytes and validation for one adapter. General layout-description syntax and target-specific by-value mappings for inductives remain open. [Rust type layout](https://doc.rust-lang.org/reference/type-layout.html)

A native C caller passed and received the example header by value through a Rust function using the x86-64 System V C ABI. Both sides checked the size, alignment, and offsets. Reversing the C fields still passed the size and alignment checks and failed both offset checks.

Separate C and Rust builds also called `bump` and `capture` in both directions on the x86-64 System V LP64 target. Each caller checked the returned fields. The Rust/LLVM object for `capture` read `Sample` from the stack, took `scale` in `xmm0`, and returned the caller's result address in `rax`. [By-value calling example](ffi-layout.md#passing-records-by-value-on-x86-64-system-v)

Decision 7 fixes the [record layout within a published ABI version](ffi.md#published-abi-versions). A native test linked the same compiled C caller against the original Rust implementation and then against a version 1 adapter over version 2. Both returned the expected field values. With only the version 2 symbol present, the old caller failed to link. A version 2 caller worked with either build that exported its symbol.

Decision 8 puts an optional version requirement in the [foreign import description](ffi.md#binding-a-foreign-import). An existing C ABI symbol needs only the usual declaration on the caller’s side. A native check called the unversioned `checksum` from C into Rust and from Rust into C. Both callers got `314` for bytes `17, 42, 255` and `0` for an empty input. In the distinct-symbol versioning example, a caller requesting `checksum_v1` failed to link against a library exporting only `checksum`. Per-target version bindings and the spelling of the import description remain open.

### Bare WebAssembly and reproducibility

Decision 11 selects LLVM and LLD for bare WebAssembly. LLVM emitted a wasm32 object from a freestanding Rust implementation of `checksum`. LLD linked it with `--no-entry`. The module exported only `checksum` and `memory`, defined one 65,536-byte page with a one-page maximum, and had no imports or start function. [Bare WebAssembly](compilation.md#bare-webassembly)

Decision 12 adopts [reproducible mode for bare Wasm](compilation.md#reproducible-builds). A toolchain check retrieved the same two Rust source units first from files and then from PostgreSQL rows. Each build ran in its own working directory with the same compiler, LLVM backend, LLD linker, and options. The complete modules compared byte for byte, including the `name`, `producers`, and `target_features` custom sections. The `checksum` export returned `314` for the three test bytes.

Decision 13 covers the [native linker’s output](compilation.md#native-linker-output), starting with x86-64 ELF shared libraries. A Rust checksum was compiled through LLVM and linked with LLD in two different directories using the same logical source path. The complete `.so` files compared byte for byte with debug information and a build ID present. The same C caller loaded each library and got `314` for all three bytes, `297` for the last two, and `0` for empty input.

The book’s C caller and WebAssembly test script also ran against the same Rust implementation built in two independent directories. Both callers got `314` for the bytes `17, 42, 255` and `297` for the last two. The empty calls returned `0` with `(NULL, 0)` in C and `(65536, 0)` in Wasm. ELF inspection found only `checksum` as a public function, with no unresolved symbols or `DT_NEEDED` entries. Comparing the two builds of each target gave byte-identical shared libraries and byte-identical Wasm modules. [C caller](compilation.md#calling-the-native-checksum) · [Wasm caller](compilation.md#a-memory-contract-for-the-checksum-fixture)

The [unsigned EFI child](compilation.md#an-explicit-timestamp-in-a-firmware-image) reproduced with a pinned timestamp. Changing that input changed the header while preserving the observed behavior in firmware. Which native artifact should gain a reproducibility guarantee next? A package or signed image would need its own inputs and a comparison of the final bytes. [Reproducible Builds definition](https://reproducible-builds.org/docs/definition/)

### What should be verified first?

The [closed identity unit](../examples/closed-identity.sigmal) gives a Rust implementer a small replay test. Derive the signatures of `Zero`, `Next`, and `Refl` from the resolved declarations of `Unary` and `Same`. The unit returns a reflexivity witness. Accept its claim that applying the transparent identity to `Unary.Zero` yields `Unary.Zero`. Keep the witness and change only the claim’s final endpoint to `Unary.Next Unary.Zero`. Replay must reject that claim. If the client sees only an opaque identity, the original claim also fails. If replay needs a transparent definition whose body is missing, report the unavailable dependency. The Agda fixture checks the transparent and opaque cases on resolved terms. Running the source through a Sigmal frontend and replaying its output in an independent checker remains to be done. [Replay judgments](core/kernel.md#replaying-a-closed-identity-proof) · [Agda replay fixture](../examples/ClosedIdentityReplay.agda)

The finite dependent function and local-definition fragment has a preservation proof and a checker for raw input. When a bounded check finishes, its verdict persists at every larger allowance. Exhausting an allowance leaves the check unfinished. For each raw input, including an ill-typed one, some finite allowance suffices if well-typed terms in the target calculus are β-normalizing. The combined kernel still needs a proof of preservation and termination covering dependent records, inductive elimination, and inferred higher levels together. [Bounded checking](core/kernel.md#when-a-finite-allowance-settles-the-whole-check) · [Termination premise](core/finite-normalization.md#typing-the-translation) · [Kernel gaps](implementation-gaps.md#k1-a-checkable-core)

The [two-byte option fixture](option-wire.md) connects a source-level proof to native and Wasm caller tests. The Agda value model proves the round trip and uniqueness of accepted encodings. Both target callers passed against a Rust implementation. Replaying the Sigmal producer through two resolver backends and running those callers against Sigmal-generated artifacts remain end-to-end tests for the reference compiler.

MetaRocq studies checking and erasure. CompCert specifies compiler correctness in terms of observable source and target behavior. [MetaRocq](https://metarocq.github.io/coqcoqcorrect) · [CompCert’s verification scope](https://compcert.org/man/manual001.html)
