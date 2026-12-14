# Pure core

Sigmal bases its core on the Calculus of Inductive Constructions (CIC) and aims to keep its typing and evaluation rules minimal. Terms include types, functions, proofs, and data. The same calculus defines their types and how they evaluate. The core can serve as a foundation for a future proof assistant. Tactics and proof automation are outside the current specification.

## What the kernel checks

A compile unit can return a type, a proof, or an ordinary data value. In each case the consumer checks a result term at its claimed type against the declarations it uses. The table collects the term forms used by the book’s kernel rules. The notation describes checked structure. A binary encoding can use different tags or binder numbers. [Checking a separately supplied value](../checked-interfaces.md#checking-a-separately-supplied-value)

| Term forms | What the checker needs |
| --- | --- |
| Bound variable `x`, declaration reference `c` | Resolve the binder in its context or the declaration in the checked dependencies. Unfold a transparent definition when conversion needs its body. [Function kernel](kernel.md#checking-rules) |
| Universe `(U i)` | In the finite grammar `i` is a natural number. Under a static binder the level can retain a checked expression. A product can also have an inferred higher or symbolic level. [Universes](universes.md#checking-a-symbolic-product-level) |
| `Pi`, `lam`, `app`, `let` | Check function types, annotated lambdas, applications, and nonrecursive local definitions with their indicated binder scopes. [Terms and scope](kernel.md) |
| `RecT`, `rec`, `get` | Check a record type with field binders, a value with a record type annotation and keyed entries, or a projection with a resolved key. [Record rules](kernel-records.md#terms-and-scope) |
| `ctor`, `elim` | A constructor reference selects a checked family and constructor key. Its eliminator carries the family, motive level, parameters, motive, keyed branches, indices, and scrutinee. The family declaration determines how to check each branch. [Constructor and eliminator rules](kernel-inductives.md#core-forms) |
| `(localSym s)` | Resolve the site reference to its stable introduction in the producing unit. [Local symbol identity](symbols.md#identity-of-a-local-symbol) |

A family declaration supplies its parameter and index telescopes, result universe, and constructors. A reference to its type constructor can appear in a term and take ordinary arguments. Nominal types expand to families applied to a brand. Typeclass implementations elaborate to ordinary record values, and well-founded recursion expands to a checked library call. A profile may also accept a compact literal when it can validate it and recover the same ordinary value. [Family declarations](kernel-inductives.md#checking-a-directly-recursive-declaration) · [Nominal expansion](kernel-inductives.md#nominal-type-expressions) · [Recursion shorthand](well-founded-recursion.md#surface-shorthand) · [Literal replay](kernel-literals.md#replaying-a-payload)

## Evaluation

Sigmal is total. Evaluation of every well-typed Sigmal term terminates. Pure evaluation admits no infinite loops or unrestricted recursion. A general fixed-point combinator such as the Y combinator is neither provided nor definable. Structural recursion follows the [recursor generated for the inductive type](type-system.md#structural-recursion-and-induction). For example, a list constructor exposes its tail as a child, so a function processing the list can recurse on that tail. The [finite function fragment](finite-normalization.md) has a termination argument for dependent functions and local definitions.

Evaluation is pure and gives the same value for the same inputs. An infinite loop requires an [explicit effect system](../effects.md#unbounded-repetition). A term can construct a description of repeated work in finitely many steps. Executing that description on the target can repeat the work indefinitely.

The type checker uses definitional equality to compare terms by reduction and structure. A claim that needs reasoning beyond this comparison requires an explicit witness. For example, a program can use a proof of equality to transport a value from one type to another.

The [kernel rules for functions and local definitions](kernel.md) show how the checker types an elaborated term and substitutes an argument into a dependent result type. For ordinary functions and natural-number recursion, the [closed evaluation proof](kernel-inductives.md#evaluating-closed-natural-number-programs) derives a unique numeral for each closed natural-number program.

### Why pure code has no general fixed-point operator

A general fixed-point operator would take any type `A` and any function `step : A -> A` and return a value `x : A` equal to `step x` in the identity family `Eq A x (step x)`. Consider just the proposed type at level zero. This unit checks and returns a function.

```sigmal
Fix = \ (A : $ { 0 }) -> (A -> A) -> A;
choose = \ (fix : Fix) (A : $ { 0 }) -> A =
    fix A (\ (x : A) -> A = x);
choose
```

`Fix` itself lives in `$ { 1 }`. The caller owes `choose` an implementation of `Fix`. Supplying one would let `choose` return a value of *any* small type, including the empty type. Apply a proposed operator to a fresh type `X` and the identity on `X`. The result would have type `X` in a context containing only the type variable. There is no such normal form. This argument works at each fixed finite level and uses only the operator’s type.

The [proof with dependent records](kernel-records.md#why-records-cannot-supply-a-value-of-every-type) uses [strong normalization](record-normalization.md) to rule out a closed implementation of `Fix` in the finite fragment, even after adding [opaque declarations with checked witnesses](#justifying-an-opaque-declaration). A [separate proof for functions](finite-normalization.md#why-no-closed-function-can-return-an-inhabitant-of-every-small-type) uses [target normalization](finite-normalization.md#why-the-target-terminates) and accounts for each unfolding of a local variable.

At one inhabited type the equation itself matters. A function of type `(Bool -> Bool) -> Bool` can always return `Bool.False`. But if `step` swaps `Bool.True` and `Bool.False`, case analysis on the returned Boolean would require an identity between distinct constructors in both branches. Using a dictionary result as that identity requires a proof that a successful comparison implies identity. [Constructor disjointness](indexed-elimination.md#equality-and-empty-elimination) · [Comparison evidence](../typeclasses.md#using-a-comparison-result-as-evidence)

A recursive pure computation can call itself on a smaller input by passing a decrease proof. An HTTP server can accept indefinitely because its effect handler starts the next accept after each completed connection. [Well-founded recursion](well-founded-recursion.md) · [Repeating handlers](../effects.md#unbounded-repetition)

## Compile-time normalization

A projection key can be any const-normalizable expression of type `Sym`. The level expression in `$ { e }` can be any const-normalizable `Nat`. The checker can also [infer level ω](universes.md#functions-over-finite-universe-levels) for a function type that ranges over all finite levels. A generic definition may use parameters in either expression. A concrete projection requires the key of an actual field. A generic call can forward a checked static level expression wherever its types match by conversion. A use requiring a specific finite level must establish that level. For example, a definition may use `$ { n }` with a parameter `n : Nat`. An argument that normalizes to `2` gives `$ { 2 }`. The checker cannot execute a device operation to obtain that numeral. A [reply bound in a continuation](../effects.md#using-a-reply-as-a-universe-level) follows the same rule as any other parameter. [Forwarding a stored level](kernel-records.md#forwarding-a-stored-level)

```sigmal
settings = &{ level = 1; };
key = .std.core.TextSym "level";
$ { settings.@{ key } }
```

The projection uses the symbol bound to `key`, so it selects `settings.level`. That field contains `1`, making the final expression definitionally equal to `$ { 1 }`. Compile-time normalization can evaluate pure descriptions of operations without invoking their device or OS handlers.

A symbolic product level can retain a dependency that becomes concrete after import or specialization. [Universe bounds](universes.md#checking-a-symbolic-product-level) · [Symbols and static keys](symbols.md#symbols-and-static-keys) · [Surface syntax](syntax.md)

## Generic projection keys

A function over `k : Sym` must justify every projection at its declared input type. For example, suppose `r` has type `&{ size : Nat; }`. A body that selects `r.@{ k }` cannot by itself implement `Sym -> Nat`. Calling it later with the key for `size` would leave the same function ill-typed for other symbols.

A signature can restrict its domain with evidence. In this example, `Eq`, `Nat`, and `Sym` refer to checked definitions in scope. The pattern `Refl` comes from the `Eq` family. The match makes the evidence explicit to the checker.

```sigmal
sizeKey = .std.core.TextSym "size";
readSize = \ (r : &{ size : Nat; }) (k : Sym)
             (p : Eq Sym sizeKey k) -> Nat
           = ^ p { Refl => r.@{ k }; };
readSize (&{ size = 3; }) sizeKey (Eq.Refl Sym sizeKey)
```

In the `Refl` branch, the constructor index refines `k` to `sizeKey`. The branch elaborates to the ordinary projection of `size`, whose type is `Nat`. The core elimination on `p` has constant motive `λ k p. Nat` and branch `(get r size)`. Thus the call returns `3`. Passing a distinct concrete key with the same proof fails when checking the proof argument. Removing the match and projecting at the unknown `k` also fails. Having a proof in scope alone does not rewrite a key. [Equality elimination](indexed-elimination.md#equality-and-empty-elimination)

A caller can pass the partially applied function to another unit. Its type still requires the remaining key and evidence, or just the evidence if the key has already been supplied. A Boolean returned by a [comparison dictionary](../typeclasses.md#equality-dictionaries) supplies no index refinement. A [dictionary with a soundness proof](../typeclasses.md#using-a-comparison-result-as-evidence) can turn its own successful comparison into the evidence that `readSize` accepts. At every projection that reaches the kernel in this example, the refined key normalizes to a concrete symbol. After resolution the kernel can normalize the supplied Sigmal definition. It cannot perform device accesses or call executable-only host code to compute a key.

A [key passed as a type parameter](kernel-records.md#keeping-an-unknown-key-in-a-type) can distinguish a size from a count even when both store natural numbers. When keys and entries come from runtime data, a [search through a list](../collections.md#searching-a-list-by-a-symbol-value) can return `Option (P k)` for an arbitrary supplied key `k`. The search needs only ordinary record fields, structural recursion, and a comparison that gives evidence on a hit.

### Selecting a field whose type depends on the record

Suppose a packet has a count and an item. The count always has type `Nat`. The packet carries its item type in another field, `A`. A caller can pass a selector indexed by both the key and the type it wants back. The following unit uses the standard `Sym`, `Nat`, and `Bool` bindings. [Field selection unit](../../examples/field-selection.sigmal)

```sigmal
{{#include ../../examples/field-selection.sigmal}}
```

The parameter `A` stays fixed in both constructors of `Select`. The key and result type are indices. At a packet `p`, the motive takes `k`, `T`, and a selector at those indices and returns `T`. Its values are small types, so the recursor uses motive level zero even though `Select A k T` was declared in `$ { 1 }`. [Checking a match result](type-system.md#checking-a-match-result)

| Constructor at parameter `p.A` | Indices in this branch | Checked branch term |
| --- | --- | --- |
| `Count` | `countKey`, `Nat` | `p.count : Nat` |
| `Item` | `itemKey`, `p.A` | `p.item : p.A` |

At an unknown selector the match stays neutral and its result has type `T`. The elaborator checks each arm after substituting that constructor’s indices. The two occurrences of `p.@{ k }` therefore elaborate to different projections. Removing the match would leave the projection key unknown. At `flag`, passing `Select.Item Bool` while requesting `Nat` fails because the constructor gives `Bool` as its result index. Passing `Select.Item Nat` at `countKey` also fails, even for `numbers` where the two field types agree. The [Agda fixture](../../examples/FieldSelection.agda) checks both branch equations for an arbitrary packet. It also shows that neither constructor supplies a selector for `.std.core.NatSym 0`.

A caller can also forward a request from another unit. Given `q : Request p.A`, projecting `q.which` supplies exactly `Select p.A q.k q.T`. The call in `run` therefore returns `q.T` even when `q` is a variable. Reading `q.k` uses the known field named `k`. Projecting `p.@{ q.k }` directly would leave the key neutral. Matching on `q.which` is what justifies each concrete projection.

The unit returns `count = 3`, `item = 17`, and `enabled = Bool.True`. In the first two calls the packet and the return type agree, yet the fields hold different values. A backend can specialize the calls or retain enough information to select the field. The return type alone cannot determine which value to load. A library can construct the selector from a supplied key. [Argument erasure](../argument-erasure.md) · [Looking up a packet field](../typeclasses.md#looking-up-one-of-two-fields-by-a-supplied-key)

## Host implementations and definitional equality

A function supplied only by the host is opaque to the type checker by default. The checker can use the function’s declared type to check a call. Using the result as [evidence for a theorem](type-system.md#host-supplied-evidence) requires a separate justification. To reduce that call during normalization, it needs a Sigmal definition or a pure, total reduction rule supplied by the selected kernel profile. Providing executable host code does not add a reduction rule.

For example, `identity (inc 1) ($ { 1 }) ($ { 0 })` requires `inc 1` to convert to `2`, since `$ { 1 } : $ { 2 }`. A transparent Sigmal definition of `inc` as natural-number successor supplies that reduction. With only an opaque signature `inc : Nat -> Nat` and an executable host implementation, the call fails. Knowing the result type of `inc` supplies no equation for `inc 1`. A generic caller forwarding the same checked static level on both sides of a comparison needs no such equation. [Forwarding a stored level](kernel-records.md#forwarding-a-stored-level) · [Numeral normal forms](kernel-inductives.md#when-a-natural-number-normal-form-is-a-numeral)

To implement a checked pure operation at runtime, a host replacement must produce a value permitted by the checked operation for every supported input and preserve its observable behavior under the entry's resource contract. For example, a host optimization for exact `Nat` successor cannot use a wrapping machine increment for all inputs. Returning a truncated number after overflow would invalidate callers that used the checked definition. A routine whose answer depends on an unpassed clock or mutable global needs an explicit effect interface. A replacement callable by the backend does not make its machine code available to kernel conversion.

Allocation and device access remain explicit effects. The checker can normalize a description of a read without executing the read or using its runtime result in a proof.

## Trusted reduction rules

The checker runs under a versioned kernel profile. The profile identifies its primitive declarations and fixes their typing and reduction rules. Only a change of profile can add or replace a trusted rule. A compile unit can define a reducible Sigmal function using the rules already present. A resolver, FFI description, host executable, or comparison dictionary has no authority to install a rule.

Before replay, identify the exact rules required by the input and check that the selected profile supplies them. If a required rule is unknown or different, report an unsupported or mismatched profile. A consumer may separately recheck the original declarations under a different profile. Success under one profile alone establishes no judgment under another.

A profile author must establish that its primitive reductions preserve typing and termination and that overlapping reductions agree up to conversion. For example, two rules for the same closed text constructor call that yield distinct symbol values cannot belong to a valid profile. Replacing a checked operation with faster executable code must preserve its behavior. Such a replacement adds no rule available to normalization. A read of a clock whose value changes between calls belongs in an effect interface.

### Justifying an opaque declaration

A profile author must justify every primitive available to closed proofs, even one with no reduction rules. Suppose a proposed primitive `choose` takes any type `A : $ { 0 }` and returns a value of `A`. Its type is well formed. Applying it to the ordinary zero-constructor family `Empty` would give a closed inhabitant of `Empty`. Empty elimination would then prove any small claim, including `Eq Nat 0 1`. As an explicit function parameter, `choose` is a legitimate premise. Every use of that parameter still depends on the caller supplying it. [Empty elimination](indexed-elimination.md#equality-and-empty-elimination) The [finite function fragment](finite-normalization.md#why-no-closed-function-can-return-an-inhabitant-of-every-small-type) rules out a closed `choose` using its normal forms.

One way to justify opaque declarations is to give each a checked term in the original core. Check the terms in dependency order. For a signature containing `T : $ { 0 }` followed by `x : T`, choosing `Nat` for `T` requires a witness of type `Nat` for `x`. The new declarations cannot serve as their own witnesses. Substituting all the witnesses into a proof gives an original-core proof at the substituted type. If the claim mentions only the original declarations, its type stays the same. The [function proof](../../examples/ProfileAssumptions.agda) and the [record proof](kernel-records.md#what-opaque-parameters-change) use the same [witness rule](../../examples/RawWitnesses.agda). Both allow a finite sequence of opaque parameters over a context with local definitions.

The justification must cover the whole signature. Suppose it also declares `refute : T -> Empty`. The pair `T, x` has an interpretation with `T = Unit`. The pair `T, refute` has one with `T = Empty` and `refute` the identity. Taking both pairs as evidence for one profile would admit `refute x : Empty`.

A witness can justify a declaration without making the witness available to conversion. For example, a profile could justify an opaque `idNat : Nat -> Nat` with the ordinary identity function. In the absence of a reduction rule, `idNat 0` is a closed normal form of type `Nat` and cannot supply the numeral for a concrete universe level. Publishing the checked identity as a transparent definition lets the same application reduce to zero. [Numeral normal forms](kernel-inductives.md#when-a-natural-number-normal-form-is-a-numeral)

For a profile with new computation rules, an interpretation by substitution must also carry each new conversion to a conversion of the interpreted terms. A propositional equality between their results alone cannot justify that step. New eliminators and rules that inspect primitive heads need their own justification. A sound model of all the rules in which `Empty` has no elements establishes consistency relative to that model. Conservativity requires a further argument about proofs of claims in the original core. A promise that evaluation always reaches a constructor requires a computation argument. The profile author supplies these justifications. An interface consumer replays proofs under the selected profile.

### Comparing opaque primitive declarations

After checking the profile and applying its reduction rules, a primitive reference can remain opaque. Compare such references by the declaration each one identifies in the selected profile. For an applied primitive, compare its arguments as well, including level arguments. A checked interface must carry enough information to recover that declaration. A checker can assign its own table indices after resolution. Exchanging a numerical index requires an agreed mapping to the declarations in that profile. Resolver aliases can lead to the same declaration. Source names, matching ABI layouts, and identical host implementations cannot establish that two declarations are the same.

For example, suppose a test profile supplies two opaque types, `First` and `Second`, both in `$ { 0 }`, with no rule connecting them. A resolver exposes `First` under two keys. A value of that type checks through either alias. Passing it where `Second` is required fails conversion, even if both types use the same machine word. An imported claim that one entry has a different type must fail replay against the profile. This example adds no primitives to the first profile.

Comparing two stuck applications of `F : Nat -> $ { 0 }` uses the same head and argument rule. It supplies no theorem that every function of this type is injective. For instance, a checked function that always returns `Nat` gives convertible results at zero and one while the inputs remain distinct. [Conversion and proofs](type-system.md#conversion-and-proofs)

### The primitive signature of the first profile

The first profile trusts no opaque constant and adds no reduction rule for a primitive. A [compact literal](../checked-interfaces.md#a-portable-proof-package) can represent a `Nat`, a signed integer, a rational, a fixed-width word of either signedness, a `Text`, a `ByteString`, a `CString`, or a floating-point value. A closed proof may use all eight kinds of values as well as `Bool`, `Unit`, and equality. The checker replays each carrier’s ordinary family or record declaration as the [literal rules](kernel-literals.md#replaying-a-payload) require.

A library can define floating-point arithmetic in Sigmal using the [bits of the value](kernel-literals.md#floating-point-conversion). For example, [`abs32`](numbers.md#implementing-math-in-sigmal) clears the sign bit. With transparent definitions of the bit conversions and mask operation, the checker can evaluate `abs32` at negative zero (`80000000`) and get positive zero (`00000000`). A target instruction can replace `abs32` only if the result bits agree for every input. For example, the NaN `FF800007` must give `7F800007`. The instruction supplies no equation for proof replay.

The Agda fixtures use `--safe` and make their assumptions explicit. For example, the [natural-number check](kernel.md#recognizing-an-imported-natural-number-type) works in a context with a symbol carrier and compares references to resolved sites. The [package check](../checked-interfaces.md#comparing-the-reader-with-the-literal-fixtures) compares selected literal payloads with ordinary expansions. An implementation may speed up an existing reduction if the answer agrees with its checked definition. A new reduction rule would require a different profile.

The first profile still needs a complete set of declarations and a way to check their dependencies from the empty context. A nominal family takes a brand of type `Sym`. Defining `Sym` in terms of that same branded `Nat` would make each declaration depend on the other. The [numeric key adapter](symbols.md#checking-the-conversion-from-nat-to-a-numeric-key) breaks that cycle. It counts the successors of a public `Nat` using a private count type that the checker has already accepted.

A [first pair of declarations](symbols.md#checking-the-first-constructor-names) uses closed text keys before the checker has a definition of `TextSym : Text -> Sym`. The example proves agreement with the model on every sequence of scalar numbers. A [third declaration](symbols.md#checking-a-symbol-family-before-linking) takes the text, byte and site types as parameters. A [concrete application](symbols.md#keeping-invalid-payloads-out-of-keys) gives the text and byte payloads bounded elements while the site type remains abstract. With one variable per verified site, [conversion of generated keys](symbols.md#comparing-all-four-kinds-of-keys) agrees with comparing the tags and payloads for all four cases. The earlier private count type supplies [witnesses for these site parameters](symbols.md#witnesses-for-the-site-parameters) without exposing their numbering to clients.

The [bootstrap keys](../compile-units.md#bootstrapping-key-notation) locate `TextSym`. The [adapter check](symbols.md#from-branded-text-to-a-key) verifies the function at `Text -> Sym` given the checked dependencies and a resolved brand. The [list proof](symbols.md#encoding-a-list-of-scalars) relates its result on literals to the bootstrap reader. Treating `Sym` as a trusted opaque constant would violate this profile.

## Checking an imported declaration again

A checker replaying a proof needs the claim, the core term offered as evidence, and the declarations on which either depends. For each reference, it must be able to recover the checked type and the definitions or trusted reduction rules that conversion uses. The input also identifies the kernel rules used for checking. The resolver can supply these inputs separately or as one package. Their logical contents determine the judgment.

1. Check referenced declarations and their dependencies under the same kernel rules. A previously checked result can be reused if its rules and dependency inputs still agree. A missing dependency leaves replay incomplete.
2. Form the premise context from the explicit parameters, including parameters of function type and dependent record fields. An executable-only declaration supplies no closed logical evidence. A host may provide a checked Sigmal definition and use an executable implementation of it when running compiled code.
3. Check the claimed type and check the core evidence against it in that context. To use it at a caller-supplied type, check conversion after interpreting the producer’s references in the caller’s context. A closed exported theorem has no remaining free premises. A conditional theorem abstracts over its premises, so its function type records what an application must supply. [Checking the requested theorem](../checked-interfaces.md#checking-the-theorem-the-caller-asked-for)

For example, assume a host supplies only executable code for `bad : Unit -> Eq Nat 0 1`. From a variable `h` of that type and `unit : Unit`, the checker can derive `h unit : Eq Nat 0 1`. Abstracting over `h` gives a valid conditional theorem. Replacing `h` with a reference to the executable supplies no evidence that the theorem can be used unconditionally. The same rule applies if `h` is obtained from a record returned by another unit. It applies whenever a term is used as evidence, including when the type in question is given through a transparent alias.

For a separate-compilation check, let a producer define a transparent `n : Nat = 0;` and return `Eq.Refl Nat 0` at `Eq Nat n 0`. Replay succeeds with the original definition. If the dependency instead defines `n : Nat = 1;`, the old term fails at the new type even though the dependency's name and machine type agree. A consumer may replay against the original pinned inputs or recheck using the changed inputs. A cache keyed only by the external name would give the wrong answer.

A [closed literal in an interface](kernel-literals.md) must have the same checked meaning as its ordinary expansion. The profile must identify the declarations and any primitive rules that expansion requires. Version 1 of the [proof package](../checked-interfaces.md#a-compact-literal-in-a-package) encodes all eight carriers in form 19. The [fixture](../checked-interfaces.md#comparing-the-reader-with-the-literal-fixtures) validates their payloads. Replaying a proof that uses one still requires the checked declarations.
