# Checking values across compile units

A consumer can import a function, a type, or a proof. Consider a unit that returns a function constructing values of a local type. To check a call, the consumer needs the constructor’s type and the identity of the returned type, even though the producer’s local names are out of scope. The same requirement applies when the [resolver](compile-units.md#resolver) supplies a checked interface.

## Returning a locally defined type

A unit can return a type defined inside a block, including one whose constructors mention an outer argument. The local binding leaves scope at the closing brace. The returned value still carries the checked family and the arguments captured by its definition.

```sigmal
makeBox = \ (A : $ { 0 }) -> $ { 0 } = {
    Local = #@{} { Wrap : A -> Local; };
    Local
};
makeBox
```

Suppose the resolver supplies this unit as `.boxes`. A consumer can use the returned family without the producer's local name.

```sigmal
Small = .boxes Nat;
Flag = .boxes Bool;
box : Small = Small.Wrap 7;
^ box { Wrap n => n; }
```

The result is `7 : Nat`. Both calls to `.boxes` reach the same anonymous brand site. The constructor in `Small` takes a `Nat`; the one in `Flag` takes a `Bool`. Checking `b : Flag = box;` therefore fails. Calling `.boxes Nat` again yields the same type as `Small`.

To close a result, substitute transparent local bindings into its type where needed and retain a checked declaration for each local family the result still references. Abstract the free enclosing variables required by that declaration or its interface, together with the variables needed by their types, in dependency order. Apply the captured arguments to the declaration and to its constructor and eliminator references. Here `Small.Wrap` already carries the brand and `A = Nat`, so its only source argument is the payload. The consumer needs the resulting declarations and dependencies for [separate checking](#checking-a-separately-supplied-value). It needs no access to the producer's lexical scope. Any runtime borrow captured by a returned value still has to satisfy its [ownership contract](ownership.md#ownership-at-a-compile-unit-boundary).

The Rust prototype closes a local family before specializing it. It keeps the captured parameters in the order of their enclosing binders, ahead of any brand, written parameters and indices. For example, if a field has type `P x` with `x : A` and `P : A -> $ { 0 }`, the declaration also needs `A` to type its two arguments. A later binding with the same name cannot replace that `A`.

The [list example](running-compiler.md#exporting-a-local-family) shows how this affects structural comparison. A local list that captures `A` compares equal to `List A` with an explicit parameter. The prototype can export this structural family. An [interface checked against source](#checking-a-saved-interface-against-source) can also describe the anonymous brand in `makeBox`.

### Passing a nominal type through a record

A producer can return a record containing a type and the operations available on it. Suppose `.idOps` supplies this record type, with `Nat` in scope.

```sigmal
&{ T : $ { 0 }; make : Nat -> T; read : T -> Nat; }
```

A producer can choose a nominal record for `T` and use its public field in the implementation of `read`.

```sigmal
UserId = &@{} { value : Nat; };
ops : .idOps = &{
    T = UserId;
    make = \ (n : Nat) -> UserId = &{ value = n; };
    read = \ (u : UserId) -> Nat = u.value;
};
ops
```

Given that producer as `.userIds`, the following consumer returns `7`.

```sigmal
readBack = \ (ops : .idOps) (n : Nat) -> Nat = ops.read (ops.make n);
readBack (.userIds) 7
```

Inside `readBack`, `ops.make n` has type `ops.T`. Projecting `(ops.make n).value` there fails because the parameter's interface specifies no fields for `T`. With a second parameter `other : .idOps`, `other.read (ops.make n)` also fails. Its argument has type `ops.T`, and the checker expects `other.T`. A caller with an equality proof can explicitly transport the argument.

For the concrete producer above, reduction exposes `UserId` and its public field. A theorem of type `Eq Nat (readBack ops n) n` for every implementation would need a law relating `read` and `make`. Their function types alone admit an implementation of `read` that always returns zero. [Nominal destructuring](core/syntax.md#destructuring-nominal-values) · [Equality evidence](core/type-system.md#conversion-and-proofs)

### Passing a value between two abstract carriers

Let `s` and `t` be parameters of type `.idOps`. Each carrier is a small type. The interface gives `x : s.T` no visible constructor, so a generic client cannot match `Wrap r` on `x`. If a caller also supplies evidence that `s.T` and `t.T` are equal, the client can transport `x` to `t.T`. Alternatively, it can read a number through `s` and ask `t` to construct a value from that number. The following unit opens `Nat` and defines both functions and a pair of providers. [Source fixture](../examples/carrier-transfer.sigmal)

```sigmal
{{#include ../examples/carrier-transfer.sigmal}}
```

`carry` matches on the equality witness. The left endpoint `s.T` is fixed. The right endpoint varies over small types `C`, and the motive returns `C`. In the `Refl` branch the result type is therefore `s.T`, precisely the type of `x`. The evidence lives in `$ { 1 }` because it compares two elements of `$ { 0 }`. The motive returns a type in `$ { 0 }`. A variable witness leaves the match stuck. Replacing the whole match with `x` would fail under independent `s` and `t`. [Equality elimination](core/indexed-elimination.md#equality-and-empty-elimination)

In `readLeft`, the caller identifies the abstract carrier with the known type `Pair`. The result of `carry s leftOps e x` has type `Pair` even when `e` is a variable, so projecting its `left` field checks. Projecting `x.left` directly still fails under the same assumptions.

Here both carrier projections reduce to `Pair`, so reflexivity supplies `e`. Both providers also satisfy `read (make n) = n` for every `n`. Even so, they give different readings after a transfer.

| Expression in the result | Value | What the destination reads |
| --- | ---: | --- |
| `carried` | 0 | Transport along reflexivity returns the original pair. Its right field is zero. |
| `rebuilt` | 7 | The source reads its left field. The destination stores that number in a new pair’s right field. |
| `projected` | 7 | Transport exposes the original pair at its known type. The client selects its left field directly. |

For arbitrary carriers, `rebuild` preserves the source reading whenever the destination satisfies `read (make n) = n`. Apply that law at `n = s.read x`. The source needs no such law, and the two carrier types can differ. A caller who needs `carry` to preserve the reading must establish `t.read (carry s t e x) = s.read x`. The example with two readers shows why that law needs its own proof. A checker specializing these clients must preserve which provider supplied each operation. The [Agda fixture](../examples/CarrierTransfer.agda) checks the general law and all three results.

## Importing a theorem

Suppose the resolver supplies the [function over a dictionary of facts](core/type-system.md#host-supplied-evidence) as `.fromFacts`. Then `.fromFacts 0 (&{ zero = Eq.Refl Nat 0; })` proves `Eq Nat 0 0`. Replacing the first argument with `1` fails because the same proof cannot fill a field of type `Eq Nat 0 1`. An executable host dictionary with only a declaration for that field also leaves the premise outstanding.

A consumer can pass the premise on explicitly. The following unit returns a theorem whose type exposes `p`, even though the imported function receives the evidence inside a record.

```sigmal
\ (n : Nat) (p : Eq Nat 0 n) -> Eq Nat 0 n
= .fromFacts n (&{ zero = p; })
```

The [proof replay rules](core/index.md#checking-an-imported-declaration-again) specify how a consumer checks imported evidence, including when a dependency keeps its name but changes its definition. A [package with a function premise](#a-package-with-a-function-premise) shows the check at two different arguments.

### Forwarding a premise through a record

When the consumer calls `.fromFacts n`, substitute its argument for the producer’s parameter in the type of the field `zero`. The supplied record must have exactly that key, and its initializer must check at `Eq Nat 0 n`. Projecting `zero` returns the caller’s witness `p`. The caller still has to bind `p` or supply a checked term for it.

The [Agda proof](../examples/RecordPremise.agda) covers a single field of any well-formed type. Given a checked literal, it identifies the initializer supplied for that key and derives its type after substitution. Packing a witness into the literal and then selecting the field returns that very term. This matters when [two proofs of the same proposition](core/type-system.md#two-proofs-of-membership-in-one-list) have different observable results.

The example assumes the symbol carrier and the [resolved brand for `Nat`](core/kernel.md#recognizing-an-imported-natural-number-type). It checks the natural-number and equality declarations, then exercises [literal projection](core/kernel-records.md#checking-a-literal-before-projecting-from-it) with a resolved key for `zero`.

| Supplied field | Expected result |
| --- | --- |
| `Eq.Refl Nat 0` at `n = 0` | Return that witness. |
| The same initializer at `n = 1` | Reject the initializer. Its second endpoint is zero. |
| A reference with no checked binding | Reject the reference. A host signature supplies no evidence. |
| An unused local claiming `Eq Nat 0 1` by reflexivity, followed by a valid witness at zero | Reject the local before reducing the initializer. |
| `p` under the binders `n : Nat` and `p : Eq Nat 0 n` | Return the bound variable at its original type. |

These checks start with resolved declarations and terms. A [two-field example](core/kernel-records.md#checking-a-function-that-projects-one-field) distinguishes a proof about a field from a proof about a separate parameter. The [linked record example](#a-package-with-a-record-premise) exercises the byte format and import resolution.

## Checking a separately supplied value

A consumer checking the same logical unit revision, resolved inputs, and profile must obtain the same type, conversion judgments, and usable constructors whether the resolver supplies source or checked core. A checked interface identifies the unit's result and type, and carries or references the declarations needed by the consumer. What must travel depends on the use.

| Consumer use | Information needed |
| --- | --- |
| Typecheck a call | The checked product, including its dependent codomain, and the declarations needed for conversion at the supplied argument. [A call at a symbolic universe](#replaying-a-product-whose-universe-depends-on-an-import) |
| Reduce a transparent definition in a type or specialize a static argument | Its checked body and the definitions needed by that reduction. Machine code alone cannot decide a static argument. |
| Replay a compact literal | Its checked carrier, the profile’s validation and expansion, and the dependencies of the ordinary value. A [byte-key proof](core/kernel-literals.md#replaying-a-proof-from-another-unit) exercises both representations. A [rational with a caller-supplied witness](core/kernel-literals.md#replacing-an-ordinary-rational-with-a-compact-literal) shows when a transparent export must retain that argument. |
| Construct or eliminate a value of an imported family | The checked parameter and index telescopes, result universe, constructor keys and signatures, and the self and local-symbol references they use. Before deriving the recursor, check which fields contain recursive children in the scope of self, the uniform parameters, and earlier fields. [Replaying the recorded split](core/kernel-inductives.md#replaying-the-recorded-split) |
| Use a nominal record's constructor or public fields | Check its [wrapper family](core/kernel-inductives.md#expansion-of-a-nominal-record), including the text key `Wrap`, the brand, and the structural payload. A hand-written family with the same checked expansion supports the same operations. |
| Expand a wildcard binding | The complete immediate key set from the checked record type and the dependent types of the projections it introduces. |
| Apply an imported proof | The proof’s explicit premises and transitive evidence. |
| Use or re-export a resource-bearing function | The checked input and result permissions for the calls its contract relies on. A change from returning an owner to returning a shared loan requires rechecking any cached usage judgment that depended on ownership, even when the normalized core term is identical. [Checked forwarding example](ownership.md#re-exporting-an-owner-or-a-shared-view) |

For example, let `.ids` and `.again` resolve to the same revision of a unit returning `&@{} { value : Nat; }`. With `Nat` in scope, this consumer returns `7` through either resolver representation.

```sigmal
x : .ids = &{ value = 7; };
y : .again = x;
y.value
```

If `.again` instead names a *different logical unit* with identical source, checking the initializer of `y` fails. If both producers intentionally use the same imported key for the same payload, the initializer checks. A consumer can also qualify a constructor of a returned inductive family directly. When `.vectors` supplies the book's `Vec`, `.vectors.Nil Nat` has type `.vectors Nat 0`. The consumer gains a lexical name for that value only by binding it or importing a record field.

Compare two builds of the *same* logical `.ids` unit. The first defines `User = &@{} { value : Nat; };` and a sibling `version = 1;`, then exports both in a record. In the second, spell the same declaration `User = &@ @{} { value : Nat };`, add a doc comment, and change `version` to `2`. An imported value of the first `User` still has the second `User` type. In either build, adding `Order = &@{} { value : Nat; };` creates a distinct type. Replacing that initializer with `Order = User;` makes it an alias. The two builds can have different dependency snapshots and different output bytes.

A cache hit must preserve these judgments. Check or replay a missing dependency when it becomes necessary. If the required evidence cannot be recovered, report that the use could not be checked. A resolver may still supply an explicitly opaque execution binding wherever its checked interface permits one. [Proof replay](core/index.md#checking-an-imported-declaration-again) · [Stable local symbols](core/symbols.md#identity-of-a-local-symbol) · [Safe interfaces](ownership.md#what-a-safe-interface-must-preserve)

### Interpreting a producer’s dependency references

A producer and a consumer can number their declarations differently. For a reference to a particular declaration, recover the declaration selected by the producer’s resolver and dependency snapshot. For a formal parameter, use the argument the caller actually supplied. The checked interface distinguishes these cases. Matching types alone cannot identify which declaration a reference denotes. [Resolver redirects](compile-units.md#when-a-resolver-redirects-a-dependency)

In the finite function kernel, suppose the producer has checked a result `t : T` in a context of parameters and transparent definitions. To use that derivation in another well-formed context, process the producer’s entries in dependency order. For each entry `x : A`, check its proposed replacement at `A` with the preceding replacements applied. For a definition `x : A = v`, the replacement must also convert to `v` after those substitutions. A reader can use the substituted body directly. Once the assignment checks, apply it to both `t` and `T`. Under a product, lambda, or local definition, preserve the inner binder and shift outer references where the binder is in scope. The same assignment preserves source conversion, including an unfolding whose two sides become identical after substitution. [Kernel substitution](core/kernel.md#substitution-in-a-dependent-context)

For example, suppose the two contexts contain these declarations in the order shown. The producer returns the function `λ (z : A). chosen` at `A -> A`. The agreed references take `A` to `T`, `left` to `p`, and `right` to `q`.

```text
Producer    A : U 0, left : A, right : A, chosen : A = left
Consumer    T : U 0, q : T, p : T, cached : T = p, Extra : U 0
```

| Replacement for `chosen` | Result |
| --- | --- |
| `p` | Checks directly against the substituted body `p`. |
| `cached` | Checks after unfolding `cached` once. With zero steps available for that comparison, replay is incomplete. |
| `q` | Has the required type `T`, but the distinct parameters `q` and `p` do not convert in this context. |

With `cached`, the translated function returns that outer binding under the fresh `z`. A reader that instead returns `q` can still produce a function of type `T -> T`. Even checking all the definition bodies cannot detect a consistent exchange of `left` and `right` if the reader has already resolved them to the wrong declarations. Reuse as the producer’s result requires both the correct references and the checked assignment. Rechecking the producer against a changed resolver is a new judgment. [Build snapshots](compilation.md#comparing-build-inputs)

If `left` and `right` are formal parameters, a caller can supply `p` for both. Their images now convert even though the two parameter references did not convert in the producer’s context. Reusing that negative comparison at the call would reject a valid specialization.

A later dependency can expose the error in its type. Extend the producer’s context with `F : A -> U 0` and `w : F chosen`. Let the consumer supply `F : T -> U 0` and two witnesses, one at `F p` and one at `F q`. When `chosen` maps to `cached`, the first witness checks at `F cached` because `cached` unfolds to `p`. The second witness fails. Returning `λ (z : A). w` also carries the substituted dependency into the function’s result type.

The [Agda fixture](../examples/InterfaceSubstitution.agda) takes resolved references, validates both raw contexts, replays the producer’s claim, and checks the assignment. On success it supplies a derivation of the translated term at the translated type in the finite function kernel. A safe interface carrying a borrowed or owned value also needs its [usage contract](ownership.md#ownership-at-a-compile-unit-boundary).

For [verified site references](core/symbols.md#moving-site-references-between-comparisons), each distinct origin keeps a distinct variable. In the finite function fragment this lets the consumer reuse both positive and negative conversion results when only the numbering changes or new sites enter the context.

### Reusing a computed result after import

Suppose the finite checker validates `t : T` and computes a normal form `v`. Under a checked assignment σ, `σ(t)` has type `σ(T)` and converts to `σ(v)`. The caller may still need to reduce `σ(v)`. In the [identity example](core/finite-normalization.md#which-call-needs-the-definition), the result with an abstract `f` is `f A (f A x)`. Supplying the identity for `f` lets the caller reduce it to `x`. [Checked transfer of typing and conversion](../examples/UniformFieldLevels.agda)

The [three-unit test](compile-units.md#reading-the-three-units-from-source) first computes `S (S (S Zero))` with abstract bindings for `Nat`, `Zero` and `S`. It then [checks an imported natural-number family](#a-compact-natural-number-inside-a-level) and substitutes the family and constructors applied to the designated brand. Both local identity definitions stay in scope. The proof transfers the client’s type and its equation with three through this assignment.

The [script](../examples/check-identity-source.sh) also [infers the local types again](compile-units.md#inferring-the-clients-local-types) in the imported context. For this client the resulting term agrees exactly with the term obtained by substituting into the original core input. This comparison covers both orders of the constructor declarations. Exchanging the positions of `S` and `Zero` still gives three applications of the successor to zero. Initializing `answer` with the type `Count` instead of the value `number` fails during source checking. The test also sends the corresponding malformed core term directly to replay, which rejects it.

#### When an imported binding gets a different annotation

Take `A : U 0` and `x : A` in the producer. The body `z = x; z` elaborates to `let z : A = x in z`. The consumer has `B : U 0`, a transparent definition `Alias = B`, and `y : B`. Map `A` to `Alias` and `x` to `y`. This assignment checks because `B` converts to `Alias`.

| How the consumer obtains the term | Core term |
| --- | --- |
| Substitute into the producer’s checked term | `let z : Alias = y in z` |
| Infer the local type again from the mapped initializer | `let z : B = y in z` |

Both terms check at `Alias` and reduce to `y`. A consumer that requires identical syntax would reject this example. Even if every replacement is already in normal form, substitution can create a new application to reduce. In `F A`, replace `F : U 0 -> U 0` with the identity on `U 0` and `A` with `B`. The resulting application reduces to `B`.

If the producer writes `z : A = x; z`, both routes keep the annotation `Alias`. The producer can check the binding at zero steps per request. Checking it again in the consumer needs one unfolding to compare `B` with `Alias`. The checked assignment already justifies transporting the producer’s judgment.

The [Agda proof](../examples/SourceAssignment.agda) covers [resolved bodies](compile-units.md#inferring-the-clients-local-types) in the finite function fragment. Suppose the producer computes `v` at `T` and the consumer computes `w` at `σ(T)` after applying a checked assignment σ to the same resolved body. Then `σ(v)` converts to `w`. If the consumer normalizes `σ(v)`, it gets `w`. The runs may use different step allowances. The proof assumes that both runs succeed and that the names have already been resolved.

The proof uses a property of this particular elaborator. It adds annotations only to the lets for the local bindings. Contracting those lets removes the annotations, and substituting for imports before or after the contractions gives the same expression. This comparison alone says nothing about typing. Contracting first in `z = x x; x` would hide the ill-typed application.

#### Can checking the mapped body fail?

Suppose the producer checked its resolved body at `T`, the consumer’s context is valid and the assignment σ checks. The consumer can use the translated judgment directly, even if the producer never computed the value. If the consumer infers the local types again and asks for the value at `σ(T)`, the [finite checker](../examples/SourceRecheck.agda) either returns a value or runs out of steps. It cannot reject the mapped body.

To see why, fill in the missing annotations with the types inferred by the producer. Applying σ gives the consumer one well-typed completion of the body. A written annotation stays fixed after substitution. For an inferred annotation the consumer might choose a different type. Both types belong to the same initializer, so [uniqueness of typing](core/kernel.md#preservation-under-every-reduction) makes them convertible. The subsequent bindings and final expression still check with the new annotation.

This argument works for any well-typed completion. A rejection therefore rules out every way of filling the missing annotations. A successful run supplies one such completion. By [strong normalization](core/kernel.md#computing-the-result-after-checking-local-bindings), a sufficiently large allowance gives a value exactly when such a completion exists.

The proof covers resolved terms in the finite function fragment. Every typable initializer in this fragment admits inference. A form that needs an expected type to check would require a separate argument.

The converse for imports fails. Give the producer independent `A : U 0` and `C : U 0` and a parameter `x : A`. The binding in `z : C = x; z` fails. Map both types to `B` and `x` to `y : B`. The mapped body checks and returns `y`. That success cannot replace [checking the producer’s original claim](#checking-the-theorem-the-caller-asked-for).

### Checking the theorem the caller asked for

The producer supplies a resolved core term `t` and its claimed type `T` in the producer’s declaration context. The caller supplies the type `B` it wants to use in its own context. Replay uses the selected kernel profile and the resolver’s identification of the producer, revision, and dependencies. Resolve the declarations in the caller’s request independently. In the closed example below, the caller identifies its equality family by the checked declaration, including the constructor signature. The term and its type may travel together or by reference. [Proof inputs](core/index.md#checking-an-imported-declaration-again) · [Resolver snapshots](compilation.md#comparing-build-inputs)

1. Check the producer’s context, form `T`, and check `t : T` there. A prior check can supply this judgment when its profile and dependencies still agree.
2. Check the caller’s context and the assignment of producer references. Apply the assignment to both `t` and `T`. The caller’s `B` already refers to its own declarations. [Checking the assignment](#interpreting-a-producers-dependency-references)
3. Form `B` in the caller’s context. Compare the translated `T` with `B` by kernel conversion. Agreement gives the caller the translated term at `B`. A failed comparison between well-formed types leaves the producer’s proof valid at its own claim. A missing required definition or an exhausted conversion allowance leaves the check incomplete.

Consider a theorem with parameters `A : $ { 0 }`, `p : A`, `q : A`, `F : A -> $ { 0 }`, and evidence `w : F p`. Returning `w` at the claimed type `F p` checks. A caller asking for `F q` while its own `p` and `q` are distinct opaque parameters gets a mismatch. If the producer instead claims `w : F q`, its export fails the first step. Checking only after a caller supplies the same value for both parameters would conceal that error. [Checked assignment and request](../examples/InterfaceSubstitution.agda)

The same rule applies to closed exports. In the source replay, one producer proves reflexivity at zero and another proves it at its successor. Both proofs check at their respective claims. If the second producer claims reflexivity at zero, its term fails even when the caller asks for the successor. A numeric literal also keeps the type chosen by its producer. A caller expecting `Int` needs an explicit conversion to use an export of `0 : Nat`. [Source replay](core/kernel.md#reading-the-proof-from-sigmal-source) · [Literal types](core/source-literals.md)

#### Importing a value at a projected type

A producer takes a record `r`, names its first type `chosen`, and exports `x : chosen`. The caller has a record `s` with the same fields in the opposite order.

```text
Producer    r : { X : U 0, Y : U 0 }, chosen : U 0 = r.X, x : chosen
Caller      s : { Y : U 0, X : U 0 }, y : s.X
```

The caller supplies `s` for `r` and `y` for `x`. The [assignment](../examples/RecordAssignments.agda) checks `s` against the producer’s declaration by key. It then translates the body of `chosen` to `s.X`, which gives the expected type of `y`. Only the two parameters take arguments. The caller can use the export at `s.X`. A request for `s.Y` fails because the projections have distinct keys and `s` is a parameter.

Now let the producer claim `x : r.Y`. Supply a literal with the empty record type at both keys and the empty record value for `x`. The specialized claim checks in isolation. **The import fails** because the producer’s claim must hold for every `r`.

The [replay proof](../examples/RecordImports.agda) checks both contexts, including unused definitions. A consumer with a checked producer and a valid context can reuse that evidence for several requests. Each request supplies one argument per parameter. The fixture stores the newest argument first and checks the list from the end, in dependency order. Each argument already refers to the caller’s context. The checker substitutes earlier arguments into the expected type and leaves the argument itself alone.

For the original claim `x : chosen`, substitution gives the caller `y : s.X`. The checker also verifies that the caller requested a well-formed type. [Uniqueness of typing](core/kernel-records.md#passing-a-record-without-rebuilding-it) makes conversion to the requested type necessary, and the conversion rule makes it sufficient.

The [decision procedure](core/record-normalization.md#deciding-a-raw-claim) also covers this sequence of checks. With a step limit of zero, the request `s.X` succeeds but `let Z : U 0 = s.X in Z` remains pending. One step suffices for the latter. Each operand has its own reduction allowance. An implementation can also limit the space used to expand definitions. If it runs out, replay remains incomplete.

This proof covers the finite function and record fragment after [resolving field keys](core/kernel-records.md#renumbering-resolved-fields) and dependency references. It uses each translated definition body directly.

#### Reusing a cached definition

Suppose the producer defines `R : U 1` and a caller already has a type `S`.

```text
R = { X : U 0, Y : U 0, map : X → Y }
S = { Y : U 0, X : U 0, map : X → Y }
```

Can the caller use `S` wherever the producer refers to `R`? **Yes, once the checker verifies both the type and the defining equation.** The [replacement check](../examples/CachedDefinitions.agda) first checks `S : U 1`. It then [compares the two types by key](core/kernel-records.md#normal-forms-for-checked-terms). A later parameter of type `R` can now take a caller variable of type `S`. A function that takes `r : R` and returns `r.map` still has result type `r.X → r.Y` when its domain becomes `S`.

| Proposed replacement | Outcome |
| --- | --- |
| A transparent alias for `S` | Both checks pass after unfolding the alias. |
| The same fields with `map : Y → X` | The type checks at `U 1`, but the equation fails. |
| The empty record type | Its exact level is zero, so the first check fails. |

The same two checks apply to a cached value. An opaque parameter of empty record type has the right type to replace the empty literal. The equation fails because [record conversion has no eta rule](core/kernel-records.md#rebuilding-a-record-from-its-projections). Failure rules out that replacement. The caller can still use the translated body.

For a chain of definitions, compare two [assignments](../examples/CachedAssignments.agda) with the same parameter arguments. The first uses the bodies directly. The second checks each replacement against the type and body obtained with the **earlier replacements**. The [substitution proof](../examples/EquivalentImages.agda) shows that both assignments give convertible results for every checked producer term and its type. Under a binder each assignment extends its own context. For example, the two copies of a local definition can have different field orders. The proof compares their expanded representations using substitution on [comparison codes](core/kernel-records.md#comparing-nested-declarations-by-key). Only the producer’s typing evidence is needed to build the code for the term being translated.

For any fixed request `B` in the caller’s context, **one translation checks at `B` exactly when the other does**. If one checks, uniqueness of typing makes its translated type convertible to `B`. The other translated type then converts to `B` as well. This argument uses the finite fragment’s exact universes and annotated core terms. It assumes the same resolved dependencies throughout.

### A family whose imports occupy different slots

Suppose two units get the same declarations from a resolver. Each returns a packet. The producer uses the following source, and the consumer declares the constructors in the opposite order.

```sigmal
&{ A; B; F; x; v; } = .inputs;
Packet = \ (tag : A) -> $ { 0 } = #{
    Hold : F x -> Packet x;
    Spare : B -> Packet x;
};
Packet.Hold v
```

Here `A` and `B` are distinct opaque types. The imported family `F` takes an `A`, and `v` has type `F x`. Both constructors return a packet at the imported point `x`, so the header binder `tag` is an index. Either constructor can be used without supplying `tag` as an argument.

A reader can encounter these entries in different dependency orders. The last entry added occupies slot zero in this example.

| Producer context, oldest first | Consumer context, oldest first |
| --- | --- |
| `A, B, F : A -> $ { 0 }, x : A, v : F x` | `Extra, B, A, x : A, F : A -> $ { 0 }, v : F x` |

The producer’s slot 2 denotes `F`. Its image is consumer slot 1. The producer’s slot 1 denotes `x`, whose image is consumer slot 2. Recover each fixed reference from the producer’s pinned dependencies, then check the assignment of the producer context into the consumer context. For `v`, this checks the consumer’s value at the image of `F x`. A second producer reference through an alias can use the same consumer binding. If the consumer keeps both `x` and a transparent alias for it, either checked path supplies `x`. Extra consumer entries need no producer counterpart.

Check each family in its original context. Substitute the outer assignment into the producer’s checked header and constructor signatures, keeping its recorded parameter and index telescopes. The header is outside the self binder. In a constructor signature, protect self and every parameter and field binder as the substitution passes under them. Now compare the declarations in the consumer context. To check the returned application, match `Hold` by key and carry the outer image of `v` past the consumer’s family and constructor bindings. Both units then return the same `Hold v : Packet x`. [Constructor comparison](core/kernel-inductives.md#comparing-constructor-values-from-two-units)

Three changes distinguish the checks a reader makes.

| Change | Outcome |
| --- | --- |
| The consumer declares `Spare : Extra -> Packet x` | Both units still construct `Hold v`. Their families differ at `Spare`. |
| The reader can recover only another opaque type at the slot formerly used for `B` | The pinned dependency is unavailable. A proposed mapping that claims this slot still denotes `B` fails the identity check, even though the positional terms and all their types can still agree. |
| A field has type `Saved`, an imported transparent alias for `A`. The supplied entry claims the same alias but defines it as `B` | Checking its defining equation rejects the assignment. If the allowance runs out while comparing two matching bodies, replay is unfinished. |

The executable fixture starts from already identified dependencies and checks the resolver’s proposed slots, the assignment, the family, and the exported terms. Its identity labels stand for declarations in the example’s profile and snapshot. The language requires no shared numbering scheme. [Dependency replay fixture](../examples/FamilyDependencies.agda)

### Replaying two nominal types with the same payload

Let `.src` expose the following producer from source and `.iface` expose its checked result. Both identify the same pinned logical unit. The result exposes its type fields transparently. [Producer fixture](../examples/nominal-sites.sigmal)

```sigmal
{{#include ../examples/nominal-sites.sigmal}}
```

The call to `twice` passes one type. Substituting its argument for both occurrences of `T` preserves that one introduction. In `separate`, each field introduces a type of its own. All three types have the same payload.

Check two clients separately. Check the first against the source and retain its result as `.made`.

```sigmal
s : .src.shared.first = &{ value = 5; };
a : .src.separate.first = &{ value = 7; };
b : .src.separate.second = &{ value = 11; };
&{ shared = s; first = a; second = b; }
```

In a fresh checker, load the producer’s checked interface and expose this second client as `.read`.

```sigmal
&{
    shared = \ (x : .iface.shared.second) -> Nat = x.value;
    first = \ (x : .iface.separate.first) -> Nat = x.value;
    second = \ (x : .iface.separate.second) -> Nat = x.value;
}
```

A third unit combines the two checked clients.

```sigmal
&{
    shared = .read.shared (.made.shared);
    first = .read.first (.made.first);
    second = .read.second (.made.second);
}
```

The result has fields `shared = 5`, `first = 7`, and `second = 11`. Checking `.read.first (.made.second)` or `.read.first (.made.shared)` separately must fail. If a reader interchanges the two independent sites, comparisons inside its copy still distinguish them. The call `.read.first (.made.first)` exposes the swap because its argument and parameter come through different clients.

An implementation can reorder its private site table if each reference still resolves to its producer’s introduction. The [Agda fixture](../examples/LocalSiteReplay.agda) checks a three-site table before and after renumbering. Swapping two resolved introductions changes the result. Erasing their origins during substitution loses the distinction between one introduction used twice and two independent introductions. Given the correspondence to binders, the fixture shows how to form each key from the owner’s normalized body and recover the same result on replay. [Forming keys from the normalized declaration](core/symbols.md#referring-to-a-site-in-its-own-normalized-declaration)

The same pinned producer underlies both clients here. Across two builds of one logical unit, a reader can also compare the verified types after the producer [exchanges independent fields](core/symbols.md#exchanging-fields-that-introduce-nominal-types). Each build supplies its own declaration and dependencies for that comparison.

### Checking a saved interface against source

The [reference compiler](running-compiler.md#checking-an-interface-against-source) can check the producer and its clients in one resolver snapshot. It saves a description of the checked type and value. On a later request the caller supplies the producer source again and pins all resolver answers. The source check establishes the sites, including any that the producer re-exports.

The experimental encoding is a deterministic CBOR array `["sigmal-interface", 6, snapshot, count, judgment]`. `snapshot` is a 32-byte SHA-256 digest of the checked judgment and its input evidence. The last item is a byte string containing one [proof package](#a-portable-proof-package) with no imports; it may contain transparent definitions for a long closed byte list. The writer visits the type before the value and numbers each distinct site on first use, starting at zero. It uses the same table for family declarations, keys `[3, slot]` and terms `[13, slot]`. A family can appear before the claim in the bytes even when the writer encountered it while writing the claim. When a family has local constructor keys, the writer visits those constructors and their match arms in declaration order. Loading a dependency earlier in the request cannot change their order. The count is the number of sites that survive reduction. The example above needs three.

Write `H` for SHA-256 and `||` for byte concatenation. Keep the version 3 token snapshot as the exact fallback: lex the source, concatenate `"sigmal-interface-inputs-v3-tokens"` and each non-EOF token's raw UTF-8 byte length as a big-endian 64-bit integer and its raw bytes, then start with `H("sigmal-interface-inputs-v3-source" || H(token transcript))`. Whitespace and comments outside tokens do not enter this transcript. For each dependency in checking order, including a repeated use of a completed unit, replace the snapshot with `H(snapshot || 0x44 || length || ID || dependency snapshot)`. `length` is the ID's UTF-8 byte length as a big-endian 64-bit integer. A portable package has snapshot `H("sigmal-interface-inputs-v3-portable" || H(package bytes))`. A raw byte unit has snapshot `H("sigmal-interface-inputs-v1-raw" || byte length || exact bytes)`, with its byte length encoded as a big-endian 64-bit integer. Its kind and contents therefore differ from source with the same bytes. Attached ordinary claim evidence adds `H(snapshot || 0x45 || H(evidence bytes))`; an attached interface does not hash itself. An exported judgment obtained by replaying a proof adds `H("sigmal-interface-request-v1" || snapshot || H(proof bytes))`. Package imports are already pinned to SHA-256 digests and checked on replay.

The reusable mode starts a dependency transcript at `H("sigmal-interface-v4-dependencies")`. It applies the same dependency and claim-evidence events to that transcript, without the source-token seed. A proof supplied with the request applies the same proof event to both transcripts. The check admits no ownership registration anywhere in the unit's checked import graph.

A used site from the current producer can qualify through a direct text-named declaration `s = @{};`, whose checked definition is fixed. A site inside another top-level text-named initializer uses that declaration's checked type and value as its owner; its structural path must begin at the declaration and its introduction must lie inside the initializer. A chain of three or more nested text-named value bindings can also qualify when each checked binding contains exactly that one local site across its exported type and value. After its first two bindings, that chain may pass through a text-keyed record field: the enclosing named owner pins the complete record value. A nominal struct or enum identity at the end of a nested text-named binding can instead use its outer named owner's checked value, which must include the complete nominal declaration. A site inside a text-named field of the final anonymous record can qualify when its path passes only through blocks and nested record, row, or enum construction: the exported judgment contains the field's complete checked type and value. A local symbol in an owner key, or a path through a projection, application, match, decrease, open or destructuring binding, or other intermediate local binding, uses the exact fallback until its dependencies can be checked separately. An imported site qualifies through the dependency transcript before any local owner rule, because that transcript pins the original producer's token snapshot or portable package bytes. An anonymous struct identity directly in a top-level text-named binding's annotation or beneath literal text-keyed record fields can use that binding's checked type and value as owner evidence. Other sites in a final unnamed expression and annotation paths through intermediate computations use the exact fallback.

The writer exports each named owner's checked judgment as a proof package, replays it against the current type, and checks that the replayed value converts to the checked value. It numbers every local site used by the owner, including sites absent from the outer judgment. Form `O` by concatenating `"sigmal-interface-v6-checked-owner"`, `H(owner package)`, the owner's site count as a big-endian 64-bit integer, and one descriptor per owner slot in writer order. Each descriptor includes its producer and path. Append byte `2` for an imported site before considering any local owner class. For a site of the current producer, append byte `0` for a direct site, byte `1` and another owner's 32-byte evidence for a site from that owner, or byte `3` for a site introduced by this owner. Compute other owners' evidence recursively and cache it within this export. Set this owner's evidence to `H(O)`. A site without usable evidence, including a profile site, an owner that cannot be exported and replayed, or an owner-evidence chain beyond the normalization depth limit uses the exact fallback; limits outside optional owner evidence still stop export.

Form `D` by concatenating `"sigmal-interface-v6-checked-owners"`, the dependency transcript, the used-site count as a big-endian 64-bit integer, and one descriptor per writer slot. A descriptor begins with byte `0` for the current producer or byte `1` followed by an imported producer's logical ID. It then gives the versioned structural site path. Length-prefix each ID and path with a big-endian 64-bit integer. Append byte `2` for an imported site already pinned by the dependency transcript, before considering its local owner class. For a site of the current producer, append byte `0` for a direct `s = @{};` site, byte `1` followed by the 32-byte owner evidence, or byte `3` for a site owned by the current package, including a qualifying field of the final anonymous record. The judgment pins that field's complete value. For a chain of three or more nested text-named value bindings, append byte `4`, the number of bindings as a big-endian 64-bit integer, and `H(owner package)` for each binding from innermost to outermost. Text-keyed record fields crossed by the chain are not counted as bindings. Each package is replayed at its checked type and must contain precisely this site and no other local site. An unsupported owner or an owner-evidence chain beyond the normalization depth limit selects the exact fallback; limits outside optional owner evidence stop export. Set `snapshot = H(D || H(judgment))`. A profile site cannot qualify as a used source site.

If any used site has no descriptor under these rules, or any ownership contract is registered, set `snapshot = H("sigmal-interface-v6-exact-tokens" || exact fallback snapshot || H(judgment))`. An interface with no used sites qualifies for the reusable form when there are no contracts. Version 6 still requires the current source and every dependency to be checked. It does not authorize a source-free import or an object-code cache hit. Earlier interface versions do not verify as version 6. Regenerate an existing version 6 interface if a newly supported owner path now selects checked evidence instead of exact tokens, or if its judgment contains a closed `List U8` whose new chunked encoding changes the package bytes.

When verifying a saved interface, first compare its complete envelope with exact evidence for the checked source. An exact match needs no optional owner replay. Otherwise compute checked-owner evidence. A work or package-byte limit reached in that evidence leaves verification incomplete; it does not establish a mismatch. Export may select exact evidence when an optional owner exceeds a fixed depth or package-byte limit.

A resource limit reached while deriving optional owner evidence selects the exact-token form. Limits reached while checking or encoding the root judgment remain errors.

The snapshot is a cache check, not a local symbol's identity. It omits the root unit ID so the same saved interface can be verified under two distinct producers; each check creates that producer's own sites. An imported site's descriptor retains its original producer ID. Dependency events retain each resolved logical ID and its transitive exact-token snapshot, even when source bytes match another unit's.

The checker regenerates the package from the selected source and replays those bytes with the table it just built. It compares both the type and the value by conversion. It then requires the entire saved interface, including the snapshot, to match the regenerated bytes and gives the client the source result. Caller-supplied bytes never choose a site. An ordinary proof reader still lacks the table, even if the caller extracts the inner package.

A saved interface records the pure judgment and the input evidence appropriate to its owner class. For example, the same identity function can [transfer a handle or lend a shared view](ownership.md#re-exporting-an-owner-or-a-shared-view). Such a unit uses the exact-token fallback. Changing just that registration leaves the pure judgment unchanged but requires a new saved interface. The compiler rechecks the producer's registration and uses its current contract at the call. A client that needs ownership fails if the producer now returns a view.

This comparison checks the shape and sharing of the exported sites against the current source. Redirecting a dependency to an identical copy changes its resolved ID in the snapshot and requires a new export. Reformatting or changing comments outside tokens preserves the interface. For a pure `a = @{}; b = @{}; &{ x = a; y = b; }`, inserting a sibling that adds no dependency or evidence event, or exchanging the two declarations, also preserves it. Exchanging the references in `x` and `y` changes the slot-to-owner path transcript and rejects the old interface. A site inside `a = { s = @{}; s };` survives an unrelated sibling before or after `a`, and an unused binding inside `a`, when its checked definition is unchanged. The same holds for `a = { r = &{ x = { s = @{}; s }; m = 0; }; r.x }; a` after adding an unused sibling and exchanging its independent record fields: each replayed named owner still contains only that site. Changing a named owner's checked value or the site's field key requires a new interface. The dependency transcript is ordered and includes each use of an imported unit, so adding or reordering imports can still require a new interface. A source-token change inside an imported unit also changes its dependent's snapshot, even if that imported unit can reuse its own interface. Other sites owned by the current producer still use the exact-token fallback: an unrelated token edit can invalidate their saved interface while the [nominal identity rule](core/symbols.md#identity-of-a-local-symbol) keeps their brands. General reuse across those edits needs [checked owner evidence](#following-a-local-reference-across-imports).

For example, `&{ x = { s = @{}; s }; }` keeps its saved interface after adding an unrelated `n = 0;` before the final record. Exchanging independent text-named result fields also keeps their site identities and interface. A projection such as `(&{ x = { s = @{}; s }; }).x` introduces a different owner path; it uses the exact fallback. A text-keyed field in a locally bound record can instead use checked owner evidence when every named owner contains only that site; spelling the same key as `@{ .std.core.TextSym "x" }` preserves that evidence. A record with two sites still uses the exact fallback. A site introduced before a discarded record keeps its own owner: `a = { s = @{}; r = &{ s = s; m = n; }; r.s };` can keep its interface when `n` changes. A change to an earlier owner referenced by a result field still changes its transitive checked evidence. A local symbol used as a computed key within a site path also forces the exact fallback; the path alone cannot prove that key's owner.

### When two import paths share a type and a proof dependency

Suppose `.left` and `.right` resolve to the same revision of one logical unit. One path supplies source and the other a checked interface. Both expose the following transparent fields, with `Nat` in scope.

```sigmal
Id = &@{} { value : Nat; };
seed = 7;
&{ Id = Id; seed = seed; }
```

Let `.ticket` supply the result of `x : .left.Id = &{ value = 7; }; x`. The next unit, available as `.attested`, proves that the ticket contains the current seed. Here `Eq` denotes the ordinary inductive equality family.

```sigmal
p : Eq Nat (.ticket.value) (.left.seed) = Eq.Refl Nat (.ticket.value);
p
```

A reader, `.readCurrent`, takes both the ticket and the evidence. Its type refers to the shared unit through the other path.

```sigmal
\ (x : .right.Id) (p : Eq Nat x.value (.right.seed)) -> Nat = x.value
```

The entry `.readCurrent (.ticket) (.attested)` returns 7. The argument types agree through both paths, and the proof checks because the ticket contains 7 and the seed reduces to 7. Now keep the same logical unit and change only `seed = 7;` to `seed = 9;` for a second build.

| Use in the second build | Result |
| --- | --- |
| Check `x : .right.Id = .ticket; x.value` as an independent entry | Returns 7. The declaration that owns the brand and its payload are unchanged. |
| Check `.attested` from source or replay its claim against the current seed | Reject. Reflexivity would have to prove that 7 equals 9. |
| Pass previously checked evidence whose closed type says the ticket contains 7 to `.readCurrent` | Reject at the call. The reader now requires evidence that the ticket contains 9. |

The reader can be checked with either seed. Its body uses only the ticket. Its parameter type still matters to the caller. A cached reader that has already unfolded the seed to 7 cannot supply its old signature for the second build. Resolve the signature against the selected inputs or use a checked interface valid for them.

A checker can recheck an entire affected unit against its current dependencies. Implementations can reuse finer-grained results when they can establish the dependencies of each judgment. If a build pinned to the first revision loses access to the evidence it needs, report which pinned input is unavailable. Substituting the newer seed would change the claim being checked. [Build snapshots](compilation.md#comparing-build-inputs) · [Identity of a local symbol](core/symbols.md#identity-of-a-local-symbol)

The [Agda fixture](../examples/shared-unit-replay.txt) models the already identified `Id` with one record declaration. Run it in a scratch directory with Agda 2.8.0.

```sh
split-file shared-unit-replay.txt units
cd units
sh replay.sh
```

The script runs three clients, changes `seed` from 7 to 9 while keeping the generated interfaces, and checks each client again. `Plain` still passes. `Entry` fails while checking the proof in `Issue`. In `SavedClaim`, the proof about 7 still checks, and the call that passes it to the reader fails. Restoring 7 lets all three clients check again. The [site replay fixture](#replaying-two-nominal-types-with-the-same-payload) checks the correspondence between Sigmal’s source and interface brands.

### Replaying a function with a transparent type dependency

Suppose a producer supplies a type `T : $ { 1 }`. A consumer claims to return a function of type `T -> $ { 0 }` and supplies the core body for `\ (x : T) -> $ { 0 } = x`. Whether that body checks depends on what the producer supplies.

| Dependency available on replay | Result |
| --- | --- |
| `T : $ { 1 } = $ { 0 };` | Accept. The body has type `T`, which unfolds to the declared result type. |
| `T : $ { 1 } = ($ { 0 } -> $ { 0 });` | Reject the consumer. The producer’s new definition still has its advertised universe, but a product cannot convert to `$ { 0 }`. |
| Only an opaque assumption `T : $ { 1 }` | Reject the consumer. Its body would have to typecheck for an arbitrary such `T`. |
| `T : $ { 0 } = $ { 0 };` | Reject the producer’s declaration. Its initializer lives in `$ { 1 }`. |

The [finite-kernel replay fixture](../examples/FunctionNormalization.agda) checks all four outcomes. Its input is the [ordered context, claimed result type, and result term](../examples/RawChecking.agda). It validates the needed declarations in order, checks that the result type has a universe, then checks the supplied term at that type. Opaque assumptions remain premises of the judgment. The fixture begins after decoding and resolving declaration references. The [record replay fixture](core/kernel-records.md#checking-a-complete-record-from-raw-terms) takes the same three inputs for calls that return a dependent projection.

### Replaying a product whose universe depends on an import

Suppose `.T` supplies this transparent type. The producer resolves `.producerLevel` to a checked function `F : Nat -> Nat`.

```sigmal
\ (n : Nat) -> $ { .producerLevel n }
```

At each `n` the codomain is the universe `$ { F n }`. The product itself has level `supNat(n. S (F n))`, since that codomain lives one level higher. An interface can carry this symbolic bound or let the checker reconstruct it from the product. To accept a claimed level for `.T`, the checker must compare the claim with the level of the whole product under the selected profile and dependencies. [Symbolic product levels](core/universes.md#checking-a-symbolic-product-level)

Now check a consumer that uses just one argument.

```sigmal
\ (g : .T) -> $ { .clientLevel 0 } = g 0
```

Unfolding `.T` gives `g 0 : $ { F 0 }`. Let `H` be the function selected by `.clientLevel`. The body checks exactly when `F 0` converts to `H 0`.

Write `B(F)` for the level of `.T` and `B(H)` for the level of the analogous product over `H`. The consumer promises a result only at zero. Its function type has level `max(B(F), S (H 0))` because the result type is independent of `g`. For example, when `H` is successor, `B(H)` is ω but the result type `$ { 1 }` contributes only 2.

In the table, `id n = n` and `alwaysZero n = 0` are transparent definitions. The declared function type has a level even in the rows where its body fails.

| Producer’s `F` | Consumer’s `H` | `B(F)` | `B(H)` | Consumer’s type level | Body at zero |
| --- | --- | --- | --- | --- | --- |
| Opaque | Alias of `F` | `B(F)` | `B(F)` | `max(B(F), S (F 0))` | Pass |
| Opaque | Distinct opaque | `B(F)` | `B(H)` | `max(B(F), S (H 0))` | Fail |
| `id` | `alwaysZero` | ω | 1 | ω | Pass |
| `id` | Successor | ω | ω | ω | Fail |
| `alwaysZero` | Successor | 1 | ω | 2 | Fail |
| `alwaysZero` | `alwaysZero` | 1 | 1 | 1 | Pass |

The [replay fixture](../examples/ProductLevels.agda) checks `B(F)`, `B(H)` and the index comparison in each row. It starts with resolved bindings for the standard natural-number operations and the two functions. Assigning `alwaysZero` to both opaque parameters takes the second row to the last. A failed comparison in the original context cannot rule out a later specialization.

The [typing proof](../examples/ProductTyping.agda) starts after the checker exposes `.T`. Given `g` at that product type, application derives `g a : $ { F a }`. The proof `atUniverse` uses uniqueness of typing to show that any other accepted universe for this term must have an index convertible to `F a`. Conversely, conversion suffices.

#### The level of a consumer that returns a call

The proof models a consumer `D -> B` by checking its body with one entry `g : D` in the signature. Supplying a checked argument for that entry preserves the result type. To interpret the [maximum](core/universes.md#maximum-of-two-levels), the proof asks whether a proposed upper bound covers both `D` and `B`. Replaying their inferred levels after an import gives the same answer as checking both types again.

Suppose the body is exactly `g a` for a natural number `a` and the body checks. Under any closing assignment, `a` reduces to a numeral. Every upper bound for the level of `D` covers the result at that numeral. Since the call checks at `B`, it covers `B` too. The proof `Consumer.Maximum.direct` shows that the consumer’s type and `D` have the same upper bounds. This fact adds no conversion rule for the symbolic maximum in the first row.

The [examples](../examples/ProductExamples.agda) verify the two rows where `H` is successor. The maximum is ω in one case and 2 in the other. Both bodies fail. They also cover a [partial application with three natural arguments](core/universes.md#when-three-or-more-arguments-matter). With index `f m (f i j)` and `f` the first projection, the domain has level ω. Applying `g` to `f 3 0` leaves a product at level 4. The consumer’s type still needs ω.

#### Which dependencies must replay preserve?

To check `g 0`, the checker needs a product it can expose, with the binder scoped over the codomain and each surviving dependency identified. If `.T` exposes only an opaque type and its universe, applying `g` fails. A missing body for a promised transparent dependency leaves any check that needs that body unresolved.

Suppose a producer claims that `.T` lives in `$ { 1 }`. With `F = alwaysZero`, checking the claim can eliminate every occurrence of `F`, leaving the product `Nat -> $ { 0 }`. Reusing that judgment for the producer still depends on the definition that justified the reduction. If the next build supplies `id` for `F`, the product has level ω. The old claim fails even though the consumer with `H = alwaysZero` still checks at zero. If `F` is now an opaque assumption, its signature alone also cannot justify the old claim. [Dependencies of a source check](#when-a-discarded-expression-depends-on-an-import)

The [import examples](../examples/ProductExamples.agda) check both judgments. With `H = alwaysZero`, the change to `id` preserves the typing of `g 0` and makes `g 1` fail at `$ { 0 }`. With `F` opaque, `g 0` checks at `$ { F 0 }` and fails at `$ { H 0 }` for a distinct opaque `H`. None of these calls establishes the producer’s claim about `.T`.

Checking more sample calls cannot establish that claim. For any finite list of sampled naturals, choose `m` at least as large as each one. Truncated subtraction `F n = n − m` gives zero on the entire list. Yet for every proposed finite bound `k`, taking `n = m + k` gives codomain level `S k`. This one input refutes the proposed bound. The [Agda fixture](../examples/UniverseBounds.agda) proves agreement through any cutoff and failure of every finite bound.

Implement truncated subtraction by applying predecessor `m` times. At cutoff zero the body level is `S n`, so the checker returns ω. At every positive numeral cutoff the innermost predecessor waits for a constructor of `n`. The [recursor fixture](../examples/RecursiveLevels.agda) checks that the level stays symbolic and proves that its least upper bound is ω for this same implementation. Even a [function that always returns zero](core/universes.md#when-a-closed-bound-stays-symbolic) can leave a symbolic level.

In the [simply typed recursor model](../examples/RecursiveLevels.agda), a producer may leave `F` open. The proof `again` checks that reusing its result under any well-typed assignment gives the same level as substituting into the original body and starting over. For example, assigning `λ ignored. H k` gives the finite level `S (H k)` even when the caller’s `H` and `k` are opaque. The [independence test](core/universes.md#does-the-level-use-the-bound-variable) checks references under the binder. Assigning predecessor keeps the bound symbolic.

This model starts with typed terms and a typed assignment. The [finite function fixture](../examples/ProductLevels.agda) checks assignments in dependent contexts with a reduction allowance. Neither fixture checks dependent elimination together with open universe levels.

### When a discarded expression depends on an import

Suppose `.T` supplies a transparent type in `$ { 1 }`. This producer discards a function and returns a universe.

```sigmal
_ = \ (x : .T) -> $ { 0 } = x;
$ { 0 }
```

When `.T` supplies `$ { 0 }`, the function checks and the producer returns `$ { 0 } : $ { 1 }`. If the same lookup later supplies `$ { 0 } -> $ { 0 }`, the function body fails. Its variable `x` now has a function type where the annotation requires a small type. Reducing the outer `let` first would give the same closed term `U 0` in both cases. Only the first source check succeeds. [Checking discarded bindings](core/syntax.md#underscores-in-bindings-and-arguments)

A cached **source check** must account for the inputs its verdict relied on. Here those include the selection at `.T` and the transparent definition used to check the function body. The final term mentions neither. Replaying the original input snapshot suffices to reuse an established check under the same profile. To reuse it under a different root, establish that the relevant observations still hold there, or recheck the affected judgments. For instance, if `.T` now supplies `{ X = $ { 0 }; X }`, the initializer checks again by conversion. An implementation can keep these dependencies with the source check even when it stores the closed result separately. [Resolver dependencies](compile-units.md#requests-dependencies-and-cycles) · [Build snapshots](compilation.md#comparing-build-inputs)

A resolver can independently supply the closed core input `U 0 : U 1`. Checking it needs no lookup of `.T`. To use it as a cached result of the source above, the cache must also associate that value with the successful source check. The alternative result `$ { 0 } -> $ { 0 }` passes the very same exported type check. A client can tell the two values apart. Given the producer as `.result`, the function `\ (x : .result) -> $ { 0 } = x` checks for the original result and fails for the alternative.

The [finite-kernel fixture](../examples/FunctionNormalization.agda) checks all three provider bodies, both closed candidates, and the client. The raw `let` step that drops the unused function is the same in every context. The [source reader](compile-units.md#inferring-the-clients-local-types) checks two consecutive discards and distinguishes a missing import from a cycle when the discarded calls are the only uses of that import.

### Replaying a proof about a target-sized word

Suppose `.target.Word` supplies a checked unsigned word type and `.target.wrappingInc` supplies its transparent wrapping increment. These paths are example bindings for numeric carriers recognized by the profile. In one build the resolver supplies the 32-bit type and operation. In another it supplies their 64-bit counterparts. Both types live in `$ { 0 }`. With `Eq` in scope, check the same source in each build.

```sigmal
W = .target.Word;
x : W = 0xffff_ffff;
y = .target.wrappingInc x;
p : Eq W y 0 = Eq.Refl W y;
&{ value = y; proof = p; }
```

At 32 bits, `x` is the largest word and `y` reduces to zero. The proof checks. At 64 bits, the literal still fits, but `y` reduces to 4,294,967,296. The proof then fails. For comparison, changing the initializer of `x` to `0x1_0000_0000` makes the 32-bit build fail earlier, at the literal. These outcomes use the supplied wrapping operation. Natural-number arithmetic stays exact.

A consumer on a 64-bit host can replay the original 32-bit proof. Its interface must identify the producer’s carrier and operation, including the width on which they depend. If the consumer can recover those inputs, it checks the proof at the original type. To use its value at the wider word type requires a conversion. Zero-extending the original `y` gives a 64-bit zero. Zero-extending `x` and then incrementing it gives 4,294,967,296. Executing a compiled call at either width also requires backend support for the chosen representation.

The [Agda fixture](../examples/TargetWord.agda) uses a vector of exactly *w* bits as the payload. It proves that increasing the width by adding high zero bits preserves the represented natural number. It also checks that a successful increment adds exactly one and that carry past the last bit occurs precisely on the all-ones vector. In this fixture a packed payload supplies one bit per position. Its decoder rejects a 32-bit sequence supplied as a complete 64-bit payload. [Interface literal rules](core/kernel-literals.md#replaying-a-payload)

## A portable proof package

A [source client](running-compiler.md#importing-a-checked-function) can import a function from a package. The consumer supplies the expected type independently. Replay checks the package’s own judgment and compares its type with the requested one before the client applies the function. A [portable package](running-compiler.md#importing-a-package-at-its-own-claim) instead supplies its own checked claim without source. Version 8 carries that unit’s own nominal sites; version 9 can cite sites in another registered portable package. Keep the dependency’s role, claim source when supplied, and exact package in the [build snapshot](compilation.md#comparing-build-inputs). Two functions can have the same type and produce different answers.

A producer can hand a closed claim and its evidence to an independent checker as one byte string. The package lists the inductive families and definitions the two terms use, in dependency order. Its reader reconstructs the [core inputs](core/index.md#from-source-or-a-package) before replay. It names the kernel profile and carries no source text or host code. Version 8 adds paths for local nominal sites; version 9 also names a foreign site's producer ID and exact package digest. Site paths can expose declaration keys and are not access-control secrets. Ownership and usage contracts travel separately. The consumer checks the terms under the named profile.

Two packages can establish the same claim and have different digests. For example, the [reference compiler](running-compiler.md#exporting-a-proof-from-source) reduces `identity Unary Unary.Zero` to `Unary.Zero` before writing the claim. The [fixture](../examples/closed-identity.cbor) preserves the call. Replaying the reduced proof checks the result. To check the definition of `identity` itself, read the source or replay a package that includes the definition and its body.

The bytes are deterministically encoded CBOR. Every integer and length uses its shortest head. Lengths are definite. The package uses unsigned integers, byte strings, text strings, and arrays only. A decoder rejects any other encoding of the same data, so equal packages have equal bytes. [Deterministic CBOR, RFC 8949 §4.2.1](https://www.rfc-editor.org/rfc/rfc8949.html#section-4.2.1) · [CDDL, RFC 8610](https://www.rfc-editor.org/rfc/rfc8610.html)

```cddl
package = ["sigmal-proof", 1, profile: tstr, [* import],
           [* family], [* definition], claim: term, evidence: term]
package-v8 = ["sigmal-proof", 8, profile: tstr, [],
              sites: [+ bstr], [* family], [* definition],
              claim: term, evidence: term]
package-v9 = ["sigmal-proof", 9, profile: tstr, [],
              sites: [+ (bstr / foreign-site)], [* family], [* definition],
              claim: term, evidence: term]
foreign-site = [producer-id: tstr, producer-digest: bstr .size 32,
                site-path: bstr]
import = bstr .size 32
family = [header: [* term], result: term, [* constructor]]
constructor = [key, fields: [* term], result: term]
definition = [type: term] / [type: term, body: term]

term = [0, uint]              ; variable, counted from the nearest binder
     / [1, uint]              ; definition, by position in the package
     / [2, uint]              ; universe at a finite level
     / [3, term, term]        ; product: domain, codomain under one binder
     / [4, term, term]        ; lambda: domain, body under one binder
     / [5, term, term]        ; application
     / [6, term, term, term]  ; let: type, value, body under one binder
     / [7, [* [key, term]]]   ; record type
     / [8, term, [* [key, term]]] ; record value with its type
     / [9, term, key]         ; projection
     / [10, uint]             ; family, by position in the package
     / [11, uint, key]        ; constructor of that family
     / [12, uint, uint, [* term], term, [* [key, term]], [* term], term]
     / [13, uint]             ; local symbol site
     / [14, uint, uint]       ; family of an import: import, position
     / [15, uint, uint, key]  ; constructor of that family
     / [16, uint, uint]       ; definition of an import: import, position
     / [17, uint, uint, uint, [* term], term, [* [key, term]], [* term], term]
     / [18, term, term, uint] ; numeral: zero, successor, count
     / literal                ; compact literal, form 19
     / [20, term]             ; universe whose level is a term

key = [0, tstr] / [1, uint / bstr] / [2, bstr] / [3, uint]
```

Form 12 is an eliminator, and form 17 an eliminator for a family of an import. In versions 1 through 4, the fields after the family are the motive level, the parameters, the motive, one branch per constructor key, the indices, and the scrutinee. [Version 5](#inferring-a-match-level-in-a-package) can omit the motive level. The four key forms are a text symbol, a natural-number symbol, a byte-array symbol, and a local site. A natural-number symbol above 2⁶⁴ − 1 is the byte string of its big-endian digits, at least nine bytes with a nonzero first byte, as in a [literal](#a-compact-literal-in-a-package). A definition with one item is opaque. A second item gives its transparent body.

The reader checks the scope of every decoded term before type checking. For a package with imports, it first [resolves the declaration positions](#importing-another-package).

Replay checks the universe of each complete family header and constructor signature by closing its checked levels over the telescope from right to left. Checking each domain separately is insufficient: a later domain may have a symbolic level whose successor cannot be bounded over an earlier parameter. This check also applies to a family with no constructors.

- Each entry of a telescope is in scope for the entries after it. The family result and constructor signatures see the whole header, including any indices. A record field type sees the earlier fields.
- A family’s header can name earlier families. Its constructor types can also name the family itself. A constructor reference needs a family whose constructors are already declared. Version 1 places the entire family list before the definition list, so [no definition is in scope inside a family](#a-constructor-field-that-uses-an-imported-type).
- A definition can refer to every family and to earlier definitions. The claim and evidence are closed over the whole package.
- Record keys, constructor keys, and branch keys are distinct within their list. An eliminator has exactly one branch for each constructor key of its family.

The reference writer uses these ordinary definitions for a closed standard `List U8` with at least 32 elements. It defines `List.Cons U8` once per distinct byte sequence, then writes the list from its tail in chunks of at most 32 cells. Each chunk refers to the preceding definition, and the evidence refers to the last one. Repeated equal closed lists refer to the same final definition. The reader checks each definition from a fresh depth and reconstructs the same ordinary list. A 1 KiB list containing all 256 byte values four times uses a version 2 package with 33 definitions. Shorter lists keep their existing inline encoding. Family declarations keep their lists inline because definitions are not yet in scope. A byte list of at least 48 cells inside a family declaration reports a resource limit before the writer recurses into it. A proof library appends its exported value as the last definition, after any byte-list chunks; its final evidence refers to that definition.

Version 1 stores a resolved declaration before the [parameter split](core/kernel-inductives.md#inferring-the-parameter-prefix). Each checker derives the longest uniform prefix by conversion under the package’s profile and pinned dependencies. It records that split in the checked declaration, removes the index binders from the constructor signatures, and [checks those signatures again](core/kernel-inductives.md#replaying-the-recorded-split). If a comparison runs out of resources, replay remains incomplete. The checker cannot publish a shorter prefix.

For example, `Same A x y` has three header binders. In the encoded result `Same A x x` of `Refl`, the arguments have variable numbers 2, 1, 1. Only `A` and `x` are uniform. Removing the binder for `y` changes the numbers to 1, 0, 0. Using the old numbers in the checked constructor would change which variables they denote.

The [195-byte package](../examples/closed-identity.cbor) for the [closed identity unit](../examples/closed-identity.sigmal) declares `Unary` and `Same`, defines `identity` with its body, and gives the claim `Same Unary (identity Unary Zero) Zero` with evidence `Refl Unary Zero`. The [Rust fixture](../examples/proof-package.rs) encodes and decodes the package. Agda reconstructs its missing lambda annotations and checks that the declarations and core term equal those read from [Sigmal source](core/kernel.md#reading-the-proof-from-sigmal-source). The test repeats the comparison with both endpoints set to the successor of zero.

The [reference compiler](running-compiler.md#replaying-a-proof-from-bytes) checks these bytes against an independent request for `Same Unary Unary.Zero Unary.Zero`. The request and the package define `Unary` and `Same` separately. Their structural declarations agree, and the producer’s application reduces to the requested endpoint. Run the Rust fixture with `--binary` to reproduce the package.

Constructor keys keep their [exact scalar sequences](core/symbols.md#text-derived-symbol-identity) when the reader prints a term for Agda. For example, U+0000 followed by the digit `1` must remain distinct from U+0001. In Agda, `"\01"` denotes the latter. The fixture prints the two scalars as `"\x0\x31"` and checks the characters Agda reads back. These escapes belong to the fixture’s Agda output. [Sigmal source escapes](core/source-literals.md#escapes-and-line-endings)

A definition carries its declared type and, when transparent, its body. The reader preserves the domain of each lambda in the body. The checker compares the inferred function type with the declaration by conversion. In a second package only the first lambda of `identity` changes, from `A : $ { 0 }` to `A : $ { 1 }`. Both versions pass the scope check. Replay rejects the changed definition even though substituting the declared domain would make the proof pass.

The fixture rejects nine malformed encodings, including a two-byte spelling of 23, an indefinite-length array, a map, and trailing bytes. Six changed packages fail the scope check. They name an unknown constructor key, a family or a definition past the end of its list, a variable with no binder, an unknown term form, and version 7. A record type whose second field names the first field passes, and one that names a missing binder fails. An eliminator with a branch for only one of the two constructors of `Unary` also fails.

The [scope tests](../examples/proof-package.rs) use slot zero in three contexts. In a record type’s second field it names the first field. In a record value’s second entry it needs an enclosing binder, which a surrounding `let` can supply. In the `Next` branch of an elimination over `Unary`, two lambdas bind the child and the recursive result. Slot one then names the child. A bare slot zero at the root of the branch has no binder in this closed example.

In the [predecessor proof](running-compiler.md#checking-predecessor-without-a-recursive-call), the source checker keeps only the field binder for `Next k => k`. When writing the package or comparing this arm with a full branch, the compiler restores the [hypothesis binders](core/kernel-inductives.md#generating-the-branch-hypotheses) after all the fields and before any arguments of the returned function. The reader checks the complete branch type even when the body ignores a hypothesis. The [Agda test](../examples/EliminationReplay.agda) rejects the abbreviated branch. With both arguments present, it proves that two beta steps return the child without inspecting the recursive answer.

### Referring to a standard family

The Rust compiler experiments with version 2 of the package under the `first` profile. For example, the evidence for `42 : Nat` fits in version 1’s literal form. The claim needs a way to name the [standard type itself](core/kernel.md#recognizing-an-imported-natural-number-type). Declaring a structural family with constructors `Zero` and `S` would give the claim a different type.

The experimental format keeps the version 1 terms and adds a choice in the family list.

```cddl
package-v2 = ["sigmal-proof", 2, "first", [* import],
              [* (family / profile-family)], [* definition],
              claim: term, evidence: term]
profile-family = ["profile", "Nat" / "Int" / "Rat" / "Bool" / "Unit" / "Sym" /
                            "Text" / "ByteString" / "CString" /
                            "List" / "Vec" / "Option" / "Fin" / "Scalar" / "Holds" /
                            "Result" / "BoundsError" / scalar]
scalar = "U8" / "U16" / "U32" / "U64" /
         "I8" / "I16" / "I32" / "I64" / "Float32" / "Float64"
```

For example, the compiler writes the following package for `42`. The claim `[10, 0]` refers to family slot zero. The evidence `[19, [0], 42]` has the type that the profile assigns to natural literals.

```json
["sigmal-proof", 2, "first", [], [["profile", "Nat"]], [],
 [10, 0], [19, [0], 42]]
```

Role names are exact. Two slots for the same role name the same type, even across imports. A package cannot supply a replacement declaration or a brand. For the [three base families](core/kernel.md#checking-the-compact-families), the constructor keys are the text symbols `Zero` and `S` for `Nat`, `False` and `True` for `Bool`, and `unit` for `Unit`. Constructor references and eliminators use the ordinary scope and type checks.

The next roles identify the [literal types](core/kernel-literals.md#replaying-a-payload), the [families in their signatures](../examples/sequence-types.sigmal), the [vector](../examples/vector-lookup.sigmal) and [optional result](../examples/list.sigmal) used by the list library, and the [result and error types](../examples/vector-lookup.sigmal) used by `checkIndex`. The reader supplies each type’s standard brand. For `Text` and `ByteString` it also supplies the record type that `Wrap` expects. Older version 2 readers reject unfamiliar roles. Version 1 has no profile slots.

| Role | Public constructor keys |
| --- | --- |
| `Int` | `Nonnegative`, `NegativeStep` |
| `Rat` | `Make` |
| `Text`, `ByteString` | `Wrap` |
| `CString` | `End`, `More` |
| `List`, `Vec` | `Nil`, `Cons` |
| `Option` | `None`, `Some` |
| `Fin` | `First`, `Next` |
| `Scalar` | `Make` |
| `Holds` | `Yes` |
| `Result` | `Err`, `Ok` |
| `BoundsError` | `OutOfBounds` |

For example, the constructor reference for `Int.NegativeStep` has type `Nat -> Int`. The producer supplies only the natural argument. To check a match, the reader recovers the hidden arguments from the profile and checks the written parameters, indices and branches against the resulting family. The package cannot insert another brand into the parameter list.

The reader takes each family’s type from its checked declaration. In particular, `List` takes a type, `Fin` takes a natural number and `Holds` takes a Boolean. In a match on `List (Fin 256)`, the parameter list contains `Fin 256` and the index list is empty. In a match on `Fin n`, the parameter list is empty and the index list contains `n`. Omitting either argument changes what the branch checker can assume and fails replay. The [C string encoder](running-compiler.md#checking-an-encoder-for-every-c-string) uses both families.

A match on `Vec A n` has one parameter `A` and one index `n`. The reader rejects a package that puts both in the parameter list. Although `Vec` and `List` share the constructor keys `Nil` and `Cons`, replacing `Vec.Nil A` with `List.Nil A` changes the result type. The [round-trip proofs](running-compiler.md#converting-between-lists-and-vectors) use both families. The result of `list.head A xs` has type `Option A`, with one parameter and no indices.

These roles identify types. A package still carries the checked bodies of functions such as `list.toVec` and `bytes.toVec` where they survive reduction. A claim that calls a different implementation has to convert to the same type. For instance, the [byte-string proof](running-compiler.md#reading-a-byte-string-as-a-vector) defines its own octet conversion. The reader checks that it agrees by reduction with the standard function used in the claim.

In a match on `Result (Fin n) BoundsError`, the parameter list contains both `Fin n` and `BoundsError`, in that order. The index list is empty. An `Ok` arm binds a position and an `Err` arm binds the error. The [range example](running-compiler.md#checking-the-last-element-and-the-end-of-a-range) checks both results at the same type. A separately branded error with a constructor named `OutOfBounds` would give a different type.

A package can supply the bound before the index. For example, the [page checker](running-compiler.md#exporting-a-page-checker) uses form 5 to apply the complete `checkIndex` lambda to 65,536. The Rust writer uses this representation for a pending call at a closed bound of three or more. Smaller bounds take fewer bytes when expanded. The reader checks the lambda and every arm before applying it. It can reuse the standard implementation only when both the inferred type and the function itself convert to the checked definition. A different function with the same signature keeps its own behavior.

The [import test](#importing-another-package) puts the page record in a definition slot. A client identifies the package by digest, projects `at` and applies it to 65,535. The result must agree with a direct check of that offset. Changing only the argument in the proof to 65,536 gives a bounds error in place of the last position, so replay rejects the proof.

A closed position in `Fin n` can travel as a constructor term or as an application of the [position function](../examples/fin-position.sigmal) to two natural numbers. The Rust writer uses the function for chains of 16 or more `Next` constructors to bound the nesting depth. It includes the function body in the term, so the reader needs only the usual application and induction rules. The [low byte example](running-compiler.md#checking-the-low-byte-of-1) checks a position obtained from `lowBits` against one built by induction. The [257-bit example](running-compiler.md#replaying-a-257-bit-position) uses the same function with a larger argument. Both arguments use the [natural number encoding](#where-the-integer-encoding-changes) regardless of the reader’s pointer width.

The [premise of `Rat.Make`](../examples/rational-profile.sigmal) requires a positive denominator and a fraction in lowest terms. When a numerator or denominator is unknown, the writer expands a suspended call to `gcd` into the [checked recursive definition](../examples/bounded-euclid.sigmal). The reader can check that definition with the ordinary rules for functions and induction. It rejects a constructor signature that replaces the premise with `Eq Bool Bool.True Bool.True` for all inputs.

The writer can use [form 19](#a-compact-literal-in-a-package) for a closed value. For example, `0.500` gives `[19, [2], [[0, 1], 2]]`. A denominator larger than 2⁶⁴ − 1 requires the ordinary constructor application. For `1e-40` the writer passes 10⁴⁰ as a `Nat` to `Rat.Make`. It also keeps the application when the proof of lowest terms is a variable. Replacing that variable with the standard witness could change the checked value.

A scalar slot names a type. The package can use it as a parameter, field or result type and supply [closed literals](#reading-words-and-floating-point-bits) of that type. The representation is private. The scope checker rejects constructor references and eliminators on a scalar slot, including a match with no branches. A private constructor still gives the type inhabitants.

### Referring to a scalar conversion

Suppose a library exports `.machine.lowByte` and a client supplies the input word. Experimental version 3 of the `first` profile’s package format adds one term to version 2. The term `[21, "lowByte"]` denotes a function of type `U32 -> U8`. The package below exports that function directly.

```json
["sigmal-proof", 3, "first", [], [["profile", "U32"], ["profile", "U8"]], [],
 [3, [10, 0], [10, 1]], [21, "lowByte"]]
```

Form 21 takes exactly one text string. The [profile table](../examples/package-scope.rs) fixes each spelling and its full signature. Ordinary application (form 5) supplies one argument at a time. The reader never looks up this name in the client’s environment. An import cannot add a function to the table or change a reduction rule.

| Name | Input and result | Operation |
| --- | --- | --- |
| `widen`, `widen16`, `widenWord` | `U8 -> U32`, `U16 -> U32`, `U32 -> U64` | Fill the new bits with zeros. |
| `widenI8`, `widenI16`, `widenI32` | `I8 -> I32`, `I16 -> I32`, `I32 -> I64` | Copy the sign bit into the new bits. |
| `lowByte`, `low16`, `lowWord` | `U32 -> U8`, `U32 -> U16`, `U64 -> U32` | Keep the low bits. |
| `toBitsI8`, `toBitsI16`, `toBitsI32`, `toBitsI64` | Signed to unsigned at the named width | Keep every bit. |
| `fromBitsI8`, `fromBitsI16`, `fromBitsI32`, `fromBitsI64` | Unsigned to signed at the named width | Keep every bit. |
| `toBits`, `toBits64` | `Float32 -> U32`, `Float64 -> U64` | Keep every bit, including the sign of zero and NaN payloads. |
| `fromBits`, `fromBits64` | `U32 -> Float32`, `U64 -> Float64` | Interpret the bits in the corresponding format. |

The [Sigmal definitions](../examples/machine-casts.sigmal) use the same [branded scalar types](#reading-words-and-floating-point-bits) as the literal reader. For example, `lowByte` opens the word with `Pack`, selects `lo.lo` and packs the resulting eight bits as a `U8`. The compact evaluator folds a conversion only when it has the input bits. An unknown operand leaves an application, even in a dependent claim. The second pass checks the functions at the signatures above and replays the judgment with those ordinary definitions. Both passes share one budget.

The first pass must also recognize each conversion as a known lambda. For example, `lowByte` and `\ (x : U32) -> U8 = lowByte x` convert because unfolding `lowByte` and reducing the application gives the same body. With an unknown `f : U32 -> U8`, the analogous comparison still fails. [Conversion and proofs](core/type-system.md#conversion-and-proofs)

### Referring to a symbol constructor

A `Sym` slot names the standard symbol type. Its representation is private. The scope checker rejects constructor references and eliminators on this slot, including an empty match.

Version 3 lets a package refer to three [checked functions](../examples/symbol-adapters.sigmal) that produce symbols. The reader uses the same definitions as the source checker.

| Form 21 name | Type |
| --- | --- |
| `TextSym` | `Text -> Sym` |
| `NatSym` | `Nat -> Sym` |
| `BytesSym` | `ByteString -> Sym` |

For example, the package for `.std.core.NatSym 65` applies the function to a natural literal.

```json
["sigmal-proof", 3, "first", [], [["profile", "Sym"]], [],
 [10, 0], [5, [21, "NatSym"], [19, [0], 65]]]
```

Changing only the name to `BytesSym` fails the argument check. Changing the argument too, to the byte string `b"A"`, gives a different key of the same type. No form 21 name creates a local symbol. Its identity needs [evidence for the declaration site](#a-local-key-behind-a-re-export).

### Referring to a word operation

Form 21 also names the [binary operations](../examples/word-operations.rs) on the eight integer types in `.machine`. Each takes two operands of the same type `W`. A comparison returns the standard `Bool`. Every other operation returns `W`.

| Operation | Unsigned name | Signed name | Result |
| --- | --- | --- | --- |
| Arithmetic | `wrapAdd`, `wrapSub`, `wrapMul` | Same | Sum, difference or product modulo 2 raised to the word width |
| Bitwise | `bitAnd`, `bitOr`, `bitXor` | Same | Combine each pair of corresponding bits |
| Shift | `shiftLeft`, `shiftRight` | Same | Shift by the second operand modulo the width. Fill with zeros except on signed right shift, which copies the sign bit. |
| Comparison | `eqWord`, `ltWord` | `eq`, `lt` | Equality or strict order at the operand type |

Append `8`, `16` or `64` for `U8`, `U16` or `U64`. Leave the name unchanged for `U32`. For signed words append the full type name, including the `I`. For example, `[21, "ltI8"]` has type `I8 -> I8 -> Bool`. The reader rejects `ltWordI8`, `wrapAdd32` and any other spelling outside the table.

Each application supplies one operand. This term adds two to a word that the client will supply.

```json
[5, [21, "wrapAdd"], [19, [3, 32, 0], 2]]
```

The [checked definitions](../examples/machine-words.sigmal) read the private bit trees from the least significant bit up. They wait for both words before building the result. Addition carries one bit between steps. Subtraction complements the second input and starts with carry one. Multiplication doubles the product of the remaining bits and adds the other factor when the low bit is set. Packing keeps only the requested width.

As with conversions, the function and its partial application have known lambda bodies. For example, `wrapAdd 2` converts to `\ (x : U32) -> U32 = wrapAdd 2 x`. Exchanging the operands requires a proof. A reader must check applications that the writer would have folded, including a product of two literal words.

### Reconstructing a nominal record

The [packet reader](running-compiler.md#importing-a-packet-reader) accepts a function `f` and a packet whose field `Cell` has type `$ { f n i }`. The [wrapper](core/kernel-inductives.md#expansion-of-a-nominal-record) lives at the universe of the record payload. Its level still mentions `f`. A family slot has no access to that binder, and adding a parameter to the declaration would change the type that a client must supply.

Experimental version 4 of the `first` profile adds three terms. Every operand is a term in the surrounding scope. The forms introduce no binders, so a motive or branch that binds an argument still contains its own lambda.

| Form | Checked meaning |
| --- | --- |
| `[22, b, R]` | The type `W b R` |
| `[23, b, R]` | The constructor `Wrap` with both parameters supplied, of type `R -> W b R` |
| `[24, x, P, a]` | Eliminate `x` with motive `P` and the single branch `a` for `Wrap` |

For forms 22 and 23, check `b : Sym` and check that `R` exposes a structural record type. Use the [record formation rule](core/kernel-records.md#declaring-the-length-and-position-directly) to obtain its exact sort `U L` in this context. Build the usual two-parameter declaration `W` at that sort. The package supplies no level or constructor signature. When the same syntax occurs under a different binder, the reader must use that binder’s type. Apply the constructor to a payload with ordinary application (form 5).

For form 24, infer the type of `x`. Require the exact wrapper declaration, including its parameter telescope, constructor key and signature. Take its level, brand and payload from that checked instance. An unrelated one-constructor family with a field of type `R` fails this check even if the constructor is named `Wrap`.

Check `P : W b R -> U M` for one inferred level `M` independent of the subject. The branch must have type `(r : R) -> P (Wrap b R r)`. Check it even when the subject is already a constructor application. The result has type `P x` and uses the ordinary [constructor step](core/kernel-inductives.md#computing-one-constructor-step). To read a field, the source checker can use the constant motive returning `R`, the identity branch, and a projection from the result. A match with a projection *inside* the branch retains that distinction.

For example, let `b` stand for the term `[5, [21, "TextSym"], [19, [4], "Box"]]` and `R` for `[7, []]`, the empty record type. This judgment also checks when the consumer supplies the type `&@ Box {}` through a closed family declaration.

```text
claim     [22, b, R]
evidence  [5, [23, b, R], [8, R, []]]
```

Changing the brand in the evidence alone invalidates the proof. Changing it in both terms proves a different claim. These forms do not encode an arbitrary inferred universe as a term or establish the provenance of a local symbol.

### Inferring a match level in a package

Experimental version 5 permits form 12 without its unsigned motive level:

```text
[12, family, parameters, motive, branches, indices, scrutinee]
[17, import, family, parameters, motive, branches, indices, scrutinee]
```

The older forms remain valid in version 5. Versions 1 through 4 reject either shortened form. The reader checks the motive and infers its level from the resulting type, then checks every branch at that motive. The inferred level must be independent of the scrutinee and its varying indices. No value supplied by the package can override it.

The writer uses the shorter form when the inferred level is symbolic or exceeds 2⁶⁴ − 1. This covers a match returning a type in `$ { u }`, a match whose result type is bounded jointly by two universe parameters, and a concrete level above the unsigned 64-bit range. [The source example](../examples/level-telescope.sigmal) exports a match that returns its stored type at level `u`. A version 4 package with the shorter form fails the scope check.

### Replaying an inferred universe level

Version 6 adds form 25 for a universe whose level contains an inferred bound or maximum. Its operand uses a separate level grammar:

```cddl
inferred-sort = [25, level]
level = [26, term]           ; a finite Nat expression
      / [27, count: uint, level] ; count positive successors
      / [28, level, level]   ; maximum
      / [29, domain: term, level] ; bound over one fresh variable
```

The reader checks the operand of form 26 at `Nat`. It checks the domain of form 29 as a type in the outer scope, then checks its body with one new variable. It builds the bound, maximum and successors using the kernel's existing level rules. The package cannot supply a new reduction rule or assert that an arbitrary expression is a level. Form 27 requires a positive count; expansion consumes the checking budget before it creates successors. Nested level forms count toward the kernel's depth limit. Earlier package versions reject all five new forms.

For example, `[29, [10, 0], [26, [0, 0]]]` denotes the bound of `n` over `n : Nat`, where family slot zero is the standard `Nat`. The checker can use `[25, ...]` as the type of `(n : Nat) -> $ { n }`; it reconstructs and compares that type rather than trusting the annotation. [The independent replay test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/replay.rs) also checks successor and maximum forms, and rejects a level with a non-`Nat` finite operand, an unbound variable, an oversized successor count, or excessive nesting.

### Replaying an open record key

Version 7 adds `[4, binder]` as a key. The unsigned binder index names a local `Sym` variable already in scope. The scope checker rejects an out-of-range index, the wrong package version, or this key in a constructor or match arm. Source imports still require a concrete key. The replay checker also verifies that the indexed local has type `Sym` and is a rigid variable.

The first profile permits this key in a row or record with exactly one field and in a projection from that field. A row with another field could acquire duplicate keys after substitution, so both the source checker and package reader reject it. Applying the enclosing function replaces the key in the row, record and projection together. The [generic record example](running-compiler.md#checking-records-with-open-symbol-keys) can therefore pass through a higher-order function or an imported checked package before its caller supplies a concrete key.

### Selecting the package version

The reference writer keeps the earlier encoding for a wrapper when it can name the closed family in a slot. It uses version 4 for a wrapper whose declaration captures variables or whose level needs an inferred bound or maximum. It also uses form 24 when the wrapper’s motive level cannot be written as a 64-bit unsigned integer. A remaining match with a symbolic or wider motive level requires version 5. A universe containing an inferred bound or maximum requires version 6. An open record key requires version 7. A proof package containing its own local symbol sites uses version 8; a package citing a registered portable producer's site uses version 9. In the absence of these forms, a symbol constructor, scalar conversion or word operation that survives reduction requires version 3. Otherwise a profile family slot requires version 2 and the remaining judgments use version 1. For example, `.machine.lowByte 298` still produces the version 2 package for the byte 42.

A package through version 7 may import its own version or an earlier one. A reference to a version 3 library therefore needs version 3 even when its claim contains no profile function. The [linker](#importing-another-package) checks every edge, including repeated visits to the same digest. Each family reference, profile function, nominal record term, shortened eliminator and inferred universe term must be legal in the package that contains it. A version 4 client cannot authorize form 22 in a version 3 dependency or a shortened eliminator from version 5. The joined package keeps the root version. Versions 8 and 9 have empty digest import lists. Version 9 identifies foreign sites in its site table and requires their producers as separately registered portable packages. The [Agda translator](../examples/proof-package.rs) accepts only version 1.

### Carrying a unit's own nominal sites

The reference writer lists the paths of the package's own local sites in first-use slot order. Form `[13, n]` and key `[3, n]` refer to entry `n`. A path starts with the exact bytes `sigmal-local-site-v10` and contains the normalized declaration's structural path. The reader rejects an empty table, a repeated path under the same producer, an unknown path prefix, an invalid first part tag, or an out-of-range slot. It permits an unused entry and keeps the rest of each path opaque. The writer rejects a site introduced by a source-backed dependency or the profile; version 9 accepts a site from a registered portable producer.

The path prefix has its own version, separate from the proof-package format. Site-path version 10 omits anonymous bindings without introductions when numbering later sites. Removing an earlier anonymous sibling with an introduction can let a later site take its ordinal, so resolver mappings remain scoped to pinned source and dependency snapshots. Packages carrying older paths fail validation, their forwarders need republishing, and saved interfaces with those paths fail verification. Rebuild persisted mappings using the previous prefix.

The resolver selects one logical unit ID for a portable package. Replay creates a distinct site for each table entry and binds it to that ID before checking the claim and evidence. The table asserts the paths supplied by this package; replay proves the terms well typed, but it cannot recover the producer's source from those assertions. A host must scope any persisted `Lookup::Local` mapping for that unit to the pinned package bytes. Equal paths across package revisions do not prove unchanged owners. Installing identical bytes under two different IDs gives distinct local brands. Changing an unrelated field may change the package digest while leaving each unchanged site's path intact.

Version 8 works as a portable compile unit with its own checked claim. Claim evidence and digest imports have no selected owner for these sites and reject the package. Ownership contracts remain separate; a portable package does not grant one. The [Rust example](running-compiler.md#importing-a-package-at-its-own-claim) checks two same-shaped nominal types and rejects a value of the wrong type after source-free import.

Version 9 retains that own-site form and adds `[producer ID, SHA-256 of producer package bytes, site path]` for a foreign site. The writer emits it only for a site loaded from a registered portable producer. The reader requires that producer under the same logical ID, checks its exact package digest, checks the producer package, and finds the path in the producer's checked site table. It reuses the resulting kernel site; it cannot mint the foreign identity from a claimed path. Missing or source-backed producers, changed package bytes, absent paths, and duplicate entries fail. Equal paths under different producer IDs remain distinct. An unchanged site path may survive an unrelated source edit, but the forwarding package must be republished when the producer package digest changes. A package containing only foreign sites can also serve as claim evidence when those producers are registered. These references convey nominal identity, not an ownership contract or an access-control grant.

### A lambda as the proof

A package can present the identity function itself as evidence. Its claim is the type `\ (A : $ { 0 }) -> A -> A`. The three empty arrays stand for imports, families and definitions. The complete package takes 50 bytes in deterministic CBOR.

```text
["sigmal-proof", 1, "first", [], [], [],
 [3, [2, 0], [3, [0, 0], [0, 1]]],
 [4, [2, 0], [4, [0, 0], [0, 0]]]]
```

Form 4 stores `[4, A, t]`. To reconstruct the [core lambda](core/index.md#abstract-grammar), check `A` as a type in the current context. Extend the context with a fresh parameter `x : A` and infer `t : B` there. Infer the universe of `B` and apply the ordinary [product formation rule](core/universes.md#checking-a-symbolic-product-level) before building `(lam x A B t)` with type `(Pi x A B)`. A dependent level above the first profile’s bound rejects the lambda even if its body checks. Both `B` and `t` are already under the binder. Inside the second lambda above, slot 0 names the value to return and slot 1 names its type `A`.

Apply the same rule to every occurrence of form 4, including a lambda inside another term. The body uses [annotated core syntax](core/index.md#abstract-grammar). For example, a record literal carries its record type and a constructor reference identifies its family. Check the completed term against any required type by [conversion](core/kernel.md#checking-rules). A local definition inside `t` substitutes its initializer into the inferred result type when leaving scope. The parameter `x` stays bound. The inferred annotation adds no bytes to the package.

The [Agda fixture](../examples/PackageLambdas.agda) proves two facts for the finite function fragment. A checked domain and a typing derivation for the body suffice to type the completed lambda. If the same body checks at two result types under that domain, the two annotations give convertible lambdas.

Reconstruction alone establishes neither the package claim nor the caller’s request. The fixture binds each definition in order and ends with `let proof : claim = evidence in proof`. It checks this whole term against the [caller’s independently supplied type](#checking-the-theorem-the-caller-asked-for) in the checked family context. In particular, a wrong claim cannot pass just because the evidence would check at the caller’s type.

The reader keeps both written domains. The [replay test](../examples/check-identity-source.sh) checks the result against the independently declared identity type. Changing the first lambda’s domain to `[2, 1]` leaves every reference in scope but fails replay. Even a constant function returning `$ { 0 }` at the claimed type `$ { 0 } -> $ { 1 }` fails if the lambda declares its unused argument at `$ { 1 }`.

#### A lambda in function position

Here the evidence applies the identity function to `U 0`. The claim `U 1` describes the result of the call. It supplies no product for the lambda.

```text
["sigmal-proof", 1, "first", [], [], [],
 [2, 1],
 [5, [4, [2, 1], [0, 0]], [2, 0]]]
```

Under `x : U 1`, the body `x` has type `U 1`. The function therefore has type `U 1 -> U 1`, and the argument `U 0` checks. Changing the domain to `U 0` makes the argument fail. Even a constant function must receive a well-typed argument. In `[5, [4, [2, 1], [2, 0]], [5, [2, 0], [2, 0]]]`, the argument applies `U 0` to itself. Reject it before a reduction can discard it.

The result type can also depend on the argument. Take the [identity function](#a-lambda-as-the-proof) above and raise its outer domain to `U 1`. Its type becomes `(A : U 1) -> A -> A`. Applying it to `U 0` gives a function of type `U 0 -> U 0`. The [tests](../examples/check-identity-source.sh) also pass a lambda as an argument and check a claim that computes to this product.

#### A function type behind two aliases

Keep the evidence above. Give the identity type a name `T`, then define `Alias` as `T`. The package now has two definitions and claims `[1, 1]`, a reference to `Alias`.

```text
["sigmal-proof", 1, "first", [], [],
 [[[2, 1], [3, [2, 0], [3, [0, 0], [0, 1]]]],
  [[2, 1], [1, 0]]],
 [1, 1],
 [4, [2, 0], [4, [0, 0], [0, 0]]]]
```

The checker infers the same function type as before. It unfolds `Alias` and `T` during conversion. Changing the declared universe of `T` to `[2, 0]` fails when checking the definition. Changing the lambda’s first domain to `[2, 1]` fails when comparing the products.

The same rule works for a definition, a local initializer and a lambda under another binder. The [reader](../examples/proof-package.rs) assigns slots to the linked declarations in order, oldest first. Within a package definition, claim or proof, Agda converts a slot `i` to variable `d − 1 − i` at context depth `d`. Local variables already count from the nearest binder. In the test with [two imports](#importing-another-package), import 0 contributes one definition before import 1 supplies `T` and `Alias`. The client’s claim `[16, 1, 1]` becomes `[1, 2]`, and `Alias` now refers to `[1, 1]`.

#### A reference under two binders

Let slot 0 hold `T = U 0` and slot 1 hold `F = U 0 -> U 0`. Both have type `U 1`. Consider the claim `(x : T) -> (y : F) -> T`. Under `x` and `y` the context has depth four. The result reference `[1, 0]` names `T` at variable 3. Changing it to `[1, 1]` selects `F` at variable 2. Both claims are well formed.

| Result reference | Lambda body | Caller requests | Outcome |
| --- | --- | --- | --- |
| `T` | `x` | `T -> F -> T` | Accept |
| `F` | `x` | `T -> F -> F` | Reject the evidence |
| `F` | `y` | `T -> F -> F` | Accept |
| `F` | `y` | `T -> F -> T` | The proof checks at its own claim. The request fails. |

#### What the fixture checks

The Agda checker receives terms from the Rust reader. A verdict about the original bytes also depends on correct decoding, linking and slot assignment in Rust. The source comparisons and the [two-binder test](#a-reference-under-two-binders) check particular inputs. They leave correctness of the reader on arbitrary bytes open.

The fixture handles definitions, the claim and the evidence in the finite function fragment. The family, record and open-level fixtures cover narrower cases. An unsupported form, a missing [definition body](#when-a-library-omits-a-definitions-body) or an exhausted allowance leaves replay incomplete. A failed typing judgment rejects the package.

#### How deep a package can the fixture read?

The [CBOR reader](../examples/cbor-items.rs) allows 4,096 arrays on a path, counting the outer package and any empty array at the end. Each child needs at least one byte. If an array declares more children than there are bytes left in the input, the reader reports truncation before allocating space for the children. If the next array exceeds the nesting allowance, the check is incomplete. Version 1 sets no limit on nesting.

Linking leaves the depth of each surviving term unchanged. It rewrites references in place and appends declarations to flat lists. The [package test](../examples/proof-package.rs) places an imported definition reference under 4,094 local bindings. The package, the bindings and the reference use all 4,096 arrays. The linker must produce the same bytes as a package with the definition in place and a local definition reference at the bottom. Replacing the reference with variable 4,093 selects the oldest binder. Variable 4,094 is out of scope.

The printer stops earlier. For each term it translates for Agda, the printer allows 128 terms along a path and 262,144 visits in all. Printing a numeral counts the numeral, both constructor references and each expanded application. The deeply nested package passes linking and scope checking but exhausts the printer’s allowance. Its typing judgment remains open.

The checker gives [each normalization request](core/kernel.md#checking-raw-input) its own reduction allowance. Reconstructing a nested lambda can check the surrounding context again. These allowances do not bound the total work.

For example, define `D₀ = U 0` and `Dᵢ₊₁ = Dᵢ -> Dᵢ`. A [557-byte test package](../examples/proof-package.rs) claims `D₄₀` and supplies the identity function on `D₃₉`. The reader prints 40 products, each referring twice to the previous definition. Expanding `D₄₀` as a tree would create 2⁴⁰ occurrences of `U 0`. The test stops at the reader. A checker can share subterms or delay substitutions if it preserves binder scope and conversion. If it cannot finish within its resources, it must leave the check incomplete.

### Importing another package

An import is the SHA-256 digest of the imported package’s bytes. Forms 14 through 17 name a family, constructor, definition, or eliminated family of an import by the import’s position in the list and the declaration’s position in that package. An import supplies the declarations it lists itself. To use a declaration of a transitive dependency, a package imports that dependency directly. A client can use a proof exported as a definition. The import’s final claim and evidence contribute no declaration. [SHA-256, FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)

The [reference compiler](running-compiler.md#publishing-a-definition-by-digest) can publish a value as a library with no imports and one transparent definition `[A, v]`. Its final claim repeats the encoding of `A` and its evidence is `[1, 0]`. If ordinary helper definitions precede `[A, v]`, the exported value is the last definition, at index `k`, and the evidence is `[1, k]`. The corresponding reference keeps the version and profile, imports the library at position zero and declares no families or definitions. In `A`, local definition references (form 1) become imported references (form 16), while local family, constructor, and eliminator references (forms 10, 11 and 12) become forms 14, 15 and 17. Keys remain keys. The reference evidence is `[16, 0, k]`. Joining the two packages recovers the library’s original judgment. Other package layouts remain valid inputs to the general reader.

Libraries with no helper definitions retain their previous bytes. Regenerate a library and its pinned references if it contains a closed `List U8` of at least 32 elements: the chunk definitions change its bytes and digest.

A checker joins the declarations before it checks scopes and types.

1. Read the root package’s profile before following imports. Require every package to name exactly that profile. A checker that lacks the named profile reports incomplete replay.
2. Check that each import digest is exactly 32 bytes before requesting the package. A malformed digest is an error. Hash the received bytes. Missing bytes or a different hash leave replay incomplete.
3. Visit the root’s imports from left to right, visiting each package’s own imports the same way before placing that package. On first placement, append its families to the family list and its definitions to the definition list, preserving the order within each list. Record both starting positions and counts under its digest. Place the root last.
4. Reuse a completed package’s positions at every later occurrence of its digest. Keep every position in the importing package’s list, including duplicates. For example, in `[A, A, B]`, both 0 and 1 select A and 2 selects B.
5. Rewrite each reference to a declaration in its own package or a direct import. Check the local position against the selected package’s count, then add its starting position in the appropriate list. Check positions before narrowing them to host indices. With just one import, position 2³² is out of range even on a 32-bit host.
6. Check the scopes of the joined declarations and of each package’s claim and evidence. Keep the root profile, the two joined lists and the rewritten root claim and evidence. Encode the import list as `[]`.

This depth-first order fixes the [joined bytes](#declaration-positions-after-linking) for a successful link. Packages may arrive in any order. A cache hit uses the positions for this traversal, even if an earlier link placed the same digest elsewhere. If several independent faults prevent linking, the checker may report [one cause it established](compiler-library.md#what-a-request-returns).

In version 1 a [reference to a local symbol site](#a-local-key-behind-a-re-export) leaves replay incomplete even when the reference occurs only in an import.

A digest identifies package bytes. A [local symbol](core/symbols.md#identity-of-a-local-symbol) gets its identity from its logical unit and normalized declaration site. Two units can both number a site 0, and a change elsewhere in one unit can change its digest while preserving the site. To link form 13 or a local key `[3, n]` from a foreign producer, a checker needs evidence that relates each number to its original site. The [local reference check](core/symbols.md#checking-the-local-references-in-an-interface) shows how a reader with independent access to the producer can verify such a correspondence for one transparent declaration. For ordered pairs, [matching the entire value](core/symbols.md#recovering-the-meaning-of-a-private-slot) determines the keys used in that encoding. When [several declarations share a numbering](core/symbols.md#when-two-declarations-share-a-numbering), the checker needs their independently verified origins and the scope of that numbering. Version 1 has no field for that evidence. Version 8 asserts only its own sites under the resolver-selected ID. Version 9 can forward a site from a separately registered portable producer, pinned by ID, digest, and path. Neither version links local sites through ordinary digest imports. The [package reader](../examples/proof-package.rs) checks the syntax of local references in a single package and reports incomplete replay if asked to link them. [Replaying a nominal type](#replaying-two-nominal-types-with-the-same-payload)

For example, a library cannot use variable 0 in a claim with no enclosing binder. Its digest identifies the bytes exactly, even when those bytes encode an out-of-scope variable. The [fixture](../examples/proof-package.rs) rejects the same library on its own, through a direct import, and through an intermediate package. It repeats the check with an unknown constructor, an invalid C string, and a missing branch. A family in a sibling package cannot fill an undeclared slot in the library.

The result of a successful link is a package with no imports. The kernel then checks the declarations, the root claim, and its evidence. Because the digest covers the definitions, a library that changes a transparent body gets a new digest. A client pinned to the old digest then fails at step 2 and cannot replay its evidence against the changed definition.

The fixture splits the identity proof into a [library](../examples/identity-library.cbor) with `Unary`, `Same`, and `identity` and a [client](../examples/identity-client.cbor) that holds the claim, evidence and import digest. Run the fixture with `--library --binary` and `--client --binary` to generate the two inputs for the [reference compiler](running-compiler.md#supplying-a-proof-import). The [Sigmal consumer](running-compiler.md#using-a-proof-that-imports-a-library) matches the witness. The compiler tests compare its LLVM IR with a build from source and its re-exported proof with the proof checked from source. Linking the client gives the Agda replay text of the single package, byte for byte, and the identity script compares the two before it runs Agda. With no stored library, linking reports incomplete replay. A package that imports the library along three paths links to two families and one definition. References to a declaration the import only imports, to a fourth import, and to a second definition fail. An import that names another profile fails even if the root profile string is empty. The Agda fixture replays only packages naming `first`.

#### Declaration positions after linking

Two imports can share dependencies and list them in opposite orders. In the [linker test](../examples/proof-package.rs), each family has no parameters or indices, lives in `U 0` and has one nullary constructor. The constructor names below are text keys. The package, family and definition names are just labels for the example. All five packages use profile `first`. Each library has claim `U 1` and evidence `U 0`.

| Package | Import list | Family and constructor | Definitions in order |
| --- | --- | --- | --- |
| Common | `[]` | `S` with `Seed` | `s : S = Seed` |
| Side | `[]` | None | `T : U 1 = U 0` |
| Left | `[Common, Side]` | `A` with `L` | `x : S = s` |
| Right | `[Side, Common]` | `B` with `R` | `Y : U 1 = T`, then `y : S = Seed` |
| Root | `[Left, Right, Left, Common]` | None | `z : S = x` |

Root claims `S` and supplies `y`. It names `x` through its second occurrence of Left, so the initializer of `z` is `[16, 2, 0]`. The claim is `[14, 3, 0]` and the evidence is `[16, 1, 1]`. Switching the initializer to `[16, 0, 0]` gives identical joined bytes. Import position 4 is out of scope.

Now exchange Root’s first two imports and update the reference to `y` to `[16, 0, 1]`. Right visits Side first. Side contributes one definition and no family, so `S` still occupies family position 0.

| Joined result | Left first | Right first |
| --- | --- | --- |
| Package order | Common, Side, Left, Right, Root | Side, Common, Right, Left, Root |
| Families | `S, A, B` | `S, B, A` |
| Definitions | `s, T, x, Y, y, z` | `T, s, Y, y, x, z` |
| Initializer of `z` | `[1, 2]` | `[1, 4]` |
| Claim | `[10, 0]` | `[10, 0]` |
| Evidence | `[1, 4]` | `[1, 3]` |

Each output is 134 bytes. The first SHA-256 digest below identifies the output with Left first. The second identifies the output with Right first.

```text
0010e4835e8dbd54bebfc22e4836a341b55178579f297bc66c099f3df6179f4d
a6ef5d6818b0d1fb832b5a4aa60f41bba473c7f64f28e77cc440056645041d00
```

The Rust fixture keeps the current import path on an explicit stack. It releases each decoded package after placing its declarations and saving its claim and evidence for scope checking. A test links a chain of 4,096 imports. The reader uses separate stacks for [nested terms within a package](#how-deep-a-package-can-the-fixture-read).

#### A constructor field that uses an imported type

Suppose a library exports `T : U 1 = U 0` as its first definition. A client imports it at position 0 and declares a family with a constructor `Make` taking one field. The field type `[16, 0, 0]` resolves to the library’s definition, but that definition is out of scope. The same problem arises with `[1, 0]` if the client defines `T` itself. All families in the joined package precede even the first definition.

In this case the producer can put `[2, 0]`, the body of `T`, in the field type. A constructor field can also refer to an earlier family directly. This ordering constraint belongs to the version 1 package format. The [core declaration grammar](core/index.md#abstract-grammar) permits a checked definition before a family that uses it.

#### A local key behind a re-export

Two packages each export a record type with one field of type `U 0`. Both encode the field key as local slot 0. The two packages have different digests because one ends with `U 0 : U 1` and the other with `U 1 : U 2`. A third package forwards the first type through an imported definition. Call the forwarded type `R₁` and the second type `R₂`.

A client offers the identity function on `R₁` at the type `R₁ -> R₂`. Neither the client nor the forwarding package mentions a local slot. The checker still needs to compare the original field keys.

- If both paths lead to the same introduction, the two record types agree.
- If the introductions belong to distinct logical units, the two record types differ even when both units use the same normalized declaration and binder.

The [Agda comparison](../examples/SiteBindings.agda) proves these outcomes for the example once the checker has the two origins. Version 1 supplies neither origin. The [Rust reader](../examples/proof-package.rs) reports incomplete replay and names the first unresolved slot. With the same text key in both declarations and the imports pinned to the new bytes, linking succeeds. The [Rust test](../examples/proof-sites.rs) checks the linked references in the claim and evidence. It stops before kernel checking.

#### When two imports have identical bytes

Let a client import a record type from a library and also through a forwarder. The forwarder has one dependency and returns the library’s type unchanged. The client offers the identity function between the two types. The library uses local slot 0 for its field key.

| What the resolver establishes | Expected comparison |
| --- | --- |
| Both paths reach the same introduction in unit A. | Equal |
| The direct path reaches A. The forwarder reaches a copy in unit B. | Distinct |

The library bytes can be identical in both cases. The forwarder then contains the same digest in both cases, so its bytes and the client’s bytes also stay the same. Even a reader that sees every import position and every byte cannot always decide this comparison correctly. Version 1 reports incomplete replay.

The [Rust test](../examples/proof-sites.rs) also runs the example with two identical forwarders. Replacing the local key with the text key `x` lets the linker share one copy of each package. With a local key, a reader would need to follow each path back to the [original binding](core/symbols.md#identity-of-a-local-symbol). A table indexed solely by the forwarder’s digest and its import position would conflate the two readings.

The [Agda fixture](../examples/SiteBindings.agda) proves that any checker that always gives the correct comparison must distinguish these inputs (`Forwarded.Observation.distinguishes`). It also tests a proposed origin against independently checked declarations. The same origin can occupy different slots in two encodings. A claim that changes the unit or the owner fails. Missing evidence leaves the comparison pending. The fixture assumes the resolver has already established the origins. Version 8 covers sites introduced by the package's own selected unit. Version 9 covers a forwarded site when its producer is another registered portable package; the general source-backed case remains open.

#### Following a local reference across imports

Suppose two clients in one build import the same definition through different paths. Did both paths use the same inputs to check it? Comparing the keys alone cannot tell us. Two dependencies can forward the same key, and two dependencies with identical bytes can introduce different keys.

A reader with access to the pinned producer can check the correspondence in dependency order.

1. Recover the [consulted lookups](compile-units.md#when-a-resolver-redirects-a-dependency) from the producer’s check, including those used only for normalization or in a discarded initializer. Within one check, require the same resolved inputs for every use of a shared definition. Follow the usual [cycle rule](compile-units.md#requests-dependencies-and-cycles). A dependency of the source check can disappear from the encoded term.
2. For each introduction, recover its [owner and normalized definition](core/symbols.md#referring-to-a-site-in-its-own-normalized-declaration) with the introductions still bound. This determines the site before any caller specializes the definition. For a re-export, follow the selected dependency and export to its checked result. An opaque declaration exposes only what its checked interface establishes.
3. Identify which references [share a numbering](core/symbols.md#when-two-declarations-share-a-numbering). Check each slot against the independently established sites of its defining occurrences. One slot must have one meaning throughout that numbering. Several slots can refer to the same site. A consistent exchange of two introductions can preserve all internal type checks and still [change a client’s claim](#replaying-two-nominal-types-with-the-same-payload).
4. Use the recovered sites in the [dependency assignment](#interpreting-a-producers-dependency-references) and check the requested judgment. Compare keys by their origins. Neither the path length nor the private slot numbers enter that comparison.

Reject a contradiction, such as a slot required to denote two distinct sites. If the reader lacks evidence for a required correspondence, replay remains incomplete. An unused slot has no established meaning. Version 1 alone cannot supply the correspondence. The [prelude example](compile-units.md#which-sites-supply-the-prelude-brands) checks how a change of numbering affects the client’s reference to `Nat`.

In a later build, [changing a sibling definition](#when-two-import-paths-share-a-type-and-a-proof-dependency) can invalidate a proof while preserving a brand. Check the dependencies of each judgment before reusing it.

#### Checking two paths with a pinned resolver

The [Rust fixture](../examples/proof-sites.rs) takes an independent description of each logical unit. It lists the dependencies in order. Each exported record type has one field of type `U 0`. The description identifies the source of its key. A declaration either introduces a site or selects a definition from a dependency. All introductions in this example have the same normalized template and one binder. The resolver fixes the order of the declarations, so the unit and declaration position suffice to identify each site here.

The fixture rebuilds each package, including the dependency digests, and compares the bytes. A re-export can refer directly to an imported definition or encode its field key in a private slot. Each package has one numbering. Two encodings of a unit may choose different slots. They must agree on the original declarations and dependencies.

Libraries A and B have identical bytes. Each exports two declarations. Two forwarders each select the first declaration of their library. A third unit takes both forwarded types and exports them again, using slot 8 for the first field key and slot 3 for the second. A final forwarder selects the second export.

The client offers the identity function between two record types. The first two cases have identical bytes throughout, including the client. Only the resolver distinguishes the paths. A cache keyed by the client digest would give the same answer for both.

| Where the two paths end | Record types | Both keys in one record |
| --- | --- | --- |
| First declaration in unit A through both paths | Equal | Duplicate field |
| First declaration in A and first in B | Distinct | Two valid fields |
| First declaration in A, directly and through a forwarder | Equal | Duplicate field |
| First declaration in A, with private slots 0 and 7 | Equal | Duplicate field |
| First and second declarations in A | Distinct | Two valid fields |
| First export of the pair and first declaration in A | Equal | Duplicate field |
| Forwarded second export of the pair and first declaration in B | Equal | Duplicate field |
| First export of the pair and forwarded second export | Distinct | Two valid fields |

The [replay script](../examples/check-identity-source.sh) compares the generated keys, runs the [record checker](../examples/RecordKeyReplay.agda) for both columns, and checks the [identity function with an abstract type family](core/kernel-records.md#returning-a-record-unchanged). In all eight cases the function checks exactly when the record types agree.

The Rust tests also try to give one logical unit two different dependencies. The check fails even when both dependencies forward the same site and have identical bytes. The fixture assumes the resolver supplies the correct declarations and selections. It also handles [a claim that uses private slots directly](#reading-a-private-slot-in-the-claim-or-evidence).

#### Which declaration supplied a re-exported key?

Even a fixed graph of logical units leaves a choice. Library A exports two record types with different local field keys. Unit B imports A and re-exports one of those types. A client offers the identity function from A’s first type to B’s export.

If B writes a direct reference to an import, its body records both the import position and the selected declaration. If B instead writes the record type with private key slot 7, the selection disappears from the bytes.

| Independently checked source of B’s slot 7 | Comparison with A’s first type |
| --- | --- |
| A’s first declaration | Same field key. The identity function checks. |
| A’s second declaration | Distinct field keys. The identity function fails. |

The [Rust test](../examples/proof-sites.rs) keeps every package byte, logical unit and dependency edge fixed across the two snapshots. Each selection gives the same keys as the corresponding direct reference. Trying to use both selections for B in one snapshot fails.

Within this package’s single numbering, every use of slot 7 must agree. Identifying the declaration behind that slot requires independent evidence. A cache that records only the package digests and the graph of units would miss this change.

#### Reading a private slot in the claim or evidence

A package exports four aliases for two record types from a library. Each record type has one field of type `U 0`. The resolver has independently checked which library declaration supplies each key. The reader can now [recover the package’s numbering](core/symbols.md#recovering-the-meaning-of-a-private-slot) without knowing the slot numbers in advance.

| Definition in order | Source of the field key | Slot in the encoded record |
| --- | --- | --- |
| First | Library site A | 7 |
| Second | Library site B | 9 |
| Third | Library site A | 3 |
| Fourth | Library site A | 5 |

The [Rust fixture](../examples/proof-sites.rs) reads the slots from the definitions. It checks every definition, including any that the claim never uses. One slot cannot represent both A and B. A direct import reference must select the pinned declaration and contributes no private slot. The reader rebuilds the package and checks every byte, including the field types, import digests and lambda body.

Write `R(n)` for the record whose field key uses slot `n`. The package claims `R(a) → R(b)` and offers `λ (r : R(c)). r`. All three slots must have meanings in the table just checked. A slot used only in the claim or the evidence leaves replay incomplete, even if a dependency uses that number.

| Claim | Lambda input | [Replay](../examples/check-identity-source.sh) |
| --- | --- | --- |
| `R(7) → R(3)` | `R(5)` | Accept. All three slots denote A. |
| `R(7) → R(3)` | `R(9)` | Reject. Both ends of the claim require A, but the lambda uses B. |
| `R(9) → R(3)` | `R(5)` | Reject. The input requires B. |
| `R(7) → R(9)` | `R(5)` | Reject. The result requires B. |

The [typing proof](core/kernel-records.md#returning-a-record-unchanged) uses the three resolved keys. The last three rows fail before the checker considers the caller’s request.

#### A caller with a different numbering

Keep the successful first row. The caller reads another encoding of the library in which slot 7 denotes A and slot 5 denotes B. Slot 5 in the proof package denotes A. Comparing the numbers directly would give the wrong answer.

| Requested type in the caller’s numbering | Resolved request | Can the caller use the proof? |
| --- | --- | --- |
| `R(7) → R(7)` | A to A | Yes |
| `R(5) → R(7)` | B to A | No. The domain differs. |
| `R(7) → R(5)` | A to B | No. The result differs. |

The [test](../examples/proof-sites.rs) also keeps the proof package’s bytes fixed and changes the independently checked sources in a new resolver snapshot. If all four definitions now select B, the identity still checks for the record keyed by B. A caller asking for the identity on the record keyed by A gets a [claim mismatch](#checking-the-theorem-the-caller-asked-for). If instead only the fourth declaration changes to a fresh introduction, the lambda’s input type changes and the proof itself fails.

This experiment assumes one numbering per package and independent evidence for the sources of the keys. Splitting the table after discovering a conflict would let the same slot stand for two sites. Version 1 alone still lacks the evidence to replay these local references.

#### Which claims did replay check?

A successful replay establishes the [requested theorem](#checking-the-theorem-the-caller-asked-for) for the root package. It checks every declaration in the joined lists, even one that the root never uses. To give clients a theorem they can refer to, export it as a definition with a checked body. An import’s final claim and evidence pass the scope check and then drop out of the linked package.

Consider the identity library. Its own final claim is `U 1`, with evidence `U 0`. Keep the claim fixed and change only the evidence to `U 1`. The new term is closed, but `U 1` has type `U 2`. The library fails replay as a root. A client pinned to the new digest can still use `identity`. Linking produces the same 195 bytes as the original closed proof. Replaying those bytes says nothing about the library’s separate final claim.

| Change to the library | Where the change matters |
| --- | --- |
| An unbound variable in the final claim | The scope check fails even through an intermediate import. |
| The well-scoped evidence `U 1` for the claim `U 1` | Replaying the library rejects the evidence. The identity client still checks. |
| [Omit the body](#when-a-library-omits-a-definitions-body) of `identity` | Linking succeeds. The first profile lacks evidence for a closed replay. |
| Change the first lambda’s domain in `identity` to `U 1` and keep its declared type | The kernel rejects the definition, even in a client that never calls it. |

In each case the importer pins the new library digest. Supplying the changed bytes under the old digest stops replay at the digest check.

For the last case the [Rust fixture](../examples/proof-package.rs) links a client whose entire proof is `U 0 : U 1`. It checks that direct and indirect imports give identical linked bytes. The [Agda replay](core/kernel.md#reading-the-proof-from-sigmal-source) accepts this client with the original definition and rejects it with the changed domain. The requested type stays `U 1` in both runs.

#### Checking lengths and positions on a 32-bit host

On wasm32, narrowing `2^32` to the low 32 bits gives zero. An unchecked conversion could silently select the first import. The [package test](../examples/proof-package.rs) runs the same cases on the [development host](implementation-gaps.md#running-the-rust-fixtures) and in [32-bit Wasm](embedded-backend-tests.md#reading-sigmal-source-in-a-bare-wasm-host). It first links the identity client and its library and compares the result with the original 195-byte package.

| Input | Accepted control | Rejected change |
| --- | --- | --- |
| Imported family `[14, i, 0]` in the client | Import `i = 0` | Import `i = 2^32` is out of scope. |
| Local family `[10, i]` in the library | Family `i = 0` | Family `i = 2^32` is out of scope. |
| Byte string carrying the digest | The declared length and the payload are both 32 bytes. | Declaring `2^32 + 32` bytes with the same payload gives a truncated input. |

The two reference cases check scope only. Putting a family reference in the evidence slot does not establish the claim. The [proof replay](core/kernel.md#reading-the-proof-from-sigmal-source) checks the original evidence against its type.

#### Checking an import digest

The library in `split_identity` ends with the claim `U 1` and evidence `U 0`. Its full encoding is 132 bytes. An independent implementation can use this input to check its encoder and digest calculation.

```text
88 6c 73 69 67 6d 61 6c 2d 70 72 6f 6f 66 01 65
66 69 72 73 74 80 82 83 80 82 02 00 82 83 82 00
64 5a 65 72 6f 80 82 0a 00 83 82 00 64 4e 65 78
74 81 82 0a 00 82 0a 00 83 83 82 02 00 82 00 00
82 00 01 82 02 00 81 83 82 00 64 52 65 66 6c 80
83 05 83 05 83 05 82 0a 01 82 00 02 82 00 01 82
00 01 81 82 83 03 82 02 00 83 03 82 00 00 82 00
01 83 04 82 02 00 83 04 82 00 00 82 00 00 82 02
01 82 02 00
```

Hashing those bytes gives the following import digest. The client stores the 32 bytes directly.

```text
1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
```

The [digest implementation](../examples/package-digest.rs) uses the fixed SHA-256 words from [FIPS 180-4, sections 4.2.2 and 5.3.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf). The fixture checks the [one-block and two-block examples](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf) as well as this library.

Change the library’s final judgment to `U 1 : U 2` and keep all its declarations. A client that requests the original digest cannot use the changed library. After updating just the import digest in the client, linking produces the same bytes as before. The library’s final judgment supplies no declaration.

### When a library omits a definition’s body

Replace the definition of `identity` in that library with its signature alone. This changes the digest. A client pinned to the old digest reports incomplete replay if the old bytes are missing or the resolver returns the new bytes in their place.

A client pinned to the **new** digest can link the library and check scopes. That establishes which declaration the client means. It supplies no proof of that declaration. The [first profile](core/index.md#the-primitive-signature-of-the-first-profile) trusts no opaque constant. The Rust fixture requires bodies for every definition in the joined package and stops before it emits input for Agda. It does so even if a client ignores the declaration or imports it indirectly.

For example, the simpler claim `identity Unary Unary.Zero : Unary` needs no reduction of `identity`. Its type follows from the signature *if* the caller supplies such a function. This client also stops at the missing body. To prove a conditional theorem, [bind the premise explicitly](#importing-a-theorem).

### A package with a function premise

Use the `Unary` and `Same` families of the [identity example](core/kernel.md#replaying-a-closed-identity-proof). Write `P n` for `Same Unary Unary.Zero n`. A producer can export the following conditional theorem.

```sigmal
use = \ (n : Unary) (h : Unary -> P n) -> P n = h Unary.Zero;
use
```

The package contains one transparent definition. The claim is its full type `(n : Unary) -> (Unary -> P n) -> P n`, and the evidence refers to that definition. The [reader](../examples/proof-package.rs) checks each product’s domain in the current scope. Only the codomain gains a binder. Inside `Unary -> P n`, the unused argument occupies position 0, so `n` moves to position 1. The result of `use` also refers to position 1, this time under `h`.

The [replay test](../examples/check-identity-source.sh) checks the package against the caller’s independently written type. Returning `h` itself fails because it has a function type. Returning `Same.Refl Unary Unary.Zero` fails because `n` can be any `Unary`. Changing the lambda’s annotation to `h : Unary -> P Unary.Zero` fails too. Finally, keep the original definition and omit the premise from the package’s claim. The definition cannot prove that stronger theorem.

Three client packages import that producer by digest. In each client the evidence applies the imported `use` to `n` and a local `h`. Both functions occupy definition slot 0 in their own packages. Linking must keep those references distinct.

| Argument `n` | What the client supplies for `h` | Outcome |
| --- | --- | --- |
| `Unary.Zero` | A constant function returning `Same.Refl Unary Unary.Zero` | The application proves `P Unary.Zero`. |
| `Unary.Next Unary.Zero` | The same function | The argument fails type checking. Its result proves `P Unary.Zero`. |
| `Unary.Next Unary.Zero` | Only the signature `Unary -> P (Unary.Next Unary.Zero)` | The packages link, but the fixture stops at the [missing body](#when-a-library-omits-a-definitions-body). |

### A package with a record premise

Keep the two structural families and `P n` from the [function example](#a-package-with-a-function-premise). This time the imported definition takes its proof in a record.

```sigmal
fromFacts = \ (n : Unary) (facts : &{ zero : P n; }) -> P n = facts.zero;
fromFacts
```

The producer writes the record type in form 7 and the projection in form 9. The consumer names the imported function in form 16 and supplies a record literal in form 8. The [Rust reader](../examples/proof-records.rs) links the two packages, checks scopes and assigns one slot per distinct tagged key across the joined terms. In the package, a field type sees the earlier fields. Each initializer sees only the enclosing scope. The elaborator has already translated [references to earlier initializers](core/syntax.md#scope-of-record-initializers) into local bindings.

The [replay script](../examples/check-identity-source.sh) requires the expected `Unary` and `Same` declarations. It sends the declared type, the lambda annotations, the selected key, the arguments and the claim to the [projection check](core/kernel-records.md#checking-a-function-that-projects-one-field). No host implementation runs.

The [reference compiler](running-compiler.md#importing-a-checked-function) can import `fromFacts` as a closed value and check a source client. The test in `compiler/tests/evidence.rs` passes reflexivity at zero, exports the result and replays it in a fresh compiler. It also substitutes the successor of zero for the argument. The unchanged field initializer then fails at the call.

| Input | Outcome |
| --- | --- |
| `Unary.Zero` and `&{ zero = Same.Refl Unary Unary.Zero; }` | The returned proof checks at `P Unary.Zero`. |
| The successor of zero with the same initializer | The literal requires a proof at one. Reflexivity at zero fails. |
| The valid call at zero with the claim changed to `P (Unary.Next Unary.Zero)` | The result fails to match the claim. |
| The projection selects `Zero` | There is no such field in the declared type. |
| The lambda annotation alone calls the field `other` | The two record types differ. |
| The literal supplies a byte key containing `zero`, or an extra field | The keys fail the literal check. |
| The literal repeats a key | The Rust scope checker rejects the duplicate. |
| The field refers to a client declaration of `P (Unary.Next Unary.Zero)` with no body | The packages link. The [missing body](#when-a-library-omits-a-definitions-body) leaves the premise undischarged. |

A second producer takes `n : Unary` and `r : &{ a : Unary; zero : P a; }`. It returns `r.a`. The consumer lists `zero` first and supplies reflexivity at zero. With `a = Unary.Zero` the call checks. With `a = Unary.Next Unary.Zero` the unused proof fails. If the producer returns `r.zero` and promises `P n`, its definition fails even when the caller happens to pass zero for both `n` and `a`. The definition has to work for every `n`.

This fixture handles a projection as the function body. It reports incomplete replay for a body returning the whole record or for an initializer it cannot translate, even in an unselected field. The [branded natural-number example](#forwarding-a-premise-through-a-record) checks the standard carrier separately under its profile assumptions.

### A numeral in a package

Form 18 abbreviates a count of successor applications to a zero. It names both constructors, so it adds no trusted rule. A checker may expand `[18, z, s, n]` to `s` applied *n* times to `z` and check that term, or keep the numeral compact when its typing and comparisons agree with the expansion. A numeral whose two terms are not constructor references is rejected. [Literal replay](core/kernel-literals.md#replaying-a-payload)

For a structural type such as `Depth = #{ Stop; Step (d : Depth); };`, the prototype can write 4,096 nested applications of `Depth.Step` to `Depth.Stop` as one numeral. The references identify the actual constructors. Their names and declaration order carry no special meaning.

In the [page advance proof](running-compiler.md#advancing-one-page-from-any-starting-offset), the base is a variable. Form 18 cannot name that base. The writer represents a long run of standard successors with the ordinary `Nat` eliminator (form 12) applied to the count. Its zero arm returns the base in the original scope. The successor arm ignores the predecessor and applies `Nat.S` to the recursive answer. The same checks apply as for a handwritten recursor.

The fixture writes each `Zero` endpoint of the identity proof as the numeral 1 over `Unary.Zero` and `Unary.Next`. After [lambda reconstruction](#a-lambda-as-the-proof), Agda checks that the declarations and term equal those read from source with `Unary.Next Unary.Zero` written out. For the numeral 0, the Rust reader prints the same replay input as for an explicit `Unary.Zero`. The fixture prints up to 65,536 applications per numeral. At 65,537 the package still passes the scope check, but the printer reports incomplete replay. That limit belongs to the fixture. A numeral of 2⁶⁴ − 1 takes just eight bytes more than the numeral 3.

### A compact literal in a package

Form 19 pairs a carrier with a closed data payload. The selected profile supplies the [checked expansion](core/kernel-literals.md#replaying-a-payload). A tag outside the version 1 grammar, an invalid payload, or a form forbidden by that profile makes the package invalid. If the checker lacks the profile or cannot obtain the declarations it needs to check an allowed expansion, replay is incomplete. Neither outcome establishes the claim.

```cddl
literal = [19, carrier, payload]
carrier = [0]                                 ; Nat: natural
        / [1]                                 ; Int: integer
        / [2]                                 ; Rat: [integer, denominator: uint]
        / [3, bits: 8 / 16 / 32 / 64, signed: 0 / 1]  ; uint, or integer if signed
        / [4]                                 ; Text: tstr
        / [5]                                 ; ByteString: bstr
        / [6]                                 ; CString: bstr
        / [7, bits: 32 / 64]                  ; bit pattern: bstr, high byte first
natural = uint / bstr
integer = [negative: 0 / 1, natural]
```

A natural number above 2⁶⁴ − 1 is the byte string of its big-endian digits, at least nine bytes with a nonzero first byte, so each number keeps one encoding. The integer `[0, n]` is *n* and `[1, n]` is −(*n* + 1). A reader validates the payload when it reads the term, whether or not anything uses the literal.

- A rational has a positive denominator that shares no factor with the numerator. Zero is `[[0, 0], 1]`.
- A fixed-width integer lies in the range of its width. For eight signed bits, `[1, 127]` is −128, and `[0, 128]` and `[1, 128]` are rejected.
- CBOR text is UTF-8, which has no surrogate and no value above U+10FFFF. A leading U+FEFF is data.
- A C string ends in its only zero byte. `FF 00` and `00` pass. The empty string and `41 00 42 00` fail.
- A floating-point payload has exactly four or eight bytes, and every pattern is a value.

### Where the integer encoding changes

The largest unsigned CBOR integer consists of the header `1B` and eight `FF` bytes. The next natural number, 2⁶⁴, has the byte-string header `49` followed by `01` and eight zero bytes. The [integer fixture](../examples/IntegerProfile.agda) reads the digits in order, starting from zero and replacing the accumulated value `n` by `256n + d` for each byte `d`. It rejects a leading zero even when the remaining digits encode a large enough value. It also rejects `48` followed by eight `FF` bytes because that number fits in an unsigned CBOR integer.

For `Int`, use the same boundary on the payload. The negative constructor stores the predecessor of the magnitude. Thus −2⁶⁴ still uses an unsigned integer, and −(2⁶⁴ + 1) is the first negative value that needs a byte string.

### Checking a large rational numerator

In version 1 a compact rational can carry an arbitrarily large numerator. Its positive denominator `q` must fit in a CBOR unsigned integer, so it cannot exceed 2⁶⁴ − 1. A larger denominator requires an ordinary checked term. This limit belongs to the abbreviation. The [rational carrier](core/kernel-literals.md#rational-examples) admits any positive natural denominator for a reduced pair.

To validate a numerator encoded with bytes, start with remainder zero. For each byte `d` in order, replace the remainder `r` by `(256r + d) mod q`. The negative case adds one to the final remainder modulo `q`, since its magnitude is `n + 1`. Euclid’s algorithm on `q` and the resulting remainder gives the same gcd as on the full magnitude and `q`. Keep the original payload. For example, a payload of sixteen `FF` bytes denotes 2¹²⁸ − 1 in the nonnegative case and −2¹²⁸ in the negative case. With denominator 2⁶⁴ − 1 only the negative case is canonical.

The [Agda proof](../examples/RationalBytes.agda) compares this byte-by-byte test with the [ordinary validator](core/kernel-literals.md#rational-examples) on the full integer. Replacing a prefix by its remainder before appending the next byte changes the resulting number by a multiple of the denominator. Induction on the remaining bytes proves agreement for any length. The proof covers both signs and rejection of denominator zero.

The Rust fixture checks both signs with numerators up to 1,024 bytes and verifies that reading and writing the evidence preserves the bytes. In the byte step, `r < q` and `d < 256`, so the intermediate value fits in 72 bits. The reader uses a 128-bit unsigned integer. The Agda proof uses mathematical naturals and assumes the reader has checked the encoding.

With the nine bytes representing 2⁶⁴ and denominator 2, the nonnegative case fails and the negative one succeeds. Reversing the latter verdict makes the generated Agda module fail to check.

### Reading words and floating-point bits

A signed payload `[1, 0]` represents −1. The [word fixture](../examples/PackageWords.agda) and generated checks recover all ones at widths 8, 16, 32, and 64. At width 8 each sign accepts payload 127 and rejects 128. For the largest unsigned 64-bit value, the checker starts from the word of 64 ones. The [round-trip theorem](core/kernel-literals.md#checking-the-integer-payload-against-its-width) proves that decoding its value succeeds. This avoids performing unary division on 2⁶⁴ − 1.

A floating-point payload lists bytes from most to least significant. The checked word lists bits from least to most significant. Read each byte as an unsigned word of width eight and prepend its low-bit-first vector to the bits accumulated so far. Check the resulting length against the selected format.

| Format | Bytes in order | Recovered bits |
| --- | --- | --- |
| binary32 | `7F C0 00 01` | `7FC00001`, including the low NaN payload bit |
| binary32 | `01 00 C0 7F` | `0100C07F`, a different value of the same width |
| binary64 | `80 00 00 00 00 00 00 00` | `8000000000000000`, negative zero |
| binary64 | `7F C0 00 01` | Rejected because the payload has only 32 bits |

The Rust compiler checks [ten branded declarations](../examples/machine-carriers.sigmal) on first use. Each has one constructor `Pack` whose argument holds exactly the specified number of Boolean leaves. Each pair stores the lower half in `lo` and the upper half in `hi`. For example, bit zero of an `I8` is at `lo.lo.lo` in the payload and the sign bit is at `hi.hi.hi`. The compiler checks each defining site and the full constructor signature. Even at the same width, `I32`, `U32` and `Float32` have distinct brands.

For a judgment involving these scalars, the compiler first checks the compact terms against the caller’s claim. It then checks the same declarations, definitions, claim and evidence with the ordinary types and packed Boolean values. Both passes use the same resolved inputs and share the request’s remaining budget. The compiler returns evidence only if both succeed. It can [replay the data logger’s two trace proofs](running-compiler.md#calling-c-with-different-scalar-types) this way. Their branch tests reduce before export. A [comparison on two parameters](../examples/compare-words.sigmal) keeps the comparison in the package.

The caller’s type has already passed through the source checker. For example, if that checker reduced `wrapAdd 2 3` to `5`, replay receives only `5`. Only the compact pass compares the package claim with the caller’s type. The second pass checks the package terms against the claim written in that package. It cannot recover the caller’s original expression. The prototype therefore relies on the compact evaluator for source reduction and for the value it returns to clients. [Agreement tests](implementation-gaps.md#k1-a-checkable-core) compare both implementations at each word type. Proving agreement for every input remains open.

The backend must also preserve the operation when it [lowers words to LLVM](llvm-lowering.md#checking-all-three-integer-policies-on-two-targets). Package replay cannot check the emitted machine code.

The separate Rust fixture supplies the bytes to Agda in package order. Neither side needs to perform [floating-point arithmetic](core/kernel-literals.md#floating-point-conversion) to check the bits.

### Comparing the reader with the literal fixtures

The [identity script](../examples/check-identity-source.sh) generates an Agda module that compares 40 of the Rust reader’s verdicts across all eight carrier tags. Rust decodes CBOR first. Four further cases fail in Rust before they can reach a typed validator in Agda. They have a missing integer payload, a 24-bit word, text in place of a byte string, or an unknown tag.

The first profile permits all eight carriers. The closed identity fixture checks only part of that profile. Its reader validates compact payloads and continues checking scopes. For example, a valid literal followed by an out-of-scope argument fails the scope check. If the package passes those checks, the fixture still lacks the carrier declarations needed to replay a proof containing the literal. It reports incomplete replay.

### A level that is a term

A [universe level](core/index.md#compile-time-normalization) can be any `Nat` expression that normalizes at compile time, and a product can keep a level that mentions a binder. Form 20 is the universe at the level its term denotes. The term obeys the scope rules of every other term, so under a binder it can name that binder. The reader accepts a function whose body names its parameter as a level and rejects the same reference outside the binder. The checker still has to establish that the expression has type `Nat` and apply the [level rules](core/universes.md#checking-a-symbolic-product-level). The identity replay fixture requires numeral levels and reports incomplete replay for form 20. Level ω is inferred and has no written form.

Form 2 writes a level directly as an unsigned CBOR integer. Its largest value is 2⁶⁴ − 1. The [identity script](../examples/check-identity-source.sh) decodes this universe and checks in Agda that its type is the universe at 2⁶⁴. The successor remains exact even though it exceeds the largest level that form 2 can encode. Version 1 permits neither a byte string in form 2 nor a form 19 literal directly inside form 20. A checker that cannot represent the exact successor must leave this check incomplete. A Sigmal program can [observe the larger level](argument-erasure.md#erasing-arguments-after-specialization).

A family header can carry a universe at a parameter level in form 20. Replay checks that the level belongs to the [uniform parameter context](core/kernel-inductives.md#a-result-level-computed-from-uniform-parameters) and that all stored fields fit there. A variable can be in scope under an index binder in the encoded header and still fail this formation rule.

For example, take a form 20 fragment in a telescope with five binders, in order `Nat, Z, S, u, len`. Assume the first three denote the standard natural-number type and its constructors. The last two are the header of `Tele`, with just `u` uniform. Read the fragment as the result universe of `Tele`. Keep the fields of `More` fixed, including `A : $ { u }` and `rest : Tele u k`. Variable 0 is the nearest binder.

| Fragment | Scope check | Family result |
| --- | --- | --- |
| `[20, [5, [0, 2], [0, 1]]]` | `S u` is in scope. | The level survives removal of `len` and all fields fit. |
| `[20, [5, [0, 2], [0, 0]]]` | `S len` is in scope. | The level refers to an index. |
| `[20, [5, [0, 2], [0, 2]]]` | `S S` is in scope. | The argument to `S` is a function where `Nat` is required. |
| `[20, [5, [0, 2], [0, 3]]]` | `S Z` is in scope. | Level 1 is well formed. The field `A` needs level 2 already at `u = 1`. |
| `[20, [5, [0, 2], [0, 5]]]` | There is no variable 5. | Checking stops at the scope error. |

Now consider `[20, [6, [0, 4], [0, 0], [5, [0, 3], [0, 2]]]]`. The level expression binds `x : Nat = len` and returns `S u`. Only the body of form 6 sees `x`, so `S` and `u` move one slot farther away. After checking the binding, the checker can reduce the body to `S u` and remove `len`. Without a reduction step the check is unfinished. Changing the body to `S x` leaves `S len` and fails. Changing only the initializer to `S` fails even though the body ignores `x`.

The [identity script](../examples/check-identity-source.sh) passes these in-scope terms from the Rust decoder to the [Agda checker for `More`](core/kernel-inductives.md#checking-the-storage-bound-for-more). It also checks the exact binder references for `S u` and `S len`. This test supplies the context, parameter split, and constructor fields. Full package replay would have to establish those inputs, including the [identity of the standard `Nat`](core/kernel.md#recognizing-an-imported-natural-number-type). The identity example’s structural `Unary` cannot stand in for it.

Versions 1 through 4 encode the motive level of forms 12 and 17 as an unsigned integer. [Version 5](#inferring-a-match-level-in-a-package) omits that field when the checker must infer a symbolic or wider level.

#### Reading the fields and the result together

The [family reader](../examples/proof-package.rs) also reads one version 1 `family` item in an ambient context of `Nat, Z, S`. These three bindings have the same meanings as above. This is an open fragment. A closed package would need to establish the declarations behind those bindings.

Take [`Tele`](core/kernel-inductives.md#a-result-level-computed-from-uniform-parameters) with header `u : Nat, len : Nat` and result `$ { e }`. The reader recognizes `End : Tele u Z` and `More` with fields `k : Nat`, `A : $ { t }`, `rest : Tele p k` and result `Tele u (S k)`. It checks the fixed parts of the signatures and finds the constructors by key in either order. The two universes use form 20. The reader passes the decoded `e`, `t` and `p` to [Agda](../examples/HeaderBindings.agda) together.

| Expression | Binders after `Nat, Z, S`, oldest first | Example | Encoding of the example |
| --- | --- | --- | --- |
| Result level `e` | `u, len` | `S u` | `[5, [0, 2], [0, 1]]` |
| Stored type’s level `t` | `u, len, k` | `Z` | `[0, 4]` |
| Tail parameter `p` | `u, len, k, A` | `u` | `[0, 3]` |

Both constructor results pass `u` unchanged. Since `End` fixes the length to zero, only the first parameter can be uniform. When `p` converts to `u`, the split is `u | len`. Passing `k`, `Z` or `S u` for `p` ends the prefix before `u`. Rechecking then fails because the result of `End` still names `u` outside the parameter telescope.

With `u` uniform, the checker removes `len` from the normalized carrier level while keeping `k` in scope. In that position, slots 2, 1 and 0 mean `u`, `len` and `k`. For `e = S u`, setting `t = u` passes. The choice `t = len` fails when removing the index. Choosing `t = k` survives removal but fails the [storage bound](core/kernel-inductives.md#checking-the-storage-bound-for-more). A local definition can discard `len` only after its initializer checks. With no reduction step available the check remains unfinished.

The [test](../examples/check-identity-source.sh) compares the three positions in the table with the decoded terms and checks the result against the earlier fragment test. The reader leaves other signature shapes outside this fixture.

The tail’s first argument can itself use the stored type. For example, take `p = { x : $ { 0 } = A; u }` with `A : $ { Z }`. Under `A`, slot 3 names `u`. The local binding moves `u` to slot 4. The encoded argument is `[6, [2, 0], [0, 0], [0, 4]]`. Checking the initializer and reducing the binding gives back `u`, so the prefix still has one parameter. Changing the last `[0, 4]` to `[0, 3]` returns `len` and ends the prefix.

Raise the declared level to `S (S u)` and the stored type’s level to `S Z`. The field now fits, but the same initializer fails. The local annotation must change to `$ { 1 }`. The checker uses the same normalized level of `A` for this binding and for the storage comparison.

#### Checking a tail at an open level

Now let `A : $ { u }`. A tail that omits `A` can drop its slot. A tail that uses `A` can also check before the caller supplies `u`. For instance, take this expression for `p`.

```sigmal
{ id : A -> A = \ (x : A) -> A = x; u }
```

The encoding is `[6, [3, [0, 0], [0, 1]], [4, [0, 0], [0, 0]], [0, 4]]`. The lambda body returns its parameter, so its inferred type is the written domain shifted under one binder. Here the domain is slot 0 and the inferred codomain is slot 1. Changing the written domain to `Nat` makes the initializer ill-typed even though the body of the block ignores `id`. With the original domain the block reduces to `u`, preserving the uniform parameter. Returning `len` instead ends the prefix.

The [Agda proof](../examples/CarrierReplay.agda) uses the finite checker to get a candidate derivation at the level computed for `u = 0`. The variable `u` in the argument stays abstract. The proof then rebuilds the typing of the argument and its normal form for every finite level of `A`. Changing that level preserves the local definitions. One conversion proof therefore relates the argument to that normal form at every level.

Forming `A -> A` only requires a universe for each occurrence of `A`. Its level can vary. Checking an initializer against a specified universe requires that exact level. If the general reconstruction fails, the fixture reports `unavailable`. If reduction runs out of steps, it reports `unfinished`. Neither result certifies the declaration.

#### Naming the stored type at its own level

Suppose the tail uses a local name for `A`. With `A : $ { u }`, the following block still returns `u`. The function type uses `X`, while the lambda binds its argument at `A`.

```sigmal
{
    X : $ { u } = A;
    id : X -> X = \ (x : A) -> X = x;
    u
}
```

In the [family reader](../examples/proof-package.rs), the outer binding has the form `[6, [20, s], [0, 0], body]`. Here `s` is `[0, 3]` for `u`. Only the body sees `X`. There `A` moves to slot 1 and `u` to slot 4. The binding of `id` moves `u` once more, to slot 5.

The [checker](../examples/HeaderBindings.agda) checks `s : Nat` under `A`, normalizes it and compares it with the stored level in that same scope. A local definition that reduces to `u` works. Writing `S u` fails. With `A : $ { S u }` and family level `S (S u)`, the same annotation `S u` works.

A fixed annotation `$ { i }` fails for `A : $ { u }` even when the body ignores `X`. Take `u = i + 1`. The initializer would have to inhabit two different universes. The [tests](../examples/check-identity-source.sh) check this failure for zero written both as `[2, 0]` and as `[20, [0, 5]]`, where slot 5 names the zero constructor. Both encodings pass with `A : $ { 0 }`.

After matching the levels, the [proof](../examples/CarrierReplay.agda) checks the body with `X = A` in scope. It assigns both types the same arbitrary finite level. This lets conversion unfold `X` while checking `id`. Only then does the checker reduce the outer binding. Changing the block’s result to `len` still ends the uniform prefix.

#### Checking a function type at the stored level

A local name can also stand for a function type. In this tail argument, `A : $ { u }`. The domain written on the lambda must convert to `X` before the checker can discard the two bindings and return `u`.

```sigmal
{
    X : $ { u } = A -> A;
    id : X -> X = \ (f : A -> A) -> X = f;
    u
}
```

The [reader](../examples/proof-package.rs) passes the initializer to the checker. Its encoding is `[3, [0, 0], [0, 1]]`. Both references denote `A`. The codomain sees the function argument at slot zero, so replacing the last 1 with 0 would use a value of `A` as a type. Inside the binding of `X`, the same function type uses slots 1 and 2.

Let `h(u)` be the checked level of `A`. To check the annotation `$ { h(u) }`, the [proof](../examples/CarrierReplay.agda) reconstructs how the initializer’s universe depends on the carrier level `n`. A product takes the [maximum](core/universes.md#maximum-of-two-levels) of its domain and codomain levels. A fixed contribution `k` combined with the carrier gives `max(k, n)`.

| Initializer | Inferred level | Fits at `h(u) = u` | Fits at `h(u) = S u` |
| --- | --- | --- | --- |
| `A -> A` | `n` | Yes | Yes |
| `Nat -> A` or `A -> Nat` | `max(0, n)` | Yes | Yes |
| `A -> $ { 0 }` | `max(1, n)` | No at zero | Yes |

In this fragment `h` is a sequence of successors applied to `u`, possibly empty. The checker first tries the annotation at `h(0)`, keeping the term variable `u` abstract. If the reconstruction gives `max(k, n)` for every `n`, uniqueness of typing at that first instance forces `k ≤ h(0)`. Since `h(0) ≤ h(u)`, the initializer has exactly the required level for every `u`.

The body needs its own proof. Replace the binding of `id` with `Y : $ { 0 } = X;` and keep `h(u) = u`. The binding checks at zero and fails at one, even though the block still returns `u`. The [counterexample](../examples/HeaderBindings.agda) works for any fixed annotation `i` by taking `u = S i`.

The [replay tests](../examples/check-identity-source.sh) distinguish a successful reconstruction from `unavailable` when the fixture cannot supply a uniform derivation, and `unfinished` when it lacks reduction steps. Neither outcome certifies the family. The fixture handles one varying level shared by the stored type and the alias. Independent level expressions still need a general checker.

#### A compact natural number inside a level

The following form 20 fragment binds `x : Nat = 1` and computes `S x`. Form 19 occurs in the initializer. The outer level expression is a local definition.

```text
[20, [6, [0, 4], [19, [0], 1], [5, [0, 3], [0, 0]]]]
```

Carrier tag `[0]` selects the standard `Nat` of the package’s profile. The tag contains no reference to a declaration in the package. Adding the identity example’s `Unary` family leaves the expansion unchanged. Annotating the binding with `Unary` would fail because the compact initializer has the distinct type `Nat`. The fragment reader has no slot for that family and stops before this comparison.

The Rust reader checks the encoding, scope, and payload, then passes the count to Agda. The [Agda fixture](../examples/HeaderBindings.agda) first uses three abstract bindings `Nat, Z, S`. For every count *n*, it proves that *n* applications of `S` to `Z` have type `Nat`. Substituting a checked assignment for the three bindings gives exactly the term built from the assigned zero and successor. The checker must separately identify the constructors that play these roles.

In this example, the resolver supplies the family declaration `D` and a brand reference `b`. The [site check](core/kernel.md#recognizing-an-imported-natural-number-type) accepts either re-export of the designated brand, rejects a fresh copy, and leaves replay unfinished if the reference cannot be resolved. Version 1 cannot establish the origin of a package’s local site number from its bytes alone.

The fixture checks the family and uses its derived constructor signatures and tagged keys to identify `Zero` and `S`. It maps the first three header bindings to `D b`, `Zero b` and `S b`, then extends that substitution under `u` and `len`. The proof shows that the substitution preserves typing in the finite function fragment. Swapping `u` and `len` would also preserve their types, so the test separately checks the images of `S u` and `S len`.

Before binding `x`, zero and successor occupy slots 3 and 2. Agda expands one to `S Z` and compares the term with an independently encoded ordinary initializer. In the body of a binding the same constructors occupy slots 4 and 3. A second case binds zero and returns the compact two from the body. Both expressions reduce to level two. Changing the first annotation to `$ { 0 }` fails even if the body ignores `x`.

Exchanging the two constructor declarations changes their positions in the imported context. In either order, the translated term for two normalizes to `(S b) ((S b) (Zero b))`. Exchanging only the keys fails the signature check. Using a byte key containing `0x53` also fails where the profile requires the text key `S`.

The [storage check](core/kernel-inductives.md#checking-the-storage-bound-for-more) uses the level in the original five-binder context. Level two still fails for `More` with `A : $ { u }`. At `u = 2` the field needs level three. The [test](../examples/check-identity-source.sh) checks this failure separately from the level computation. The fixture limits expansion to natural numbers up to 65,536. Larger payloads and other carriers leave this replay incomplete.

#### A closed package using the profile’s natural numbers

The following package claims that the universe at level two has type `U 3`. The level expression binds `X : U 1 = U 0` and returns the compact natural number two. The three empty lists hold imports, families, and definitions.

```text
["sigmal-proof", 1, "first", [], [], [], [2, 3],
 [20, [6, [2, 1], [2, 0], [19, [0], 2]]]]
```

The [compiler’s replay tests](running-compiler.md#replaying-a-proof-from-bytes) check this package against `$ { 3 }`. The [Rust reader](../examples/proof-package.rs) checks scope before the checker introduces any profile bindings. In place of the literal, variable 0 would name `X` and variable 1 would be out of scope. The [identity script](../examples/check-identity-source.sh) passes the claim and the level expression to Agda.

The proof checks the same level in two contexts. Under any checked assignment of `Nat, Z, S`, the level expression has the assigned type `Nat` and converts to `S (S Z)`. In the empty context, `U 2` has the claimed type.

Can the checker recover the count from the expression alone? Several functions have the type of successor. For example, the identity function has type `Nat -> Nat`. If a reader uses it for `S`, then `S Z` reduces to `Z`. Even zero and one become indistinguishable.

The [constructor check](../examples/HeaderBindings.agda) rules out that substitution. In the finite function model, `Zero b` takes just the brand, while `S b x` takes the brand and a predecessor. Conversion [preserves the number of arguments](core/kernel.md#comparing-applications-of-an-assumed-function) when the constructor names refer to fixed bindings. Comparing two successors reduces the question to their predecessors. By induction, any two convertible expansions have the same count, in either declaration order. The [package test](../examples/check-identity-source.sh) uses this fact to prove that the only possible count for the decoded expression is 2. It then checks `U 2` against the claim.

Changing the annotation of `X` to `U 0` fails even though the body ignores `X`. Changing only the claim to `U 4` leaves the level unchanged and fails the [exact universe check](core/universes.md#crossing-finite-universe-levels).

The proof assumes the profile can supply a checked assignment. Establishing the [first profile’s declarations](core/index.md#the-primitive-signature-of-the-first-profile) from the empty context remains open. An explicit reference to a local brand in a package also needs [evidence of its origin](#importing-another-package).
