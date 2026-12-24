# Kernel terms for functions and local definitions

What should a checker receive for `\ (A : $ { 0 }) (x : A) -> A = x`? The frontend resolves names, expands the two binders, and supplies the annotations. The kernel checks the resulting term against a context and previously checked declarations. It needs no source text, resolver, or lexical defaults.

This chapter covers the fragment of the [core grammar](index.md#abstract-grammar) with concrete finite universes, functions and local definitions. Implementations can choose how to store binders and terms.

```text
t, A, B ::= x                 bound variable
          | c                 reference to a declaration
          | (U i)             universe at a concrete natural level i
          | (Pi x A B)        dependent function type
          | (lam x A B t)     function with result annotation B and body t
          | (app f a)         application
          | (let x A v t)     local definition with initializer v and body t
```

The source arrow `A -> B` expands to `(Pi x A B)` with a fresh, unused `x`. The application `f x y` expands to `(app (app f x) y)`. The grammar uses `(U i)` for `$ { e }` once `e : Nat` normalizes to the concrete level `i`. The [symbolic product rule](universes.md#checking-a-symbolic-product-level) extends this concrete fragment when the bound variable ranges over `Nat`.

The letters `A` and `B` range over the same terms as `t`. In a type position the term must itself have a universe as its type. In `Pi`, the binder scopes over `B`. In `lam`, it scopes over both `B` and `t`. In `let`, it scopes over `t` alone. Occurrences of `x` and `c` identify their respective binder or declaration. Consistently renaming a binder and its bound occurrences preserves the term up to **alpha-equivalence**.

### Checking `Nat` before elaborating source numerals

A checker can read the level in the core term `(U 0)` directly. The zero here is a finite mathematical index in the kernel grammar. Reading it requires no Sigmal binding. This lets the checker validate the standard natural-number family at level zero before it can elaborate the source expression `$ { 0 }`.

The selected profile identifies the symbol carrier, the defining site of the natural-number brand, and the zero and successor keys. With these keys resolved, check a directly positive family `D` with one uniform parameter `b : Sym`, no indices, and result sort `(U 0)`. Its zero constructor returns `D b`. Its successor stores one recursive child of type `D b` and returns `D b`. Apply `D` to the designated brand to obtain the standard `Nat`. Both the family and the brand must agree by ordinary conversion. For example, applying the same family to a fresh brand gives a different type. The checker can perform these steps before loading the prelude or checking [`NatSym`](symbols.md#checking-the-conversion-from-nat-to-a-numeric-key), whose own argument type is `Nat`. [Standard type identities](../compile-units.md#identity-of-standard-structs-and-enums) · [Natural-number elimination](kernel-inductives.md#natural-numbers)

When checking source, `$ { e }` requires an ordinary term of that `Nat` type. At a use requiring a concrete level, normalize the term and read its zero and successors. A compact numeral can supply the same result after its carrier and payload have been checked. A resolver that substitutes a type with similar constructors for the standard carrier fails the profile check. A transparent alias of the designated type passes. Opening an ordinary record that calls its byte-string type `Nat` still leaves the level operand subject to this check. [Exchanged prelude carriers](../compile-units.md#exchanging-two-carriers-and-their-symbol-constructors) · [Checked literal expansions](kernel-literals.md#replaying-a-payload)

#### Checking the compact families

The Rust compiler stores a natural as a magnitude and can expose one constructor when a match needs it. It also keeps compact constructor tables for `Nat`, `Bool` and `Unit`. Before checking the caller’s source, it verifies all three tables against the nominal declarations in two embedded units. The [symbol family](symbols.md#how-the-rust-compiler-builds-symbols) is already in scope for the hidden brand parameters.

Consider `Nat`. The checker finds the site of `#@{}` on the binding named `Nat`, then reads the unit’s export `T`. Its value must be a family applied to the key from that site. The example below exports `Alias`, so the check succeeds. Exporting `Copy` would preserve both constructor signatures and still fail the site check.

To check the family, the compiler expands the compact table under a fresh parameter `b : Sym`. Both occurrences of the recursive type in the signature of `S` become `D b`. Ordinary [family conversion](kernel-inductives.md#comparing-separately-declared-families) checks the header, parameter count, constructor keys and signatures. Reordering `S` and `Zero` is harmless. Moving the predecessor field from `S` to `Zero` fails.

The same comparison checks [`Bool` and `Unit`](kernel-inductives.md#checking-the-standard-boolean-and-unit-declarations). The checker also verifies the type and value of the export `unit` against `Unit.unit`. Each compact table retains its checked family application for the duration of the request. A [second copy supplied by a caller](../running-compiler.md#converting-copies-of-standard-types) keeps its own brands.

#### Recognizing an imported natural-number type

Suppose a profile designates the first declaration in this [example unit](../../examples/nat-profile.sigmal) as its natural-number family and uses the text keys `Zero` and `S`. These spellings belong to the example. The unit needs the standard [key notation](../compile-units.md#bootstrapping-key-notation) to elaborate its source.

```sigmal
{{#include ../../examples/nat-profile.sigmal}}
```

Supply that unit as `.numbers`. The following client returns `$ { 1 }`. The alias preserves the brand, so both constructors used to build `one` belong to the designated type.

```sigmal
n : .numbers.T = .numbers.one;
$ { n }
```

Replacing the whole client by `$ { .numbers.other }` fails at the level operand. The [site rule](symbols.md#identity-of-a-local-symbol) gives `Copy` a different brand even though the two families have identical constructor signatures. Returning the same unit through another resolver path preserves the original brand.

An independent checker can compare the resolved declarations under the assumption `Sym : U 0`. It needs the profile’s resolved natural-number site, distinct constructor keys, and evidence for the candidate’s site references. For a fixed brand parameter `b`, check the keyed signatures `Zero : D b` and `S : D b -> D b`. Exchanging their declaration order preserves the family. Replacing the key `S` with `Succ`, or assigning the successor signature to `Zero`, fails even with the expected brand.

The [combined declaration test](kernel-literals.md#checking-a-signed-value-against-a-request) checks this family with a definition of `Sym` and then uses the resulting `Nat` in the signed constructors.

The [recognition fixture](../../examples/IntegerProfile.agda) starts after ordinary family checking. It reads the candidate’s constructor keys and the profile’s keys with the same [closed-key checker](symbols.md#replaying-a-closed-symbol-key). Each candidate key must match exactly one role in this family, and both roles must occur. A byte key containing 0x53 fails where the profile expects the text key `S`. A table assigning both roles to `S` cannot identify either role.

The fixture takes a procedure for deciding equality of resolved sites. It proves that whenever recognition succeeds, the candidate’s brand resolves to the profile’s designated local key. A text key such as `TextSym "Nat"` cannot stand in for that site. The numbers in this example label resolved identities only within the test.

| Candidate’s slot | Evidence | Result for the same family |
| --- | --- | --- |
| 1 or 2 | Both refer to site 7 | Accept either re-export |
| 0 | Refers to site 9 | Reject the fresh copy |
| 3 | Evidence is unavailable | Leave the check unfinished |
| 5 | Outside the table | Reject the malformed reference |

A second [fixture](../../examples/SiteBindings.agda) derives the lookup from an ordered value whose origins the checker already knows. When [two declarations share a numbering](symbols.md#when-two-declarations-share-a-numbering), a successful check shows that every consistent reading of the value gives the brand slot the same complete origin. This also rules out using the slot for a fresh local symbol in the same table.

If no local reference can be resolved, no candidate can pass. For example, the [version 1 package](../checked-interfaces.md#importing-another-package) alone supplies no site evidence. Checking a declaration relative to its dependencies leaves [verification of the symbol carrier itself](index.md#the-primitive-signature-of-the-first-profile) open.

## Checking rules

Write `Γ ⊢ t : A` when term `t` has type `A` in local context `Γ`. The empty context is well formed. Extend a well-formed context with a fresh variable `x : A` after establishing `Γ ⊢ A : (U i)` for some `i`. A local definition `x : A = v` also requires `Γ ⊢ v : A` before extension. Freshness refers to binder identity. Two nested binders can have the same source spelling.

| Term | Premises and resulting type |
| --- | --- |
| `x` or `c` | A variable has the type recorded for its binder in `Γ`. A declaration reference has the type in its checked interface. An out-of-scope variable or unknown reference fails checking. |
| `(U i)` | Has type `(U (i+1))`, where `i+1` denotes the successor of the concrete level. |
| `(Pi x A B)` | If `Γ ⊢ A : (U i)` and `Γ, x : A ⊢ B : (U j)`, the type is `(U (max i j))`. Here both levels are concrete. |
| `(lam x A B t)` | Check that `(Pi x A B)` is a type and that `Γ, x : A ⊢ t : B`. The lambda has type `(Pi x A B)`. |
| `(app f a)` | The type of `f` must reduce to a product `(Pi x A B)`, possibly after unfolding definitions. Check `Γ ⊢ a : A`. The result has type `B[a/x]`. |
| `(let x A v t)` | Check that `A` is a type and `Γ ⊢ v : A`. Find a type `B` for `t` under `Γ, x : A = v`, where `x` may unfold to `v`. The whole term has type `B[v/x]` in `Γ`. |

Checking against an expected type uses conversion. If `Γ ⊢ t : A`, `B` is a well-formed type, and `A` and `B` are definitionally equal in `Γ`, then `Γ ⊢ t : B`. These rules apply after elaboration, so even an unannotated source binding has a type annotation in its core `let`.

## Substitution and reduction

`B[a/x]` substitutes `a` for the free occurrences of the binder `x` in `B`. It preserves the identity of every free variable in `a`. An implementation using names can rename an intervening binder to a fresh name before descending under it.

```text
(app (lam x A B t) a)  →  t[a/x]
(let x A v t)          →  t[v/x]
```

Conversion includes these equations under binders and in subterms, alpha-equivalence, and unfolding a local definition or a transparent checked definition. An opaque declaration stays stuck unless the selected [versioned kernel profile](index.md#trusted-reduction-rules) supplies a rule for that declaration. Each reduction must preserve the type up to conversion. For example, reducing the application above gives a term of type `B[a/x]`. The kernel applies [no function or record eta rule](type-system.md#conversion-and-proofs). A comparison dictionary is an ordinary argument and cannot add a conversion rule.

### Substitution in a dependent context

Suppose `Γ ⊢ a : A` and `Γ, x : A, Δ ⊢ t : T`. Here Δ is the ordered list of declarations after *x*. Substitution gives the following judgment.

```text
Γ, Δ[a/x] ⊢ t[a/x] : T[a/x]
```

Substitute in the type of each declaration in Δ and in the bodies of any local definitions there. For example, if Δ contains `y : P x`, the resulting context contains `y : P a`. Leaving its type as `P x` would leave a reference to a binder that has gone out of scope.

For the concrete finite-level rules, follow the typing derivation together with the derivation that its context is well formed. Weakening allows a judgment to be used under additional well-formed declarations with fresh binders. At a use of *x*, use the derivation of `a : A`, weakened by the substituted later declarations. At a use of a later variable, its context entry gives precisely the substituted type. In a product or lambda, choose a fresh inner binder and apply substitution under it, including in the result annotation. At application, if *z* is the fresh product binder and *b* the argument, `B[b/z][a/x]` agrees up to renaming with `B[a/x][b[a/x]/z]`. The conversion case uses stability of the conversion equations under substitution. For the displayed β and let equations this follows from capture avoidance and composition of substitutions. Any additional profile rule used in the derivation must also support substitution in its context.

A local definition needs a slightly different premise. Given `Γ ⊢ v : A` and `Γ, x : A = v, Δ ⊢ t : T`, discharge *x* by substituting its checked body *v* throughout the judgment. Any conversion in the derivation that unfolded *x* to *v* then compares the substituted body with itself. Substituting an arbitrary value of type *A* for this definition could invalidate such a conversion.

The [rational client](kernel-literals.md#inlining-with-arithmetic-equations-in-scope) exercises this rule with four generated arithmetic equations. Substitution changes the positions of the declarations used in each equation. The proof tracks those positions through an application, under a function parameter and across two adjacent local definitions.

### Why the application and let equations preserve types

For the application of a lambda at its declared product, the lambda rule already checks `Γ, x : A ⊢ t : B`. The application checks `Γ ⊢ a : A` and has type `B[a/x]`. Substitution with an empty Δ gives the reduct `t[a/x]` that same type. The let rule checks its body under the actual local definition and assigns the whole expression type `B[v/x]`. Discharging that definition gives the same type for `t[v/x]`.

These derivations use the product or definition supplied by the typing rule itself. A lambda whose type was converted before application also needs the product comparison below. The next chapters give the principal cases for [record projection](kernel-records.md#why-literal-projection-preserves-types) and [inductive elimination](kernel-inductives.md#why-a-constructor-step-preserves-its-motive).

### What conversion of two products tells the checker

Suppose a lambda checked at `(Pi x A B)` is applied through the type `(Pi y C D)`. If these products convert, their domains must convert, and so must their codomains with the two bound variables brought into correspondence. The checker can then use an argument checked at `C` where the lambda body expects `A`. This property is called *product injectivity*. It concerns the `Pi` form in the kernel. An ordinary function `F` can still have equal results at different arguments.

For the two reduction equations above, the result follows from confluence. Take any conversion between the products, allowing equations in either direction and inside annotations. Both products can reduce to a common term. A reduction starting at a product can change only its domain and codomain. The common term therefore has a domain reachable from both `A` and `C`, and a codomain reachable from both `B` and `D`. Likewise, distinct concrete universes cannot convert, and a product cannot convert to an assumed variable or an application headed by a rigid declaration with no reduction rule. A variable with a local definition can unfold to a product.

The [checked confluence proof](../../examples/RawConversion.agda) allows a *parallel step* to contract several redexes already present in a term. For instance, one step may substitute into the body of a lambda while another first reduces its argument. Capture-avoiding substitution takes related bodies and arguments to related results. This joins the two reductions. The proof checks all overlaps, including those under binders and in `let`, and shows that each parallel step can be taken as a sequence of single contractions. The [term and substitution definitions](../../examples/RawTerms.agda) retain both annotations of every lambda. The [same proof with literal projection](kernel-records.md#how-projection-interacts-with-function-reduction) also covers a record returned by a function. [Exchanging literal entries](kernel-records.md#comparing-literals-in-different-orders) inside either part of a product preserves product injectivity.

The [dependent application proof](kernel-records.md#when-the-result-type-projects-from-the-argument) extends product injectivity to a comparison that also matches record declarations by key. It relates the result types of two calls whose arguments list the same fields in different orders.

The proof treats references as rigid and studies raw terms. The checker uses conversion on well-typed endpoints. [Typed preservation](#preservation-under-every-reduction) covers those reductions, and a [separate termination argument](finite-normalization.md) accounts for reductions in annotations and unused initializers. A profile that adds computation rules must establish confluence for the enlarged relation.

### Comparing applications of an assumed function

Suppose `F` is a function parameter and the checker must compare `F a b` with `F c d`. In this context it must establish that `a` converts to `c` and `b` to `d`. More generally, two applications headed by an assumption or an opaque declaration with no computation rule convert exactly when their heads agree, they have the same number of arguments, and corresponding arguments convert. Head identity is the resolved binder or declaration identity. A local alias of `F` exposes that same head when unfolded.

The reason is that reduction can change the arguments but leaves the head and the number of applications intact. If the two terms convert, confluence gives them a common reduct. The arguments at each position consequently have a common reduct too. In the other direction, conversion of corresponding arguments can be used inside their applications. The [checked proof](../../examples/NeutralConversion.agda) derives both directions for the finite function grammar and recovers argument conversion under local definitions when their expansions have neutral heads. The [text and byte key encoder](symbols.md#comparing-the-generated-text-and-byte-keys) uses this result to recover each list element from a conversion between generated terms.

For example, let `F : $ { 1 } -> $ { 1 }`. Both `$ { 0 }` and `($ { 0 } -> $ { 0 })` inhabit `$ { 1 }`. Given `x : F ($ { 0 })`, checking `x` at `F ($ { 0 } -> $ { 0 })` fails because a universe and a product have different heads. Now supply the constant function `\ (_ : $ { 1 }) -> $ { 1 } = $ { 0 }` for `F`. Both result types reduce to `$ { 0 }` and the specialized check succeeds.

This distinction matters for coverage. A mismatch between arguments to an assumed function cannot by itself justify omitting a branch that becomes reachable at a concrete function. Proving that a function is injective is a separate obligation. Given an arbitrary `f : A -> B`, evidence of `Eq B (f x) (f y)` alone cannot establish `Eq A x y`. A constant Boolean function gives reflexivity at its outputs even when its inputs are distinct constructors. [Coverage at a function-computed index](type-system.md#when-a-function-computes-the-index)

### Comparing terms under local definitions

In a context with an assumed type `A` and the local definitions `T = A -> A` and `Alias = T`, the checker may apply a value of type `Alias` to an argument of type `A`. Expanding `Alias` must recover the original outer `A`, including under a later binder that also happens to be called `A`.

For a finite sequence of assumptions and nonrecursive definitions, expand each initializer using the preceding context. Leave assumptions as variables. In the function fragment, two terms convert using local unfolding exactly when their expansions convert by β and let. With records, compare the expansions using projection and [literal entry exchange](kernel-records.md#comparing-literals-in-different-orders) as well. The [function-only proof](../../examples/LocalDefinitions.agda) shows that exchange leaves every term in that grammar unchanged. The forward direction checks that looking up a definition and expanding its written body give the same term. For the reverse direction, each term converts to its own expansion by ordinary unfolding and substitution. An implementation may share these expansions. [Checked local-definition proof](../../examples/RawDefinitions.agda)

Suppose the products `(Pi x A B)` and `(Pi y C D)` convert in this context. The domains convert there, and the codomains convert under the corresponding fresh assumption. A lambda’s result annotation and body can likewise be compared under its bound variable. For a let body, the corresponding substitution uses its actual initializer. Comparing `t` and `u` under `x : A = v` gives the same answer as comparing `t[v/x]` and `u[v/x]` in the preceding context. The checked fixture proves both directions.

When substituting for an outer assumption, rewrite later definitions too. For example, substituting `Nat` for the outer `A` above changes the initializer of `T` to `Nat -> Nat`. The general substitution lemma for conversion requires the substitution to respect each definition it crosses. Extending it through a definition updates the initializer. Discharging a definition with its own body meets the requirement. The typing proof below checks the context and the types of the substituted arguments. A consumer of separately supplied declarations must also replay their interfaces.

### Preservation under every reduction

In a well-formed context, each reduction of a well-typed term in the [finite function and record fragment](kernel-records.md#typing-the-projection-and-its-reduct) preserves its original type. This includes reducing a domain, a lambda’s result annotation, an application argument, a local initializer or a [record entry](kernel-records.md#reducing-an-initializer).

The [preservation proof](../../examples/RawPreservation.agda) includes unfolding a local definition. It represents rigid declarations by outer assumptions and transparent declarations by acyclic definitions. It also shows that every ordinary step in the [confluence proof](../../examples/RawConversion.agda) is a step of this relation. Since each parallel step decomposes into ordinary steps, both paths to a common reduct preserve the starting types.

For a [worked example](../../examples/FunctionTyping.agda), assume `A : (U 0)`. Let `T : (U 0)` have initializer `(let S (U 0) A S)`. Its body can return `(lam z T A z)` because the checker can unfold `T` to `A`. Reduce the initializer to `A` before reducing anything in the body. A checker that treats the new local binding as an arbitrary type would lose the justification for giving `z` the result type `A`. The proof transfers the body’s derivation to the context with the new initializer. Each use of the old defining equation follows by unfolding the new definition and converting between the two initializers. Discharging the outer let now gives the identity on `A`, still at the original type.

The [shared typing rules](../../examples/RawTyping.agda) establish **uniqueness of typing up to conversion**. If a checked term has types `T` and `T′` in one context, those types convert. For an application, product injectivity gives conversion of the two codomains, and substituting the actual argument preserves it. For a product, the domain and codomain each have a unique universe level, so both derivations take the same maximum. For records, uniqueness holds both at [fixed declaration order](kernel-records.md#typing-the-projection-and-its-reduct) and with [comparison by key](kernel-records.md#passing-a-record-without-rebuilding-it). The [stronger result for convertible terms](kernel-records.md#why-convertible-types-have-the-same-level) gives convertible types even when the terms have different annotations. [Exchanging literal entries](kernel-records.md#exchanging-entries-in-a-typed-term) preserves the assigned type in either case, including when the exchanged entries occur in a local definition. Each extra term form or profile reduction needs its own cases.

## Conversion in this fragment

Conversion compares well-typed terms in the same context under the same kernel profile. A reference implementation for the finite-level terms in this chapter can normalize both sides and compare the results as follows.

- Substitute at a lambda application or local definition. Unfold transparent checked definitions and use only the computation rules supplied by the profile. Compare universe levels by their natural-number values. Distinct finite levels fail conversion.
- For two closed [literal values](kernel-literals.md), use their ordinary expansions at the checked carrier. A compact and an expanded value must give the same conversion judgment.
- Compare two products, or two lambdas, by comparing their domains, bringing both bound variables into correspondence, and comparing their scoped components under that correspondence. For lambdas this includes the checked result annotations. An outer variable stays distinct from every freshly introduced binder.
- A variable or opaque declaration at the head of an application can leave a *neutral* term, a computation which cannot reduce further in this context. Two such applications compare by the identities of their heads and the conversion of corresponding arguments. The fact that two results are both stuck supplies no equality on its own. A lambda and an unknown function variable have different normal forms.
- For concrete-key [records](kernel-records.md), [expose the receiver’s record type](kernel-records.md#finding-the-record-type-behind-an-alias) to [infer the type of a projection](kernel-records.md#inferring-the-type-of-a-projection). Compare [nested declarations](kernel-records.md#comparing-nested-declarations-by-key) by key, with a fresh receiver for each declaration. The [raw checker](kernel-records.md#checking-a-complete-record-from-raw-terms) uses this comparison even when a [dependent result](kernel-records.md#passing-a-record-without-rebuilding-it) refers to fields of the argument. Reduce literal projections and compare matching keys and values. For two neutral projections, require the same key and compare the records they project from by conversion. For example, both uses of [`r.B` in a constructor](kernel-inductives.md#projecting-a-type-from-an-earlier-field) refer to the same `r` even under different numbers of binders. A [constructor reference](kernel-inductives.md#why-the-self-binder-must-stay-distinct) compares by checked family and constructor key. An eliminator on a known constructor uses the branch equation at that key, including when the constructor comes from a structurally equal family. For two stuck eliminations, compare the checked families and motive levels, then their parameters, motives, branches by key, indices, and scrutinees under the ordinary typed comparison rules.

For example, in a context with a bound `f : Nat -> Nat` and checked `zero : Nat`, `(app f (let x Nat zero x))` converts to `(app f zero)`. Replacing the head on the second side with a different bound variable `g : Nat -> Nat` fails conversion. A Boolean comparison of the two functions, if a library supplies one, is irrelevant to this check.

A checker may share subterms, delay substitutions, or compare heads before reducing arguments. For a completed judgment it must produce the same answer. Exhausting a time or memory budget before comparison finishes yields an incomplete check. It supplies neither a proof of equality nor evidence of distinct normal forms that could justify omitting a match arm.

## Checking raw input

Start with a well-formed context. To infer a type for an annotated core term, inspect its outer constructor and check its immediate subterms. Normalizing arbitrary input first can make the checker itself loop. In this algorithm every call to the normalizer receives a **type already known to be well formed**.

| Input | Checking procedure |
| --- | --- |
| Variable or declaration reference | Look up its checked type. Reject an unknown reference. |
| `U i` | Return `U (i+1)`. |
| Product or lambda | Infer the type of the domain and require its normal form to be a universe. Extend the context with the parameter and do the same for the codomain. For a product, return the universe at the maximum of those levels. For a lambda, also check its body against the codomain and return the product. |
| Application | Infer the function's type and expose a product by conversion. Check the argument against its domain and substitute the argument into its codomain. A well-formed type whose normal form has any other head fails this test. |
| Local definition | Check the annotation as a type and the initializer against it. Infer the body’s type in the context containing the actual definition. Substitute the initializer into that result before returning it. |
| Record declaration | Check the field types in order, binding each field for the rest of the declaration. Reject repeated keys. Return the universe at the maximum field level, starting at zero. |
| Annotated record literal | Check the annotation, expose its declaration and match the keys exactly once. Check each initializer against the field type specialized by earlier values. Return the written annotation. |
| Projection | Infer the receiver’s type and expose a record declaration. Find the key and specialize its type by earlier projections of that receiver. |

To check a term against a well-formed expected type, infer its type and compare the two types by conversion. For example, `let T : U 1 = U 0 in (λ x : T. x)` can declare `U 0` as its lambda’s result annotation. The inferred type of the body is `T`. Unfolding that binding makes the comparison succeed. In contrast, take the raw term `d = (lam x (U 0) (U 0) (app x x))`. Contracting `(app d d)` reproduces that same application. The checker rejects `d` when it reaches the inner `(app x x)`, because the type of `x` is a universe. It never needs to contract the outer application.

The [shared inference fixture](../../examples/RawChecking.agda) constructs a typing derivation on success. A type error carries a proof that the required derivation cannot exist. For example, if an argument fails at an exposed domain, another typing derivation for the same function would have to give it a convertible product. Product injectivity then gives the same domain up to conversion. Its [record instance](kernel-records.md#checking-a-complete-record-from-raw-terms) accepts literals in any entry order and compares declarations at fixed field order. A [separate comparison](kernel-records.md#comparing-declarations-through-a-fresh-receiver) checks reordered declarations through their projections.

The [function-only normalizer](../../examples/FunctionNormalization.agda) supplies comparisons for the finite function fragment. On a checked type it contracts one redex at a time, unfolds local definitions, and [compares the resulting terms structurally](../../examples/RawEquality.agda), including annotations and binder references. The [bounded comparison for records](kernel-records.md#comparing-terms-after-reduction) uses the same structural test after sorting resolved literal entries. Preservation gives an exposed product its original universe. Confluence ensures that a normal form with another head cannot convert to a product. The [unrestricted function checker](../../examples/TargetNormalization.agda) uses the [termination proof](finite-normalization.md#why-the-target-terminates) to finish each request.

The same normalizer can compare two checked terms at an arbitrary checked type. For example, [replaying a dependency assignment](../checked-interfaces.md#interpreting-a-producers-dependency-references) compares a proposed replacement for a transparent definition with its substituted body. Both must first check at the substituted type.

The executable checker gives each normalization request its own step allowance. A term already in normal form succeeds at zero. If it needs one contraction and the allowance is zero, the request reports exhaustion. Given evidence of termination, `sufficientBudget` follows the reductions that the normalizer selects and counts them. At that allowance the bounded run returns the same normal form and evidence as the unrestricted run. Once a request succeeds, `extendBudget` proves that any larger allowance gives the same answer.

At allowance zero, inference reports an incomplete check for the local alias above. At one it accepts. If the lambda instead declares its result as `U 1`, zero again gives an incomplete check, but one now exposes the mismatch and inference rejects the term. For fixed inputs, two runs of inference or interface replay cannot give opposite completed verdicts. An acceptance supplies the very typing or interface evidence that a rejection rules out.

### When a finite allowance settles the whole check

In an application, the checker first exposes the function’s product type. The argument check then uses the domain it found. For example, take this context in declaration order, with `:=` denoting a transparent local definition in the kernel.

```text
A : U 1 := U 0
B : U 1 := A
F : U 1 := (U 0 -> U 0)
f : F
x : B
```

Replaying `f x` at `U 0` needs one unfolding to expose the product at `F`. Checking the argument requires two unfoldings in a single normalization request, from `B` through `A` to `U 0`. At zero or one step per request, replay is incomplete. At two it accepts. Changing the claimed result to `U 1` still leaves the check incomplete at one step. At two the checker finishes checking the application and rejects the result claim. Both verdicts persist at every larger allowance.

For the finite function fragment, the same two properties hold for arbitrary inputs to this checker.

- Once a bounded run finishes, increasing the allowance for each request preserves its verdict and evidence. This holds for both acceptance and rejection and requires no assumption about unfinished runs.
- By [strong normalization](finite-normalization.md#why-the-target-terminates), every fixed inference or replay reaches the unrestricted answer at some finite allowance and keeps it at every larger allowance. Replay includes validating the supplied context. The input term or claimed type can be ill typed.

The [Agda proof](../../examples/ReplayBudget.agda) follows the conversion questions asked by the [shared checker](../../examples/RawChecking.agda). The checker builds its requests by structural recursion over the raw context and term. Each path through the request tree is finite. Each question carries the typing evidence for its inputs. A successful answer determines the next question. A negative answer refutes a prerequisite and ends that branch. To construct a sufficient allowance, take the maximum of the bound for the current question and the bound for the continuation selected by its answer. Exhaustion supplies neither answer. This gives a bound for this derivation without assuming one allowance suffices for every source program.

The evidence comparison is between two executions of the same checker. Another implementation can use a different normalization strategy and produce its own checked evidence. Step counts in the example apply to the fixture’s reduction strategy. The [checker with records](kernel-records.md#checking-a-complete-record-from-raw-terms) also preserves completed verdicts. Its [termination proof](record-normalization.md) covers dependent fields and comparison by key.

For any allowance fixed independently of the input, a closed expected type can exhaust it even when its normal form is `U 1`. Start with `T₀ = U 1` and write `Tₙ₊₁ = let X : U 2 = Tₙ in X`, with each `Tₙ` standing for the whole preceding term. Every `Tₙ` has type `U 2`. Contracting the outer let of `Tₙ₊₁` exposes `Tₙ` in one step, so the fixture’s normalizer takes exactly *n* steps to reach `U 1` from `Tₙ`. At three steps per request, replaying either `U 0` or `U 1` against `T₄` is incomplete. At four, replay accepts `U 0` and rejects `U 1`. [Proof for arbitrary alias depth and both replay cases](../../examples/FunctionNormalization.agda)

#### Computing the result after checking local bindings

Consider a unit that binds `X` to a universe and returns that universe without referring to `X`.

```sigmal
X = $ { 0 };
$ { 0 }
```

In the finite function fragment, the checker infers `U 1` for `X` and accepts `let X : U 1 = U 0 in U 0` at `U 1` without reducing anything. A caller that asks for the value still needs one let contraction. At zero steps the computation is unfinished. At one it returns `U 0`.

The [proof for resolved bodies](../../examples/SourceBudget.agda) starts with a fixed context, a sequence of inferred or annotated bindings, a final expression and an expected type. Increasing the allowance preserves the exact core term produced by [binding inference](../../examples/SourceLets.agda). The kernel checks that term at the expected type before computing its value. Once this process rejects the input or returns a normal form, every larger allowance gives the same result. A [rejection](../checked-interfaces.md#can-checking-the-mapped-body-fail) rules out every way of supplying the missing local annotations at that expected type.

[Strong normalization](finite-normalization.md#why-the-target-terminates) gives a sufficient allowance for each such input. Take the largest allowance needed by any check along that path, including the final computation if the checks succeed. This covers a bad context or a bad binding as well as a bad final expression. Parsing and name resolution precede the proof.

Why does a theorem about types cover the last computation? For any `t : A`, the term `let x : A = t in U 0` is itself a type in `U 1`. Every reduction of `t` can also run inside that initializer. Strong normalization of all formed types therefore implies strong normalization of every well-typed term in this fragment. Knowing only that one strategy can discard the unused binding would tell us nothing about reductions of `t`.

## Worked judgments

**A curried dependent function.** The identity function at finite level zero elaborates to this closed term. The `Pi` in the outer lambda is its result annotation.

```text
(lam A (U 0) (Pi x A A)
  (lam x A A x))
```

In the context `A : (U 0), x : A`, the innermost body `x` has type `A`. The whole term has type `(Pi A (U 0) (Pi x A A))`, which belongs to `(U 1)`. If the inner body is changed from `x` to `A`, checking fails. The body would have type `(U 0)` where the bound type `A` is required.

**A local type alias.** Assume the checked declarations `Nat : (U 0)` and `zero : Nat`, with `zero` denoting `0` at type `Nat`. The source block `{ T = Nat; x : T = 0; x }` elaborates to the following term.

```text
(let T (U 0) Nat
  (let x T zero x))
```

Inside the outer body, unfolding `T` allows `zero` to check at type `T`. The inner let has type `T`. Substituting `Nat` for `T` gives the whole block type `Nat` in the empty local context. The term reduces to `zero`. Applying the identity above first to `Nat` and then to this block also yields `zero : Nat`. With the initializer `(U 0)` in place of `zero`, the inner binding fails to check. The [normal-form proof for polymorphic functions](finite-normalization.md#what-can-a-closed-polymorphic-function-return) also covers other closed implementations with the identity’s type.

**Capture avoidance.** In the context `A : (U 0), y : A`, evaluate the following application. Its final argument refers to the outer `y`.

```text
(app (lam x A (Pi y A A) (lam y A A x)) y)
```

The result is alpha-equivalent to `(lam z A A y)` for fresh `z`. Returning `(lam y A A y)` would change the result into the identity function. Both terms have the same type, so testing the result type alone would miss this error.

The [kernel rules for records](kernel-records.md) extend these judgments to dependent fields and projection. For a directly positive inductive family, the elaborator [infers the uniform parameter prefix](kernel-inductives.md#inferring-the-parameter-prefix) and records it in the checked declaration. The kernel uses that split to check constructors and eliminators. General formation with open or higher levels remains [work for the kernel specification](../implementation-gaps.md#k1-a-checkable-core).

## Replaying a closed identity proof

This unit defines a type of unary natural numbers and a family for equality at any small type. Supply the standard text-key constructor and the profile’s `Nat` for the level expression `$ { 0 }`. The program opens no prelude. Its own zero is `Unary.Zero`. [Source fixture](../../examples/closed-identity.sigmal) · [Frontend dependencies](../compile-units.md#checking-source-without-an-open-prelude)

```sigmal
{{#include ../../examples/closed-identity.sigmal}}
```

[Run the Rust compiler on the source](../running-compiler.md#checking-an-identity-proof) to check the proof and try changing one endpoint. To replay the elaborated unit, first check these two family declarations. Each result universe is `(U 0)`. Juxtaposition below denotes ordinary application. [Checking family declarations](kernel-inductives.md#checking-a-directly-recursive-declaration)

| Family | Parameters | Indices | Constructors under the parameters |
| --- | --- | --- | --- |
| `Unary` | none | none | `Zero : Unary`, `Next : Unary -> Unary` |
| `Same` | `A : (U 0), x : A` | `y : A` | `Refl : Same A x x` |

Check the closed lambda for `identity` in the [worked judgments](#worked-judgments). Let `z` abbreviate `(ctor Unary Zero)`. Supply the proof term and its claimed type separately.

```text
term         = (ctor Same Refl) Unary z
claimed type = Same Unary (identity Unary z) z
```

The family type `(A : U 0) -> A -> A -> U 0` itself lives in `U 1`. Once applied, `Same Unary z z` lives in `U 0`. In the constructor signature `Refl : Same A x x`, the result uses the parameter `x` twice. Removing the index binder `y` leaves both occurrences bound to `x`. Hence `Same.Refl` takes exactly `A` and `x`.

The constructor application has type `Same Unary z z`. Unfolding `identity` and applying its two lambdas reduces the first endpoint of the claim to `z`, so the term checks. Now change only the last endpoint to `(ctor Unary Next) z`. At the last index, the inferred type has `Zero` and the claim has `Next z`. Those constructor heads differ, so the claim fails conversion.

The unit body binds `identity`, then `proof`, and returns `proof`. Contracting both lets in the raw syntax leaves the same witness whether the annotation used `z` or `Next z`. Replay checks the initializer against its annotation before accepting the returned value.

There is a second test for clients of a checked interface. Give the client an opaque declaration for `identity` at the same function type. The application at `Unary` and `z` stays neutral. Reflexivity alone cannot discharge this version of the claim. If a producer instead declares the identity transparent and its required body is unavailable, replay needs that dependency to finish. The [Agda fixture](../../examples/DependentReductions.agda) checks the closed proof and eliminates a hypothetical equality of zero with its successor.

### Reading the proof from Sigmal source

Run the following command from the repository root with Rust, a C11 compiler, and Agda 2.8.0 available. It reads the checked-in source on each run. The Rust fixture reads a byte slice. Its command-line driver supplies standard input, and its C entry point accepts a pointer and length. Both can emit the two family declarations and the complete term, including the annotations on the local definitions. Agda and a [small Rust checker](#checking-the-identity-proof-in-rust) check the same reading against a claim supplied by the consumer. [Source reader](../../examples/read-identity.rs) · [Replay script](../../examples/check-identity-source.sh)

```sh
sh book/src/examples/check-identity-source.sh
```

To check the [reference compiler’s output](../running-compiler.md#exporting-a-proof-from-source) as well, set `SIGMALC` to the path of a built CLI. The script translates the generated CBOR to Agda. It checks the declarations in the order the writer emits them, `Same` followed by `Unary`. The Agda checker accepts the claim at zero and rejects the request with the second endpoint changed to the successor of zero.

```sh
SIGMALC=target/release/sigmalc sh book/src/examples/check-identity-source.sh
```

For the source reading, the consumer first requires `Unary` followed by `Same`, including the constructor keys and their signatures under the family binders. Both checkers derive the callable constructor types there, then check the returned term at `Same Unary Unary.Zero Unary.Zero`. The source reader supplies no parameter counts, callable types, or verdict. A second replay takes independently written core declarations with the split already recorded. In both constructor orders, the same proof body checks at zero and the successor proof fails at zero. [Recorded constructor scopes](kernel-inductives.md#replaying-the-recorded-split)

| Change to the producer | What the fixture checks |
| --- | --- |
| Use the original source | The body agrees with the independently written core term. Agda accepts it at allowance 3 and reports an unfinished check at 0. |
| Remove the documentation line before `proof` | Both sources produce identical declarations and the same term. The consumer checks the original source against its independently written claim. |
| Declare `Next` before `Zero` | The reader emits the constructors in that order. The consumer still checks the proof at `Unary.Zero`. Pairing the reordered declarations with the original body fails because its constructor references still use the old slots. |
| Rename the type parameter of `identity` to `Unary` | The parameter shadows the outer family. The resolved declarations and body stay identical. A separate use of `Unary.Zero` through that parameter fails in the reader. |
| Change only the final endpoint in the annotation of `proof` | Replay rejects the initializer, even though dropping the annotation would leave the same returned witness. |
| Replace every use of `Unary.Zero` in the proof with `Unary.Next Unary.Zero` | In either declaration order, the proof checks at the successor on both sides and fails at the consumer’s requested zero endpoints. |
| Rename `Refl` and its use together, change its declared result to `Same A x y`, add or remove a key, or exchange the signatures of `Zero` and `Next` | The declarations fail the consumer’s interface check. The reader itself rejects a duplicate `Zero`. |

The reader keeps the source spelling for parsing and diagnostics. For lookup it compares decoded names. For example, spelling the first constructor `` `\u{5a}ero` `` leaves the proof unchanged. A space before the closing backtick would change the key. The [quoted constructor example](source-tokens.md#selecting-a-constructor-by-its-decoded-name) checks the reader’s result against keys built directly from Unicode scalar values in Agda. Both the source reader and the package reader use the same [Agda string encoder](../../examples/agda-text.rs).

The script also reads two separate declarations of `Signal` with their two nullary constructors in opposite orders. Agda compares the declarations and the returned values by constructor key. A third unit returns the other constructor at the same type. [Comparing constructor values from two units](kernel-inductives.md#comparing-constructor-values-from-two-units)

In `Stamp`, the family parameter and the field of `Mark (tag : Unary);` have the same name. The shorthand takes two arguments. Passing zero and its successor gives a value of `Stamp Unary.Zero`. If the written result refers to the stored `tag`, the constructor takes just the stored value, and passing the successor gives a value of `Stamp (Unary.Next Unary.Zero)`. Agda checks the resolved signatures against independently written ones and rejects each call at the other result type. [Source unit](../../examples/shadowed-stamp.sigmal) · [Constructor field scope](kernel-inductives.md#when-a-constructor-field-shadows-a-header-parameter)

For proof exchange, the script combines each source-read body with the core family declarations and an explicit producer claim. It checks the term at that claim before comparing it with the caller’s requested theorem. [Checking the requested theorem](../checked-interfaces.md#checking-the-theorem-the-caller-asked-for)

The C host compares the delivered term with the Rust result and retains a diagnostic location across calls. To build the hosted reader as a static library, run `rustc --edition=2021 --cfg identity_reader_library --crate-type=staticlib read-identity.rs` in the examples directory. The entry point `fixture_read_identity` returns the reading. For a [direct constructor call](matches.md#checking-a-qualified-call-from-source), it checks the declarations needed to establish the parameter count. For a [computed receiver](matches.md#computing-the-family-before-a-constructor-call), it also checks the expression that produces the family. Use `fixture_check_identity` to check the whole identity proof. Both entry points run in a bare Wasm host that supplies its own allocator. For a [whole record argument](kernel-records.md#from-a-source-literal-to-a-checked-call), a [returned record literal](kernel-records.md#checking-a-returned-record) or a [nested initializer](kernel-records.md#checking-a-nested-record-initializer), the reader emits a `recordReading` for Agda. The hosted replay checks the resulting term. [Freestanding reader](../embedded-backend-tests.md#reading-sigmal-source-in-a-bare-wasm-host) · [C callback declarations](../../examples/check-reader-location.c) · [Source locations](../compiler-library.md#locating-a-diagnostic-in-source)

The reader handles the subset used by these fixtures, including bare ASCII names, backtick names, named and anonymous binders, [inline functions](function-expressions.md#checking-a-call-with-an-inline-function), constructor shorthand and qualified constructor references. It infers types for local values such as `z = Unary.Zero;` and for fields in [a record used through projections](matches.md#selecting-a-family-from-a-record). For `$ { e }` it accepts a single [integral numeral](source-literals.md#reading-a-numeral-at-an-expected-integer-type) and records its exact value. Names use text-derived keys. For an empty block or an [implicit result](kernel-inductives.md#checking-an-implicit-result), the reader emits `profileUnit n`. This Agda expression builds the ordinary constructor application under `n` source bindings. Its replay uses the supplied profile context. The closed identity proof still starts from the empty context. A general frontend must implement profile lookup and the full source grammar. For the [version 1 proof package](../checked-interfaces.md#a-portable-proof-package), Agda [reconstructs the result types of lambdas](../checked-interfaces.md#a-lambda-as-the-proof) and compares the resulting declarations and core term with the source reading. The package covers a subset of checked interfaces. [Source syntax](syntax.md)

### Checking the identity proof in Rust

A host can ask for a proof of `Same Unary z z` with either `z = Unary.Zero` or `z = Unary.Next Unary.Zero`. The [Rust checker](../../examples/replay-identity.rs) needs only the source bytes, the choice of endpoint and a work allowance. To try the two requests from the examples directory, run the following commands. The first prints the checked unit and its type. The second reports `WrongClaim` and exits with status 1.

```sh
rustc --edition=2021 read-identity.rs -o read-identity
./read-identity --check-zero < closed-identity.sigmal
./read-identity --check-one < closed-identity.sigmal
```

The identity request requires exactly the two resolved family declarations above, including their levels. Inserting a definition between them shifts the bindings in the caller’s claim. The [source reader](kernel-inductives.md#using-an-earlier-definition-in-a-constructor) accepts that order, but the identity request reports `Declarations`.

The checker uses the constructor keys to locate `Zero` and `Next`. Both signatures refer to `Unary` in the same scope. Entering the second constructor in the context shifts its references past the first. The checker [derives the parameter split](kernel-inductives.md#checking-constructor-types-from-source) of `Same` from the result `Same A x x`. The first two arguments agree with the header. The third uses `x` where the header has `y`, so `Refl` takes just `A` and `x`. The claim sees both families and their constructors. The remaining definitions belong to the proof body.

The [replay script](../../examples/check-identity-source.sh) also defines `choose` to take a `Unary` and return `Same Unary Unary.Zero`. Then `(choose Unary.Zero).Refl` supplies both uniform parameters through the receiver. The script also stores `Same Unary Unary.Zero` in a record field `F` and uses `api.F.Refl` as the witness. Both proofs check in either declaration order of `Zero` and `Next`.

Changing the constructor result to `Same A x y` gives a well-formed family with three uniform parameters. The command `--derive` reports three. The identity checker still rejects that family because the caller requested the original declaration.

Local definitions can use other levels. For example, `u : $ { 2 } = $ { 1 };` checks. Changing the annotation to `$ { 3 }` fails even if the proof never uses `u`.

For each definition the checker forms the annotation, checks the initializer and keeps the normal type and value together. A reference under further binders shifts both by the number of slots crossed. Application checks the argument before substituting it into the result type and reducing the call. If substitution puts a lambda at the head of another application, reduction continues there. Products take the maximum of the two levels. Comparison preserves exact levels and includes every lambda’s result annotation.

The [replay script](../../examples/check-identity-source.sh) runs both checkers in both constructor orders. On success it checks that Rust returned the entire input reading and that the returned type agrees with Agda’s independently constructed claim. The cases below exercise the body checker while keeping the declarations fixed.

| Change | Why it matters |
| --- | --- |
| Replace the first endpoint with `apply (identity Unary) Unary.Zero`, where `apply f x` returns `f x`. | Substituting the first argument exposes a call to the identity. The endpoint reduces to zero. |
| Apply `(\ (A : $ { 0 }) (x : A) -> A = x)` directly to `Unary` and `Unary.Zero`. | The second domain and the result type both specialize to `Unary`. |
| Use `pick Unary.Zero (Unary.Next Unary.Zero)`, where `pick x y` returns `x`. | The first argument stays bound to zero under the binder for `y`. |
| Introduce `T : $ { 0 } = Unary;` and `id : T -> T = identity T;`, then use `id Unary.Zero`. | Both the type alias and the local function unfold. |
| Insert an unused `bad : $ { 0 } = $ { 0 };`. | The initializer lives one level too high. |
| Try to prove `Same Unary (f Unary.Zero) Unary.Zero` by reflexivity inside a function taking any `f : Unary -> Unary`. | The parameter has no definition to unfold. |

The two checkers count work differently. Agda bounds contractions per normalization. Rust counts visits during inference, reconstruction of terms from normal forms, lifting, substitution and relocation of constructor signatures. The reader has a separate limit on [copying arguments from aliases](../embedded-backend-tests.md#checking-a-proof-without-a-backend). The tests compare completed judgments and check exhaustion separately. The [bare Wasm test](../embedded-backend-tests.md#checking-a-proof-without-a-backend) exercises retry through both language interfaces.

### Replaying reflexivity with distinct variables

In the same source unit, replace the final expression `proof` with these two definitions and their result.

```sigmal
first = \ (A : $ { 0 }) (a : A) (b : A) -> A = a;
keep = \ (n : Unary) (m : Unary) -> Same Unary (first Unary n m) n =
    Same.Refl Unary n;
keep
```

Check the body of `keep` with fresh `n` and `m`. The expected type reduces to `Same Unary n n`. Changing only its last endpoint to `m` fails. Changing only the proof to `Same.Refl Unary m` also fails, as does exchanging the arguments in `first Unary m n` while keeping the rest of the original definition. A test that substitutes zero for both variables before checking the body would accept all three changes. The [Rust test](../../examples/read-identity.rs) keeps the two family declarations, defines `first` and `keep`, and returns `keep Unary.Zero Unary.Zero`. It checks `keep` under distinct binders before checking the call, so all three changes fail.

More generally, take a witness already checked at `Same A x x` and a well-formed claim `Same A l r` with the same resolved family and carrier. To reuse that witness, conversion must identify `x` with each of `l` and `r`. The head of the applied family stays rigid, so conversion compares the corresponding arguments. Conversely, those two conversions suffice to check the witness at the claimed type. A caller can still supply a parameter `p : Same A l r` and return `p` directly when `l` and `r` are distinct variables. Its declared type already matches the claim. [Conversion of neutral applications](#comparing-applications-of-an-assumed-function)

This example catches an error in a checked interface. Suppose its copy of the constructor signature gives `Refl` the type `(A : U 0) -> (x : A) -> Same Unary Zero Zero`, where `Zero` denotes `Unary.Zero`. This is a well-formed function type with the right number of arguments. Using it as an assumption accepts the original closed example but rejects the body of `keep`. A consumer resolves the constructor key in the checked family and derives its signature there. If it uses a separately supplied signature, that signature must convert to the derived one under the binders. [Constructor references](kernel-inductives.md#core-forms)

The [Agda replay fixture](../../examples/ClosedIdentityReplay.agda) runs the finite function checker on the two local definitions and their returned proof, then checks `keep` with both binders. A signature that unfolds to the derived one passes. The fixture also proves the endpoint criterion for any rigid family head in that fragment. Starting from the resolved declarations of `Unary` and `Same`, it [infers their parameter prefixes](kernel-inductives.md#adding-a-constructor-can-change-a-parameter-into-an-index) and derives the types of `Zero`, `Next`, and `Refl`. It uses those types to check the returned proof. Changing the source result of `Refl` to `Same A x y` would make all three header binders uniform and give callers a constructor with three arguments. That declaration describes a different family. [Comparing structural families](kernel-inductives.md#comparing-separately-declared-families)
