# Lexical defaults

At a definition boundary in a block or compile unit, `_ T = value;` registers a default for any type `T`. Parse `T` like the annotation in `x : T = value;`, up to the binding `=`; `_` is not applied as a hole. Thus `_ Nat -> Nat = id;` registers a function type without extra parentheses. `_ (T) = value;` has the same meaning when parentheses group the type expression. Both forms expand to the same registration. The checker verifies that `value` has type `T` using the defaults already in scope, then binds it once to a fresh internal name. The registration is visible after the declaration. An inner scope can shadow it. Reject a new registration if its type is definitionally equal, at that declaration, to one already registered in the same scope. This includes two names for the same type. The word `default` remains an ordinary identifier.

When a default owns a handle, lookup still selects the nearest matching registration. The [ownership check](../ownership.md#registering-an-owned-handle-as-a-default) determines whether that binding can supply the argument. Moving its handle leaves the registration in scope.

## Initializing a default from an outer scope

With `Nat` and its successor `S` in scope, this unit uses the outer default to compute the inner one. The quoted name `` `_` `` holds a separate value. [Source fixture](../../examples/default-initializer.sigmal)

```sigmal
{{#include ../../examples/default-initializer.sigmal}}
```

The block `{ T = Nat; T }` gives the registration its type, `Nat`. Both `before` and the argument in `S _` use the outer default of 3. Once the initializer checks, `id _` gives 4. Thus `inner.before` is 3, `inner.after` is 4, and `outside` is 3. The anonymous parameter of `readName` leaves the quoted name in scope, so `named` is 9. Discarding a call to `readName` installs no default. In a fresh scope with no enclosing registration, `_ (Nat) = S _;` fails at the argument to `S`.

In the checked term, the new local binding holds `S` applied to the previously selected reference. Adding the binding shifts the positions of earlier references. On leaving the scope, substitution for the new binding recovers its initializer and preserves any earlier selection. The [finite-kernel proof](../../examples/LexicalDefaults.agda) checks these two substitutions for any registered type in the fragment and any checked function from that type to itself.

## Resolving argument holes

1. Run [ordinary inference](type-system.md#inferring-dependent-arguments) on the whole call using all arguments and the expected result type, if any. Leave a numeric literal’s type open whenever those constraints do not yet determine it.
2. Among unresolved `_` arguments whose expected type is known and has at least one matching registration, select the leftmost hole in source order. Match by [definitional equality](type-system.md#conversion-and-proofs) at the hole. Search scopes from inner to outer and stop at the first scope with a match. If exactly one registration matches there, insert a reference to it and return to step 1. If several match there, report an ambiguity at the hole and identify the matching declarations.
3. When no hole is eligible for lexical lookup, group literals whose carrier is the same unresolved type variable after ordinary inference. Choose `Rat` for a group containing any decimal-point or exponent spelling, and `Nat` for a group containing only whole-number spellings. Apply this rule to each unconstrained group independently. Return to step 1 after filling the carrier types so that the new constraints reach any remaining holes.

Once the necessary comparisons have finished and these steps make no further progress, any remaining hole is a compile-time error. The diagnostic identifies the unresolved argument and reports its expected type if known, or which type is still undetermined. Lookup never tries registrations to guess an unknown expected type.

For example, suppose `inc : Nat -> Nat` and `b : Bool` are in scope along with the following universe-generic function.

```sigmal
identity = \ (u : Nat) (A : $ { u }) (x : A) -> A = x;
```

```sigmal
_ (Nat) = 3;
_ ($ { 0 }) = Nat;
&{
    next = inc _;
    idNat = identity 0 _;
    value = identity 0 _ _;
    flag = identity 0 _ b;
}
```

The first registration supplies `3` wherever a `Nat` argument needs a default, regardless of the parameter’s name. Thus `next` is `inc 3`. The second supplies a type, so `idNat` is `identity 0 Nat`. In `value`, the first hole takes `Nat` from the default for `$ { 0 }`. Rerunning inference gives the second hole expected type `Nat`, whose default is `3`. The call elaborates to `identity 0 Nat 3`. In `flag`, the supplied argument `b` determines the missing type as `Bool` during ordinary inference.

An expected result type can also settle a hole. With only the two defaults above, `flag : Bool = identity 0 _ _;` determines `A = Bool` before lookup. The remaining argument needs a `Bool` and has no default, so the checker reports the missing `Bool` argument. Adding `_ (Bool) = Bool.False;` before the call makes it elaborate to `identity 0 Bool Bool.False` and return the `False` constructor.

The same rule covers functions, [typeclass dictionaries](../typeclasses.md#lexical-defaults), and proofs. A proof default must supply [checked evidence](type-system.md#host-supplied-evidence). Each inserted reference follows the ordinary ownership rules. [Registering an owned handle](../ownership.md#registering-an-owned-handle-as-a-default) shows where the grant moves and which later holes may borrow it. To use an imported value as a default, register it in the importing scope. A [wildcard import](../compile-units.md#opening-a-record-that-contains-a-default-value) makes that value available by name. Later shadowing preserves the bindings captured by an earlier call or partial application.

### An incomplete comparison during lookup

Suppose the outer scope registers `11` for `Nat`, and an inner scope registers `22` for a transparent alias of `Nat`. A hole expecting `Nat` selects 22. If a checker exhausts its reduction budget while comparing the alias, selecting 11 would change the program’s value. It can resume the comparison or report that checking is incomplete. Moving on to an outer scope requires establishing that the nearer scope has no match. Likewise, inserting one candidate requires ruling out any competing match in the same scope. Numeric fallback cannot bypass an unfinished comparison that could change the selected argument.

The [finite checker fixture](../../examples/FunctionNormalization.agda) tests lookup with two scopes and a hole expecting `U 0`. Comparing a local alias for `U 0` leaves the lookup incomplete at zero steps and selects the inner registration at one step. An inner registration for `U 1` is already distinguishable at zero steps, so the outer registration wins. [Kernel conversion](kernel.md#conversion-in-this-fragment)

An unfinished comparison also matters when admitting a new registration. Suppose the scope already registers a value at `Nat` and a second registration uses a transparent alias for `Nat`. Accepting the second declaration requires ruling out a duplicate in that scope. If conversion runs out of steps, the checker can resume it or report an incomplete check. Once the alias reduces, the checker rejects the duplicate at its declaration.

A lookup can finish even if an outer registration would take more steps than the checker has. Consider two defaults registered while `A` and `B` are distinct, with values `x : A` and `y : B`. Check a fresh hole of type `A` in a context where `B` now unfolds to `A`. If `x` is the only registration in the inner scope and `y` is in the outer scope, zero reduction steps suffice to select `x`. If both were registered in the same scope, the hole is incomplete at zero steps and ambiguous at one. Every larger allowance identifies the same two bindings.

For a fixed hole with a known expected type in the finite function fragment, a completed lookup keeps its answer at every larger allowance. By [strong normalization](finite-normalization.md#why-the-target-terminates), every such lookup eventually gives the unrestricted result, including when all scopes miss. The bound covers every competitor in the selected scope and every registration in nearer scopes. A matching scope ends the search, so the proof needs no bound for any farther scope. These results concern a lookup after ordinary inference has supplied its target type. [Lookup proof](../../examples/DefaultBudget.agda) · [Kernel conversion budgets](kernel.md#when-a-finite-allowance-settles-the-whole-check)

## Defaults under type parameters

Check registrations and holes in a generic function with its parameters in scope. A bound type parameter is a known, rigid type. A registration for `A` can fill a hole of type `A` there. A registration for `Nat` alone cannot fill it, even if a later caller supplies `Nat` for `A`. Use a registration only when conversion establishes a match without assigning an inference variable. A variable discarded by reduction does not prevent a match.

```sigmal
pickBoth = \ (A : $ { 0 }) (B : $ { 0 }) (a : A) (b : B)
             -> &{ first : A; second : B; } = {
    _ (A) = a;
    _ (B) = b;
    &{ first = identity 0 A _; second = identity 0 B _; }
};
pickBoth Nat Nat 11 22
```

The two registration types are distinct while checking the body. The first hole selects the binding for `a` and the second selects the binding for `b`. Specialization substitutes into these checked references. The call returns `&{ first = 11; second = 22; }`. Repeating the duplicate-registration check after substitution would reject this valid call. If a consumer instead writes `pickBoth Nat Nat _ 22` with `_ (Nat) = 99;` in scope, its own hole supplies 99 for `a`, so the first field is 99.

Duplicate detection still uses conversion. For example, if `Marker = \ (T : $ { 0 }) -> $ { 0 } = Nat;`, then `Marker A` and `Marker B` both reduce to `Nat` in the generic body. Registering defaults for both in one scope is a duplicate at the second declaration. Merely having a proof of equality in scope does not add a conversion rule.

## When a match arm makes defaults ambiguous

Suppose a function takes `n, m : Nat`, freely reusable vectors `xs : Vec Nat n` and `ys : Vec Nat m`, and a proof `p : Eq Nat n m`. It registers `_ (Vec Nat n) = xs;` and `_ (Vec Nat m) = ys;` in the same scope. Both registrations check there. In the `Refl` arm of a match on `p`, the length `m` refines to `n`. A new hole sees both registrations at the same type.

| Expression in the `Refl` arm | Outcome |
| --- | --- |
| `identity 0 (Vec Nat n) _` | Report ambiguity at `_` and point to both registrations. |
| `identity 0 (Vec Nat n) xs` | Return `xs`. The argument is explicit. |
| `{ _ (Vec Nat n) = ys; identity 0 (Vec Nat n) _ }` | Return `ys`. The inner scope supplies the only match consulted. |

At length one, `xs` might contain 11 and `ys` might contain 22. Source order would silently choose between different results. An arm that makes no such lookup remains valid, and entering it preserves references already resolved outside the arm.

### Keeping a choice made before refinement

The following unit opens a [record](../../examples/refined-defaults-context.sigmal) containing `Nat`, `Vec`, `Eq`, and the universe-generic `identity`. It returns a function that makes one choice outside a match and another inside the `Refl` arm. [Compile unit](../../examples/refined-defaults.sigmal)

```sigmal
{{#include ../../examples/refined-defaults.sigmal}}
```

Let `.choose` supply this unit. Given singleton vectors `xs` containing 11 and `ys` containing 22, the call `.choose 1 1 xs ys (Eq.Refl Nat 1)` returns `xs` in `earlier` and `ys` in `current`. The initializer of `previous` selects the registration for `xs` while `n` and `m` are still independent. The fresh hole sees the arm’s registration for `ys`. Removing that inner registration makes the fresh hole ambiguous. Removing the fresh hole as well and writing `current = previous;` gives `xs` in both fields. Ambiguity concerns the registrations a hole can use, even if a particular caller supplies the same vector twice.

In checked core the arm must justify using `ys` at length `n`. For this example, let `R` denote the declared result record at `n`. Use the equality eliminator with motive `λ j q. Vec Nat j -> R`. At reflexivity the branch receives a vector at length `n` and can put it in `current`. The field `earlier` uses the already chosen binding for `xs`. Apply the result of elimination at `m, p` to `ys : Vec Nat m`. This gives the required record even when `p` has yet to reduce. A consumer of the checked function substitutes the call arguments into this term. Its own default registrations affect only holes at its call site. [Check the expansion in the compiler](../running-compiler.md#checking-a-choice-after-an-index-changes) · [Equality elimination](indexed-elimination.md#equality-and-empty-elimination)

The [scope lookup proof](../../examples/LexicalDefaults.agda) uses the finite kernel’s conversion service to compare registration types in the context of a hole. It scans from the innermost scope outward. A completed search lists every matching binding position in the nearest matching scope, or gives an empty list after ruling out every registration in the chain. Any two completed searches of the same ordered scopes in the same context yield the same list. A singleton supplies an ordinary well-typed variable reference, which stays well typed under substitution. The fixture models the effect of refinement by changing a rigid type parameter into a transparent alias. It also checks the equality eliminator above and its result for the two singleton vectors.

## Nested calls and expected types

Parentheses in an argument group its expression. They do not commit its holes or numerals before a known parameter type from the surrounding call has been applied. Propagate ordinary constraints in both directions through the application tree before looking up an eligible default. Apply each lookup at the lexical position of its hole. The leftmost rule uses the source positions of the holes, and checking restarts after an insertion. A partial application has only the arguments actually supplied. When an expected record type connects several initializers, this order extends across their holes. [Shared record defaults](syntax.md#which-field-supplies-a-shared-default)

For example, assume the universe-generic `identity` above and the bindings below.

```sigmal
takeByte = \ (x : U8) -> U8 = x;
_ ($ { 0 }) = Int;
takeByte (identity 0 _ 7)
```

The parameter of `takeByte` requires the inner result to have type `U8`. That fixes the missing type to `U8` before the default for `$ { 0 }` can be used. The argument becomes `identity 0 U8 7` and the unit returns `7 : U8`. Replacing 7 with 300 fails the range check at `U8`. With an explicitly typed binding `n : Int = identity 0 _ 7;`, the later call `takeByte n` fails because a typed integer requires an explicit conversion.

An inference variable may be solved only by a term well typed in the scope where the hole was created. After reduction, assigning a variable to itself supplies no new constraint. Assigning it to a term that still contains that variable would create a cyclic substitution and is forbidden. If the occurrence lies inside a stuck computation, retain the equation when another argument could make it reduce. A solution also cannot refer to an inner binder that would escape its scope. When both sides are rigid constructor forms, incompatible constructors fail the comparison. A stuck computation may need another argument before comparison can proceed.

For example, let `same` take a type `A : $ { 0 }` followed by two values of type `A`. In `same _ flag count` with `flag : Bool` and `count : Nat`, the argument types already conflict. No choice of a lexical default can repair them. If a necessary constraint is still stuck when inference, eligible defaults, and numeral fallback have all stopped, the call fails checking.

### Solving a type hole under a function binder

A hole for `A : $ { 0 }` asks for one type in the scope of the call. Comparing two function types can produce an equation for that hole under an extra binder. The following unit assumes only `Nat` and returns 23 and 7. [Source fixture](../../examples/inferred-function-arguments.sigmal)

```sigmal
{{#include ../../examples/inferred-function-arguments.sigmal}}
```

In `applyAt _ keepFirst 23`, the domain of `keepFirst` fixes `A = Nat`. Now try `applyAt _ (idAt _)`. Write `B` for the inner hole. The supplied function has type `B -> B`, and the parameter requires `A -> (Nat -> A)`. Comparing domains gives `B = A`. Comparing codomains gives `B = Nat -> A`. Substituting the first equation into the second would require `A = Nat -> A`. The checker rejects the partial application even before anyone supplies `x`.

No type in the finite function fragment solves that equation. In the normal form of a candidate for `A`, count the leading products by following their codomains. Moving the candidate under a fresh binder shifts variable references and preserves this count. Forming `Nat -> A` adds one product. Conversion of the two formed types would require identical normal forms and therefore identical counts.

In `atNat _ seven`, comparing the result types under a fresh `T` gives `A = dropType T`. Reduction gives `Nat`, which is in scope at the hole. In `atNat _ idAt`, the proposed result type is `T -> T`. Both occurrences refer to the parameter introduced during comparison. There is no such `T` at the hole. The fact that the body of `atNat` eventually calls `get Nat` cannot change the type required of its argument.

To check a fully determined candidate, normalize it in the comparison context. Remove the extra binders if every free reference comes from the hole’s original context. Preserve binders inside the candidate and adjust indices that cross the removed binders. Check the recovered type at the universe expected by the hole. For example, under fresh parameters `T : $ { 0 }` and `x : T`, a candidate `T` still refers to a private binder after removing `x`. A candidate `X -> X` using an outer `X` survives both removals. With inference variables still unresolved, retain an equation whose outcome could change after substitution. Exhausting the normalization budget leaves the check incomplete.

The [checked scope test](../../examples/InferenceScope.agda) returns a type checked in the outer context and evidence that moving it back under all the comparison binders recovers the candidate by conversion. It also proves why the cyclic function argument above has no solution. The fixture covers any finite sequence of comparison binders in the finite function fragment, including a parameter whose type mentions an earlier one.

## Inference at a local definition

Finish checking an ordinary local initializer before introducing its name. An annotation on the definition gives the initializer its expected type. Without an annotation, infer the initializer's type using the arguments, holes, and defaults at that definition. Later callers see that checked type. Checking the final expression of a block against an expected type can constrain a call in that expression.

For example, with no defaults in scope, `n = identity 0 _ 7;` binds `n : Nat`. A later `takeByte n` fails. Writing `n : U8 = identity 0 _ 7;` fixes the type at the definition and the call succeeds. Writing `takeByte { identity 0 _ 7 }` also succeeds because the call inside the block is its final expression. In `takeByte { n = identity 0 _ 7; n }` the initializer has already fixed `n : Nat`.

An expected record type can constrain holes in its field initializers. An ordinary definition inside an initializer still finishes at its own boundary. With a type default of `Nat`, writing `item = { t = identity 0 _ _; t };` fixes `t` at `Nat` even when the record requires a byte. [Record initializer example](syntax.md#when-a-later-field-determines-an-earlier-fields-type)

<a id="whole-number-fallback"></a>

## Numeric literal fallback

With no defaults in scope, `identity 0 _ 1` leaves the type of `1` open after ordinary inference. The numeral takes type `Nat`, and the next inference pass fills the hole, giving `identity 0 Nat 1`.

For a function `same` taking a type and two arguments of that type, `same _ 1 0.5` and `same _ 0.5 1` both choose `Rat` when the shared type is otherwise unconstrained. `same _ 1 2` chooses `Nat`. With `_ ($ { 0 }) = U8;` in scope, `same _ 1 0.5` selects `U8` first and fails at `0.5`. Fallback cannot retry a call whose selected type rejected an argument.

When an ordinary match supplies an argument, its arms share the type of that parameter. Let `keep` be the identity function with an explicit type argument. In `same _ 0.5 (^ b { True => keep _ 7; False => 2; })`, all three literals share one type. With no defaults in scope, the decimal selects `Rat` even when `b` is already known. A [local definition](#inference-at-a-local-definition) settles its own type before the next expression. [A nested match in the compiler](../running-compiler.md#a-match-inside-another-arm)

With `_ ($ { 0 }) = U8;` in scope, the following cases distinguish a requested type default from numeral fallback.

| Source | Outcome |
| --- | --- |
| `identity 0 _ 1` | The type hole takes the lexical default `U8`. The result is `1 : U8`. |
| `n : Int = identity 0 _ 1;` | The result annotation fixes the hole as `Int` during ordinary inference. The binding holds `1 : Int`. |
| `identity 0 _ 300` | Compile-time range error. Once the hole selects `U8`, the literal must fit its range of 0 through 255. |
| `1` | The standalone literal has type `Nat`. Only an explicit hole requests a lexical default. |
