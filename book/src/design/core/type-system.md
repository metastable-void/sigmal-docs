# Type system

Sigmal's pure core is a dependently typed calculus with structural type identity. Types are terms. A well-typed term can appear in a later type, as in a function whose result type depends on its argument.

## Universes

A term of type `Nat` can index a finite universe. For example, `$ { 0 } : $ { 1 }`. The [universes chapter](universes.md) gives the formation and conversion rules. <span id="crossing-finite-universe-levels"></span>[Crossing finite universe levels](universes.md#crossing-finite-universe-levels) requires an explicit lift.

## Natural and signed integers

`Nat` and `Int` have unbounded range. A fixed-width integer has the range of its declared width and signedness. The [numbers chapter](numbers.md#natural-and-signed-integers) defines their values together with <span id="exact-rational-values"></span>[exact rationals](numbers.md#exact-rational-values).

<span id="integer-conversions"></span>[Integer conversions](numbers.md#integer-conversions) · <span id="extracting-a-chosen-number-of-bits"></span>[Low-bit extraction](numbers.md#extracting-a-chosen-number-of-bits) · <span id="fixed-width-arithmetic"></span>[Fixed-width arithmetic](numbers.md#fixed-width-arithmetic) · <span id="widening-narrowing-and-saturating-in-one-call"></span>[Worked signed-byte example](numbers.md#widening-narrowing-and-saturating-in-one-call)

## Functions

The dependent function type `\ (x : A) -> B` binds `x` in `B`. If `A : $ { u }` and `B : $ { v }` under that binding, with finite levels `u` and `v` in scope outside the binder, the function type has [level `u ⊔ v`](universes.md#maximum-of-two-levels). A function value `\ (x : A) -> B = body` checks when `body` has type `B` under that binding. Applying the function to `a : A` gives the result type obtained by substituting `a` for `x` in `B`.

### Inferring dependent arguments

When checking a call, the checker reduces its type constraints using the same rules as [definitional equality](#conversion-and-proofs). When both sides reduce to the same constructor, the checker compares arguments at injective positions. At such a position, equal constructor values must have equal arguments. If reduction gets stuck on a function of an unknown argument, the checker retains the constraint. It rechecks the constraint once another argument, the expected result type, or a [lexical default](lexical-defaults.md#resolving-argument-holes) supplies the missing information. Ordinary inference does not search for inputs that make an arbitrary function produce a given result.

For example, suppose `first` takes `(n : Nat)` followed by `(xs : Vec Nat (S n))`. Given `four : Vec Nat 4`, the call `first _ four` equates the length `S n` with `4`. Since `4` is `S 3` and successor is injective, the call elaborates to `first 3 four`, even with `_ (Nat) = 2;` in scope.

The argument can also determine an expression whose value is still unknown. Suppose `v : Vec A (list.length A xs)`. Comparing this type with `Vec A n` gives the solution `n = list.length A xs` even if `xs` depends on a runtime choice. A checked match inside that expression already has a motive. Applying it to the scrutinee’s indices and the scrutinee gives the result type without having to select an arm. A candidate must still [type check in the scope of the hole](lexical-defaults.md#solving-a-type-hole-under-a-function-binder). [List example](../running-compiler.md#inferring-a-length-chosen-at-runtime)

A constructor payload may need an expected type. For example, suppose `At` takes a `ByteString` index and `read` expects `(s : ByteString)` followed by `At s`. Both `read _ (At.Key b"\0")` and `read _ (At.Key (ByteString.Wrap (&{ octets = b"\0".octets; })))` determine the same index. The checker uses the constructor declaration that checked the payload. It still checks the scope of every free variable in the application. A field whose value depends on a fresh comparison binder cannot escape the comparison.

A [C string literal](kernel-literals.md#the-terminator-in-a-c-string) can also determine part of an index. This time let `At` take a `CString` index. Suppose `read` expects `(i : Fin 255)`, `(t : CString)` and a value of type `At (CString.More i t)`. In `read _ _ (At.Key c"\xffA")` the first byte determines index 254 and the tail is `c"A"`. Both solutions take precedence over defaults. With `c""` the constructor is `End`, so no arguments to `More` can satisfy the constraint.

Now suppose `pairs` takes `(n : Nat)` followed by `(xs : Vec Nat (double n))`, and `six : Vec Nat 6`. Let `double` recurse on its input, with `double 0` reducing to `0` and `double (S k)` reducing to `S (S (double k))`. In `pairs _ six`, reduction of `double n` needs to know the constructor of `n`. If nothing else determines `n` and there is no `Nat` default, the checker reports the unresolved argument. Both `pairs 3 six` and `pairs _ six` with `_ (Nat) = 3;` pass because `double 3` reduces to `6`. With `_ (Nat) = 2;` the latter call fails because `double 2` reduces to `4`.

### Functions over finite universe levels

For a fixed level `u`, the type of identity on types in `$ { u }` lives at its successor. Quantifying over all finite levels gives the whole function type level ω. [Functions over finite universe levels](universes.md#functions-over-finite-universe-levels) · <span id="storing-a-universe-generic-function"></span>[Storing a universe-generic function](universes.md#storing-a-universe-generic-function)

When a product’s level depends on a parameter, a checked interface can carry the bound until specialization. <span id="checking-a-symbolic-product-level"></span>[Checking a symbolic product level](universes.md#checking-a-symbolic-product-level) · <span id="a-symbolic-bound-over-a-finite-enumeration"></span>[Finite enumerations](universes.md#a-symbolic-bound-over-a-finite-enumeration) · <span id="a-level-that-changes-after-specialization"></span>[Specialization example](universes.md#a-level-that-changes-after-specialization)

## Records and dependent fields

The [kernel rules for records](kernel-records.md) define formation, field checking, structural comparison, and projection for concrete keys. A record type associates symbol keys with field types. A field type can refer to parameters in scope and to fields declared earlier in the same record type. Declare each field before any field whose type uses it. This rules out cyclic field dependencies. A record can also [store its own finite universe level](kernel-records.md#a-universe-level-stored-in-a-record) and expose a value at the corresponding type. A type field may depend jointly on [several independent selectors](kernel-records.md#a-level-depending-on-two-stored-fields).

```sigmal
HasDefault = &{
  A : $ { 0 };
  default : A;
};

natDefault : HasDefault = &{
  A = Nat;
  default = 0;
};
natDefault.default
```

For any `d : HasDefault`, the projection `d.default` has type `d.A`. When checking `natDefault`, substituting `Nat` for `A` makes the expected type of `default` concrete. The record type `HasDefault` itself lives in `$ { 1 }` because one of its fields ranges over `$ { 0 }`.

Record type equality requires the same key set and compares the types at matching keys, with references to corresponding fields identified. There is no implicit width subtyping. Reordering independent declarations preserves the type when the bindings stay the same. For instance, `empty : A` and `append : A -> A -> A` can appear in either order after a field `A`. Records with entirely independent fields follow the same rule. Two record literals of the same type compare structurally by their corresponding fields. These rules specify type checking and equality. A foreign interface that exposes the record directly selects its [target layout](../ffi.md#foreign-record-layout).

A dependent pair (Σ-type) packages a value `a : A` with a value of type `B a`. With `A` and `B` in scope, `&{ first : A; second : B first; }` expresses that pair with named projections. The same relationship can also be expressed with a single inductive constructor taking `a` and then an argument of type `B a`. The two representations support the same pairing operation. Choosing an inductive representation does not make its type definitionally equal to a record type.

## Inductive families and elimination

An inductive family can take parameters and indices. Each constructor has a type ending in an application of the family. A grouped header and directly nested lambdas elaborate to the same parameter telescope, so constructor signatures can use the family's name in either spelling. The first profile checks [strict positivity for direct children, products, and structural record fields](kernel-inductives.md#checking-a-directly-recursive-declaration). Nested recursive occurrences under another family and mutual declaration groups are unsupported. The [example unit](../../examples/vector-family.sigmal) binds `S` to the standard successor and returns `Vec`. This structural `Vec` illustrates the parameter and index rules. The standard library’s `Vec` uses the same source signatures with a fixed brand. [Standard type identities](../compile-units.md#identity-of-standard-structs-and-enums)

```sigmal
{{#include ../../examples/vector-family.sigmal}}
```

In `Vec A n`, every constructor result and recursive occurrence passes `A` unchanged. `Nil` returns `Vec A 0`, so `n` is an index. The elaborator [infers the longest uniform prefix](kernel-inductives.md#inferring-the-parameter-prefix) and writes both telescopes into the checked declaration. For `Eq A x y` below, `Refl` returns `Eq A x x`, making `A` and `x` parameters and `y` the index.

A family’s finite result level can depend on its uniform parameters. For example, a [list with a packaged element type](kernel-inductives.md#a-list-at-the-level-stored-in-a-parameter) has level `p.n` for a package `p` chosen by the caller. Every stored field must fit at that level before the caller supplies `p`. The result level cannot depend on an index.

Matching on a constructor makes its arguments and the corresponding index available to that branch. A dependent match supplies a motive, a type family giving the result type for each possible scrutinee. Each branch must inhabit the motive at its constructor, and the match must be exhaustive. Inductive families compare structurally by constructor keys and corresponding constructor types under a [correspondence for their recursive binders](kernel-inductives.md#comparing-separately-declared-families).

### A type constructor with a unique identity

A [nominal type expression such as `&@ UserId { value : Nat; }`](syntax.md#nominal-type-expressions) returns a type with an identity and ordinary public field names. A local unique symbol can also serve directly as the key of a data constructor. For example, let two **distinct** logical compile units each contain exactly this source.

```sigmal
brand = @{};
Box = \ (A : $ { 0 }) -> $ { 0 }
    = #{
        @{ brand } : A -> Box A;
    };
Box
```

Each unit returns a type constructor of type `$ { 0 } -> $ { 0 }`. Suppose the resolver supplies the first as `.left` and the second as `.right`. The declarations have different constructor keys because the two `brand` sites belong to different units. Consequently `.left Nat` and `.right Nat` are distinct types even though both wrap a single `Nat`. The following function fails at its body.

```sigmal
\ (x : .left Nat) -> .right Nat = x
```

If `.alias` refers to the same producing unit as `.left`, the analogous function from `.left Nat` to `.alias Nat` checks. Applying `.left` to another element type preserves the constructor site and changes its type argument. An ordinary local alias such as `UserId = Nat;` cannot introduce such a distinction. This encoding uses the existing [structural family comparison](kernel-inductives.md#comparing-separately-declared-families) and the [site identity rule](symbols.md#identity-of-a-local-symbol). A library can expose ordinary named functions for constructing and inspecting its wrapped values.

### Checking a match result

For `^ x : P { … }`, first obtain the checked family, uniform parameters, and indices of `x`. Check that `P` accepts those indices and the scrutinee at those indices and returns a type. For each constructor, substitute its result indices and its constructed value into `P` to get the branch's expected result type. The match returns `P` applied to the original indices and scrutinee. A nominal brand is already among the fixed family parameters.

For example, take the [standard nominal `Bool`](kernel-inductives.md#standard-bool) with its two nullary constructors.

```sigmal
{{#include ../../examples/indexed-entry.sigmal:5:8}}
choose = \ (b : Bool) -> Pick b = ^ b : Pick {
    True => 7;
    False => Bool.False;
};
choose Bool.True
```

The first match returns a small type on each branch. The second match supplies `Pick` as its motive. Its `True` arm checks at `Nat` and its `False` arm at `Bool`. The final application reduces to `7 : Nat`. In the `False` arm, replacing `Bool.False` with `7` fails because a numeral cannot inhabit `Bool`. In the header, `Pick b` alone would be the result type at one input. The annotation calls for the family `Pick`. A library can take both the result family and its finite level as arguments. [Checking the generic match](kernel-inductives.md#matching-at-a-finite-level-supplied-by-the-caller)

For a non-dependent match, check the arms against a common result type in the enclosing scope. A known type expected of the match supplies that type, so in a function returning `U8` the arms `True => 0;` and `False => 255;` both check as bytes. When synthesizing a result, constraints from the arms must determine a common type without letting any arm-local variable escape. For `Bool`, check both arms even when the scrutinee reduces to a known constructor. The [option decoder](../option-wire.md#checking-the-branches-the-encoder-never-reaches) illustrates this with a comparison of zero against itself. The [ordinary inference and numeral rules](lexical-defaults.md#numeric-literal-fallback) apply. Supplying an explicit motive expresses a result that varies with the scrutinee.

In the [sensor reader](../running-compiler.md#inferring-one-type-for-a-match), one arm binds a byte `x` and returns `keep _ x`. The other returns `keep _ 42`. The shared result type `U8` is available in the enclosing scope. The value `x` stays local to its arm. If the two arms instead returned `1` and `0.5` with no expected type, they would share the [fallback type](lexical-defaults.md#numeric-literal-fallback) `Rat`.

For example, if the expected type mentions a package `p`, an unannotated nonrecursive match on `p` keeps that result type fixed. A constructor binding uses the same rule. An explicit motive `carrier` makes the branch result depend on the freshly constructed package, while the result of the whole match has type `carrier p`. [Returning a dependent field](syntax.md#returning-a-field-whose-type-is-stored-in-the-same-struct)

For a family `Empty` with no constructors, `\ (A : $ { 0 }) (e : Empty) -> A = ^ e {}` checks. The function’s return annotation supplies `A`. With an explicit motive `P : Empty -> $ { 0 }`, `^ e : P {}` has type `P e`. In an initializer with neither an expected type nor a motive, an empty match has no arm from which to infer a result type. Replacing `Empty` by `Unit` in the function fails coverage because `Unit` has a reachable constructor. [Empty elimination](indexed-elimination.md#equality-and-empty-elimination)

An omitted impossible arm still needs justification in checked core. For example, the [vector head derivation](indexed-elimination.md#vectors) uses an internal motive that returns `Unit` at zero and the element type at a successor. Its result agrees with the required source type at the actual scrutinee index. Merely omitting the constructor from the kernel branch map would fail checking.

### Coverage for indexed matches

The checker instantiates each constructor at the scrutinee’s family parameters, takes fresh variables for its fields, and compares its result indices with the scrutinee’s indices. It reduces both sides and compares matching constructors at [injective positions](#inferring-dependent-arguments). If a required equality would equate distinct constructors of the same inductive type, that arm may be omitted. The elaborator uses the contradiction to justify the omission during kernel checking. If the comparisons get stuck and none establishes a contradiction, the match must still cover that constructor.

| Scrutinee type | Required arms | Index comparison |
| --- | --- | --- |
| `Vec A 0` | `Nil` | `Cons` would require `S k` to equal `0`. |
| `Vec A (S n)` | `Cons` | `Nil` would require `0` to equal `S n`. In the `Cons` arm, matching `S k` with `S n` refines `k` to `n`. |
| `Vec A (double n)` for an unknown `n` | `Nil` and `Cons` | `double n` can reduce to zero or a successor depending on `n`. |

For `xs : Vec A 0`, the match `^ xs { Nil => 0; }` is exhaustive. The same match on `xs : Vec A (double n)` is rejected because it omits `Cons`. A [lexical default](lexical-defaults.md#lexical-defaults) such as `_ (Nat) = 0;` cannot specialize the bound `n` for coverage. The match must handle every value its declared input type permits. The same index evidence determines whether the ownership checker must account for [a handle moved in the `Cons` arm](../ownership.md#which-constructor-arms-can-reach-a-later-move).

A function returning the head of `xs : Vec Nat (S n)` can use a single `Cons` arm. Its head field has type `Nat`. The [kernel derivation](indexed-elimination.md#vectors) gives a motive and both branches for this source match. Returning the tail at the caller's length also needs the injectivity of successor. The [vector tail derivation](indexed-elimination.md#returning-a-tail-at-a-refined-index) constructs that equality and transports the branch result. A [checked search under successors](indexed-elimination.md#finding-a-contradiction-in-natural-number-indices) constructs the contradiction when two natural-number indices first differ several constructors deep.

A [repeated constructor index](indexed-elimination.md#when-a-constructor-repeats-an-index) can link two otherwise compatible comparisons. At `Reading2 n (S n)`, the constructor `Same k` would require both `k = n` and `k = S n`. The reference compiler uses [checked induction](indexed-elimination.md#when-a-number-would-equal-its-own-successor) to exclude this case. At `Reading2 n (S m)` the independent inputs can satisfy `n = S m`, so the match still needs a `Same` arm. For a [tree inside a larger tree](indexed-elimination.md#when-a-tree-would-contain-itself), the checker applies the same induction to counts computed along the path from the root. If the equality occurs only in a [constructor field](indexed-elimination.md#when-a-constructor-carries-the-equality-as-a-field), the arm can eliminate that evidence explicitly.

#### When a function computes the index

A generic match must cover the constructors its callers can supply. Here the same function `f` computes the result index of both constructors.

```sigmal
Mark = \ (f : Nat -> Nat) (k : Nat) -> $ { 0 } = #{
    AtZero : Mark f (f 0);
    AtOne : Mark f (f 1);
};
read = \ (f : Nat -> Nat) (m : Mark f (f 0)) -> Nat = ^ m {
    AtZero => 0;
    AtOne => 1;
};
constant = \ (_n : Nat) -> Nat = 0;
read constant (Mark.AtOne constant)
```

In the body of `read`, conversion leaves `f 1` and `f 0` as distinct neutral terms. A generic function promising `Mark f (f 0)` therefore cannot return `Mark.AtOne f` directly. The match itself checks with the constant motive that returns `Nat` at every index. Its eliminator has both branches and applies to `m` at index `f 0`. When `f` is `constant`, both indices reduce to zero. The final call returns 1. Passing `Mark.AtZero constant` returns 0 at the same scrutinee type. Omitting either arm from the generic match fails coverage.

When `S` is the successor constructor, `AtOne` would require `2` to equal `1` in a match on `m : Mark S 1`. The source may omit that arm. Its kernel branch eliminates the contradiction. For another `f`, an explicit proof that `f 1` differs from `f 0` suffices for the same elimination. For example, take `f` to send zero to zero and every successor to one. It separates these two indices even though `f 1` equals `f 2`. [Checked coverage examples](../../examples/NaturalCoverage.agda)

#### When one index determines the type of the next

The [`Pick` family](#checking-a-match-result) gives `Nat` at `Bool.True` and `Bool` at `Bool.False`. In `Entry b i`, the type of the second index is `Pick b`. Assume `S` names the successor on `Nat`.

```sigmal
{{#include ../../examples/indexed-entry.sigmal:9:16}}
```

Check the indices in dependency order. The first index excludes `Flag`. At `Bool.True` both second indices have type `Nat`, and `0` conflicts with `S n`, excluding `Zero`. On `Entry.More n xs` the result is the stored `xs : Vec Nat n`. Equating the Boolean field of `Flag` with the natural number `S n` would itself be ill-typed.

For `Entry Bool.True (double n)`, the first index still excludes `Flag`. Both remaining arms are reachable across calls. At `n = 0` the scrutinee can be `Entry.Zero`. At `n = 1`, `Entry.More 1 xs` fits for any one-element vector `xs`. The [reference compiler](../running-compiler.md#checking-several-indices-together) accepts a match with `Zero` and `More` at an unknown length. [Core derivation](indexed-elimination.md#eliminating-at-two-dependent-indices)

### Structural recursion and induction

The kernel derives a recursor from each accepted inductive declaration. It takes a motive and one branch per constructor. Applied to a constructor, the recursor reduces to the corresponding branch with the constructor’s arguments and the recursive results for its children. Structurally recursive definitions elaborate to applications of this recursor. A proof by induction uses the same rule with the claim to be proved as its motive. The [addition proof](../running-compiler.md#checking-a-proof-by-induction) uses the induction hypothesis for the predecessor to establish the claim for its successor. The kernel equations give the branch types and reductions for [natural numbers](kernel-inductives.md#natural-numbers), [continuation children](kernel-inductives.md#a-continuation-as-a-family-of-children), and [indexed families such as vectors and equality](indexed-elimination.md).

[Recursion with a decrease proof](well-founded-recursion.md) applies the same kernel rule to an accessibility witness. For instance, Euclid’s algorithm recurses on a computed remainder by supplying evidence that it is smaller than the current divisor.

For `Vec A`, write `P n v` for the desired result type at `v : Vec A n`. The `Nil` branch supplies a result of type `P 0 Nil`. The `Cons` branch receives `k`, the element `a`, the tail `xs : Vec A k`, and the recursive result of type `P k xs`. From these it must produce a result of type `P (S k) (Cons k a xs)`.

A constructor can also store a family of children in a record. In [`Free Op A`](../effects.md#the-free-construction), the field `k : X -> Free Op A` places the recursive occurrence in the result of the continuation. For a motive `P` on programs, the branch for `Step f` gets a function of type `\ (x : f.X) -> P (f.k x)`. Applying it selects the recursive result for that child. Calling the interpreter on the original `Step f` again would require a recursive result for the parent, so the checker rejects that call. Strict positivity also rules out a constructor field of type `Bad -> Nat` in a declaration of `Bad`.

#### A recursive call in a match arm

A named function can use its own name in a constructor arm to refer to the recursive result for a child. For example, this [right fold](../../examples/fold-right.sigmal) imports the vector family as `.vector`. It keeps its element type, accumulator type, combining function, and seed fixed. It recurses on the tail of the vector.

A chain of directly nested lambdas whose final body is the defining match forms the same parameter header as a grouped lambda. Type ascriptions between those lambdas or around the match check the enclosed phrase without ending the chain. Each outer result annotation must agree with the function type formed by the later binders and final result. The direct-child check applies to either spelling. A parameter that shadows the function name remains an ordinary local binding. A block opens a scope and ends this defining chain.

```sigmal
{{#include ../../examples/fold-right.sigmal}}
```

Check the function's annotated header first. In its defining match, use the type of the scrutinee to obtain the family and its parameters. Abstract the scrutinee and its indices in the result type to form the motive. Here the motive is `λ n xs. B`. For [vector map](../../examples/vector-map.sigmal), the return type `Vec B n` gives the motive `λ n xs. Vec B n`. A call counts as recursive only when it resolves to the function being defined. If every apparent call resolves to a local binding that shadows the function name, the [ordinary match rule](#checking-a-match-result) applies.

The [Rust compiler](../running-compiler.md#keeping-a-fixed-argument-after-the-length) can recognize the indices in any order among the parameters before the matched value. Each variable index must be a distinct parameter; an index can also be a closed value. For example, given `(j : Nat) (keep : Nat) (i : Nat) (g : Grid i j)`, the motive takes `i`, `j` and `g` in that order. A recursive call on `child : Grid x y` passes `y keep x child` in the function’s order. The type of `keep` must stay valid as both indices change. A parameter of type `Vec A i` could instead follow `g` as a [changing argument](#a-recursive-call-with-a-changing-accumulator).

In each arm, introduce the constructor fields and the [recursive hypotheses generated for that constructor](kernel-inductives.md#generating-the-branch-hypotheses).

For a call to this definition inside the arm, check its ordinary argument types. Then check that its fixed arguments agree by conversion, its vector argument is the child supplied by a hypothesis, and its index agrees with that child's index. Replace the call with that hypothesis. In the example the two branches become `seed` and `λ k x tail ih. step x ih`. A transparent local alias for `tail` works by the same rule. Changing the call to `fold A B step seed n xs` asks for a result on the original vector. No hypothesis supplies it, so the definition fails. Both calls have ordinary result type `B`; checking the argument types alone would admit a loop.

For a function-valued child, apply the hypothesis to the same selector argument. In the `Free` example the result for `f.k answer` is `resume answer`. A branch can put `λ answer. resume answer` in another function or record and still use the ordinary recursor. A bare reference to the function being defined gives no unrestricted recursive value.

For a [child inside a record](kernel-inductives.md#recursive-children-inside-nested-fields), follow the projections from the constructor field and [derive the answer path](kernel-inductives.md#reading-a-recursive-answer). In `PairTree`, `score f.left.child` uses `ih.left` and `score f.right.child` uses `ih.right`. Both children have type `PairTree`. Comparing their types alone would let one call take the other’s result. When a [function returns the record](kernel-inductives.md#when-a-function-returns-a-record-of-children), apply the hypothesis before selecting the field. For example, the call on `(f 3).right` uses `(ih 3).right`.

After elaboration, the right-hand side contains only the checked recursor, its arguments, and its branches. Binding the resulting function makes it an ordinary first-class value for the rest of the scope. For a vector with elements `a` and `b` in that order, the generated term reduces to `step a (step b seed)`. No target handler or termination assumption enters this calculation.

#### A recursive call with a changing accumulator

For a left fold, let recursion on the vector return a function that accepts the current accumulator. The element type, result type and combining function stay fixed. The [left fold](../../examples/fold-left.sigmal) imports the same vector family. [Run the fold with two runtime arguments](../running-compiler.md#folding-a-vector-of-runtime-arguments).

```sigmal
{{#include ../../examples/fold-left.sigmal}}
```

In `Cons _ x tail`, the first pattern position discards the name of the tail length. Call that length `k`. The type of `tail` is still `Vec A k`. In the recursive call, `step : B -> A -> B` fixes the two type arguments, and `tail` fixes the length. Even with a default of `99` for `Nat`, [ordinary inference](lexical-defaults.md#resolving-argument-holes) gives `foldFrom A B step k tail`.

The motive is `λ n xs. B -> B`, so the hypothesis for `tail` has type `B -> B`. Replace the checked prefix `foldFrom A B step k tail` with that hypothesis. The remaining application becomes `ih (step acc x)`. The accumulator can change freely within its type. Moving the call back to the parent `xs` still fails the structural check, even inside the lambda. For elements `a` then `b`, applying the result to `seed` reduces to `step (step seed a) b`. The empty vector returns `seed`. [Ordered folds](../collections.md#ordered-folds)

A function result can also take an accumulator whose type changes with its length. The [vector reversal derivation](indexed-elimination.md#an-accumulator-with-a-dependent-type) checks this case with the same recursor.

The [Rust compiler](../running-compiler.md#reversing-a-vector-onto-another-vector) also accepts the accumulator parameters in the function header after the matched value. For a recursive definition, it moves those parameters into the result product in order. Each branch receives them after the constructor fields and recursive hypotheses, at the types determined by that constructor. A pattern binder still shadows a parameter with the same name. The universe of the entire product must stay fixed as the indices and subject vary.

With a written motive `P`, the prototype first checks the [ordinary match](#checking-a-match-result). In a recursive definition, `P` describes the result with the accumulator parameters in scope. Its application to the original indices and subject must agree with the declared result by conversion while all the parameters are still arbitrary. For example, if `P i ys` stands for `R i ys m acc`, the motive of the recursor returns `\ (m : Nat) -> \ (acc : Vec A m) -> R i ys m acc`. The written motive must use its own arguments for the varying indices and subject. Capturing the original input in their place would give a child the parent’s claim. At a closed index, the first compiler profile accepts a written motive that depends on the subject when no accumulator follows it. [A proof with a changing accumulator](../running-compiler.md#proving-the-order-of-a-reversed-fold) [A proof at a closed index](../running-compiler.md#folding-at-a-closed-index)

In a call, the arguments through the matched value select the recursive hypothesis. Any remaining arguments apply to that hypothesis. For example, `revInto A k tail` names the function that can accept the new length and accumulator. Both spellings elaborate to the same recursor. An ordinary match without a recursive call keeps its original scope and result type.

## Conversion and proofs

Definitional equality uses reduction and structural comparison. Applying a lambda substitutes its argument into the body. Projecting a field of a record literal selects its value. Matching a known constructor selects its branch. At const-required positions the checker compares normalized values.

Kernel conversion compares terms by reduction and structure, including under binders. It has no eta rule for functions or records. For an unknown `f : A -> B`, the expression `\ (x : A) -> B = f x` is a lambda and does not convert to `f` merely by removing its fresh argument. If `f` unfolds to the identity function, reducing under the lambda can still make the two terms alpha-equivalent. For an unknown `d : HasDefault`, the literal `&{ A = d.A; default = d.default; }` likewise does not convert to `d`. Projecting either expression at `default` gives definitionally equal terms. [Rebuilding a record from its projections](kernel-records.md#rebuilding-a-record-from-its-projections)

Program-level equality uses the [comparison dictionary](../typeclasses.md#equality-dictionaries) selected by the caller. Its Boolean result has no role in conversion.

For claims that conversion alone cannot establish, supply a proof. Propositional equality is itself an inductive family. For example, equality at the lowest universe can be written as follows.

```sigmal
Eq =
  \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 }
  = #{
      Refl : Eq A x x;
    };
```

Dependent elimination on equality gives transport. The core does not search for a proof, rewrite by user-supplied laws automatically, or identify functions by extensional reasoning.

### Two proofs of membership in one list

Suppose a list contains the number 7 twice. “7 occurs in this list” can be expressed by an inductive family. `Here` identifies the head occurrence, while `Later` supplies evidence for an occurrence in the tail. Both witnesses prove the same claim. A caller can inspect which occurrence its witness describes.

```sigmal
{{#include ../../examples/membership-evidence.sigmal}}
```

The unit opens `Nat` and aliases its successor and the standard `List`. It returns `&{ left = 0; right = 1; }`. In the family declaration, `x` is the uniform parameter and the list is the index. The `Later` branch receives an induction hypothesis for `prev`. Taking its successor gives the position in the larger list. No comparison of the list elements or search for a witness takes place. [Compile unit](../../examples/membership-evidence.sigmal) · [Structural recursion](#a-recursive-call-in-a-match-arm)

For these inputs, a function of just the member and the list would have to return both 0 and 1 to implement `position`. The [Agda fixture](../../examples/DependentReductions.agda) proves this impossible. It also checks a function that follows the witness to read the selected *element*. That result equals `x` for every list and witness, by induction. An implementation with `x` available can therefore return it directly for the element operation. Erasing the choice of occurrence in `position` would change its result. [Erasure at an entry point](../compilation.md#erasure-and-storage-at-an-entry-point)

### Host-supplied evidence

A host may supply a proof term. The core checker checks it against the claimed type by the same rules it uses for a proof from a Sigmal compile unit. For example, `Eq.Refl Nat 0` checks at `Eq Nat 0 0`. The checker rejects it at `Eq Nat 0 1` because `0` and `1` are distinct normal forms.

A theorem that relies on an unproved claim must take the claim as an explicit parameter, either directly or as a field of a record parameter. This requirement follows the evidence through projections, function calls, and imports. The proof interface admits no user-declared axioms. A host declaration such as `p : Eq Nat 0 1` can state a premise. To discharge it, the caller must supply evidence the kernel can check, including any proof dependencies.

For example, a compile unit can return this function over a dictionary of facts, using the `Eq` family above.

```sigmal
\ (n : Nat) (facts : &{ zero : Eq Nat 0 n; }) -> Eq Nat 0 n
= facts.zero
```

The kernel can check the whole function as a closed term. Its type says exactly what the caller must provide to obtain the equality. If another unit imports the function, it can supply a checked record or bind a premise of its own. [Using the imported proof](../checked-interfaces.md#importing-a-theorem)

## Symbols and static keys

A field label, constructor name, or import path segment is a value of type `Sym`. The chapter on [symbols and static keys](symbols.md) gives the comparison rules for <span id="text-derived-symbol-identity"></span>[text keys](symbols.md#text-derived-symbol-identity) and <span id="other-symbol-constructors"></span>[numeric and byte keys](symbols.md#other-symbol-constructors). A <span id="identity-of-a-local-symbol"></span>[local key](symbols.md#identity-of-a-local-symbol) identifies its introduction in a logical compile unit, including when <span id="referring-to-a-site-in-its-own-normalized-declaration"></span>[its normalized declaration refers to that site](symbols.md#referring-to-a-site-in-its-own-normalized-declaration).
