# Constructors and recursors

A match or structurally recursive function elaborates to a recursor for a checked inductive family. The constructor key selects the branch. The recursor supplies a recursive result for each child specified by the family. The rules below give the types and computation equations for the families used in the book. The motive takes values in one universe, independent of the indices and the subject. A caller can supply a finite level that depends on an enclosing static parameter. An unwritten motive may use a checker-inferred level. For a [nominal record](#expansion-of-a-nominal-record), the checker can infer the payload and wrapper match levels even with a written motive. [Inductive families](type-system.md#inductive-families-and-elimination)

## Core forms

A [family declaration](index.md#abstract-grammar) determines how to check these two terms.

```text
(ctor D k)
(elim D L params P branches indices t)
```

`D` identifies a checked family declaration. Its interface distinguishes uniform parameters from indices and gives a type for each constructor. `(ctor D k)` has the declared constructor type abstracted over the family's parameters. Applying it to parameters and constructor fields uses ordinary application. Its result determines the indices. A constructor name in the equations below abbreviates its reference with the indicated parameters supplied. In source, [family qualification](matches.md#referring-to-constructors) produces this constructor reference. A bare constructor in an expression requires a lexical binding.

For example, deriving a reflexivity constructor's signature keeps its endpoint parameter under the binders. A separately stored signature can have the right arity and agree at zero while giving the wrong result at a variable. [Replaying the signature under binders](kernel.md#replaying-reflexivity-with-distinct-variables)

In `elim`, first check the parameters against the family parameter telescope (an ordered list in which later types can use earlier arguments). The motive `P` takes the family's indices and a value at those indices and returns a type in `(U L)`. Check each branch against its generated type, with one branch per constructor key. Check the supplied indices and the scrutinee `t : D params indices`. The result type is `P indices t`. Looking up branches by key makes the term independent of constructor declaration order.

When the scrutinee reduces to a saturated constructor, select its branch and apply the computation equation for that constructor. When the scrutinee stays neutral, such as a bound variable, the elimination can stay neutral at its checked result type. Surface coverage may omit impossible arms. Kernel elimination still accounts for every constructor through its motive and branches.

The following equations use ordinary mathematical application and lambda notation for [core applications and annotated lambdas](kernel.md). Their binder and result types are supplied by the displayed branch interfaces. Each recursor name abbreviates the single `elim` form above.

### Checking the branch a closed match will skip

Use the standard `Bool` and `Nat`. Write `D` for the underlying Boolean family and `β` for its standard brand, so `Bool = D β`. A match selects a one-field record and projects its `value`. The field and constructor keys stand for text symbols. The numerals abbreviate zero and its successor.

```text
R        = (RecT [(value, v, Nat)])
P        = (lam b Bool (U 0) R)
branches = [(False, (rec R [(value, 0)])), (True, (rec R [(value, 1)]))]
result   = (get (elim D 0 [β] P branches [] (app (ctor D False) β)) value)
```

The parameter list fixes `β` and the index list is empty. The motive returns `R : (U 0)`, hence the zero after `D` in `elim`. The function type `Bool -> (U 0)` itself lives in `(U 1)`. Each branch needs a term of type `P` applied to its constructor, which reduces to `R`. The match at `False` reduces to the first record, and the projection returns `0 : Nat`.

Now replace the `1` in the `True` branch with `(app (ctor D True) β)`. That branch still requires a natural in its `value` field. Reject the supplied term even though reducing the closed match first would still give zero. An interface containing only `0 : Nat` checks on its own. That judgment establishes nothing about the discarded branches. [Checking record initializers](kernel-records.md#checking-a-literal-before-projecting-from-it) · [Agda reduction fixture](../../examples/DependentReductions.agda)

## Inferring the parameter prefix

In a source family `D a₁ … aₙ`, the leading binders that every constructor passes through unchanged are its uniform parameters. The rest are its indices. The source elaborator computes the split once for the whole family.

1. Resolve binders and expand constructor shorthand. An omitted constructor result stands for the family applied to its header arguments. Inspect the application of `D` in each constructor result and every recursive occurrence in its fields, including children selected by a function or record. Use the same transparent reductions as the declaration checker to expose these applications.
2. Starting at the first argument, compare the actual argument at that position in **every** application with the corresponding fresh header variable by kernel conversion. Stop at the first position with an argument that does not convert to the header variable. A constructor-local binder that shadows a header binder has a different identity. If a necessary comparison runs out of resources, the inferred split is incomplete. A smaller checking budget cannot turn a parameter into an index. When there are no constructors, the entire header is the uniform prefix.
3. Record the two telescopes explicitly in the checked declaration, preserving binder order and dependencies. Check the result level in the scope of the uniform parameters. Recheck each constructor in the context of the parameters and its own fields. The constructor's result gives an expression for each index, using the parameters and fields in scope. To use a length `k` specific to a constructor, bind `k : Nat` among its fields as `Vec.Cons` does. The index telescope does not put an extra argument in scope for the constructor.

The kernel takes the recorded split as input and checks the uniform arguments at every result and recursive occurrence. A consumer replaying the declaration needs no source text. A nominal family's desugaring adds its identity to the uniform parameters. It preserves the inferred split of the source arguments.

| Source family | Uniform parameters | Indices | Deciding occurrence |
| --- | --- | --- | --- |
| `Vec A n` | `A` | `n` | `Nil : Vec A 0` fixes the second argument to zero. The recursive tail also uses its own length `k`. |
| `Eq A x y` | `A, x` | `y` | `Refl : Eq A x x` passes `x` in the third position, where the header has `y`. |
| `ConsoleOp X` | none | `X` | `GetByte : ConsoleOp U8` fixes the answer type. |
| `Free Op A` | `Op, A` | none | Each constructor result and the continuation's recursive child pass both variables unchanged. |

For example, the checked header for `Vec` records parameters `[A : U 0]` and indices `[n : Nat]`. The checked header for `Eq` records parameters `[A : U 0, x : A]` and indices `[y : A]`. A caller still writes `Eq Nat 0 1`. The split determines what a constructor fixes and what the motive can vary during elimination.

### Using an earlier definition in a constructor

The result of `Wrap` uses the function `I`. Its definition determines whether `A` is a parameter or an index.

```sigmal
{{#include ../../examples/ordered-family.sigmal}}
```

Check `I` before checking `Box`. Unfolding `I` and taking one beta step reduces `I A` to the header variable `A`. That makes `A` a uniform parameter. The definition of `z` uses `N.Zero`, which selects `Unary.Zero` through the alias `N`. The call supplies `N` for the parameter and `z` for the field. Its type `Box (I N)` converts to `Box Unary`.

Change the body of `I` to `T -> T`. Now `I A` reduces to `A -> A`, so `A` becomes an index. The field still has type `A`, but the index binder is out of scope in the field declaration. The [constructor check](#checking-constructor-types-from-source) reports `unavailable`.

The [conversion test](../../examples/FunctionNormalization.agda) starts with the identity body already available. It needs one beta step under the binder. With zero steps left the check is unfinished. The [source replay](../../examples/check-identity-source.sh) checks the whole [unit](../../examples/ordered-family.sigmal), including the definitions on either side of `Unary`.

An earlier value can also fix an index. In [this unit](../../examples/local-index.sigmal), the argument `z` reduces to `Unary.Zero` for every choice of `i`.

```sigmal
{{#include ../../examples/local-index.sigmal}}
```

Since `z` cannot convert to the fresh variable `i`, the uniform prefix is empty. The caller writes `At.Here` with no arguments. The result checks at `At Unary.Zero` and fails at `At (Unary.Next Unary.Zero)`.

### When a constructor field shadows a header parameter

Resolve the implicit constructor result in the family header's scope. Carry those binder references under the constructor fields when building the full signature. In this example both the header parameter and the stored field are called `n`.

```sigmal
Stamp = \ (n : Nat) -> $ { 0 } = #@{} { Mark (n : Nat); };
read = \ (s : Stamp 3) -> Nat = ^ s { Mark k => k; };
read (Stamp.Mark 3 7)
```

Renaming the stored field gives the signature `Mark : \ (stored : Nat) -> Stamp n;`. The result uses the header parameter, so `Stamp.Mark 3 7` has type `Stamp 3` and `read` returns 7. Only the stored natural appears in the pattern. The anonymous brand travels with the family.

Writing the explicit signature `Mark : \ (n : Nat) -> Stamp n;` changes that result. The written `n` resolves to the field. Now the family's source argument is an index, and `Stamp.Mark 7` has type `Stamp 7`. A caller requiring `Stamp 3` rejects it. Both signatures are well formed. One fixture checks the application with two independent naturals. A second reads the structural form of `Stamp` from Sigmal source and checks the result of each spelling. It also rejects explicit results with a missing or extra family argument. [Scope fixture](../../examples/ConstructorScope.agda) · [Source replay](kernel.md#reading-the-proof-from-sigmal-source)

### Where the prefix ends

Suppose a family has header `Tagged tag n`, with both arguments of type `Nat`, and a single constructor `Start : Tagged tag 0;`. The uniform prefix is `tag`. The constructor call `Tagged.Start 7` has type `Tagged 7 0`, and its match pattern is just `Start`. If the author declares the arguments in the opposite order and writes `Start : Tagged 0 tag;`, zero ends the prefix at the first position. The later `tag` is now an index and is unavailable in that constructor signature. To store it, write `Start : \ (k : Nat) -> Tagged 0 k;`. The pattern for this version is `Start k`.

A later argument’s type can itself depend on the position where the prefix ends. This unit returns an inhabitant of `Pin 0 (Fin.First 0)`. The [bounded natural family](../collections.md#indexing-a-vector-with-a-bounded-natural) gives `Fin.First k` the type `Fin (S k)`.

```sigmal
Pin = \ (n : Nat) (i : Fin (S n)) -> $ { 0 } = #{
    Origin : Pin 0 (Fin.First 0);
};
Pin.Origin
```

Zero differs from the fresh `n`, so both arguments are indices. To check `Origin`, substitute zero into the second argument type. This gives `Fin (S 0)`, exactly the type of `Fin.First 0`. Comparing that value with the header variable `i : Fin (S n)` at the header’s type would reject the valid declaration. Conversely, `Origin : Pin 0 (Fin.First 1);` fails because the bound is two, and `Origin : Pin 0;` fails because the second argument is missing. Ending the prefix search still leaves the entire constructor result to check.

At every position within an agreeing prefix, substitution of the earlier actual arguments gives a type convertible to the corresponding header argument’s type. This justifies comparing the next pair at a common type. A completed split supplies agreement at every occurrence in each retained position and, if an index follows, a failed conversion at its first position. Those facts determine one length. Adding occurrences to the same comparison problem can shorten that length or leave it unchanged. The [prefix fixture](../../examples/UniformPrefix.agda) proves both properties, exercises a conversion that exhausts its allowance, and checks the dependent argument types of `Pin` in the finite function kernel.

### Deriving a constructor’s callable type

A caller supplies the uniform parameters followed by the constructor’s fields, in declaration order. Consider a type `T : $ { 0 }` and a family `F : T -> $ { 0 }`.

```sigmal
Transfer = \ (tag : T) (mark : F tag) (i : T) (j : F i) -> $ { 0 } = #{
    Carry : \ (k : T) (payload : F k) (adapt : F tag -> F k) ->
        Transfer tag mark k payload;
};
Transfer.Carry
```

The prefix ends after `mark`. The callable type binds `tag`, `mark`, `k`, `payload`, and `adapt`, and returns `Transfer tag mark k payload`. The function `adapt` occupies one field. Changing its domain to `F i` would leave the caller with no source for `i`. Changing it to `F k` gives a well-formed constructor with a different type. In particular, a caller with `adapt : F tag -> F k` could then fail to type-check.

To derive the type, keep each retained parameter’s annotation in its original scope. When bringing it under the family’s self binder, preserve references to outer declarations such as `T` and `F` and to earlier parameters such as `tag`. In the checked declaration, the header indices are out of scope throughout the constructor field telescope and result, including annotations inside function-valued fields. Bind the retained parameters around that telescope. Check the resulting field types and result at the [declared family](#checking-a-directly-recursive-declaration).

The [Agda fixture](../../examples/ConstructorExport.agda) implements this operation on resolved function terms. For any number of removed binders, it checks whether reinserting them reconstructs the original syntax and proves that the recovered term is unique. It also checks a call at the stated result and rejects the same call at `Transfer tag mark k (adapt mark)`, even though both last arguments have type `F k`. A failed scope check establishes that the original syntax mentions a removed binder. Whether a source elaborator may [reduce away that reference](#when-reduction-hides-an-index) before exporting the signature remains open. A [core reader](#replaying-the-recorded-split) always checks the supplied signature in its recorded scope.

### Checking constructor types from source

In this [source unit](../../examples/recursive-call.sigmal), `Step` stores a function that supplies a child at any index. The child and its parent share a tag.

```sigmal
{{#include ../../examples/recursive-call.sigmal}}
```

Both constructor results and the child returned by the function use the original `tag`. The second argument can be `n`, `k` or `Unary.Zero`. Only `tag` belongs to the common prefix. This gives the following callable types.

```text
Tip  : (tag : Unary) -> (n : Unary) -> D tag n
Step : (tag : Unary) -> ((k : Unary) -> D tag k) -> D tag Unary.Zero
```

Write `one` for `Unary.Next Unary.Zero`. The call `D.Tip one` supplies exactly the function that `D.Step one` expects. The unit returns a value of type `D one Unary.Zero`. Changing just the callback to `D.Tip Unary.Zero` fails at the argument. Keeping the call and asking for `D Unary.Zero one` fails at the result. In both cases the declarations still check.

From the examples directory, run the following commands to inspect the declarations.

```sh
rustc --edition=2021 read-identity.rs -o read-identity
./read-identity --derive < recursive-call.sigmal
```

The [Rust fixture](../../examples/replay-identity.rs) parses the unit and checks its family declarations. The output begins with `ready (installed (0 ∷ 1 ∷ [])`. Here `Unary` has no uniform parameters and `D` has one. The rest is the typing context in Agda notation. Each constructor type refers to the family from its own position in that context. For example, `Step` must refer past `Tip` to reach `D`.

The command `--derive` parses the whole unit and type-checks through the last family. It also checks [how many parameters a constructor receiver supplies](matches.md#checking-a-qualified-call-from-source) wherever the qualification occurs. It checks every earlier definition in order, including unused ones. Each adds its type and value to the context and leaves the list of parameter counts unchanged. For example, [the unit with `I` and `Box`](#using-an-earlier-definition-in-a-constructor) also gives counts `0 ∷ 1 ∷ []`. Its context contains `I` and `N`. The final definition of `z` belongs to the body.

For a body without whole records, the reader also needs types for [computed receivers](matches.md#computing-the-family-before-a-constructor-call), unannotated values and [initializers of records used through direct projections](matches.md#selecting-a-family-from-a-record). It checks trailing definitions in order through the last one that needs this work. If the final expression contains a computed receiver, it checks the whole body. The returned context still ends at the last family. If an earlier definition such as `unused : $ { 0 } = $ { 0 };` fails, the reader points to `unused`. If the lookup itself fails, the reader points to the key after the dot.

For a unit that passes or returns a whole record, [Agda checks the definitions](kernel-records.md#inferring-the-public-field-types) after the last family and infers the missing annotations there.

Every term in the prefix checked by Rust must fit the [Rust checker’s limits](../embedded-backend-tests.md#checking-a-proof-without-a-backend). For example, the reader can emit a [profile reference for `{}`](kernel.md#reading-the-proof-from-sigmal-source), but this checker starts in an empty context. It reports `Unsupported` if a definition in the prefix needs that reference.

The [replay script](../../examples/check-identity-source.sh) compares the counts and the entire context against [Agda’s replay](../../examples/ClosedIdentityReplay.agda) of the same resolved syntax. Separate [Rust tests](../../examples/read-identity.rs) and Agda judgments check the body at a type supplied in that context. An ill-typed annotated definition beyond the checked prefix can still fail that check even when `--derive` succeeds.

| Source change | Result from `--derive` |
| --- | --- |
| Replace `D tag k` with `D tag i` inside the callback. | `unavailable`. The constructor would need the removed header index `i`. |
| Give a field the type `D -> Unary` in a family `D` with no arguments. | `invalid`. The field takes a recursive value as input. |
| In [the `Mark` example](matches.md#checking-a-qualified-call-from-source), write `(J z).Mark` in the final call. | `invalid`. The receiver supplies an index before the dot. |
| In the [`choose` example](matches.md#computing-the-family-before-a-constructor-call), write `(choose Unary).Mark n`. | `invalid`. The function ignores its argument, but the argument still has to check. |
| In [`Transfer`](#deriving-a-constructors-callable-type), return `Transfer tag mark k k`. | `invalid`. The last argument needs type `F k`. The field `k` has type `T`. |

The command emits an Agda term. A zero exit status means it produced that term. Only `ready` supplies a checked context. Here `unavailable` means a signature that checked in the full header scope still referred to an index after the split. Unsupported syntax and [fixture limits](../embedded-backend-tests.md#checking-a-proof-without-a-backend) stop the command with a nonzero status.

Now run `./read-identity --derive < packed-type.sigmal` on [this unit](../../examples/packed-type.sigmal).

```sigmal
{{#include ../../examples/packed-type.sigmal}}
```

The constructor returns `Box B` where the header has `Box A`, so `Box` has zero uniform parameters. The call supplies `Unary` for `B` and `Unary.Zero` for `x`. Its result has type `Box Unary`. Storing `x : B` requires level zero. Storing `B : $ { 0 }` requires level one because `$ { 0 } : $ { 1 }`. Lowering the result level to zero gives `invalid`.

Compare [`Lift01`](universes.md#a-lift-as-an-ordinary-library-type). Its constructor takes the type `A` as a uniform parameter and stores only a value of that type. The storage bound applies to fields. A field of function type counts its domain as well as its result, so storing `$ { 1 } -> Unary` requires level two.

The Rust reader handles structural families with direct children, children returned by functions, and children inside structural record fields. It treats earlier family heads as distinct variables. A function call can compute a universe, but the reader requires a [numeral](source-literals.md#reading-a-numeral-at-an-expected-integer-type) inside each `$ { e }`. Separate Agda fixtures cover [comparing separately declared families](#comparing-separately-declared-families). The [recursive record-field fixture](#recursive-children-inside-nested-fields) also checks the hypothesis paths in Agda.

### When reduction hides an index

The Rust and Agda fixtures compare arguments after reduction to infer the parameter prefix. They then try to remove the index binders from the original resolved signature. The two checks answer different questions in [this unit](../../examples/computed-constructor.sigmal).

```sigmal
{{#include ../../examples/computed-constructor.sigmal}}
```

The result of `At` reduces to `D tag k`. Both constructors preserve `tag`, and `Start` fixes the second argument at zero. The caller therefore supplies `tag` and `k` to `D.At`. The final call has type `D Unary.Zero (Unary.Next Unary.Zero)`.

In the result of `At`, change `(\ (_ : Unary) -> Unary = k) Unary.Zero` to `(\ (_ : Unary) -> Unary = k) i`. The result still reduces to `D tag k`. Once the checker removes the index binder, the constructor has no value for `i` to pass to the function. The same problem arises if only a lambda’s result annotation mentions `i`. The [Rust checker](../../examples/replay-identity.rs) and [Agda replay](../../examples/check-identity-source.sh) report `unavailable` in both cases. Writing `k` directly for the second argument of `D` restores the original result without referring to `i`.

An ill-typed argument fails earlier. Replace `Unary.Zero` in the ignored argument of `At` with `Unary`. The function requires a value of type `Unary`, so the declaration fails even though the body returns `k`. The same check applies to an ignored argument inside a result annotation. Both fixtures report `invalid` for these changes.

The [family’s result level](#a-result-level-computed-from-uniform-parameters) has a separate rule. The checker normalizes the level expression before removing the indices. If reduction discards an index there, only the remaining expression has to fit in the parameter scope.

### When a field type discards a family application

In [this declaration](../../examples/discarded-child.sigmal), the type of `x` mentions `D` at a different tag. To decide whether that use affects the parameter prefix, reduce the checked field type.

```sigmal
{{#include ../../examples/discarded-child.sigmal}}
```

The field type reduces to `Unary`. The constructor stores a number in `x`, and a match gets no recursive hypothesis for it. Only the results of `Start` and `At` contribute to the split. Both preserve `tag`, so it remains a uniform parameter. The call supplies `tag`, `k` and `x`, in that order, and has type `D Unary.Zero (Unary.Next Unary.Zero)`.

Replace `Unary.Next tag` with `Unary`. Now the first argument to `D` is a type where the family requires a number. Both the [Rust checker](../../examples/replay-identity.rs) and [Agda replay](../../examples/check-identity-source.sh) reject the declaration before using the reduced field type.

A function call can also expose a recursive occurrence. In a family `D` at level zero, a field of type `(\ (T : $ { 0 }) -> $ { 0 } = T) D` stores a direct child. Changing the body to `T -> Unary` makes the field take a child as input. The [positivity check](#finding-children-in-a-checked-field-type) rejects that declaration.

Now try `(\ (_ : $ { 0 }) -> $ { 0 } = Unary) (D -> Unary)`. The application checks in the constructor’s scope, which includes `D`. The field type reduces to `Unary`, so a constructor call can supply `Unary.Zero` and a match gets no recursive hypothesis for that field. Scope checking needs a binding for every reference in the signature. Positivity concerns the children in the resulting field type.

### Replaying the recorded split

A checked declaration gives the parameter telescope and the index telescope. A reader can represent them as one ordered header with a boundary after the last parameter. Check that the boundary lies within the header, and check each binder’s type in the scope of its predecessors. The family’s type takes arguments from both telescopes. A constructor signature starts with only the outer declarations, the family itself, and its uniform parameters in scope. Its own fields then enter scope in order.

```sigmal
D = \ (tag : Nat) (i : Nat) -> $ { 0 } = #{
    Tip : \ (n : Nat) -> D tag n;
    Step : \ (children : \ (k : Nat) -> D tag k) -> D tag 0;
};
D.Step 7 (D.Tip 7)
```

The recorded split has one parameter, `tag`, and one index, `i`. Every occurrence of `D` takes two arguments. In the type of `children`, the first argument is still the outer parameter and the second is the callback’s own `k`. The header index `i` supplies no local variable there. Changing the child type to `D k k` leaves a well-formed function type, but violates the declared uniform parameter. A reader must check occurrences inside recursive fields as well as the final result. [Checking recursive field shapes](#checking-a-directly-recursive-declaration)

Derive each callable by binding the declared parameters around its checked field telescope and result. Moving the parameter domains under the family’s self binder must preserve their references to earlier parameters and outer declarations. Here `D.Tip 7` takes any `k : Nat` and returns `D 7 k`, so the unit’s final call has type `D 7 0`. The fixture checks the call with distinct variables for the tag and result index and rejects their exchange. It also checks the dependent parameters and fields of `Transfer` above. [Constructor replay](../../examples/FamilyConstructors.agda) · [Call against a checked interface](../../examples/FamilyComparison.agda)

For an empty source family, inference records the whole header as parameters. The [eliminator test](../../examples/BranchReplay.agda) also exercises a supplied split with one parameter and one index to check binder scope. Whether the first profile admits an empty family supplied directly as core with an explicit index remains open.

#### Checking the split after a change of scope

Let `At : Nat → U 0` have one constructor, `Store : (x : Nat) → At x`. While inferring the split, the checker has a header variable `i : Nat` in scope. The field `x : Nat` says nothing about which arguments are uniform. The result `At x` settles the question because `x` and `i` are distinct. The uniform prefix is empty. Remove `i` and the constructor still returns `At x`.

An ordinary field leaves every visible header argument eligible. For `Store`, that gives a count of one during inference and zero after removing `i`. The checker takes the minimum across the fields and the mandatory constructor result. The result limits both counts to zero. Comparing the intermediate counts for a single field would give a false disagreement.

The [Agda proof](../../examples/ConstructorContexts.agda) compares the occurrence check on a whole normalized constructor signature in three scopes.

| Scope | Binders between the family and the constructor fields |
| --- | --- |
| Source | All header parameters and indices |
| Checked declaration | Only the uniform parameters |
| Branch | The uniform parameters followed by local binders such as the motive |

For signatures that differ only by those binders, all three occurrence checks return the same prefix length or all reject the shape. Inserting a binder moves the references to the family and its parameters together. No argument in the old signature can refer to the inserted variable. This also holds under a callback’s binders, as in `D.Step`.

The checker can normalize each signature independently. The [finite function rules](kernel.md#kernel-terms-for-functions-and-local-definitions) use the same outer declarations and definitions in all three checks. The source indices and branch locals enter as fresh parameters without definitions. If the index binders can be removed **before reduction** and all three normalizations finish, their results differ only in the references shifted by those binders. In particular, adding a fresh parameter introduces no reduction. If the shifted term could take a step, undoing the shift would give a step in the original normal form.

The checks can have different reduction budgets. Wrap `At x` in an application of the identity on types. With no steps left, the result stays unfinished. With one step in the source check and two in the declaration check, both report zero uniform parameters. The proof leaves open whether the source checker may first simplify a field type such as `(λ _ → Nat) i`. The written type refers to the index `i` even though its normal form omits it.

### Adding a constructor can change a parameter into an index

Suppose a library exports `Signal = \ (code : Nat) -> $ { 0 } = #{ Ack; };`. Its only constructor returns `Signal code`. A caller can write `Signal.Ack 7` or `(Signal 7).Ack`. A match arm uses the bare pattern `Ack` because the constructor stores no fields.

Now add `Reset : Signal 0;`. Zero differs from the header variable `code`, so the family has no uniform parameters. The old `Ack` still refers to that variable in its result and the declaration fails. Writing its result explicitly as `Ack : Signal code;` has the same problem. To store the code in each acknowledgement, declare it as a field.

```sigmal
Signal = \ (code : Nat) -> $ { 0 } = #{
    Ack : \ (k : Nat) -> Signal k;
    Reset : Signal 0;
};
p : Signal 7 = Signal.Ack 7;
^ p { Ack k => k; }
```

The ordinary call still checks and the unit returns 7. The receiver in `(Signal 7).Ack` now supplies an index, so that qualification fails. A match binds the stored field with `Ack k`. Here the scrutinee has index seven, which rules out `Reset`. A match at an unknown index must also handle `Reset`. Reordering the two constructors preserves their roles. [Constructor qualification](matches.md#where-constructor-qualification-stops) · [Contradictions in natural-number indices](indexed-elimination.md#finding-a-contradiction-in-natural-number-indices)

The [Agda fixture](../../examples/FamilyConstructors.agda) takes a resolved family header and constructor field telescopes. It exposes the fixed finite result universe by conversion, then checks and normalizes each constructor signature in the full header scope, finds the matching prefix at each result and recursive child, and takes the shortest of those prefixes across the family. It then derives each callable type from its original telescope. The fixture covers function-valued fields, including a child at a fixed index inside a function result. Its input grammar covers functions and local definitions. [Recursive record fields](#recursive-children-inside-nested-fields) have their own fixture.

### When a recursive field changes the parameter split

The following declaration fails even though both constructors return `D n`.

```sigmal
D = \ (n : Nat) -> $ { 0 } = #{
    Zero : D n;
    Step : D 0 -> D n;
};
```

In the field of `Step`, the recursive child has index zero. Zero does not convert to the fresh header variable `n`, so the family has no uniform parameters. On rechecking the constructor signatures, each result refers to the header index `n` without a constructor field supplying it. Reordering the constructors leaves that error in place. Even if an outer scope contains another `n : Nat`, both occurrences resolved to the header binder. Resolving them a second time by spelling would change their meaning.

A family whose `Zero` inhabits index zero and whose `Step` can produce any index can declare the index as a field of `Step`.

```sigmal
D = \ (n : Nat) -> $ { 0 } = #{
    Zero : D 0;
    Step : \ (k : Nat) -> D 0 -> D k;
};
D.Step 3 D.Zero
```

The unit returns a value of type `D 3`. In a match, `Step k z` binds the stored index and its child `z : D 0`. For a motive `P`, the recursive hypothesis has type `P 0 z` and the branch must return a value of type `P k (D.Step k z)`. The call `D.Step 3 (D.Step 1 D.Zero)` fails because the proposed child has type `D 1`. Another design keeps `n` uniform by changing the original field to `Step : D n -> D n;`. Its constructors then take `n` as a parameter, as in `D.Step 3 (D.Zero 3)`.

The [scope fixture](../../examples/ConstructorScope.agda) checks the removal of a resolved binder in the finite function grammar. Inserting a binder and then removing it recovers the original term, even under later constructor fields. In the other direction, a successful removal gives a term that reconstructs the input when the binder is reinserted. If removal fails, no term in the smaller scope reconstructs that syntax. The fixture checks both the scope of the repaired declaration and the indexed family’s branch type.

## Checking a directly recursive declaration

The first kernel checks one family at a time. Its core declaration supplies a parameter telescope, an index telescope, a result universe, and constructors keyed by distinct symbols. Check the telescopes and result sort before putting the family's own head in scope for its constructor signatures. Each constructor supplies an ordered telescope of fields and a result headed by this family. Check the fields successively, then check that the result applies the family to its unchanged uniform parameters and to well-typed indices. The arguments of this result application must be free of the family head. For example, for a family `D : (U 0) -> (U 0)`, a constructor result `D (D Nat)` fails this check. A constructor result `D Nat` passes it. The constructor's full outer telescope is peeled off before checking the shapes of its fields.

For each choice of uniform parameters, every stored constructor field must have a type whose universe is at most the declared finite result level. For example, storing `X : (U 0)` requires at least level one. An external parameter `A : (U 0)` shared by every constructor does not itself constitute a stored field. A family at level zero can store an element of `A`. Formation does not coerce a low-universe type argument into a higher expected universe.

For example, check these declarations separately.

```sigmal
FixedType = \ (A : $ { 0 }) -> $ { 0 } = #{ Mark; };
StoredType = \ (A : $ { 0 }) -> $ { 0 } = #{
    Mark : \ (B : $ { 0 }) -> StoredType B;
};
```

`FixedType` checks. Its uniform parameter chooses the family instance and `Mark` has no fields. In `StoredType`, the constructor takes its own type `B` as a field. Using that field as the result index still requires checking its storage bound. Its type `$ { 0 }` lives at level one, so the declaration fails. Changing the result universe of `StoredType` to `$ { 1 }` suffices. Check field types in telescope order after the uniform parameters enter scope. The [field-level fixture](../../examples/ConstructorScope.agda) also checks a level-one constructor that stores `B : $ { 0 }` followed by `x : B`. The same parameter and field roles govern [constructor qualification](matches.md#where-constructor-qualification-stops).

A family’s final result annotation may name a universe through a transparent definition. Before introducing the family itself, expose that universe by conversion. Its level may be a finite input or a level built from finite inputs by successors and maxima; it must retain no supremum. Source `$ { e }` supplies a checked static `Nat` input `e`. The standard [accessibility family](well-founded-recursion.md#the-library-construction) uses the maximum of two parameter levels. An [inferred maximum](universes.md#maximum-of-two-levels) need not convert to a source call of a function named `max` while its inputs are open. A numeral gives a fixed result universe. An open expression gives the [level for each instance](#a-result-level-computed-from-uniform-parameters). The header binders fix the family’s arity. In a directly nested header, earlier result annotations must convert to products over the remaining binders and the final universe. A final annotation that unfolds to a function type fails the result-universe check.

```sigmal
Small : $ { 1 } = $ { 0 };
Box = \ (A : Small) -> Small = #{ Keep (x : A); };
Box.Keep Nat 7
```

With `Nat` in scope, the call has type `Box Nat`. Unfolding `Small` gives level zero. Writing `$ { 0 }` in both places gives the same structural family. Changing the field to `Keep (B : $ { 0 });` makes the declaration fail because storing a small type requires level one. The [source test](../../examples/check-identity-source.sh) checks both declarations with `Unary` in scope and checks `Box.Keep Unary Unary.Zero` at `Box Unary` for the first.

Check the result universe even when the family has no constructors. If the only information about `Small` is an opaque assumption `Small : $ { 1 }`, the checker cannot establish that it denotes a universe. Replaying the header written with `Small` requires its checked transparent definition. A producer may instead supply the expanded header for independent checking. A reduction limit reached during conversion leaves the check unfinished. [Checking dependency references](../checked-interfaces.md#interpreting-a-producers-dependency-references) · [Family checker](../../examples/FamilyConstructors.agda) · [Structural comparison](../../examples/FamilyComparison.agda)

### A result level computed from uniform parameters

In the declaration below, `u` selects the universe of every stored type. The length is an index. Both constructors return a type at `S u`, even though their lengths differ. The [example unit](../../examples/level-telescope.sigmal) uses the standard natural-number successor.

```sigmal
{{#include ../../examples/level-telescope.sigmal}}
```

Check the header binders in order and expose the final universe in their scope. Elaborate constructor signatures with that provisional family head. Infer the longest uniform prefix by comparing the typed arguments in the constructor results and recursive occurrences. At this stage a field’s type must be well formed, but its storage check can wait. Install no constructor or computation rule until the whole declaration checks.

Normalize the level expression in the header. Remove the index binders from its scope and recheck the resulting finite level under the enclosing declarations and uniform parameters. Removing a binder preserves the identities of all remaining variables. An index passed to a transparent function that discards it can disappear during normalization. A surviving reference to an index fails the declaration, including a reference to a later binder beyond the end of the uniform prefix. A supplied core declaration undergoes the same scope check with its recorded split, and the checker verifies that split at the constructors. The scope fixture checks a retained parameter, an escaping index, and an index discarded by a beta step. [Binder removal](../../examples/ConstructorScope.agda)

Here the result and every child agree on `u`, while `End` fixes the length to zero. Writing `S len` as the result level leaves a reference to an index. Changing the recursive tail to `Tele (S u) k` ends the uniform prefix before `u`. Moving the length binder before `u` in the header and exchanging the arguments at every use also leaves `u` outside the prefix. The checker preserves the declared binder order.

In each constructor’s final telescope, bring the checked result level `e` under the field binders without capturing their names. Infer each complete field type’s level `h` in the scope of its predecessors. Require the level maximum `max(h, e)` to convert to `e` using the existing level rules. A proof or dictionary about an inequality adds no conversion equation. A completed comparison that cannot establish the bound rejects the declaration. Exhausting a conversion allowance leaves it unfinished.

In `More`, the three field types have levels zero, `S u`, and `S u`. The tail uses the same uniform argument at another length. A field supplied as a result index still counts as storage. An index binder in the header requires its ordinary formation check. For a function-valued field, the bound covers the domain too. A field of type `(T : $ { S u }) -> Tele u 0` would require level `S (S u)`, even though every child it returns has level `S u`.

Lowering the result level to `u` makes the stored `A : $ { u }` too large. Even a field `B : $ { 0 }` cannot fit a result level `u` for arbitrary `u`. It fits at one and fails at zero. Check the declaration under its parameters before any use specializes them. Each use then substitutes its actual arguments into the checked level. For example, `Tele (f n) k` lives at `S (f n)` with a static `f : Nat -> Nat`. A use requiring a particular numeral must establish conversion there.

In `firstOr`, the caller has supplied `u` before the match. Its motive returns the type `$ { u }` for every length and scrutinee, so the motive level is `S u` throughout. The `More` branch returns the stored carrier and the empty branch returns the fallback. The fixture checks the nonempty computation with `u = f n` still open, and instances at zero and one. [Checked recursive family and bound counterexample](../../examples/IndexedLevelProposal.agda)

#### Checking the storage bound for `More`

Consider a reader checking a declaration with the recorded split `u | len`. Let the family result be `$ { e }` and the fields of `More` be `k : Nat`, `A : $ { t }`, and `rest : Tele p k`. The reader must establish that `p` converts to `u` before it assigns the tail level `e`. It derives the level of the middle field from its type. Storing `A` requires `S t`, even when no branch uses it. For `e = S u`, the proposed tail `Tele 0 k` has level one and fits the storage bound. It still fails because `0` does not convert to the parameter `u`.

For this example the [level checker](../../examples/UniformFieldLevels.agda) takes `e` in the scope of `u, len` and `t, p` in the scope of `u, k`. These binders follow three entries for `Nat`, zero and successor. The [compact literal example](../checked-interfaces.md#a-compact-natural-number-inside-a-level) recovers those three entries from a supplied family and brand. The checker verifies each term’s type before normalization. For example, a function can discard `len` in a well-typed call. Passing a type in place of that natural number still fails.

After normalization the fixture handles zero, `u`, and any finite sequence of successors of either. It decides whether `max(0, max(S t, e)) = e` holds for every value of `u`. Each successful comparison supplies a proof. Each failure refutes the bound. For `t = 0` the bound holds at `e = S u` and fails at `e = u` because of the instance `u = 0`. A surviving `len` in `e` fails the scope check. Taking `t = k` would require storing a type at an arbitrarily large level for a fixed `u`.

This check assumes the recorded split and the stated field telescope. It treats `u` as an arbitrary natural number. A [reader for the whole family fragment](../checked-interfaces.md#reading-the-fields-and-the-result-together) derives the split and supplies the field levels from the same encoded declaration. It can also [check a tail that uses `A`](../checked-interfaces.md#checking-a-tail-at-an-open-level) while `u` is still abstract. A [local alias of `A`](../checked-interfaces.md#naming-the-stored-type-at-its-own-level) must share its exact level. [Scope of a level in a proof package](../checked-interfaces.md#a-level-that-is-a-term)

#### When a stored type’s level uses recursion

The same storage rule works when both levels mention a computation that cannot finish with `u` bound. For example, take [`slowZero`](universes.md#when-a-closed-bound-stays-symbolic) with `slowZero 0 = 0` and `slowZero (S u) = slowZero u`. In `More`, let the family have level `S (slowZero u)` and the field be `A : $ { slowZero (S u) }`. The field needs `S (slowZero (S u))`. One step leaves exactly the declared level.

For a comparison between two finite `Nat` expressions, normalize both in the field’s context. The family level comes from the parameter context, so introducing the field `k` must preserve its references to `u`. The [storage proof](../../examples/NaturalStorage.agda) checks which comparisons follow from the preceding rule for one shared expression.

1. Remove matching leading successors from the field level and the declared level.
2. Zero fits any remaining level. If the field still starts with a successor and the declared level has none, the comparison fails.
3. For a neutral field level, strip any remaining successors from the declared level and compare the two terms by conversion. Compare the full recursors, including their branches.

Here `plus` recurses on its first argument, with `plus 0 b = b` and `plus (S a) b = S (plus a b)`. Each row checks the field `A : $ { t }` under the indicated result level.

| Declared level | `t` | Does `S t` fit? |
| --- | --- | --- |
| `S (slowZero u)` | `0` | Yes. Removing one successor leaves zero on the left. |
| `S (slowZero u)` | `S (slowZero u)` | No. The field needs one more successor. |
| `S (slowZero u)` | `k` | No. The constructor’s length can vary independently of `u`. |
| `S 0` | `slowZero u` | No. The recursor stays neutral. |
| `S (S u)` | `plus 1 u` | Yes. The sum reduces to `S u`. |
| `S (S u)` | `plus u 1` | No. The first argument is still unknown. |

Some failures have a concrete counterexample. Take `u = 0` and `k = 1` in the third row. The field needs level two and the family promises level one. In the fourth and sixth rows, induction proves `slowZero u = 0` and `plus u 1 = S u` for every natural number. The checker needs conversion while `u` is still a parameter. A successful comparison survives any typed assignment. A failed comparison can succeed after specialization, which cannot repair the original declaration.

The proof shows that the procedure accepts exactly the bounds obtained by substituting a common term for the unknown in the preceding storage check. It covers simply typed natural-number recursion. An input level containing a symbolic maximum or supremum falls outside this procedure.

#### A level chosen by two flags

Assume the standard `Bool`, `Nat`, and successor `S`, and an outer parameter `F : Bool -> Bool -> Nat`. Each pair of flags selects one universe for all the types in a list.

```sigmal
Types = \ (left : Bool) (right : Bool) (len : Nat) -> $ { S (F left right) } = #{
    End : Types left right 0;
    More : \ (k : Nat) (A : $ { F left right }) (rest : Types left right k) ->
             Types left right (S k);
};
```

The uniform parameters are `left` and `right`. The checker can form the header without trying any flag values. The codomain `$ { S (F left right) }` lives at `S (S (F left right))`, independent of `len`. Closing it over `right` leaves a [finite symbolic bound](universes.md#a-symbolic-bound-over-a-finite-enumeration), so the checker can close that bound over `left` by the same rule.

Check storage with both flags fixed. This part of the check works even for parameters with infinitely many possible values. The field `k` has type `Nat` at level zero. The type of `A` lives at `S (F left right)`, as does `Types left right k`. Changing the tail to `Types right left k` fails the parameter check even if `F` always returns zero.

Changing only the field to `A : $ { F right left }` fails the storage check. With `F` unknown, the two applications do not convert. For example, let `F` return zero when its first argument is false and one when it is true. At `left = Bool.False` and `right = Bool.True`, the declared level is one and the field needs two. Comparing the largest levels over all pairs would miss this error.

For a tail `Types p q k`, the [fixture](../../examples/UniformFieldLevels.agda) checks both flags at `Bool` and compares their normal forms with the uniform parameters in order. It handles arguments independent of the stored type `A`, so it can check them under `left, right, k`. Swapping the flags or passing `left` twice fails even when the result level is fixed at 1. A function that discards its argument and returns `left` can supply the first flag. Passing `k` to that function still fails if it expects a Boolean.

The last binder in the header is `len`. The last binder in the type of `A` is `k`. Writing `S len` in the header and `A : $ { k }` in the field can give the two variable references the same numerical position. The checker rejects the header because it cannot remove the index from the level’s scope.

The fixture recognizes field levels built from zero, `F left right`, `F right left` or `k` by any number of successors. It handles result levels built from zero or `F left right`. The decoder proves that each reading reconstructs the normalized term. For instance, applying `\ (a : Bool) (b : Bool) -> Nat = F b a` to `right` and `left` gives `F left right`. Exchanging the arguments gives `F right left`.

Adding successors to the result level cannot rescue a field that needs an independent bound. Fix `left = Bool.False` and `right = Bool.True`. We can choose `F left right`, `F right left` and `k` independently. Set the first to zero and the other two to the resulting family level. For example, if that level is `S (S (F left right))`, it is now two. Both `A : $ { F right left }` and `A : $ { k }` need three. One such input refutes the bound. A successful check covers every input, including equal flags.

The fixture rejects both fields. It reports `unavailable` for a well-typed expression outside this comparison, such as `F left left`, and `unfinished` if normalization runs out of steps.

#### Storing an element or a type

In `TreeOf`, the caller chooses the type `A` once for the entire tree. A fork has a fallback tree and a function that chooses a tree for each element of `A`.

```sigmal
&{ Nat; } = .std.core.prelude;
TreeOf = \ (u : Nat) (A : $ { u }) -> $ { u } = #{
    Leaf : A -> TreeOf u A;
    Fork : TreeOf u A -> (A -> TreeOf u A) -> TreeOf u A;
};
TreeOf.Leaf 0 Nat 7
```

Both `u` and `A` are uniform parameters. The leaf stores an element of `A`, so its field type has level `u`. In the fork, the fallback has type `TreeOf u A` at level `u`. The domain and codomain of the function field also have level `u`. Its level is therefore `max(u, u) = u`.

Change the function field to `$ { u } -> TreeOf u A`. The domain now has level `S u`, so the field exceeds the result level. Raising the family’s result level to `S u` makes both fields fit. The child under the arrow then has level `S u` too. Strict positivity permits both versions of the arrow.

Now consider a family with only `u` as a parameter. A constructor stores three fields in order, `B : $ { u }`, `x : B`, and `choose : B -> D u`. At result level `S u`, their levels are `S u`, `u`, and `S u`. Lowering the result to `u` fails at the first field.

The [level checker](../../examples/UniformFieldLevels.agda) looks up each type reference among the parameters and preceding fields. In `choose`, the nearest binder is `x`. The domain must refer past it to `B`. A reference to `x` or beyond the context fails. This part of the fixture starts with normalized levels and assumes that each child already applies the family to its unchanged parameters.

#### A list at the level stored in a parameter

Consider a list with uniform parameters `u : Nat` and `A : $ { u }`. Both the head type `A` and the tail type live at `u`. The same calculation applies when the caller supplies `u` and `A` together in one [package](kernel-records.md#a-type-stored-at-the-callers-level). Substitute `p.n` for `u` and `p.A` for `A`.

```sigmal
&{ Nat; Bool; } = .std.core.prelude;
Packed = &{ n : Nat; A : $ { n }; };
Items = \ (p : Packed) -> $ { p.n } = #{
    Empty : Items p;
    Push : p.A -> Items p -> Items p;
};
headOr = \ (p : Packed) (fallback : p.A) (xs : Items p) -> p.A =
    ^ xs { Empty => fallback; Push x _ => x; };
numbers : Packed = &{ n = 0; A = Nat; };
types : Packed = &{ n = 1; A = $ { 0 }; };
T = headOr types Bool (Items.Push types Nat (Items.Empty types));
answer : T = headOr numbers 0 (Items.Push numbers 7 (Items.Empty numbers));
answer
```

The checker verifies that both constructor results and the recursive occurrence use the same `p` by [conversion](#inferring-the-parameter-prefix). The field types `p.A` and `Items p` both live at `p.n`. Their [level maximum](universes.md#maximum-of-two-levels) is `p.n` even for an unknown package. The [function type](universes.md#checking-a-symbolic-product-level) `\ (p : Packed) -> $ { p.n }` lives at ω. Its domain already bounds the level of every result.

In `headOr`, the parameter is in scope before the match. Its motive returns `p.A` at level `p.n` in both arms. The first call reads a type from a list at level one. It returns `Nat`, so the annotation `T` on `answer` accepts the value `7` from the list at level zero.

Changing the declaration to require a tail of type `Items (&{ n = 0; A = Nat; })` breaks uniformity. The fixed package cannot convert to an arbitrary `p`. The parameter becomes an index, so `p.n` can no longer supply the result level.

Even with the original declaration, a caller cannot substitute a list of Booleans for `Items.Empty numbers`. The levels agree, but the two carriers differ.

The storage check also distinguishes two ways to extend `Push`.

- Storing `B : $ { p.n }` in each node needs the successor of `p.n`.
- Storing a fresh `q : Packed` in each node needs ω. No finite result level suffices.

The [Agda fixture](../../examples/IndexedLevelProposal.agda) checks the two calls and proves the head equation for an arbitrary package. Its level model also rules out storing a whole package at any finite level.

#### A child selected by a type and a value

In `ChoiceTree`, one argument of the child function gives the type of its next argument. Here `S` denotes natural-number successor.

```sigmal
ChoiceTree = \ (u : Nat) -> $ { S u } = #{
    Leaf;
    Branch : (\ (B : $ { u }) (x : B) -> ChoiceTree u) -> ChoiceTree u;
};
ChoiceTree.Branch 0 (\ (B : $ { 0 }) (x : B) -> ChoiceTree 0 = ChoiceTree.Leaf 0)
```

The `Branch` constructor stores one function. Check its result under both binders. The recursive occurrence must still use the outer `u`. Replacing the function type with `(v : Nat) -> ChoiceTree v` would change the parameter. After the function type ends, neither `B` nor `x` is in scope for the constructor’s next field.

The field needs level `max(S u, max(u, S u))`. The first domain is a universe, the second is an element type in that universe, and the final child lives at `S u`. The [level rules](universes.md#checking-a-symbolic-product-level) give `S u` while `u` is still open. Lowering the family level to `u` fails at the first domain. A domain that exceeds the bound later in the function type causes the same failure.

For a sequence of domains whose levels depend only on the uniform parameter, the [fixture](../../examples/UniformFieldLevels.agda) checks each level against the family level and extends the local scope before checking the next domain. It assumes the recursive application has passed the [parameter check](#replaying-the-recorded-split) under those binders. On success it returns the family level for the field. Its proof shows that the nested maximum equals that level at every assignment. The checker still uses its fixed level rules for conversion.

A domain level that depends on an earlier function argument needs a separate check. For example, `(v : Nat) -> (B : $ { v }) -> ChoiceTree u` cannot fit any finite result level `e` fixed by the family parameters. Take `v = e`. The second domain alone needs `S e`. The fixture proves this counterexample for every finite `e` in `local-level`. Its field grammar covers only the preceding case where the levels are independent of the local arguments.

#### A record that selects a child

A constructor can store a function and its argument together in one structural record.

```sigmal
&{ Nat; } = .std.core.prelude;
S = .successor;
StepTree = \ (u : Nat) -> $ { S u } = #{
    Leaf;
    Step : &{ B : $ { u }; x : B; choose : B -> StepTree u; } -> StepTree u;
};
tree = StepTree.Step 0 (&{
    B = Nat;
    x = 7;
    choose = \ (_x : B) -> StepTree 0 = StepTree.Leaf 0;
});
^ tree { Leaf => StepTree.Leaf 0; Step r => r.choose r.x; }
```

In the `Step` arm, `r.x` has type `r.B` and `r.choose` accepts that type. The example returns `StepTree.Leaf 0`. For a motive `P`, the [induction hypothesis](#generating-the-branch-hypotheses) for the whole record takes `b : r.B` and returns a result of type `P (r.choose b)`. The [Agda model](../../examples/PositiveFields.agda) uses this hypothesis at `r.x` to count the steps along the selected path.

The three component types have levels `S u`, `u`, and `max(u, S u)`. Their maximum is `S u`. Lowering the family level to `u` fails because the record stores `B` itself.

A record without a child can have a lower level. Given uniform parameters `u : Nat` and `A : $ { u }`, the type `&{ x : A; T : $ { 0 }; }` has level `max(u, 1)`. It fits at `S u`. Checking against `u` fails at zero, and checking against one fails at two. The checker keeps the maximum because neither a constant nor a fixed number of successors of `u` gives both answers.

To check `max(a, b)` against a common upper bound `e`, check `a` and `b` separately against `e`. The empty record contributes zero. The [storage fixture](../../examples/UniformFieldLevels.agda) proves both directions of this test for nested maxima. The inputs and bound here are constants or expressions built from `u` by applying successor zero or more times. The fixture resolves earlier type fields in each record and assumes distinct keys and checked recursive applications. Its function fields end in a child.

#### Projecting a type from an earlier field

Let `r : &{ B : $ { u }; }` be a uniform parameter of a family `D u r`. A constructor can store `x : r.B` and `choose : r.B -> D u r` at level `u`. The caller chooses `r` once for the family. Each node stores an element and a function.

In `SplitTree`, each step chooses its own `r`. The constructor stores the record first, so the family needs level `S u`.

```sigmal
&{ Nat; } = .std.core.prelude;
S = .successor;
SplitTree = \ (u : Nat) -> $ { S u } = #{
    Leaf;
    Step : \ (r : &{ B : $ { u }; }) (x : r.B) (choose : r.B -> SplitTree u) ->
             SplitTree u;
};
step = SplitTree.Step 0 (&{ B = Nat; });
tree = step 7 (\ (_x : Nat) -> SplitTree 0 = SplitTree.Leaf 0);
^ tree { Leaf => SplitTree.Leaf 0; Step r x choose => choose x; }
```

After the first two arguments to `SplitTree.Step`, the [projection](kernel-records.md#formation-introduction-and-projection) of `B` reduces to `Nat`. In the match arm, the contents of `r` can be unknown. The argument `x` and the domain of `choose` still refer to the same `r.B`, so `choose x` checks. This unit returns `SplitTree.Leaf 0`. Given another parameter `s` of the same record type, the level of `s.B` is also `u`. That alone cannot justify passing an element of `s.B` to `choose`.

The [storage fixture](../../examples/UniformFieldLevels.agda) follows projections from a parameter or earlier field through nested records to a field declared at a universe. In the type of `x`, the nearest binder is `r`. In the type of `choose`, the checker must look past `x` to reach `r`. Each projection uses the position of its key in that particular record. [Exchanging independent fields](kernel-records.md#exchanging-independent-fields) can change these positions.

This check starts after key resolution. It computes the level of a type and leaves conversion between types to the kernel.

#### Applying a family from a record

A record can specify a type of shapes `Shape` and a type of positions `P s` for each shape `s`. Here every branch stores a shape, a position in that shape, and a function that selects a child at any such position.

```sigmal
&{ Nat; } = .std.core.prelude;
Tree = \ (u : Nat) (r : &{ Shape : $ { u }; P : Shape -> $ { u }; }) -> $ { u } = #{
    Leaf;
    Branch : \ (s : r.Shape) (x : r.P s) (choose : r.P s -> Tree u r) -> Tree u r;
};
table = &{ Shape = Nat; P = \ (_s : Nat) -> $ { 0 } = Nat; };
tree = Tree.Branch 0 table 0 7 (\ (_x : Nat) -> Tree 0 table = Tree.Leaf 0 table);
^ tree { Leaf => tree; Branch _ x choose => choose x; }
```

The caller supplies `r` once as a uniform parameter. Projecting `P` substitutes `r.Shape` for the earlier field `Shape`, so `r.P` accepts `s : r.Shape`. The result `r.P s` lives at level `u`. All three fields of `Branch` fit at `u`, including the function at `max(u, u)`. The example returns `Tree.Leaf 0 table`.

If each branch stores its own `r`, the family needs level `S u`. The field `P` itself has type `Shape -> $ { u }` at level `max(u, S u)`, where `S` denotes successor. Even a field `F : Nat -> $ { u }` needs `S u`. In general, storing a function of type `A -> $ { h }` counts both the level of `A` and the successor of `h`.

The [storage fixture](../../examples/UniformFieldLevels.agda) computes the level of `r.P s` after `s` has checked. It can omit `s` because the result level is independent of the argument. When [the argument selects the universe](#when-the-argument-selects-the-universe), the checker has to substitute it. [Levels computed from stored values](kernel-records.md#a-universe-level-stored-in-a-record) require a separate bound.

The [projection fixture](../../examples/RecordProjectionReplay.agda) checks the arguments at level zero using [unary numbers](kernel.md#replaying-a-closed-identity-proof). It supplies `P` before `Shape` in the literal, projects `P` by key and applies it to zero. With the constant family, one beta step exposes `Unary`. The unary numeral for seven checks at that type, and the domain of `choose` must convert to it. Even though the family ignores its argument, a proof in place of zero fails the application.

Now take `P s = Same Unary Unary.Zero s`. At shape zero, reflexivity at zero supplies a position. At shape one, the same witness fails. Both position types live at level zero. The level alone cannot tell the checker whether `choose x` is well typed.

#### Which child does the induction hypothesis describe?

Keep the table `r` abstract. A match can return `choose x` because `x` has type `r.P s`. A position `x′ : r.P s′` works only if its type converts to `r.P s`. The checker cannot assume that `r.P` ignores its argument.

For a motive `M`, the [branch hypothesis](#generating-the-branch-hypotheses) must give a result for **each** position `y`. Write `rec` for the same recursor with the motive and both arms fixed. Its computation at a branch is

```text
rec (Branch s x choose)
  ↦ arm s x choose (λ y → rec (choose y))
```

Using `λ y → rec (choose x)` instead always gives a result at `M (choose x)`. A constant motive lets this type-check even when the recursive results differ. For an unknown motive the arm needs `M (choose y)`, and the checker cannot identify the two children.

The [Agda model](../../examples/PositiveFields.agda) checks this equation with a record parameter at an arbitrary universe level. It also derives the example’s `choose x` by ignoring the hypothesis. The [raw term checker](../../examples/RecordProjectionReplay.agda) tests the position and the hypothesis at level zero. It accepts the fixed child when the result explicitly asks for that child and rejects it when the result depends on `y`. It [opens the table’s fields](kernel-records.md#checking-projections-before-the-caller-supplies-a-record) from the same declaration as the literal example and assumes the type of the recursor.

#### When the argument selects the universe

Suppose `r.P` returns a type at the level its argument specifies. A constructor can store an element of `r.P u` at level `u`, even though the function `r.P` itself ranges over every finite level.

```sigmal
&{ Nat; } = .std.core.prelude;
Token = \ (k : Nat) -> $ { k } = #{ Point; };
Table = &{ P : \ (k : Nat) -> $ { k }; };
Tree = \ (u : Nat) (r : Table) -> $ { u } = #{
    Leaf;
    Branch : \ (x : r.P u) (choose : r.P u -> Tree u r) -> Tree u r;
};
table : Table = &{ P = Token; };
tree = Tree.Branch 1 table (Token.Point 1) (\ (_x : Token 1) -> Tree 1 table = Tree.Leaf 1 table);
^ tree { Leaf => tree; Branch x choose => choose x; }
```

`Token.Point` has no stored fields, so it fits at [every level `k` chosen by the caller](#a-result-level-computed-from-uniform-parameters). The type of `P` and the record type `Table` both have [level ω](universes.md#functions-over-finite-universe-levels). As in the [list example](#a-list-at-the-level-stored-in-a-parameter), the caller supplies the record as a uniform parameter.

Ordinary application typing substitutes `u` for `k` in the result universe of `P`. This gives `r.P u : $ { u }`. The function `choose` also fits because its domain and result both live at `u`. The match returns `Tree.Leaf 1 table`.

An element of `r.P 0` fits for every `u`, since zero is the lowest level. Passing it to `choose` would also require `r.P 0` to convert to `r.P u`.

Suppose the constructor stores its own `s : Nat` and `x : r.P s`. The second field can exceed the bound. Take `u = 0` and `s = 1`. With the uniform parameter `r : &{ P : Nat -> $ { u }; }`, every input gives a type at level `u`. Then `x : r.P s` fits even when `s` is unknown.

The [storage test](../../examples/NaturalStorage.agda) starts after projection and argument checking. It substitutes the selector into the level expression before comparing it with the bound. For `P` as declared in `Table`, the selector `S u` gives a type one level too high. The same happens with selector `u` if the result universe of `P` is `$ { S k }`.

The test also proves that a successful bound survives specialization. Substituting the caller’s arguments before or after applying the level expression to the selector gives the same normal form. The proof uses the [natural-number fragment](#when-a-stored-types-level-uses-recursion) for both expressions.

#### Storing a function over all natural numbers

A row in this list has a value of type `P k` at column `k`. For example, `P k` could be the type of vectors of length `k` over a fixed carrier. Each row must supply every column.

```sigmal
&{ Nat; } = .std.core.prelude;
Rows = \ (u : Nat) (P : \ (k : Nat) -> $ { u }) -> $ { u } = #{
    End;
    More : \ (row : \ (k : Nat) -> P k) (rest : Rows u P) -> Rows u P;
};
firstAt = \ (u : Nat) (P : Nat -> $ { u }) (k : Nat)
    (fallback : P k) (xs : Rows u P) -> P k =
    ^ xs { End => fallback; More row _ => row k; };
firstAt
```

The type of a column can depend on `k` while its level stays at `u`. The row fits because `Nat` lives at zero and `P k` lives at `u`. Storing a function that returns types in `$ { u }` would instead require `S u`. The caller supplies `P` as a uniform parameter.

Try two changes separately in a copy of the [Agda model](../../examples/IndexedLevelProposal.agda). In the `More` branch of `firstAt`, replacing `row k` with `row 0` fails because the branch needs `P k`. Returning `fallback` has the right type, but then the equation `first-row` fails. A nonempty list must supply the requested column from its first row.

Suppose the signature of `P` allows the level of `P k` to vary too. The [storage rule](#a-result-level-computed-from-uniform-parameters) uses the whole field. Infer its [product level](universes.md#checking-a-symbolic-product-level) `L` and require `max(L, e)` to convert to the declared finite family level `e`.

For a single `Nat` argument and [simply typed natural-number expressions with recursion](#when-a-stored-types-level-uses-recursion), there is an equivalent test. Bind a fresh `k` and infer the level `h` of `P k`. Check whether `h` fits under `e`, shifting the references in `e` past the new binder.

| Level `h` | Family level `e` | What the checker finds |
| --- | --- | --- |
| `u` | `u` | The same outer parameter occurs on both sides. |
| A call that ignores `k` and returns `u` | `u` | Reduction removes the argument. |
| `k` | `0` | Column zero fits. The row has level ω and fails. |
| `S (slowZero k)` | `1` | The [least bound is one](../../examples/RecursiveLevels.agda). The checker rejects the field because the [symbolic bound](universes.md#when-a-closed-bound-stays-symbolic) cannot reduce to one. |

The [storage proof](../../examples/NaturalStorage.agda) shows why both checks agree. A successful comparison strips successors until the left side reaches zero or shares a term with the right side. The right side has no reference to `k`. The normalized left side therefore has none either. The checker can then remove the binder. Conversely, a finite product level that fits still fits under the fresh binder. A successful check survives substitution. Once the caller supplies all parameters, the declared level bounds every column. The equivalence concerns completed comparisons. Running out of steps still leaves the check unfinished.

For a function that takes several natural arguments and returns a type in `$ { k }`, the [joint bound experiment](universes.md#checking-a-finite-storage-bound) checks `S k` under all the binders at once.

### Checking strict positivity

For strict positivity, expose transparent aliases and inspect each field type with the new family's head held fixed. Use these cases.

| Field shape | Check and recursive children |
| --- | --- |
| A type with no occurrence of the family | Check it as an ordinary field. It contributes no recursive child. |
| The family applied to its uniform parameters and indices | Check the parameters and indices in scope. The arguments must themselves be free of the family head. The value in the field is one child at those indices. |
| A dependent product | Its domain must be free of the family. Apply the same shape check to its codomain under the binder. A value of the product supplies the children selected by an argument. |
| A structural record type | Check each field by these same rules in its dependent field context. Obtain each child through its record projection. |

An occurrence in a product domain is rejected even under two nested arrows. For example, a field of type `Bad -> Nat` fails, as does an alias that unfolds to that type. A recursive occurrence under another type constructor, such as `List (Tree A)` while defining `Tree`, needs a nested-inductive rule and is unsupported in this profile. Mutually recursive declaration groups are also unsupported. Report those forms at declaration checking. They cannot supply a recursor or a trusted rule.

A stuck application also needs its arguments checked. Suppose a parameter `F` takes a small type to a small type. A proposed field of type `F (D F)` in the family `D F` fails the occurrence check. The caller could choose `F = λ A. A -> Nat`, which puts the family in a function domain. Inspect the complete checked term, including arguments inserted by elaboration. Keep the distinguished self binder separate from any external declaration with the same spelling. If exposing a required transparent form exhausts the checker’s budget, the result is an incomplete check. [Kernel conversion](kernel.md#conversion-in-this-fragment)

The check admits `Vec A k` as a direct tail and the frame field `k : X -> Free Op A` as a function selecting a child. The result indices of constructors are checked separately from the field shapes. For example, `Vec A (S k)` is the result of `Cons`, while its child has type `Vec A k`.

#### Finding children in a checked field type

Take a family without indices and fix its uniform parameters. Write `T` for the resulting type. A checker can determine which arguments select a child directly from the field type. Trusting a producer’s list of arguments would let it describe both `Shape → T` and `T → T` as “apply once.” The second declaration violates strict positivity.

The [finite replay](../../examples/RecordProjectionReplay.agda) keeps `T` as a fresh parameter. It normalizes the checked field type and uses conversion to check the field at that normal form. For example, take `Shape` independent of `T`.

| Field type before reduction | After one step | Result |
| --- | --- | --- |
| `(λ X → X) T` | `T` | One direct child |
| `(λ X → Shape) T` | `Shape` | No hypothesis |
| `(λ X → (X → X)) T` | `T → T` | Invalid domain |

With no reduction steps available, the first check stays unfinished. For each product the [field checker](../../examples/FamilyConstructors.agda) proves that the whole domain omits the family variable, then checks the codomain under the binder. Both `(T → Shape) → T` and `G T` for an unknown type constructor `G` fail, even though both can be well-formed types.

For an indexed family, the same check ends in one of two ways. A result that omits the family gives no child. A recursive result must apply the family variable to exactly the arguments required by the header. Each argument must itself omit the family. The checker compares the leading arguments with the parameters in scope. When inferring the split, the first disagreement limits the uniform prefix. When replaying a recorded split, any disagreement within that prefix invalidates the declaration.

The finite replay keeps the family variable rigid in a context of parameters. It checks the supplied split at each recursive occurrence and uses the remaining arguments as the [child’s indices](#which-indices-reach-the-hypothesis). For example, even if `pack D : Nat`, the field type `D tag (pack D)` fails because its index mentions `D`.

### Generating the branch hypotheses

Pass the constructor's original field arguments to its branch in telescope order. Then, in the same order, pass one induction hypothesis per field containing any recursive children. For a direct child `v : D params i`, its hypothesis has type `P i v`. For a function-valued field `f`, abstract over its argument and derive the hypothesis for `f x`. For a record field, project its recursive components from the actual record value, substituting its earlier projections in dependent types. If precisely one component contributes a hypothesis, pass that hypothesis directly. If several contribute, pass a record of hypotheses keyed by those components. This keeps independent record fields reorderable. A field containing no children adds no hypothesis.

Decide which components contribute from the [normalized field types](#finding-children-in-a-checked-field-type) in the declaration. Keep that choice when substituting the caller’s arguments. In `List A`, for example, a nonempty list has a head of type `A` and a tail of type `List A`. Even if the caller chooses `List Nat` for `A`, only the tail gives a recursive hypothesis.

In the constructor computation equation, construct each such hypothesis by applying the same recursor at the child and its indices, under a lambda or through a record when the shape requires it. The branch result must have the motive instantiated at the constructor's actual result indices and constructed value. A binary tree branch receives both child values followed by their two recursive results. The [`Step` branch of `Free`](#a-continuation-as-a-family-of-children) receives the frame followed by the function of the answer. The kernel has no corresponding reduction that calls the recursor on the parent again.

#### Generating a hypothesis for a function field

Fix the parameters of a family `T` with no indices. Let `M : T → U j` be the motive and take a constructor field `f : (x : A) → B x → T`. When forming the branch type, the checker needs the type of the hypothesis before it has a recursor. It introduces `x`, then `y : B x`, and applies the motive to the selected child.

```text
(x : A) → (y : B x) → M (f x y)
```

When the recursor `rec : (t : T) → M t` reduces at that constructor, the branch receives `λ x y → rec (f x y)`. In both constructions, introducing an argument moves references to the surrounding fields under a new binder. Each application supplies the newest variable to the function built so far.

The [function proof](../../examples/FunctionChildren.agda) handles any number of arguments, including a direct child with none. Even if two arguments have the same type, reversing them can change the result. The [replay](../../examples/RecordProjectionReplay.agda) accepts `λ x y → rec (f y x)` at a type ending in `M (f y x)` and rejects it at a type ending in `M (f x y)` for an unknown motive.

#### Which indices reach the hypothesis?

In [`D.Step`](#replaying-the-recorded-split), the field `children : (k : Nat) → D tag k` gives a child at each `k`. The constructor itself returns a value at zero. Fix `tag` in the motive `M` and recursor `rec`.

| Part of the branch | After fixing `tag` |
| --- | --- |
| Hypothesis type | `(k : Nat) → M k (children k)` |
| Argument supplied by the recursor | `λ k → rec k (children k)` |
| Branch conclusion | `M 0 (D.Step tag children)` |

Read the indices from the [checked occurrence](#finding-children-in-a-checked-field-type) under all the field’s argument binders. Pass them in order to the motive or recursor before passing the child. For example, if a callback for another family returns `F s x` where `s : Shape` and `x : P s` are both indices, supplying `s` determines the type expected for `x`. The typing of the family application justifies both arguments.

Keep the split when substituting earlier fields. If `T k` has one index and a substitution replaces `T` by `D tag`, the result `D tag k` still has just `k` as its index. Apply the substitution to each saved index under the field’s argument binders. Recounting applications in the result could pass `tag` to the motive a second time.

The [indexed proof](../../examples/IndexedChildren.agda) uses the [finite function rules](kernel.md#kernel-terms-for-functions-and-local-definitions). Given a well-typed motive, it proves that the hypothesis type forms. Given a recursor of the required type, it proves that the generated term checks at that type. Both constructions commute with substitution. The proof assumes a valid context and a checked split.

For `E : (A : U 0) → (B : U 0) → A → U 0`, fix `A` and `B`. The [replay](../../examples/RecordProjectionReplay.agda) forms the hypothesis type with only the motive in scope. It accepts a callback returning `E A B x` for `x : A`. A callback returning `E B A y` for `y : B` also has a well-formed type, but fails the parameter check.

The [scope proof](#checking-the-split-after-a-change-of-scope) explains why adding the motive and recursor as fresh parameters preserves the occurrence check.

#### Assembling a whole branch

Let `Fork : T → Tag → T → T` be a constructor and `M : T → U 1` a motive. The branch has type

```text
(left : T) → (tag : Tag) → (right : T) →
M left → M right → M (Fork left tag right)
```

Keep all three fields in scope. The middle field supplies no hypothesis, but the constructed value still needs its tag. The constructor step calls the branch with five arguments.

```text
forkBranch left tag right (rec left) (rec right)
```

A checker that considered only the two child types would miss a swap because both children have type `T`. With an unknown motive, `rec right : M right` cannot fill the position for `M left`. Returning `rec left` directly would also fail. The branch owes a result of type `M (Fork left tag right)`.

The [finite checker](../../examples/ConstructorBranches.agda) starts with the family and its fixed parameters, the remaining index telescope and a constructor signature. It adds the constructor and motive as fresh parameters, then opens the fields in declaration order. Each field position records either evidence that it contains no child or the [checked occurrence](#finding-children-in-a-checked-field-type) at that position. After opening the declared fields, the constructor result must reduce to a direct family application. A remaining function type would still require another argument.

The checker forms the branch type before receiving a recursor. It uses the same field positions to generate the branch call when a recursor is available. The [examples](../../examples/BranchReplay.agda) also cover a constructor with no fields, the length of a vector tail and a callback that selects a child. The proof covers direct children and functions in the finite kernel. For [a nested record](#checking-the-path-to-each-child), the projection path determines which field supplies the child.

The [family checker](../../examples/FamilyBranches.agda) starts from the [recorded split](#replaying-the-recorded-split). It checks the whole declaration before building any branches. For example, a family in `U 0` cannot store a field of type `U 0`, even if the motive returns a type in `U 1`. Choosing a larger motive leaves the storage bound unchanged.

Both the exported constructor types and the branch types use the same parameter binders and field telescopes. The caller checks the keys and supplies the constructor order. The checker builds one branch per constructor in that order. It stops at the first failure. If a reduction runs out of steps, the result stays unfinished, even if a later constructor would fail.

#### One motive for all branches

Suppose `L` and `R` are the two constructors of `T`, both with no fields. Choose the order `L`, `R` for the proof. At motive level zero, the eliminator has type

```text
(M : T → U 0) → M L → M R → (t : T) → M t
```

Swap the two branch arguments, or ask for `M R` twice. Both changes still give well-formed types. A client may have a proof of `M L` that cannot prove `M R`, so the distinction matters at the very first argument after the motive. The [tests](../../examples/BranchReplay.agda) check that a client expecting the displayed type rejects both variants.

The [proof](../../examples/FamilyBranches.agda) fixes the parameters and assumes one variable for each constructor at its specialized signature. Each signature can refer to the family and its parameters. It cannot use another constructor as a local binding. These variables stand for constructor references, so the caller of `elim` supplies no extra constructor arguments.

Each branch was checked with its own constructor and a motive. Move its type into the common scope by renaming its constructor to the corresponding position and its motive to the shared binder. After the last branch, the eliminator takes the indices and the scrutinee. Recursive calls have this same function type, with the motive and branches already supplied. Check this type and the motive even when there are no constructors.

The chain of arrows depends on the chosen order. For [`D`](#replaying-the-recorded-split), the tests check both `Tip` followed by `Step` and the reverse order. Sigmal’s `elim` identifies branches by key. Each translation must put its arguments in the order used for its own type.

#### Checking an elimination by key

Take `P : T → U 0`, `a : P L` and `b : P R`. A client supplies `[(R, b), (L, a)]` and asks to eliminate `L`. With the order `L`, `R` above, the application is `elimT P a b L : P L`. With the opposite declaration order, the checker derives a type that takes `M R` first and builds `elimT′ P b a L : P L`.

The [finite checker](../../examples/KeyedElimination.agda) starts from a core declaration with resolved keys. It checks the recorded split and the exported constructor table, including key uniqueness. For a parameterized family, the table contains functions. The checker looks up each constructor by key and applies the caller’s parameters in telescope order. For example, the variable for `Step` in the proof of `D` stands for `D.Step tag` in the client. A [checked substitution](../checked-interfaces.md#replaying-a-function-with-a-transparent-type-dependency) verifies these applications and the parameters they share.

After checking the declaration, remove one matching branch for each constructor. Reject a missing key or any leftover entry. This catches a duplicate even when two branches have identical types. The fixture reports missing branches before it spends any reduction steps on the client’s arguments.

Why check the key if the type already checks? In a context ending in `T, L, R, P, a, b`, count from the newest binding at zero. The constructor `L` is at position 4 and `R` at 3. Both have type `T`. A checker that always returned position 3 could supply `R` twice without a type error at either lookup.

The [position proof](../../examples/ConstructorSlots.agda) starts from a successful check of the constructor table. Each new entry adds a fresh key. An earlier constructor moves back one position and keeps its key. Its position at a use site is the number of later constructors plus the number of local bindings added by the client. Lookup and the substitution into the eliminator type agree on that position. In the [equality example](../../examples/EliminationReplay.agda), the constructor slot under `A, x, y` supplies `Refl A x`, even though both `x` and `y` have type `A`.

Key uniqueness also connects the [permutation proof for record initializers](kernel-records.md#checking-a-literal-before-projecting-from-it) to the branch checker. After removing a branch, the remaining entries in a successful check cannot contain its key. The algorithm therefore selects the same argument wherever that entry moves. For a fixed declaration, client context and reduction allowance, any permutation of the resolved branches of an accepted application also checks and yields the same application term.

Bind a fresh variable at the specialized eliminator type. Shift the caller’s terms past this binder and check the application to the motive, every branch, the indices and the scrutinee. Require exactly the declared number of indices. In the example, giving `a` for both branches fails at `R` even though the scrutinee is `L`. The [tests](../../examples/EliminationReplay.agda) also use a constant motive where either order would type-check. They check the actual argument order.

#### Computing one constructor step

Both `elimT P a b L` and `elimT′ P b a L` step to `a`. Now take the constant motive `M t = T` and supply `L` for the left arm and `R` for the right arm. Either answer has type `T`. The key determines which answer the caller gets.

The [step checker](../../examples/ConstructorStep.agda) first checks the whole application. It reads the scrutinee’s head and collects its arguments in application order. Lookup finds a visible constructor under any number of local bindings. Its position selects the checked branch type and the caller’s term. The proof shows that the caller supplied this term under the constructor’s key and that no other entry has that key.

Here the parent has index zero and its child has index seven.

```sigmal
&{ Nat; } = .std.core.prelude;
Chain = \ (i : Nat) -> $ { 0 } = #{
    Tip : \ (k : Nat) -> Chain k;
    Node : \ (k : Nat) (child : Chain k) -> Chain 0;
};
last = \ (i : Nat) (c : Chain i) -> Nat = ^ c {
    Tip k => k;
    Node k child => last k child;
};
last 0 (Chain.Node 7 (Chain.Tip 7))
```

Write `rec` for the eliminator with the motive and both branches supplied. The [recursive call in the arm](type-system.md#a-recursive-call-in-a-match-arm) makes the `Node` branch `node = λ k child ih. ih`. The [direct child test](../../examples/EliminationReplay.agda) checks the following step for arbitrary parent and child indices in place of zero and seven.

```text
rec 0 (Node 7 (Tip 7))  ↦  node 7 (Tip 7) (rec 7 (Tip 7))
```

This step builds the call on the child. Evaluating the branch returns that call, and the `Tip` branch then returns seven. For the [function field](#which-indices-reach-the-hypothesis) `children` of `D.Step`, the branch receives `λ x. rec x (children x)`.

The checker counts the parameters and fields before applying the [branch proof](#assembling-a-whole-branch). The parameters specialize the constructor. The branch receives the fields followed by their recursive results. To check the step, reconstruct the call at the constructor’s result indices. Compare the original and reconstructed result types by conversion, then compare the calls at that common type. In the equality example, a local definition that reduces to `x` can stand for `x` in `Refl A x`. Exhausting the reduction allowance leaves the check unfinished.

For each successful step, the [type preservation proof](#why-a-constructor-step-preserves-its-motive) gives the result the original call’s type in the scope of the fresh eliminator variable. Recursive calls still refer to that variable. The finite function checker cannot yet use the constructor equation during conversion.

#### Exposing a constructor before choosing a branch

Suppose the scrutinee is `id T L`, where `id` is a local definition of the polymorphic identity function. The [step checker](../../examples/ConstructorStep.agda) unfolds `id`, substitutes `T` for the type parameter, then substitutes `L` for the value parameter. With two steps it reports an unfinished check. With three it finds `L` and selects the left branch.

After checking the application, reduce the scrutinee to weak head normal form in the caller’s scope. Unfold a local definition, substitute a let binding or apply a lambda to its first argument. In an application, follow the function until one of these rules applies or the head is fixed. Leave constructor fields as they are. If a field contains a local binding, the branch receives the field with that binding still in place.

Take an unknown `f : T → T` and a local binding `x = L`. The head of `f x` is `f`, so the checker can stop looking for a constructor without unfolding `x`. Comparing the type of the whole call can still require that reduction. For instance, to compare `P (f x)` with `P (f L)`, the checker must establish that the two arguments to `f` agree. The [tests](../../examples/EliminationReplay.agda) check the two operations separately.

Each head step preserves the scrutinee’s type and gives a conversion from the original term. If a sequence reaches weak head normal form in `n` steps, the proof shows that any allowance of at least `n` yields that same term. This bound covers the head search alone. The fixture handles functions and local definitions in the scrutinee. A nested elimination or record projection needs its own computation rule.

### Recursive children inside nested fields

The two fields named `child` in this declaration belong to different records. Their projections must remain distinct when generating induction hypotheses.

```sigmal
{{#include ../../examples/pair-tree.sigmal}}
```

For a motive `P`, the `Branch` arm takes the frame `f` and one record of hypotheses. Its type has fields `left : P (f.left.child)` and `right : P (f.right.child)`. The `tag` contributes no child. Each inner record contributes just one, so `ih.left` is already the hypothesis about `f.left.child`. Using the innermost key for both hypotheses would lose which subtree each describes. A checker can enumerate the two independent fields in either order and still build the same record by key.

The [recursive calls in the arm](type-system.md#a-recursive-call-in-a-match-arm) become `ih.left` and `ih.right`. The local `add` recurses on its second argument. A branch over two leaves scores 3. Placing that branch on the left gives `deeperLeft = 7`. Placing it on the right gives `deeperRight = 5`. The [Agda example](../../examples/PositiveFields.agda) checks both results.

In `PairTree.Branch`, changing the type of `right` to `&@ Frame { child : PairTree; }` puts the recursive occurrence inside the payload argument of a [nominal record wrapper](#expansion-of-a-nominal-record). The first profile rejects that nested inductive application. A nominal field such as `&@ Meta { tag : Nat; }` is admissible because its payload is free of `PairTree`. The enclosing tree itself can have a brand (`PairTree = #@ Tree { … };`) and still use the original structural frame to expose both children.

Applications and projections can also alternate. For a field `g : Nat -> &{ take : Bool -> D; }` of a family `D`, the hypothesis takes `i : Nat` and `b : Bool` and yields `P (((g i).take) b)`. Construct it by applying `g` to `i`, projecting `take`, and applying the result to `b`. The single recursive component in the record introduces no record wrapper around that hypothesis.

A family parameter `K : Sym` may name the sole field of a recursive record, as in `&{ @{ K } : Tree K; }`. Substitute the constructor's actual `K` before selecting that child and before comparing the branch's projection path. The branch then recognizes `r.@{ K }` as the recursive child even when the caller supplies a different concrete key at each use.

The [checked field-shape algorithm](../../examples/PositiveFields.agda) takes resolved fields after type checking and normalization. For each shape it either proves the occurrence rule above or refutes it. For every admitted shape it proves that the generated hypotheses reach exactly the prescribed paths through applications and projections. It also checks the `PairTree` branch for an arbitrary motive, computes both example scores, and verifies the order of operations in the alternating example. Field types, key distinctness, uniform arguments, and universe levels are premises supplied by the declaration checker.

#### Checking the path to each child

The [hypothesis checker](../../examples/RecordChildren.agda) keeps the tree of resolved field keys. It opens one variable per leaf in declaration order, so a later field type can refer to earlier projections. For the frame `f` in `PairTree.Branch`, the checker uses three variables.

| Projection | Type | Argument for the branch |
| --- | --- | --- |
| `f.left.tag` | `Nat` | No hypothesis |
| `f.left.child` | `PairTree` | `ih.left = rec f.left.child` |
| `f.right.child` | `PairTree` | `ih.right = rec f.right.child` |

Group the hypotheses from the inside out. If only one component contributes, keep its entire result. For example, suppose `left` has two children and `right` has none. The branch gets the pair of hypotheses from `left`. Both paths to the children still start with `left`, even though the hypothesis has no outer `left` field.

Checking the type of each call would miss an omitted child. The [coverage proof](../../examples/RecordChildren.agda) reads the recursive positions directly from the checked field sequence. It then reads the positions from the grouped hypotheses in declaration order. The lists agree, including when grouping removes a key. As a second check, applying a function to the calls in that order produces the same term as the [branch checker](#assembling-a-whole-branch) would produce for the sequence of individual fields. This comparison takes place inside the proof. The public branch still receives one argument for the whole group.

Now suppose `D : N → U 0` and a frame has these fields.

```text
left  : { tag : N }
right : { child : D left.tag }
```

Fix a motive `P` and a recursive function `rec`. The branch needs just one hypothesis. If the caller supplies `right` before `left`, match both entries by key, then check the values in declaration order. An index `x : N` and a child `d : D x` give the call `rec x d : P x d`. Substituting an unrelated `y : N` for the tag fails at `d`. Dropping the tag because it produces no hypothesis would lose the child’s index.

For every selected leaf, the proof traces its variable through the substitution to an initializer at the full key path. The [tests](../../examples/RecordChildReplay.agda) reorder both levels of the frame, exchange children of the same type, and check a function field whose recursive call uses the function argument as its index. A missing field fails even when its type is the empty record.

The checker handles nested literals and leaf types that depend on earlier projections. For an unknown frame `r`, it follows the [open projection rules](kernel-records.md#checking-projections-before-the-caller-supplies-a-record). One test assumes selectors `index : F → N` and `read : (r : F) → D (index r)`. The call `rec (index r) (read r)` checks. Replacing only the first `r` with a different receiver fails.

The proof covers the generated hypotheses. Checking the branch result still requires the original receiver in `P (Branch r)`. [Rebuilding a record](kernel-records.md#rebuilding-a-record-from-its-projections) from the projection variables could change that type. A later field that takes an entire nested record as an argument still lies outside the fixture.

#### When a function returns a record of children

A single call can supply several children. Here the left child has the index stored in the record, and the right child has the next index. The local binding `S` names the natural number successor.

```sigmal
{{#include ../../examples/function-children.sigmal}}
```

The `Fork` arm receives `f` and a function `ih`. For each `a`, let `r = f a`. The result of `ih a` has these two fields.

| Field | Type | Value |
| --- | --- | --- |
| `left` | `P r.index r.left` | `rec r.index r.left` |
| `right` | `P (S r.index) r.right` | `rec (S r.index) r.right` |

The recursive call in `follow` becomes `(ih 3).right` and returns 4. Choosing `(ih 3).left` gives 3. Choosing `(ih 0).right` gives 1. Writing `ih.right 3` would try to project from a function.

For an unknown `f`, the branch must still produce `P 0 (Tree.Fork f)`. The [Agda fixture](../../examples/RecordFunctionReplay.agda) checks the computation for any motive and branch. Agda itself can identify `f` with `λ a. f a`, so the fixture also checks the generated calls in the [finite function checker](kernel.md).

The [hypothesis checker](../../examples/RecordChildren.agda) represents an unknown record by a type `F a` and one selector per leaf. It derives selector types from the field declaration. In the example, the checker binds three selectors before introducing `f`.

```text
index : (a : Nat) → F a → Nat
left  : (a : Nat) → (r : F a) → Tree (index a r)
right : (a : Nat) → (r : F a) → Tree (S (index a r))
f     : (a : Nat) → F a
```

Each reference to the earlier field `index` now applies its selector to the same input and record. Under `a`, use `f a` for `r`. The checker generates both recursive calls there. After the fixture pairs the answers, the [function rules](../../examples/FunctionChildren.agda) put the original argument binders around that one result. The test compares the branch application with a term written by hand, then checks its type. The checker rejects swapped answers, an index read from `f (S a)`, and a change to the expected parent alone from `Tree.Fork f` to `Tree.Fork (λ a. f a)`.

The proof works through any number of dependent arguments. Suppose `f : (a : A) → (b : B a) → F a b` and both children have type `D`. The recursive call for `left` must use `left a b (f a b)`. With a constant motive, a call on `right a b (f a b)` would also check. The proof uses the [full key path](#checking-the-path-to-each-child) to determine the selector. Each key occurs once in its record, so equal paths designate the same leaf. If `i` leaves follow it in declaration order and the client adds `d` bindings, the selector occupies position `d + i` before entering the arguments. With an unknown motive `P`, the checker rejects a result of type `P (right a b (f a b))` where it expects `P (left a b (f a b))`.

The selectors are bound variables in the proof. Sigmal code projects directly from the record. An assumed function that pairs the answers lets the fixture check the branch type. Its signature alone says nothing about what projecting from the pair computes.

#### Reading a recursive answer

To find the hypothesis for a recursive call, walk from the constructor field to the child. At each record, keep the key if at least two fields contribute answers. Omit it if only one contributes. Count the contributing fields at that record, even when one field contains several children.

For example, suppose a frame contains a nonrecursive `tag` and the three children below. Both `left` and `right` contribute. Inside each of them, only `child` contributes.

| Child | Answer |
| --- | --- |
| `f.left.child.left` | `ih.left.left` |
| `f.left.child.right` | `ih.left.right` |
| `f.right.child` | `ih.right` |

The [lookup proof](../../examples/RecordAnswerPaths.agda) starts at any recursive position selected in the declaration. It computes the answer path and proves that looking up its keys reaches that position. Sibling keys are distinct, so an earlier field cannot hide a later one. Within one record tree, distinct recursive field positions have distinct answer paths. No such path extends another. A function field can select many children at one position, so the [function arguments](#when-a-function-returns-a-record-of-children) still matter. The [tests](../../examples/RecordChildReplay.agda) check the table above as well as the cases of no children and a single child.

The path ends at the recursive result. If the result itself is a record, ordinary projections can continue from there. With the [earlier definitions of `PairTree`, `join` and `add`](#recursive-children-inside-nested-fields), this expression counts three leaves.

```sigmal
Stats = &{ leaves : Nat; };
stats = \ (t : PairTree) -> Stats = ^ t {
    End => &{ leaves = 1; };
    Branch f => &{
        leaves = add (stats f.left.child).leaves (stats f.right.child).leaves;
    };
};
(stats (join PairTree.End (join PairTree.End PairTree.End))).leaves
```

In the branch, `(stats f.right.child).leaves` becomes `ih.right.leaves`. The path `right` selects an answer of type `Stats`. Its `leaves` field supplies the number.

The [projection proof](../../examples/RecordChildren.agda) works directly on the generated record literal. Substituting the caller’s arguments throughout the result and then projecting gives the same term and type as projecting first and substituting into that leaf. The [function example](../../examples/RecordFunctionReplay.agda) supplies `z` for the argument `a` and reads `right`. Writing `r = f z`, the result is `rec (S r.index) r.right`. Both projections use `f z`.

The Agda fixture represents fields by selectors and covers a fixed tree of fields under the argument binders. The [joint typing proof](kernel-records.md#typing-the-projection-and-its-reduct) covers projections from literals. The [Rust compiler tests](../running-compiler.md#recursing-through-fields-and-functions) also cover a function that returns a record containing another function.

### Why a constructor step preserves its motive

Fix checked parameters, motive, and branches. Suppose constructor *C* at fields *v* returns `D params j`. The principal elimination on `C v` has type `P j (C v)`, with parameters implicit here. The field telescope supplies the first arguments to the branch. For a direct child `w : D params i`, the same elimination at *i* already has type `P i w` by its typing rule. No reduction of the child is needed to check this argument. For a function field the lambda rule types the child result under its argument binder. For a record field, projection types each child at its own dependent indices. When several hypotheses are packaged, record introduction checks each under its corresponding key.

Applying the branch to these fields and hypotheses [substitutes them into its declared result](kernel.md#substitution-in-a-dependent-context). That result is exactly `P j (C v)`, up to conversion. Strict positivity and the permitted child shapes govern which eliminations the computation equation can generate. Checking that both sides have the same type is one part of the argument for a recursor. Termination also requires the structural recursion argument.

For `Vec.Cons A n x xs`, the child call has type `P n xs`. The branch applied to `n`, `x`, `xs`, and that call has type `P (S n) (Vec.Cons A n x xs)`. A branch returning the child result directly would fail for a general motive. The [vector fixture](../../examples/DependentReductions.agda) checks this equation with the motive and both branches left as parameters.

The [branch proof](#assembling-a-whole-branch) checks both sides under a single assignment of actual values to the surrounding declarations and fields. The [closed test](../../examples/BranchReplay.agda) illustrates the limit of this result. It interprets `Fork` as a function that returns its left input, takes the identity function for `rec`, and uses a constant motive. The branch that returns the left hypothesis computes the same value as `rec (Fork left tag right)`. Returning the right hypothesis can compute a different value at the same type. A recursor must also satisfy its computation equations.

## Comparing separately declared families

For two already checked, singly recursive structural family declarations, compare their definitions under a correspondence for the two recursive binders. This compares the finite declarations without repeatedly unfolding a reference to the family currently being compared.

1. Compare the parameter and index telescopes in order, bringing corresponding binders into scope. Their roles, types, and declared result universes must agree. Require the same set of constructor keys.
2. For each matching key, compare the constructor fields in telescope order and the result indices by conversion. Treat each self binder as a fresh variable that matches only its counterpart. Compare arguments to the paired heads as usual. External family references still refer to their own checked declarations.
3. The [recursive children](#generating-the-branch-hypotheses) must correspond in each field. Compare direct children at their indices, function-selected children under corresponding binders, and record children along the same field keys. This preserves the type and order of every induction hypothesis. For applications of agreeing families, compare the supplied arguments as well.

For example, two units can separately declare the same unbranded `Vec` example with different local binder names and opposite ordering of `Nil` and `Cons`. Both `Cons` results contain the matched family head applied to `A` and `S k`, so they agree. Changing one result index to `k` fails the comparison against `S k` for a fresh `k`. Likewise, a match between the two declarations does not equate `Vec Nat 0` with `Vec Nat 1`. Recursors select branches by the matching constructor keys. A [local unique symbol](symbols.md#identity-of-a-local-symbol) used as a key retains its site identity during this comparison.

Apply this rule to ordinary inductive declarations. For a profile primitive, apply the profile’s rules and compare any [remaining opaque heads](index.md#comparing-opaque-primitive-declarations) by declaration identity. The first profile rejects mutually recursive declaration groups.

### Why the self binder must stay distinct

`Left` and `Right` below can come from separately checked units. Both have a direct recursive child at `Next`. The third declaration stores an already defined `Left`.

```sigmal
Left = #{ Zero; Next : Left -> Left; };
Right = #{ Next : Right -> Right; Zero; };
Layer = #{ Zero; Next : Left -> Layer; };

one : Right = Left.Next Left.Zero;
same : Eq Right one (Right.Next Right.Zero) = Eq.Refl Right one;
same
```

In a comparison of `Left` with `Layer`, the domain of `Left.Next` refers to its own binder. The domain of `Layer.Next` refers to the earlier declaration. These uses differ even if an implementation stores the same declaration identifier for both. In an elimination on `Left`, the `Next` branch receives the child and its induction hypothesis. On `Layer` it receives just the stored value. Checking `bad : Layer = one;` must fail. A cached comparison of the closed `Left` and `Right` declarations cannot make a self binder agree with an external reference.

For `one`, the constructor references `Left.Next` and `Right.Next` agree by family and key, as do the two `Zero` references. Their applications compare the supplied arguments. This makes the reflexivity proof check. It also preserves the type of a dependent match across units. For a motive `P : Right -> U 0`, eliminating `one` with branches `base` and `step` reduces to `step Left.Zero base`. That result has type `P (Right.Next Left.Zero)`, which converts to `P one`.

### Comparing constructor values from two units

Suppose one unit returns `Signal.Ready`.

```sigmal
{{#include ../../examples/signal-value.sigmal}}
```

A second unit declares `Signal = #{ Ready; Idle; };`. Either constructor has type `Signal` in either unit. If the second unit returns `Signal.Ready`, its value converts to the first unit’s result. If it returns `Signal.Idle`, the values differ. In the source reader’s representation, `Ready` in the first unit and `Idle` in the second both occupy slot zero. The slot identifies a binding only within its own unit. The checker compares the resolved `Sym` keys by kernel conversion. A program’s equality dictionary plays no part in that check.

To compare these exports, check each declaration and derive its parameter count and callable types. Compare the family kinds in the common outer context. Once they agree, compare matching constructor signatures under one fresh self binder of that kind. Each signature can refer to the shared outer context, self, and its own parameters and fields. Sibling constructors do not enter its scope. The parameter count matters even when the callable types agree. For example, `Ack` can take a code and return `Signal` at that code in both declarations. A match binds the code only in the declaration that stores it as a field. [Changing a parameter into an index](#adding-a-constructor-can-change-a-parameter-into-an-index)

Map the producer’s family binder to the consumer’s and each constructor to the binding for its key. Check that assignment, transport the producer’s term and type, and compare them with the consumer’s in the common context. Constructor arguments go through the same comparison. If `Next` and `Skip` both take one child, `Next Zero` still differs from `Skip Zero`. If `Mark` takes a uniform type parameter and stores no fields, `Mark X` and `Mark Y` require `X` and `Y` to convert. [Checking an assignment between interfaces](../checked-interfaces.md#interpreting-a-producers-dependency-references)

The Agda fixture checks finite family headers, their parameter splits, and signatures with direct or function-selected recursive children. When the units use different dependency slots, a reader first maps the producer’s references into the consumer context, including dependencies of constructor fields. The fixture checks a changed result index, a stored external family in place of a recursive child, an ill-typed annotation that would disappear under reduction, and an unfinished comparison at insufficient fuel. The source replay command also runs the three `Signal` units through the Rust reader. [Agda comparison](../../examples/FamilyComparison.agda) · [Replay with reordered imports](../checked-interfaces.md#a-family-whose-imports-occupy-different-slots) · [Run the source replay](kernel.md#reading-the-proof-from-sigmal-source)

## Nominal type expressions

The surface expressions [`&@ Id { … }` and `#@ Id { … }`](syntax.md#nominal-type-expressions) return types carrying an identity. Two types with different identities can expose the same fields or constructor names and carry the same data. An ordinary type alias preserves the type value it refers to. Ordinary record and inductive expressions keep their structural comparison rules.

### Expansion of a nominal family

Let `b : Sym` stand for the normalized key supplied by the source expression. For an anonymous identity, `b` is the single `(localSym s)` introduced by the identity operand at this site. For a supplied key, use its normalized value without minting another identity. Translate a nominal inductive body to an ordinary structural family with one additional uniform parameter `brand : Sym`. Translate each recursive reference to use that same parameter. The value of the expression is the underlying family applied to `b` and its other supplied arguments. Introduction, matching, and induction use the ordinary core constructor and eliminator with the brand supplied. A constructor keeps its public key.

For a one-constructor family with payload type `A`, the following terms show the expansion.

```text
Wrapped (brand : Sym) (A : U 0) : U 0
  Wrap : A -> Wrapped brand A

Wrapped userKey Nat
Wrapped orderKey Nat
```

Conversion compares the structural family and all its arguments, including the brand. With distinct keys, the last two terms are distinct types. Sharing a key also cannot make incompatible payload types convertible. For a parameterized or indexed family, keep the parameters and indices in the comparison. A family inside a function can depend on an enclosing binder. To close such an interface, abstract the free locals needed by the family and their types in dependency order and carry their arguments. The same brand cannot make an earlier payload readable at a different captured type.

Aliasing or re-exporting the type value preserves its identity. The brand parameter can be erased when it has no runtime use. Elaboration requires no runtime symbol allocation, global registration, or conversion between incompatible types.

### Expansion of a nominal record

First form the structural payload type `R` from the fields and determine its exact universe level `L`. At that level, the expansion uses the following ordinary inductive declaration. `W` stands for its bound family head. The constructor key is the text symbol `Wrap` (capital W).

```text
W (brand : Sym) (Payload : U L) : U L
  Wrap : Payload -> W brand Payload
```

Both arguments are uniform parameters, in the order shown. There are no indices. The constructor stores one value. For a normalized identity `b`, the nominal record type is `W b R`. Free variables of `R` stay in that argument. Even a closed or empty record supplies its payload type here. Hard-coding the fields into a new family declaration would change its parameter telescope.

The level `L` above is notation for the checked payload level. The family has no extra term parameter for it. At a finite level `u`, the parameter `Payload` ranges over `$ { u }`. The stored field has type `Payload`, and the family result lies in `$ { u }`. The universe `$ { u }` itself lives one level higher. For `&@ Item { v : Nat; }` the payload level is zero. Checking it where a type in `$ { 1 }` is required still needs an explicit lift. The payload in `&@ Item { T : $ { 0 }; }` lives at level one. Replay uses the level in the family declaration and checks the supplied payload at that level. The same schema at an inferred level requires the ordinary formation judgment there. [Universe formation](universes.md) · [Checking a directly recursive declaration](#checking-a-directly-recursive-declaration)

For example, the payload of `&@ Packet { n : Nat; T : $ { n }; item : T; }` lives at ω. The sole field of `Wrap` has the payload type, so its level fits exactly. Recovering that payload from a packet uses a constant motive returning the payload type, also at ω. For a match with another motive, infer its level separately and check that the level stays fixed for a fresh subject. These inferred levels add no level argument to the source. [Replay of a nominal record](../checked-interfaces.md#reconstructing-a-nominal-record)

Let `Id` denote `W b R`. At expected type `Id`, check a record literal against `R` and apply `Id.Wrap` to the result. In an explicit call `Id.Wrap r`, the receiver already supplies both parameters, so the constructor takes only `r : R`. Matching `Wrap r` binds that same payload. Project a field from a wrapped value by eliminating the wrapper and projecting from the payload. Dependent field types use earlier projections from that payload. These record operations require the checker to expose the relevant structural record shape.

For two nominal record types `UserId` and `OrderId` both declaring `value : Nat`, a variable `u : UserId` cannot be returned directly as an `OrderId`. A function with result annotation `OrderId` can explicitly return `&{ value = u.value; }`. It constructs a new value at the required type. With `Alias = UserId;`, the same variable can be returned directly as an `Alias`. These judgments depend only on core conversion and elaboration of the literal. An equality dictionary can choose how to compare ID values without changing these judgments.

A caller that receives the concrete type `Id` can use `Id.Wrap` even if the defining unit keeps the brand key local and exports no initializer. Every caller must still supply the declared payload. For example, if `Percent = &@{} { value : Fin 101; };`, a caller holding `i : Fin 101` can construct `Percent.Wrap (&{ value = i; })`. To store the value of `n : Nat`, the caller must first check that it lies between 0 and 100 inclusive or supply a proof of that bound. Likewise, wrapping a raw address or handle number proves no right to use the resource. The ownership interface must check the required authority. [Checked positions](../collections.md#indexing-a-vector-with-a-bounded-natural) · [Foreign record layout](../ffi.md#foreign-record-layout)

#### The same wrapper from another compile unit

The following unit writes out the ordinary family at level zero. It assumes `Sym`, `Nat`, and the standard text-symbol constructor. [Source fixture](../../examples/nominal-wrap.sigmal)

```sigmal
{{#include ../../examples/nominal-wrap.sigmal}}
```

`Cell Nat`, `Manual`, and `Id` all use the text brand `Item` and the payload type `Row`. The [family comparison](#comparing-separately-declared-families) pairs the two self binders and compares the parameter telescopes, the result sort, the constructor key, and its signature. Comparing the applied families also checks the brand and the payload. A consumer gets the same judgment if `Cell` and `RecordBox` arrive through separate checked interfaces. A compiler's private declaration number or a source marker cannot establish that judgment.

The unit returns 7 and 11. The binding `make` uses the constructor as an ordinary function from `Row` to `Id`. In `Id.Wrap` the receiver is the type, so `Wrap` selects the constructor. In `same.Wrap` the receiver is a value, so `Wrap` selects its numeric field. Changing the constructor key of `RecordBox` to `wrap` makes the assignment to `received` fail. Changing the brand to `Other` or the payload field to `Bool` also makes it fail. The ordinary family may be applied to any suitable type. For example, `RecordBox key Nat` has a constructor and a match arm, but its payload exposes no field named `Wrap`.

Compare the declarations with `Payload` still a parameter. For example, suppose a second family has the same parameters and `Wrap` key but always stores a `Row`. At `Payload = Row` its constructor accepts exactly the expected argument. At another payload it still demands a `Row`. The heads differ, so an imported value from this family fails the assignment even at `Row`. Checking only the specialized constructor type or trusting an interface flag would miss the difference.

The [finite replay fixture](../../examples/NominalWrapperReplay.agda) checks the parameter split, constructor key, family type, and constructor signature under a shared self binder. It checks the applied brand and record payload across producer symbol tables. Its inputs are checked declarations at finite levels.

Unwrapping a constructor application returns its supplied payload. For an unknown `x : Id`, a match on `x` proves that `Id.Wrap (unwrap x)` equals `x`. In the sole arm both sides reduce to `Id.Wrap r`, so reflexivity suffices. Conversion alone leaves the match on an unknown `x` stuck. The [value model](../../examples/DependentReductions.agda) checks this round trip and the dependent payload projection.

#### Projecting after the `Wrap` branch

Why does `(unwrap explicit).Wrap` return 11? The match first selects the branch for the constructor named `Wrap`. Only then can the projection read the field named `Wrap`. Two fixtures check where these steps meet.

1. [WrapperStep.agda](../../examples/WrapperStep.agda) uses the level-zero wrapper here. It takes an arbitrary `R : $ { 0 }`, a payload `r : R` and two distinct brand variables `b` and `c`. It derives the eliminator for `W b R` and checks the [constructor step](#computing-one-constructor-step). The result is the identity branch applied to `r`. Supplying `Wrap` at brand `c` to the same eliminator fails.
2. [WrapperProjection.agda](../../examples/WrapperProjection.agda) takes `x` and `y` of the same type `A`. It [translates](kernel-records.md#can-records-change-a-comparison-of-function-terms) the checked context and both sides of the step, then supplies `R = &{ Wrap : A; }` and `r = &{ Wrap = x; }` through the same [dependency assignment](../checked-interfaces.md#importing-a-value-at-a-projected-type). Both projections have type `A`. On the branch side, function application and literal projection reduce the result to `x`. It fails to convert to `y`.

The record checker alone treats the eliminator as a parameter. Without the first step, even the projection from this known constructor stays stuck in that checker. The [combined replay](#replaying-the-constructor-step-under-a-projection) checks how the branch was selected before comparing the projected values.

#### When the constructor step also appears in the type

Now let `Package` denote the level-one wrapper `W b R` with `R = &{ Carrier : $ { 0 }; item : Carrier; }` and `r = &{ Carrier = A; item = x; }`. Write `call` for `unwrap (Package.Wrap r)` and `branch` for the identity branch applied to `r`. The [dependent test](../../examples/WrapperProjection.agda) gives both terms type `R`. Here is what the record checker can establish on its own.

| Term | Expected type | Result |
| --- | --- | --- |
| `call.item` | `call.Carrier` | Accept |
| `call.item` | `A` | Reject |
| `branch.item` | `branch.Carrier` | Accept |
| `branch.item` | `A` | Accept |
| `branch.item` | `call.Carrier` | Reject |

In the first example, both projections already had type `A`. Here the record checker alone rejects `call.item` at `A` before it can compare the value with `x`. The full conversion judgment must use the **same constructor step** under both projections. As `call` reduces to `branch`, the type `call.Carrier` reduces to `branch.Carrier`, then to `A`. The value reduces to `x`.

Checking the outer type `R` alone would miss a change of payload. The fixture also supplies a record with `A -> A` in `Carrier` and the identity function on `A` in `item`. The branch still returns a record of type `R`, but now its item checks at `A -> A` and fails at `A`.

#### Replaying the constructor step under a projection

The [combined replay](../../examples/WrapperConversion.agda) checks that `call.item` converts to `x` at `A`. It needs the checked `Wrap` step and a description of where to use it. For this example, introduce a fresh parameter `z : R` and check `z.item : z.Carrier`. Substituting the call and the selected branch for `z` gives two paths.

| What changes | Original | After the constructor step | After ordinary reduction |
| --- | --- | --- | --- |
| Type | `call.Carrier` | `branch.Carrier` | `A` |
| Value | `call.item` | `branch.item` | `x` |

The checker applies three tests.

1. Check the call against the wrapper declaration and its derived eliminator. Use **one assignment** of the parameters to obtain both the call and the selected branch. Allowing two assignments could equate `x` and `y` by silently switching records between the two sides. Check every field of the supplied record, even if the projection reads only `Carrier`.
2. Check the supplied body `t : B` with `z` still unknown, as the last parameter. Substituting `call` for `z` in `t` must reproduce the submitted term exactly, including annotations and resolved references. Guessing `z.item : A` fails because an arbitrary record of type `R` can store a different carrier.
3. Check the proposed answer at the requested type. Substitute `branch` for `z` in both `B` and `t`. First compare the resulting type with the request. Then compare the values at that type by ordinary record conversion.

The [substitution proof](../../examples/NestedTransport.agda) supplies the typing judgments on both sides. Each occurrence of `z` uses the same step, shifted past any intervening binders. For example, take the body `\ (v : z.Carrier) -> z.Carrier = z.item`. After substitution, both annotations reduce to `A` and the body reduces to the outer `x`. Returning `v` would capture the wrong variable. The fixture needs six reduction steps in the final comparison, two for each occurrence. With five it reports an unfinished comparison.

For a fixed body and receiver, any two successful replays give convertible result types and convertible answers. Failure rules out the supplied derivation. For example, a local binding that names `call` before projecting from it breaks the exact match in step 2, even though unfolding the binding exposes the same projection.

#### How much reduction does a supplied replay need?

The six steps above suffice for that lambda. For **each fixed request** in this fragment, the [allowance proof](../../examples/WrapperBudget.agda) gives a finite threshold. At or above it, the checker accepts or rejects. A check that finishes sooner keeps its result and evidence at every larger allowance.

The wrapper declaration and constructor step have already checked. During the remaining comparisons the record checker treats the family, constructor and eliminator as parameters. It expands local definitions and reduces the checked terms using its [ordinary normalization procedure](kernel-records.md#normal-forms-for-checked-terms). The proof gives a bound for that procedure on each side of each comparison.

Every comparison starts with the same allowance. When a prerequisite fails, its failure rules out the whole replay. When it succeeds, the next check can depend on the evidence it returned. Increasing the allowance preserves that exact evidence, so the next check receives the same input. Taking the larger of the two bounds then suffices for both checks.

The fixture’s `decideTrace` uses the [threshold](../../examples/RecordDecisions.agda) to decide a supplied replay. The next example shows how to recover the body and its type when the wrapper step is known.

#### Finding the body for a known constructor step

For `call.item`, the checker can try `z.item` and infer `z.Carrier`. With several occurrences of `call`, replacing them all can miss a valid replay. Suppose the caller asks to check the following conversion.

```text
submitted    \ (v : call.Carrier) -> call.Carrier = call.item
requested    \ (v : call.Carrier) -> A            = x
at type      call.Carrier -> A
```

The [search](../../examples/WrapperSearch.agda) finds the body `\ (v : call.Carrier) -> z.Carrier = z.item`. It keeps the domain fixed and changes the result annotation and body together. Changing only one of those two would leave `z.item` with the wrong annotation or `call.item` at the type of a different record. Changing all three would give the domain `A` after reduction. The final record comparison still treats the `call` in the requested domain as opaque.

The [inverse substitution proof](../../examples/InverseSubstitution.agda) covers every body that reproduces the submitted term when filled with `call`. At each exact occurrence the search can introduce `z` or keep the occurrence. Under a binder it shifts the call before comparing, leaves the bound variable alone and moves outer references past the new parameter. This also finds a body that keeps a local binding around the projection. Choosing no replacements allows an ordinary conversion that needs no constructor step.

For each body, [infer its type](../../examples/WrapperInference.agda) with `z` still unknown. Suppose a supplied annotation had already worked. After substituting the branch, both typings describe exactly the same term in the same context. Uniqueness of types up to conversion lets the inferred type replace that annotation. The checker replays the candidate against the original expression and returns the body, its type and the evidence on success.

With `n` occurrences there can be `2^n` choices. This finite search specifies which replays exist for **one fixed call and assignment**. An implementation can use a cheaper way to find a witness. The fixture tries replacement first and moves to the next choice only after a rejection. Exhausting a limit leaves the search unfinished. A completed rejection rules out every body for this step. Other constructor steps or a different order of reductions could still establish conversion.

#### Computing a field from a direct call

The [direct projection checker](../../examples/WrapperCall.agda) takes `call.item` and computes both the type and the value. The checked wrapper declaration fixes the level, brand and constructor. The caller supplies the record type `R` and the checked step for the generated eliminator. An ordinary parameter with the eliminator’s type has no such computation rule.

1. Recover the payload from the last argument of `Wrap`. The argument sits under one extra binder for the eliminator. Undo that shift, then reconstruct the **whole call** and compare it with the submitted receiver. Every genuine call yields its original payload. An argument that refers to the extra binder fails reconstruction.
2. Infer the type of `z.item` for a fresh `z : R`. Check the recovered assignment and use it on both sides of the constructor step. This checks the whole payload, including fields the projection never reads.
3. Substitute the selected branch for `z`. Normalize the resulting type, check the projected value at that type and normalize the value. Both reductions use ordinary record conversion.

With the [two payloads above](#when-the-constructor-step-also-appears-in-the-type), the same field yields `x : A` in one call and the identity function at `A -> A` in the other. For this receiver and the body `z.item`, a separately checked answer is valid exactly when its type and value both convert to the computed ones.

The [decision procedure](../../examples/RecordDecisions.agda) can run the fixture’s `projection` plan to completion. A rejection rules out a replay with this direct projection body. An alias can hide the receiver, and the answer may expose another constructor step. The proof covers one step followed by record reduction.

### Destructuring at a fixed brand

For a nominal record with underlying record type `R`, let `payload u` abbreviate elimination on `u` at its checked family and brand. The motive returns `R` and the sole branch returns its payload argument. On a wrapped record `r`, this reduces to `r`. For an unknown `u`, `payload u` still has type `R`. A field projection elaborates to `(get (payload u) k)`. A wildcard binds its right-hand side once and expands to these same field projections. Dependent fields use projections from that same payload. For fields `A : U 0` and `x : A`, the extracted `x` has type `(get (payload u) A)`.

Two packages can have the same brand and still store different types. Take independent parameters `u` and `v` of the same nominal type with fields `Carrier`, `item`, `Family`, and `payload`. Reading `u.payload` gives `u.Family u.item`. Returning that value at `v.Family v.item` would require evidence relating the two field types. The [Agda fixture](../../examples/DependentReductions.agda) wraps a dependent package in a one-constructor family with a natural-number key. Its projection reduces to the original payload for every key. Asking for the other package’s result type fails, as does returning a wrapper at key 0 where key 1 is required. [Underlying package](kernel-records.md#why-literal-projection-preserves-types)

For `Box Nat`, the match `^ b { Wrap x => x; }` elaborates to the ordinary family eliminator with parameters `[brand, Nat]`, no indices, constant motive `Nat`, and branch `λ x. x`. It reduces to `7` on `Box.Wrap Nat 7`. The source pattern contributes only the stored constructor fields. The brand is already fixed when the kernel checks the scrutinee. Neither form of elimination adds a conversion between two differently branded types. [Surface examples](syntax.md#destructuring-nominal-values)

#### Passing a value between projected and matched carriers

In the [dependent destructuring example](syntax.md#returning-a-field-whose-type-is-stored-in-the-same-struct), the structural payload and its wrapper both live in `U 1`. Extracting the payload uses `elim` at motive level 1. So does `matchedCarrier`, whose branch returns a term of type `U 0`. For a variable `p`, the head of `matchedCarrier p` is this stuck eliminator. The head of `carrier p` is a projection out of `payload p`. The two normal forms fail conversion. Rewriting the constructor binding as `r = ^ p { Wrap row => row; }; r.Carrier` would move the projection outside the arm and change that judgment.

A caller may already hold `x : carrier p` and need a value of type `matchedCarrier p`. Give the match a function-valued motive so its branch receives the argument at the type selected by that branch.

```sigmal
Change = \ (q : Package) -> $ { 0 } = carrier q -> matchedCarrier q;
convertItem = \ (p : Package) -> Change p = ^ p : Change {
    Wrap r => \ (x : r.Carrier) -> r.Carrier = x;
};
```

The caller can now use `convertItem p x`. At `Package.Wrap r` it reduces to `x`. Matching on `p` with just the motive `matchedCarrier` and returning the outer `x` in the branch would fail. That `x` still has type `carrier p`, and the branch requires `r.Carrier`.

Matching with the motive `carrier` to return an item uses level 0. At that same level the identity family can compare `selected p` and `matched p`. To compare `carrier p` and `matchedCarrier p` themselves, instantiate the identity family at `U 0`, giving an equality type at level 1. Each proof eliminates the package once and uses reflexivity in the constructor branch. With `p` still a variable, reflexivity alone fails. [Checked eliminations](../../examples/DependentReductions.agda)

## Standard Bool

The canonical declaration has the source form `Bool = #@{} { False; True; };`. Both keys are text symbols. Let `β` stand for its local brand in the defining standard unit. The ordinary nominal expansion gives this structural family and its application.

```text
D (brand : Sym) : U 0
  False : D brand
  True  : D brand

Bool       = D β
Bool.False = app (ctor D False) β
Bool.True  = app (ctor D True) β
```

The underlying family has one uniform parameter and no indices. Both source constructors are nullary. For `P : Bool -> U ℓ`, a match needs branches of types `P Bool.False` and `P Bool.True`. Its result on `b : Bool` has type `P b`. At a constructor it reduces to the branch for that key. At a neutral scrutinee it waits. A C or Wasm adapter chooses how to encode the two values at its boundary. [Standard type identities](../compile-units.md#identity-of-standard-structs-and-enums) · [Foreign Boolean bindings](../ffi.md#passing-a-boolean-or-decoding-a-numeric-flag)

The [checked Boolean model](../../examples/DependentReductions.agda) in `StandardFlags` fixes the brand, converts both constructors of a separate enum, and proves by cases that converting a standard value out and back preserves it. A direct return of the other enum, or of the same family at a different brand, fails at the result type.

### Checking the standard Boolean and unit declarations

Suppose the profile designates the two sites in this [compile unit](../../examples/bool-unit-profile.sigmal) as the standard brands. Its three exports can supply the corresponding [prelude fields](../compile-units.md#which-names-a-prelude-version-exports). Copying the source into another logical unit creates two fresh brands.

```sigmal
{{#include ../../examples/bool-unit-profile.sigmal}}
```

The [import fixture](../../examples/NullaryProfile.agda) starts with the resolved origins of `Sym` and the brands. It checks each expanded family separately, then compares constructor values across producer and consumer contexts. The checker [matches constructors by key](#comparing-separately-declared-families) and [maps each dependency](../checked-interfaces.md#a-family-whose-imports-occupy-different-slots) to the consumer’s slot for that origin.

Suppose a producer keeps the standard brand and lists `True` before `False` in its checked declaration. The client requests the specific value `Bool.False`. Both constructors have type `Bool`, so checking the type alone would accept either one.

| Producer supplies | Result |
| --- | --- |
| The second constructor, keyed by the text `False` | Matches `Bool.False` |
| The first constructor, keyed by the text `True` | Matches `Bool.True` and fails the request for `Bool.False` |
| The same family at a fresh brand | The type differs |
| The key `False` twice | The declaration is invalid |
| The bytes of `True` in place of its text key | The constructor sets differ |

With `Unit`, the checker also has to verify that the symbol is a uniform parameter. A family indexed by a symbol could give its sole constructor a stored symbol and return the family at that index. The callable would still take one symbol and return the family applied to it. The [parameter split](#replaying-the-recorded-split) distinguishes the families. The fixture rejects the stored field and accepts a transparent alias of the standard `Unit.unit` once it can reduce the alias.

#### Checking both families with a definition of `Sym`

Can the two families use the [symbol type built from checked declarations](symbols.md#comparing-all-four-kinds-of-keys)? The `WithKeys` test in [the same fixture](../../examples/NullaryProfile.agda) defines `Sym` as `Key T B S`, where `T` holds sequences of Unicode scalars and `B` holds sequences of bytes. The site type `S` and two sites `x y : S` remain abstract.

The checker replays the Boolean declaration and then the unit declaration in that context. Let `β = L T B S x` and `υ = L T B S y`, where `L` constructs a local key. Both Boolean constructors applied to `β` check at `D β`, and the unit constructor applied to `υ` checks at `Dᵤ υ`.

| Change | Why checking fails |
| --- | --- |
| Supply `True` at `υ` where the caller expects `D β` | The family agrees, but the two site variables do not convert. |
| Supply `unit` at `β` where the caller expects `D β` | The brand agrees, but the families differ. |
| Use `x` as the brand | The site has type `S`. The parameter requires `Sym`. |
| Use `L B B S x` as the brand | This key checks at `Key B B S`. Its text payload type differs from the one in `Sym`, even though this constructor stores only a site. |

Replacing `y` with `x` in the first test makes the value check. The checker can compare the variables it receives. The [origin check](symbols.md#checking-the-local-references-in-an-interface) must establish which sites those variables represent. The [prelude check](../compile-units.md#checking-the-prelude-against-the-defining-families) applies both families at the exchanged sites. It checks the type of `unit` before comparing the exports with the profile.

## Unit

The first profile supplies the nominal inductive `Unit : (U 0)` with one nullary constructor, `unit : Unit`. The checked standard bindings are `.std.core.Unit` and `.std.core.unit`. For the underlying family `Dᵤ` and the standard brand `υ`, `Unit` is `Dᵤ υ` and its constructor is `(app (ctor Dᵤ unit) υ)`.

A block or compile unit with no final expression elaborates to this constructor after its local definitions. The elaborator uses the profile's checked declarations even when no prelude has been opened. An empty block therefore has type `Unit`. In `{ unit = 7; {} }` the local name denotes a number, and the empty inner block still returns the standard constructor. A discarded effect description followed by the implicit unit result performs no effect.

For `P : Unit -> (U ℓ)` and a branch `b : P unit`, `(elim Dᵤ ℓ [υ] P {unit ↦ b} [] v)` has type `P v`. It reduces to `b` on the constructor. An unknown `v : Unit` stays neutral. Uniqueness can be proved by elimination with motive `λ v. Eq Unit v unit` and branch `Refl`. It supplies no extra conversion rule for bound variables.

### Checking an implicit result

This compile unit ends immediately after a definition.

```sigmal
unit = #{ Only; };
test : unit = unit.Only;
```

The name `unit` denotes a local type. The result still has the profile’s type `Unit`. Appending `{}` gives the same term. Appending `test` gives a value of the local type instead. Changing the annotation on `test` to `$ { 0 }` fails even if the unit ends before any use of `test`.

The [source reader](../../examples/read-identity.rs) counts the bindings in scope at the implicit result. Here the family, its constructor, and the local definition put three bindings between the result and the profile constructor. The [replay fixture](../../examples/ClosedIdentityReplay.agda) assumes `Sym` and the designated brand, checks the one-constructor family, and shifts the constructor application past those three bindings. The [test](../../examples/check-identity-source.sh) also covers empty input, a definition between two families, and two local definitions with a constructor and a binding both named `unit`. No source lookup of that name selects the implicit result.

### Checking a result indexed by `Unit`

Suppose `P : Unit -> $ { 0 }` and `b : P {}`. A caller wants a function that returns a value of type `P u` for every `u : Unit`. The sole branch of a match on `u` checks at `P {}`, exactly the type of `b`.

```sigmal
extend = \ (P : Unit -> $ { 0 }) (b : P {}) (u : Unit) -> P u =
    ^ u : P { unit => b; };
atUnit = \ (P : Unit -> $ { 0 }) (f : \ (u : Unit) -> P u) -> P {} = f {};
```

Here `{}` supplies the standard constructor and the pattern `unit` selects its key. Replacing the whole match with `b` fails. With `P` and `u` bound, the checker cannot convert `P {}` to `P u`. For a concrete example, let `Only : Unit -> $ { 0 }` have one constructor `AtUnit : Only {}`. Then `extend Only Only.AtUnit` works at every index. Returning `Only.AtUnit` directly at an unknown index fails for the same reason.

The two orders of application give different checks.

| Expression | What the checker can establish |
| --- | --- |
| `atUnit P (extend P b)` | Reduces to `b` even when `b` is a variable. The scrutinee is the constructor. |
| `extend P (atUnit P f) u` | Has type `P u`. For variables `f` and `u`, the match waits for `u`, and reflexivity alone cannot identify its result with `f u`. |

To prove the second equality for every `u`, match on `u` with the motive `λ v. Eq0 (P v) (extend P (atUnit P f) v) (f v)`. In the constructor branch both endpoints reduce to `f {}`, so `Eq0.Refl (P {}) (f {})` checks. Applying this proof at an unknown `u` gives equality of two values of `P u`. Its conclusion is pointwise. Turning such a proof into equality of the functions would require a further argument. [Complete Sigmal unit](../../examples/unit-elimination.sigmal) · [Checked proof](../../examples/UnitElimination.agda) · [Conversion and proofs](type-system.md#conversion-and-proofs)

The same construction gives a proof of a [universe bound over `Unit`](universes.md#a-bound-over-the-sole-constructor-of-unit) by extending the bound at its sole constructor.

## A match that computes its result type

For the [source definitions of `Pick` and `choose`](type-system.md#checking-a-match-result), use the standard `Bool = D β` above. Neither constructor supplies fields or induction hypotheses. Written with the core eliminator, the definitions have the following bodies.

```text
Pick b   = elim D 1 [β] (λ _. U 0) {True ↦ Nat, False ↦ Bool}       [] b
choose b = elim D 0 [β] Pick       {True ↦ 7,   False ↦ Bool.False} [] b
```

In the first line the motive returns `U 0`, which itself belongs to `U 1`. The branch expressions `Nat` and `Bool` each inhabit `U 0`. In the second line `Pick` returns a small type. At `False` that type reduces to `Bool`, so the `False` constructor checks there. At `True` it reduces to `Nat`, and `choose True` returns 7. With a bound variable `b`, the checked result type stays `Pick b`; neither branch is chosen by type inference.

### Matching at a finite level supplied by the caller

Suppose a library wants to choose between two values whose types may differ. The caller supplies the level `u` and a family `P` that gives the result type for each Boolean. Here `Bool` and `Nat` come from the standard prelude.

```sigmal
caseAt = \ (u : Nat) (P : Bool -> $ { u })
           (onFalse : P Bool.False) (onTrue : P Bool.True) (b : Bool) -> P b =
    ^ b : P { False => onFalse; True => onTrue; };

Pick = \ (u : Nat) (A : $ { u }) (B : $ { u }) (b : Bool) -> $ { u } =
    ^ b { False => A; True => B; };
```

In `caseAt`, the core form is `elim D u [β] P {False ↦ onFalse, True ↦ onTrue} [] b`. Check the level expression by the same static `Nat` rule as in `$ { u }`, in the enclosing context before introducing the motive’s index and scrutinee binders. Under those binders the expected result universe stays `U u`. Each branch checks at the type obtained by applying the motive to its constructor. Swapping the branches fails for an unknown `P`. At a known constructor the match reduces even while `u` is a parameter. [Forwarding a static level](kernel-records.md#forwarding-a-stored-level)

In `Pick`, the branches return the types `A` and `B`. Their common type is `U u`, so the constant motive `λ _. U u` takes values in `U (S u)`. Recording `u` as this eliminator’s level would require `U u : U u` and fails. Both definitions use the same eliminator. At fixed `u`, their function types live at `S u`. Abstracting over `u : Nat` gives each full function type level ω.

| Call | Result |
| --- | --- |
| `caseAt 0 (Pick 0 Nat Bool) 7 Bool.True Bool.False` | `7 : Nat` |
| `caseAt 1 (Pick 1 ($ { 0 }) ($ { 0 })) Nat Bool Bool.True` | `Bool : $ { 0 }` |

The result *type* may vary with the scrutinee inside the chosen universe. Suppose instead that `Q b : $ { level b }`, with `level Bool.True = 0` and `level Bool.False = 3`. Passing `Q` to `caseAt 0` fails even when the final argument is `Bool.True`. The motive has to check at level zero for a fresh Boolean.

On replay, compare the levels of corresponding neutral eliminations by ordinary level conversion. Specialization substitutes throughout the elimination, including in the level expression, preserving outer binder references. For a [vector](indexed-elimination.md#vectors), the step receives `P k tail` and returns `P (S k) (Cons k x tail)`. Both live at the caller’s level even though the length changes. The [Agda fixture](../../examples/UniverseBounds.agda) checks that step on a singleton, both Boolean reductions at an open level, and the two concrete calls above. It maps each natural to an Agda level with `asLevel`. [Agda universe levels](https://agda.readthedocs.io/en/v2.8.0/language/universe-levels.html)

## Natural numbers

For the standard `Nat`, both the zero constructor and the successor constructor use the same fixed brand. The recursive child of a successor has that `Nat` type. Literal expansion and the recursor use those checked constructors. A separate unary family must convert its values explicitly before using them as standard naturals or as universe levels.

For `n : Nat`, let `P n : (U ℓ)`. Supply `z : P 0` and a step taking `k : Nat` and `ih : P k` to `P (S k)`. Write `N n : P n` for this elimination of `n`.

```text
N 0      → z
N (S k)  → step k (N k)
```

A numeral checked at `Nat` represents zero followed by its number of successors. Consequently `4` converts to `S 3`, and `0` cannot convert to `S k`. Binary or other compact internal representations must give the same comparisons and the same recursor equations. Taking `P n = Nat`, `z = 0`, and `step k ih = S (S ih)` gives `N 2 = 4`. At a variable `n`, this computation supplies no rule for guessing `n` from `N n`.

### When a natural-number normal form is a numeral

Suppose the checker knows `h : Nat -> Nat` only from its type. Normalizing `h 0` stops at a neutral application. Normalizing `S (h 0)` exposes a successor, but its argument still has no numeral form. The natural-number recursor can take one step on that successor and then stop on the neutral argument. A use requiring a particular numeral cannot obtain it by running a host implementation of `h`. With a transparent definition `h = λ n. n`, those same terms reduce to zero and one.

Even for unknown `h`, reflexivity checks at `Eq Nat (h 0) (h 0)`. Abstracting over `h` gives a closed theorem. Reflexivity alone does not check at `Eq Nat (h 0) 0`. Either judgment follows from conversion under the binder, without assuming which function a caller will provide. [Replaying a proof with explicit premises](index.md#checking-an-imported-declaration-again)

There is a stronger result for the fragment with ordinary functions, `Nat`, zero, fully applied successor, and nondependent natural-number recursion. Unfold transparent definitions and reduce applications, local definitions, and recursors on constructors. A typed normal form at `Nat` is then zero, a successor of a normal form, or a neutral term. In this fragment a neutral term starts at a variable, applies a neutral function, or eliminates a neutral scrutinee. Following the function or scrutinee of each such neutral eventually reaches a variable. In an empty context with no opaque constants, there is no such variable. Induction on the remaining successor chain gives a numeral.

The [Agda proof](../../examples/NaturalNormalForms.agda) checks this result for the stated grammar of typed normal forms. It also shows why adding a single function input can leave a successor without a numeral normal form. Normalization of arbitrary terms in the full dependent calculus is a separate proof obligation.

### Evaluating closed natural-number programs

For the same simply typed fragment, every closed term of type `Nat` evaluates to exactly one numeral by a pure call-by-value strategy. This claim also covers terms that use functions as intermediate values. The [checked evaluation proof](../../examples/NaturalEvaluation.agda) represents well-typed terms with variables, lambda, application, local definitions, zero, successor, and the nondependent natural-number recursor. Its result type for a recursion can be any simple type.

An evaluation derivation records how a term returns its value. A lambda returns a closure containing its body and its defining environment. A call evaluates the body in that environment extended by the argument. To recurse on a numeral, start with the base value and apply the step to each predecessor and the corresponding recursive result. These rules contain no execution handler or foreign calls.

The proof associates a property with each type. At `Nat` the value is already a numeral. At `A -> B` the property requires that applying the closure to any argument satisfying the property at `A` has a finite derivation and returns a value satisfying it at `B`. Induction on a typed term establishes this property in every environment of suitable values. The recursor case additionally uses induction on its natural argument. The empty environment supplies the result for closed programs. A second induction on derivations shows that two evaluations of the same term in the same environment return the same value.

One test binds three and doubles it by recursion, obtaining six. Another recurses three times to build a *function* that adds three, then applies it to two and obtains five. A predecessor test returns two for three and proves that returning three would contradict the evaluation rules. This proof establishes termination and determinism for call-by-value. The [strong normalization proof](#termination-under-every-reduction-order) also covers reduction inside an unapplied lambda or an unused branch in this simply typed fragment.

### Deciding conversion for closed natural numbers

When two checked, closed `Nat` expressions use only the fragment above, the checker can evaluate each and compare the resulting numerals. Equal results give a conversion derivation. Unequal results rule out every typed derivation in the fragment, including one that uses the equations backwards or under a lambda. For example, doubling three by recursion converts to the successor of the result of applying `addThree` to two. It cannot convert to `addThree` applied to two, which gives five. The intermediate function `addThree` is itself built by recursion. [Checked conversion procedure](../../examples/NaturalConversion.agda)

Two facts justify the comparison. First, each evaluation derives a conversion from the input to its result. To turn a closure back into a term, substitute its captured values for the free variables of its body, keeping its parameter bound. The β-step then gives the same term as substituting the argument and the captured values into the original body in one pass. The derivation for the body supplies the remaining steps. At a successor, the recursor equation supplies both the predecessor and the recursive result to the step.

Second, different numerals cannot convert. Interpret `Nat` as the natural numbers, functions by application, and the recursor by iteration with the predecessor available at each step. Each typed equation preserves this interpretation. At a function type the proof relates outputs whenever the inputs are related. At `Nat` the relation is ordinary equality of numbers. Thus a conversion between the original terms would give an equality between their numerals. The proof uses this relation to distinguish numerals. Sigmal’s [conversion rules for functions](type-system.md#conversion-and-proofs) still apply. [Harper on natural numbers and higher-order primitive recursion](https://www.cambridge.org/core/books/abs/practical-foundations-for-programming-languages/system-t-of-higherorder-recursion/55B39640E68A73C94CF194C6180212C8)

The procedure takes closed terms of the standard `Nat` type after checking. An opaque `h : Nat -> Nat` leaves `h 0` outside its domain. A checker comparing such open or opaque terms uses the [ordinary neutral-term rules](kernel.md#comparing-applications-of-an-assumed-function).

### Comparing open terms with natural-number recursion

A checker can decide conversion in the same simply typed fragment with variables in scope and with a function as the result. For example, define `copy` by the two recursor equations below. Under a binder `x : Nat`, unfolding `copy x` leaves a recursor whose scrutinee is `x`. The term `x` itself is a variable. The checker therefore rejects their conversion. At each numeral the terms do convert, as induction using the two equations shows. [Checked comparison and examples](../../examples/OpenNaturalConversion.agda)

```text
copy 0      → 0
copy (S k)  → S (copy k)
```

Normalize the branches even when the scrutinee is unknown. Replacing the step `λ k ih. S ih` with `λ k ih. let y = ih in S y` preserves conversion of the two open recursors. A recursor can also return a function. If its scrutinee is neutral, keep the recursor in the normal form. Comparing that function with a lambda that applies it to a fresh argument fails. [Function conversion](type-system.md#conversion-and-proofs)

The procedure computes a normal form and a conversion to it. At a function type it also records how to normalize an application after renaming the free variables and supplying an argument with the same evidence at its own type. This lets the procedure work under a lambda while preserving the distinction between lambdas and neutral functions. For recursion it inspects the scrutinee’s normal form. Zero selects the base, a successor supplies the predecessor and the recursive result to the step, and a neutral scrutinee retains both normalized branches.

Two terms convert exactly when they have a common reduct by parallel steps. When a successor step duplicates the predecessor and the step function, reduction can follow both copies. A normal form admits only identity parallel steps. Thus two different normal forms rule out conversion, including derivations that use the equations backwards. The normalizer supplies a terminating procedure for this fragment, and confluence justifies its negative verdicts. [Checked confluence proof](../../examples/NaturalConfluence.agda)

### Termination under every reduction order

For the simply typed fragment above, an implementation can contract any β-redex, local definition, or natural-number recursor on a constructor. It can also reduce inside any child, including a lambda body or a branch that will be discarded. Every sequence of such contractions is finite. If the implementation keeps reducing until no contraction applies, it reaches the normal form returned by the open-term comparison procedure. For example, `rec 0 (λ k ih. let x = 0 in x) 0` can reach zero in one step. Reducing the inner let first takes two steps. With an allowance of one contraction, a normalizer following the second order reaches its limit with the outer recursor still present. [Checked termination and endpoint proofs](../../examples/NaturalStrongNormalization.agda)

The proof assigns each term a natural-number rank that strictly decreases at each contraction. It interprets `Nat` as numbers and a function type as monotone maps ordered at every argument. To read the rank of a map, apply it to zero at its argument type and continue until the result is a number. At a function type, zero is the constant map returning zero at the result type. The same valuation, assigning zero to every free variable, works along the whole reduction sequence. This use of higher-order interpretations to bound reduction lengths follows Gandy’s method. [Van de Pol, *Two Different Strong Normalization Proofs?*](https://ir.cwi.nl/pub/10684/10684B.pdf)

Application adds one plus the argument’s rank to the result, even if the function ignores the argument. Likewise, the recursor’s zero case adds one plus the step function’s rank to the base. Both additions act pointwise at function types. For the successor case, take the pointwise maximum of the preceding recursive result and the interpreted step applied to the predecessor and that result. Then add one. The maximum makes the interpretation grow as the index increases at every argument of a function-valued result.

For example, take the base `λ x. x` and the step `λ k ih x. 0`. Apply the resulting recursor to the index `(λ y. 0) 0`, then apply the resulting function to ten. Contracting the index drops the rank from 23 to 22. Omitting the preceding recursive result from the maximum would give 15 before the contraction and 22 after it. The program itself reduces to ten. Implementations can normalize it directly. The rank supplies a proof bound on the number of contractions.

The fragment has simple parameter and result types and a nondependent recursor. Combining this result with reduction in dependent motives, term-valued type annotations, and definitions in the checking context remains open. [Termination in the finite dependent function fragment](finite-normalization.md)

## Indexed families

The [indexed elimination chapter](indexed-elimination.md) derives the kernel branches for matches whose coverage or result depends on an index.

| Problem | Derivations |
| --- | --- |
| Return an element or a vector at a known length | <span id="vectors"></span>[Vector branches and head](indexed-elimination.md#vectors) · <span id="looking-up-an-element-at-a-finite-index"></span>[Lookup](indexed-elimination.md#looking-up-an-element-at-a-finite-index) · <span id="returning-a-tail-at-a-refined-index"></span>[Tail](indexed-elimination.md#returning-a-tail-at-a-refined-index) · <span id="an-accumulator-with-a-dependent-type"></span>[Reversal with an accumulator](indexed-elimination.md#an-accumulator-with-a-dependent-type) |
| Prove that a constructor cannot occur | <span id="finding-a-contradiction-in-natural-number-indices"></span>[Constructor mismatches](indexed-elimination.md#finding-a-contradiction-in-natural-number-indices) · <span id="when-a-constructor-repeats-an-index"></span>[Repeated indices](indexed-elimination.md#when-a-constructor-repeats-an-index) · <span id="when-a-number-would-equal-its-own-successor"></span>[An index and its successor](indexed-elimination.md#when-a-number-would-equal-its-own-successor) |
| Check an index whose type depends on another index | <span id="eliminating-at-two-dependent-indices"></span>[Matching two indices](indexed-elimination.md#eliminating-at-two-dependent-indices) · <span id="carrying-equality-through-dependent-indices"></span>[Transport across dependent indices](indexed-elimination.md#carrying-equality-through-dependent-indices) |
| Eliminate an equality proof | <span id="equality-and-empty-elimination"></span>[Equality and empty elimination](indexed-elimination.md#equality-and-empty-elimination) · <span id="matching-an-equality-with-both-endpoints-fixed"></span>[Fixed endpoints](indexed-elimination.md#matching-an-equality-with-both-endpoints-fixed) |

## A continuation as a family of children

Fix the parameters `Op` and `A` from the [Free definition](../effects.md#the-free-construction). For `p : Free Op A`, let `P p : (U ℓ)`. The `Pure` branch takes `a : A` to `P (Pure a)`. The `Step` branch takes the frame `f` and a function `ih : (x : f.X) -> P (f.k x)` to `P (Step f)`. Write `F p` for the eliminator with those branches.

```text
F (Pure a)  → pureBranch a
F (Step f)  → stepBranch f (λ x. F (f.k x))
```

For the interpreter, `P p = M A`, `pureBranch a = m.pure A a`, and `stepBranch f ih = m.bind f.X A (h.handle f.X f.op) ih`. The step receives one function it can apply to an answer. Reduction does not enumerate all possible answers or run a device. A call on the original `Step f` has no corresponding recursive hypothesis. Giving the parent a local alias does not create one.

The [parameter-prefix rule](#inferring-the-parameter-prefix) keeps `Op` and `A` fixed throughout this elimination. The [declaration checker](#checking-a-directly-recursive-declaration) establishes that `f.k x` selects a child.

## A tree with no finite bound on branch length

A node can have one child for each natural number. Let `Tree` have two constructors, `Leaf : Tree` and `Fork : (Nat -> Tree) -> Tree`. The domain of the function field is free of `Tree`. Given `children : Nat -> Tree`, the recursor supplies a hypothesis for `children i` at each `i : Nat`.

Consider this tree, defined by the usual equations for recursion on `Nat`.

```text
chain 0      = Leaf
chain (S n)  = Fork (λ i. chain n)
fan          = Fork chain
```

After the first choice `n` at the root of `fan`, exactly `n` more edges lead to a leaf, whatever choices follow. One can count the edges by following child `i` at each fork. Use a recursor with constant motive `Nat -> Nat`. Its leaf branch returns `λ i. 0`. Its fork branch takes the child function and the hypothesis `ih : Nat -> (Nat -> Nat)` and returns `λ i. S (ih i i)`. The first application selects the child, and the second supplies the choice for its remaining path.

Induction on `n` gives `depth (chain n) i = n` for every `i`. Thus `depth fan n = S n`, which exceeds any proposed natural bound `n` on the length of all paths from this one root. The recursive call still descends to a child on every step. Checking the branch requires no enumeration of the children. The [Agda fixture](../../examples/DependentReductions.agda) proves both equations.
