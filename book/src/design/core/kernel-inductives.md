# Constructors and recursors

A match or structurally recursive function elaborates to a recursor for a checked inductive family. The constructor key selects the branch. The recursor supplies a recursive result for each child specified by the family. The rules below give the types and computation equations for the families used in the book. They cover motives at any concrete finite level. [Inductive families](type-system.md#inductive-families-and-elimination)

## Core forms

```text
(ctor D k)
(elim D ℓ params P branches indices t)
```

`D` identifies a checked family declaration. Its interface distinguishes uniform parameters from indices and gives a type for each constructor. `(ctor D k)` has the declared constructor type abstracted over the family's parameters. Applying it to parameters and constructor fields uses ordinary application. Its result determines the indices. A constructor name in the equations below abbreviates its reference with the indicated parameters supplied. In source, [family qualification](syntax.md#referring-to-constructors) produces this constructor reference. A bare constructor in an expression requires a lexical binding.

In `elim`, first check the parameters against the family parameter telescope (an ordered list in which later types can use earlier arguments). The motive `P` takes the family's indices and a value at those indices and returns a type in `(U ℓ)`. Check each branch against its generated type, with one branch per constructor key. Check the supplied indices and the scrutinee `t : D params indices`. The result type is `P indices t`. Looking up branches by key makes the term independent of constructor declaration order.

When the scrutinee reduces to a saturated constructor, select its branch and apply the computation equation for that constructor. When the scrutinee stays neutral, such as a bound variable, the elimination can stay neutral at its checked result type. Surface coverage may omit impossible arms. Kernel elimination still accounts for every constructor through its motive and branches.

The following equations use ordinary mathematical application and lambda notation for [core applications and annotated lambdas](kernel.md). Their binder and result types are supplied by the displayed branch interfaces. Each recursor name abbreviates the single `elim` form above.

## Inferring the parameter prefix

In a source family `D a₁ … aₙ`, the leading binders that every constructor passes through unchanged are its uniform parameters. The rest are its indices. The source elaborator computes the split once for the whole family.

1. Resolve binders and expand constructor shorthand. An omitted constructor result stands for the family applied to its header arguments. Inspect the application of `D` in each constructor result and every recursive occurrence in its fields, including children selected by a function or record. Use the same transparent reductions as the declaration checker to expose these applications.
2. Starting at the first argument, compare the actual argument at that position in **every** application with the corresponding fresh header variable by kernel conversion. Stop at the first position with an argument that does not convert to the header variable. A constructor-local binder that shadows a header binder has a different identity. If a necessary comparison runs out of resources, the inferred split is incomplete. A smaller checking budget cannot turn a parameter into an index. When there are no constructors, the entire header is the uniform prefix.
3. Record the two telescopes explicitly in the checked declaration, preserving binder order and dependencies. Recheck each constructor in the context of the parameters and its own fields. The constructor's result gives an expression for each index, using the parameters and fields in scope. To use a length `k` specific to a constructor, bind `k : Nat` among its fields as `Vec.Cons` does. The index telescope does not put an extra argument in scope for the constructor.

The kernel takes the recorded split as input and checks the uniform arguments at every result and recursive occurrence. A consumer replaying the declaration needs no source text. A nominal family's desugaring adds its identity to the uniform parameters. It preserves the inferred split of the source arguments.

| Source family | Uniform parameters | Indices | Deciding occurrence |
| --- | --- | --- | --- |
| `Vec A n` | `A` | `n` | `Nil : Vec A 0` fixes the second argument to zero. The recursive tail also uses its own length `k`. |
| `Eq A x y` | `A, x` | `y` | `Refl : Eq A x x` passes `x` in the third position, where the header has `y`. |
| `ConsoleOp X` | none | `X` | `GetByte : ConsoleOp U8` fixes the answer type. |
| `Free Op A` | `Op, A` | none | Each constructor result and the continuation's recursive child pass both variables unchanged. |

For example, the checked header for `Vec` records parameters `[A : U 0]` and indices `[n : Nat]`. The checked header for `Eq` records parameters `[A : U 0, x : A]` and indices `[y : A]`. A caller still writes `Eq Nat 0 1`. The split determines what a constructor fixes and what the motive can vary during elimination.

For example, an ordinary function can appear in a constructor result.

```sigmal
I = \ (T : $ { 0 }) -> $ { 0 } = T;
Box = \ (A : $ { 0 }) -> $ { 0 } = #{
    Wrap : A -> Box (I A);
};
Box.Wrap Nat 7
```

After unfolding `I`, one beta step changes `I A` to `A`. The whole header is uniform, so `Box.Wrap` takes the type parameter and then its payload. The [finite checker fixture](../../examples/FunctionNormalization.agda) checks this argument comparison under a bound type variable. With the identity body already available it reports an unfinished check at zero steps and establishes conversion at one step. In contrast, the closed `0` in the result of `Vec.Nil` cannot convert to the header’s rigid length variable, so that position begins the index telescope.

### Where the prefix ends

Suppose a family has header `Tagged tag n`, with both arguments of type `Nat`, and a single constructor `Start : Tagged tag 0;`. The uniform prefix is `tag`. The constructor call `Tagged.Start 7` has type `Tagged 7 0`, and its match pattern is just `Start`. If the author declares the arguments in the opposite order and writes `Start : Tagged 0 tag;`, zero ends the prefix at the first position. The later `tag` is now an index and is unavailable in that constructor signature. To store it, write `Start : \ (k : Nat) -> Tagged 0 k;`. The pattern for this version is `Start(k)`.

A later argument’s type can itself depend on the position where the prefix ends. This unit returns an inhabitant of `Pin 0 (Fin.First 0)`. The [bounded natural family](../collections.md#indexing-a-vector-with-a-bounded-natural) gives `Fin.First k` the type `Fin (S k)`.

```sigmal
Pin = \ (n : Nat) (i : Fin (S n)) -> $ { 0 } = #{
    Origin : Pin 0 (Fin.First 0);
};
Pin.Origin
```

Zero differs from the fresh `n`, so both arguments are indices. To check `Origin`, substitute zero into the second argument type. This gives `Fin (S 0)`, exactly the type of `Fin.First 0`. Comparing that value with the header variable `i : Fin (S n)` at the header’s type would reject the valid declaration. Conversely, `Origin : Pin 0 (Fin.First 1);` fails because the bound is two, and `Origin : Pin 0;` fails because the second argument is missing. Ending the prefix search still leaves the entire constructor result to check.

At every position within an agreeing prefix, substitution of the earlier actual arguments gives a type convertible to the corresponding header argument’s type. This justifies comparing the next pair at a common type. A completed split supplies agreement at every occurrence in each retained position and, if an index follows, a failed conversion at its first position. Those facts determine one length. Adding occurrences to the same comparison problem can shorten that length or leave it unchanged. The [prefix fixture](../../examples/UniformPrefix.agda) proves both properties, exercises a conversion that exhausts its allowance, and checks the dependent argument types of `Pin` in the finite function kernel.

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

The unit returns a value of type `D 3`. In a match, `Step(k, z)` binds the stored index and its child `z : D 0`. For a motive `P`, the recursive hypothesis has type `P 0 z` and the branch must return a value of type `P k (D.Step k z)`. The call `D.Step 3 (D.Step 1 D.Zero)` fails because the proposed child has type `D 1`. Another design keeps `n` uniform by changing the original field to `Step : D n -> D n;`. Its constructors then take `n` as a parameter, as in `D.Step 3 (D.Zero 3)`.

The [scope fixture](../../examples/ConstructorScope.agda) checks the removal of a resolved binder in the finite function grammar. Inserting a binder and then removing it recovers the original term, even under later constructor fields. In the other direction, a successful removal gives a term that reconstructs the input when the binder is reinserted. If removal fails, no term in the smaller scope reconstructs that syntax. The fixture checks both the scope of the repaired declaration and the indexed family’s branch type.

## Checking a directly recursive declaration

The first kernel checks one family at a time. Its core declaration supplies a parameter telescope, an index telescope, a result universe, and constructors keyed by distinct symbols. Check the telescopes and result sort before putting the family's own head in scope for its constructor signatures. Each constructor supplies an ordered telescope of fields and a result headed by this family. Check the fields successively, then check that the result applies the family to its unchanged uniform parameters and to well-typed indices. The arguments of this result application must be free of the family head. For example, for a family `D : (U 0) -> (U 0)`, a constructor result `D (D Nat)` fails this check. A constructor result `D Nat` passes it. The constructor's full outer telescope is peeled off before checking the shapes of its fields.

At a fixed finite result level, every stored constructor field must have a type whose universe is at most that level. For example, storing `X : (U 0)` requires at least level one. An external parameter `A : (U 0)` shared by every constructor does not itself constitute a stored field. A family at level zero can store an element of `A`. Formation does not coerce a low-universe type argument into a higher expected universe.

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

### Generating the branch hypotheses

Pass the constructor's original field arguments to its branch in telescope order. Then, in the same order, pass one induction hypothesis per field containing any recursive children. For a direct child `v : D params i`, its hypothesis has type `P i v`. For a function-valued field `f`, abstract over its argument and derive the hypothesis for `f x`. For a record field, project its recursive components from the actual record value, substituting its earlier projections in dependent types. If precisely one component contributes a hypothesis, pass that hypothesis directly. If several contribute, pass a record of hypotheses keyed by those components. This keeps independent record fields reorderable. A field containing no children adds no hypothesis.

In the constructor computation equation, construct each such hypothesis by applying the same recursor at the child and its indices, under a lambda or through a record when the shape requires it. The branch result must have the motive instantiated at the constructor's actual result indices and constructed value. A binary tree branch receives both child values followed by their two recursive results. The `Step` branch below receives the frame followed by the function of the answer. The kernel has no corresponding reduction that calls the recursor on the parent again.

### Recursive children inside nested fields

The two fields named `child` in this declaration belong to different records. Their projections must remain distinct when generating induction hypotheses.

```sigmal
PairTree = #{
    End;
    Branch : &{
        left : &{ tag : Nat; child : PairTree; };
        right : &{ child : PairTree; };
    } -> PairTree;
};
PairTree
```

For a motive `P`, the `Branch` arm takes the frame `f` and one record of hypotheses. Its type has fields `left : P (f.left.child)` and `right : P (f.right.child)`. The `tag` contributes no child. Each inner record contributes just one, so `ih.left` is already the hypothesis about `f.left.child`. Using the innermost key for both hypotheses would lose which subtree each describes. A checker can enumerate the two independent fields in either order and still build the same record by key.

For example, take a constant `Nat` motive, give `End` the score 1, and compute `2 × ih.left + ih.right` at a branch. A branch over two leaves scores 3. Placing that branch on the left of a new root and a leaf on the right gives 7. Placing it on the right gives 5. The calculation depends on which child each key selects.

Applications and projections can also alternate. For a field `g : Nat -> &{ take : Bool -> D; }` of a family `D`, the hypothesis takes `i : Nat` and `b : Bool` and yields `P (((g i).take) b)`. Construct it by applying `g` to `i`, projecting `take`, and applying the result to `b`. The single recursive component in the record introduces no record wrapper around that hypothesis.

The [checked field-shape algorithm](../../examples/PositiveFields.agda) takes resolved fields after type checking and normalization. For each shape it either proves the occurrence rule above or refutes it. For every admitted shape it proves that the generated hypotheses reach exactly the prescribed paths through applications and projections. It also checks the `PairTree` branch for an arbitrary motive, computes both example scores, and verifies the order of operations in the alternating example. Field types, key distinctness, uniform arguments, and universe levels are premises supplied by the declaration checker.

### Why a constructor step preserves its motive

Fix checked parameters, motive, and branches. Suppose constructor *C* at fields *v* returns `D params j`. The principal elimination on `C v` has type `P j (C v)`, with parameters implicit here. The field telescope supplies the first arguments to the branch. For a direct child `w : D params i`, the same elimination at *i* already has type `P i w` by its typing rule. No reduction of the child is needed to check this argument. For a function field the lambda rule types the child result under its argument binder. For a record field, projection types each child at its own dependent indices. When several hypotheses are packaged, record introduction checks each under its corresponding key.

Applying the branch to these fields and hypotheses [substitutes them into its declared result](kernel.md#substitution-in-a-dependent-context). That result is exactly `P j (C v)`, up to conversion. Strict positivity and the permitted child shapes govern which eliminations the computation equation can generate. Checking that both sides have the same type is one part of the argument for a recursor. Termination also requires the structural recursion argument.

For `Vec.Cons A n x xs`, the child call has type `P n xs`. The branch applied to `n`, `x`, `xs`, and that call has type `P (S n) (Vec.Cons A n x xs)`. A branch returning the child result directly would fail for a general motive. The [vector fixture](../../examples/DependentReductions.agda) checks this equation with the motive and both branches left as parameters.

## Comparing separately declared families

For two already checked, singly recursive structural family declarations, compare their definitions under a correspondence for the two recursive binders. This compares the finite declarations without repeatedly unfolding a reference to the family currently being compared.

1. Compare the parameter and index telescopes in order, bringing corresponding binders into scope. Their roles, types, and declared result universes must agree. Require the same set of constructor keys.
2. For each matching key, compare the constructor fields in telescope order and the result indices by conversion. Treat each self binder as a fresh variable that matches only its counterpart. Compare arguments to the paired heads as usual. External family references still refer to their own checked declarations.
3. The [recursive children](#generating-the-branch-hypotheses) must correspond in each field. Compare direct children at their indices, function-selected children under corresponding binders, and record children along the same field keys. This preserves the type and order of every induction hypothesis. For applications of agreeing families, compare the supplied arguments as well.

For example, two units can separately declare the book's `Vec` with different local binder names and opposite ordering of `Nil` and `Cons`. Both `Cons` results contain the matched family head applied to `A` and `S k`, so they agree. Changing one result index to `k` fails the comparison against `S k` for a fresh `k`. Likewise, a match between the two declarations does not equate `Vec Nat 0` with `Vec Nat 1`. Recursors select branches by the matching constructor keys. A [local unique symbol](type-system.md#identity-of-a-local-symbol) used as a key retains its site identity during this comparison.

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

Use the same family construction for a nominal record, with one constructor taking the underlying structural record as its payload. To check a record literal against the nominal type, check its fields against the underlying record type and then apply the wrapper constructor. To project a field, eliminate the wrapper to obtain the payload and apply the ordinary record projection. For a dependent field, earlier field projections in its result type use the same expansion. The checked interface exposes these introduction and projection rules to consumers.

For two nominal record types `UserId` and `OrderId` both declaring `value : Nat`, a variable `u : UserId` cannot be returned directly as an `OrderId`. A function with result annotation `OrderId` can explicitly return `&{ value = u.value; }`. It constructs a new value at the required type. With `Alias = UserId;`, the same variable can be returned directly as an `Alias`. These judgments depend only on core conversion and elaboration of the literal. An equality dictionary can choose how to compare ID values without changing these judgments.

A public nominal record with a public initializer still allows its callers to construct values. An ownership interface that grants authority additionally needs checked construction and usage restrictions. Foreign layout remains an explicit [ABI choice](../ffi.md#foreign-record-layout).

### Destructuring at a fixed brand

For a nominal record with underlying record type `R`, let `payload u` abbreviate elimination on `u` at its checked family and brand. The motive returns `R` and the sole branch returns its payload argument. On a wrapped record `r`, this reduces to `r`. For an unknown `u`, `payload u` still has type `R`. A field projection elaborates to `(get (payload u) k)`. A wildcard binds its right-hand side once and expands to these same field projections. Dependent fields use projections from that same payload. For fields `A : U 0` and `x : A`, the extracted `x` has type `(get (payload u) A)`.

Two packages can have the same brand and still store different types. Take independent parameters `u` and `v` of the same nominal type with fields `Carrier`, `item`, `Family`, and `payload`. Reading `u.payload` gives `u.Family u.item`. Returning that value at `v.Family v.item` would require evidence relating the two field types. The [Agda fixture](../../examples/DependentReductions.agda) wraps a dependent package in a one-constructor family with a natural-number key. Its projection reduces to the original payload for every key. Asking for the other package’s result type fails, as does returning a wrapper at key 0 where key 1 is required. [Underlying package](kernel-records.md#why-literal-projection-preserves-types)

For `Box Nat`, the match `^ b { Wrap(x) => x; }` elaborates to the ordinary family eliminator with parameters `[brand, Nat]`, no indices, constant motive `Nat`, and branch `λ x. x`. It reduces to `7` on `Box.Wrap Nat 7`. The source pattern contributes only the stored constructor fields. The brand is already fixed when the kernel checks the scrutinee. Neither form of elimination adds a conversion between two differently branded types. [Surface examples](syntax.md#destructuring-nominal-values)

## Unit

The first profile supplies an ordinary inductive type `Unit : (U 0)` with one nullary constructor, `unit : Unit`. The checked standard bindings are `.std.core.Unit` and `.std.core.unit`. The abstract core value is `(ctor Unit unit)`, where `Unit` identifies that family and the second `unit` is its constructor key.

A block or compile unit with no final expression elaborates to this constructor after its local definitions. The elaborator uses the profile's checked declarations even when no prelude has been opened. An empty block therefore has type `Unit`. In `{ unit = 7; {} }` the local name denotes a number, and the empty inner block still returns the standard constructor. A discarded effect description followed by the implicit unit result performs no effect.

For `P : Unit -> (U ℓ)` and a branch `b : P unit`, `(elim Unit ℓ [] P {unit ↦ b} [] v)` has type `P v`. It reduces to `b` on the constructor. An unknown `v : Unit` stays neutral. Uniqueness can be proved by elimination with motive `λ v. Eq Unit v unit` and branch `Refl`. It supplies no extra conversion rule for bound variables.

## A match that computes its result type

For the [source definitions of `Pick` and `choose`](type-system.md#checking-a-match-result), take `Bool : (U 0)` with nullary constructors `True` and `False`. Neither constructor supplies fields or induction hypotheses. Written with the core eliminator, the definitions have the following bodies.

```text
Pick b   = elim Bool 1 [] (λ _. U 0) {True ↦ Nat, False ↦ Bool} [] b
choose b = elim Bool 0 [] Pick       {True ↦ 7,   False ↦ False} [] b
```

In the first line the motive returns `U 0`, which itself belongs to `U 1`. The branch expressions `Nat` and `Bool` each inhabit `U 0`. In the second line `Pick` returns a small type. At `False` that type reduces to `Bool`, so the `False` constructor checks there. At `True` it reduces to `Nat`, and `choose True` returns 7. With a bound variable `b`, the checked result type stays `Pick b`; neither branch is chosen by type inference.

## Natural numbers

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

One test binds three and doubles it by recursion, obtaining six. Another recurses three times to build a *function* that adds three, then applies it to two and obtains five. A predecessor test returns two for three and proves that returning three would contradict the evaluation rules. This proof establishes termination and determinism for the stated evaluation strategy. Checking conversion under dependent binders and proving termination for every kernel reduction sequence remain separate obligations.

## Vectors

Fix `A : (U 0)`. For `n : Nat` and `xs : Vec A n`, let `P n xs : (U ℓ)`. Each key determines a branch type.

| Key | Branch type |
| --- | --- |
| `Nil` | `P 0 Nil` |
| `Cons` | For `k : Nat`, `a : A`, `tail : Vec A k`, and `ih : P k tail`, return `P (S k) (Cons k a tail)`. |

With these branches, write `V n xs` for the eliminator. Its type is `P n xs`.

```text
V 0 Nil                    → nilBranch
V (S k) (Cons k a tail)    → consBranch k a tail (V k tail)
```

For a right fold with `seed : B` and `step : A -> B -> B`, take the constant motive `P n xs = B`, the empty branch `seed`, and the cons branch `λ k a tail ih. step a ih`. On a two-element vector containing `a` then `b`, the result reduces to `step a (step b seed)`.

**The head of a nonempty vector.** Define `HeadResult : Nat -> (U 0)` by natural-number elimination, with `HeadResult 0 = Unit` and `HeadResult (S k) = A`. The motive of this Nat elimination returns `(U 0)`, whose own type is `(U 1)`. Now instantiate vector elimination as follows, with `unit : Unit`.

```text
params    = [A]
P         = λ n xs. HeadResult n
branches  = { Nil ↦ unit, Cons ↦ λ k a tail ih. a }
indices   = [S n]
scrutinee = xs : Vec A (S n)
```

The `Nil` branch checks at `Unit`, and the `Cons` branch checks at `A`. The resulting type reduces to `A` at the supplied index `S n`. This derives the single-arm source example without a primitive cast or an unchecked assertion that the missing arm is impossible. A scrutinee of type `Vec A (double n)` with unknown `n` does not give the same reduction. [Surface coverage](type-system.md#coverage-for-indexed-matches)

### Looking up an element at a finite index

In the [bounded vector lookup](../collections.md#indexing-a-vector-with-a-bounded-natural), take the vector motive `P n xs = Fin n -> A`. The `Nil` branch must supply `Fin 0 -> A`. Eliminate the index with a motive giving `A` at bound zero and `Unit` at every successor bound. Both `Fin` constructors give a successor bound, so both kernel branches return `unit`. At bound zero the result type reduces to `A`.

In the `Cons` branch, let `k` be the tail length, `x : A` the head, and `rest : Fin k -> A` the recursive result on the tail. To select between them at `i : Fin (S k)`, define the following family on bounds.

```text
Choice 0     = Unit
Choice (S j) = A -> (Fin j -> A) -> A
```

Eliminate `i` with motive `λ n i. Choice n`. The `First` branch at `j` returns `λ head tailLookup. head`. The `Next` branch at `j` with `prev : Fin j` returns `λ head tailLookup. tailLookup prev`. It can ignore the recursive hypothesis for `prev`. Both branches check at `Choice (S j)`. At the caller’s bound `S k`, apply the result to `x` and `rest`. The two type-valued case analyses on bounds use Nat elimination at level 1 for `A : U 0`.

A constant motive returning `A` loses the connection between the two bounds. In its `Next` branch the field `prev : Fin j` cannot be passed to the outer `rest : Fin k -> A`. The `Choice` motive supplies that branch with a function whose domain is `Fin j`.

The [checked equations](../../examples/VectorLookup.agda) give `x` at `First k` and `rest prev` at `Next k prev`, with arbitrary `x`, `tail`, and `prev`. They also check lookup on a two-element vector using the result of signed low-bit extraction.

### Returning a tail at a refined index

The following source function uses both disjointness of constructors and injectivity of successor. Its result mentions the caller's `n`.

```sigmal
tailOf = \ (A : $ { 0 }) (n : Nat) (xs : Vec A (S n)) -> Vec A n = ^ xs {
    Cons(k, a, tail) => tail;
};
```

Fix `A` and `n`. Use the vector recursor at the motive `Q i ys = Eq Nat i (S n) -> Vec A n`. It returns a function asking for evidence of the index at which the source match is performed. The two core branches account for both constructors.

- In the `Nil` branch, assume `e : Eq Nat 0 (S n)`. Define `Z : Nat -> U 0` by Nat elimination with `Z 0 = Unit` and `Z (S j) = Empty`. Transport `unit : Z 0` along `e` to obtain a value of `Z (S n)`, which reduces to `Empty`. Empty elimination then supplies `Vec A n` under that assumption. This branch needs no source arm or inhabitant of `Empty` in the caller's context.
- In the `Cons` branch, take the fields `k, a, tail`, the unused recursive hypothesis, and `e : Eq Nat (S k) (S n)`. Define `pred 0 = 0` and `pred (S j) = j` by Nat elimination. Congruence of `pred` along `e` gives `p : Eq Nat k n`. Congruence itself is equality elimination, with reflexivity in its sole branch. Transport `tail : Vec A k` along `p` in the family `λ j. Vec A j` to obtain `Vec A n`.

Finally, apply the recursor result at `xs` to `Eq.Refl Nat (S n)`. On `Vec.Cons A n a tail`, both congruence and transport reduce on reflexivity, leaving the original tail. Every step uses the [ordinary equality and empty eliminators](#equality-and-empty-elimination). If the input were `Vec A (double n)` for unknown `n`, assuming the empty case would give `Eq Nat 0 (double n)`. The expression `Z (double n)` can stay stuck. This derivation supplies no contradiction for omitting that arm.

The same disjointness argument works for different constructor keys of a fixed ordinary inductive carrier. Define a type-valued discriminator by case analysis, returning `Unit` at one key and `Empty` at the conflicting key. Transport along the claimed equality. For a dependent index or a comparison under another constructor, each use of injectivity or transport still needs a term at the required type. A coverage verdict or a Boolean comparison does not fill that obligation.

### Finding a contradiction in natural-number indices

The search starts with a checked homogeneous equality `e : Eq Nat left right` in the branch’s motive. For a record of indices with an independent `Nat` field, congruence of its projection supplies that equality. A dependent field can instead give an equality with a transport still present in one endpoint. In that case the frontend must first justify a comparison at `Nat`, as the `count` function does in the [two-index example](#eliminating-at-two-dependent-indices). An implementation can then look for a constructor mismatch under a finite sequence of successors.

| Exposed indices | Evidence the frontend can construct |
| --- | --- |
| `S x` and `S y` | Congruence of `pred` maps the current equality to `Eq Nat x y`. Continue on `x` and `y`. |
| `0` and `S y` | Transport `unit` along the current equality in the zero/successor discriminator above. The result has type `Empty`. |
| `S x` and `0` | Reverse the equality by equality elimination, then use the same discriminator. |
| Two zeros, or either index still neutral | This search supplies no contradiction. |

For example, an arm at index two facing a required index `S (S (S n))` can apply congruence twice. It obtains `Eq Nat 0 (S n)` and then `Empty`, even when `n` is unknown. In contrast, comparing `S n` with `S 0` leaves `Eq Nat n 0`. The substitution `n = 0` makes that equality reflexive. Treating a stuck comparison as a mismatch would drop a reachable arm.

The [checked search and replay example](../../examples/NaturalCoverage.agda) represents each unreduced subexpression by a variable. A successful search records where the two constructor keys differ and how many successors surround them. Replay constructs a function from the assumed equality to `Empty` for **every** valuation of those variables. The kernel checks the resulting branch. If the search stops, an explicit arm can use a separate proof.

### When a constructor repeats an index

In this family, both arguments are indices. The `Same` constructor uses the same natural number in both positions.

```sigmal
Reading2 = \ (i : Nat) (j : Nat) -> $ { 0 } = #{
    Same : \ (k : Nat) -> Reading2 k k;
    Stored : \ (i : Nat) (j : Nat) (v : Nat) -> Reading2 i j;
};
```

Consider a reader for `w : Reading2 0 (S m)`. Comparing the first index of `Same k` with zero in isolation allows `k = 0`. Comparing its second index with `S m` in isolation allows `k = S m`. A single constructor occurrence must satisfy both equations with the same `k`. The following kernel motive keeps the two pieces of evidence in scope together.

```text
P i j w = Eq Nat i 0 -> Eq Nat j (S m) -> Nat
result  = (elim Reading2 0 [] P {Same ↦ same, Stored ↦ stored} [0, S m] w)
              (Eq.Refl Nat 0) (Eq.Refl Nat (S m))
```

In `same k p q`, reverse `p : Eq Nat k 0` and compose it with `q : Eq Nat k (S m)`. The result has type `Eq Nat 0 (S m)`. Transport in the zero/successor discriminator gives `Empty`, which eliminates at `Nat`. In `stored i j v p q`, return `v`. At `Reading2.Stored 0 (S m) 42`, the reader reduces to 42. The motive `P` returns types at level zero. Defining the discriminator by natural-number elimination uses the motive `λ _. U 0` at level one. Both index types are the fixed type `Nat`. If one index determines the next index’s type, the [dependent-index motive](#carrying-equality-through-dependent-indices) accounts for transport first.

The [checked fixture](../../examples/NaturalCoverage.agda) constructs this reader for any pair of indices for which the successor search supplies a clash. The branch map contains both constructors. This derivation justifies an omitted source arm when the elaborator builds the proof. For a reader at `Reading2 n n`, `Same n` is reachable. Changing the constructor to return indices `k, S k` also makes it reachable at `0, 1`. At `0, 1` the two equalities now start at different terms, `k` and `S k`, so the composition used for `Same` is unavailable.

### When a number would equal its own successor

The constructor comparison stops on `n` and `S n` while `n` is unknown. A programmer can prove `noNext : (n : Nat) -> Eq Nat n (S n) -> Empty` by induction on `n`. The motive is `λ n. Eq Nat n (S n) -> Empty`.

- At zero, an argument `e : Eq Nat 0 (S 0)` lets us transport `unit` in the family that gives `Unit` at zero and `Empty` at a successor. Defining this family by Nat elimination uses the constant motive `λ _. U 0` at level 1, since `U 0 : U 1`. The transported value has type `Empty`.
- At `S k`, the argument has type `Eq Nat (S k) (S (S k))`. Applying congruence of `pred` to it gives `Eq Nat k (S k)`, exactly the argument the induction hypothesis needs.

A constructor can carry the equality as a field. Assume `Nat`, its successor `S`, `Eq`, and the proof `noNext` above are in scope.

```sigmal
Reading = \ (n : Nat) (m : Nat) -> $ { 0 } = #{
    Payload : Nat -> Reading n m;
    Step : Eq Nat n (S m) -> Reading n m;
};
readSame = \ (n : Nat) (w : Reading n n) -> Nat = ^ w {
    Payload(x) => x;
    Step(e) => ^ (noNext n e) {};
};
```

Both `n` and `m` are uniform parameters of `Reading`. Matching on `w` alone cannot exclude `Step` by its result indices. Inside that arm, `noNext n e` has type `Empty`. The inner match therefore has no arms and checks at the expected type `Nat`.

For every `w : Reading n n`, rebuilding `Reading.Payload n n (readSame n w)` gives a value provably equal to `w`. In the `Payload` arm the equality holds by reflexivity. In the `Step` arm the same contradiction supplies the equality proof. [Checked fixture](../../examples/NaturalCoverage.agda)

Keeping the parameters independent changes what can be proved. For any `m`, `Reading.Step (S m) m (Eq.Refl Nat (S m))` is a value of `Reading (S m) m`. A generic reader for `Reading n m` cannot apply `noNext n` to its field `e : Eq Nat n (S m)`. [Empty elimination](#equality-and-empty-elimination)

### An accumulator with a dependent type

Consider reversing a vector onto an existing vector. Fix `A : U 0` and write `revInto n xs m acc` for reversing `xs : Vec A n` onto `acc : Vec A m`. Define its output length `advance n m` by Nat elimination on `n` with result type `Nat -> Nat`. The zero branch returns `λ m. m` and the successor branch returns `λ k ih m. ih (S m)`. Thus `advance (S k) m` reduces to `advance k (S m)` even when both lengths are variables.

```text
P n xs   = (m : Nat) -> Vec A m -> Vec A (advance n m)
nil      = λ m acc. acc
cons     = λ k x tail ih m acc. ih (S m) (Vec.Cons A m x acc)
revInto  = λ n xs. elim Vec 0 [A] P {Nil ↦ nil, Cons ↦ cons} [n] xs
```

In the cons branch, `ih` accepts any length and an accumulator of that length. Prepending `x` gives it a vector of length `S m`. The result has length `advance k (S m)`, which converts to the required `advance (S k) m` by the defining equation. For input elements `a` then `b`, reduction yields `Vec.Cons A (S m) b (Vec.Cons A m a acc)`. This holds for an unknown original accumulator. The input tail supplies the recursive hypothesis while the accumulator grows. [Source rule for function-valued results](type-system.md#a-recursive-call-with-a-changing-accumulator)

## Eliminating at two dependent indices

In the [`Entry` example](type-system.md#when-one-index-determines-the-type-of-the-next), the checked family has no parameters and indices `[b : Bool, i : Pick b]`. Fix the caller's `n : Nat`. Let `I` be the record type with fields `b : Bool` and `i : Pick b`, and write `pack b i` for its record literal. The match in `readMore` elaborates to an elimination followed by an application.

```text
target  = pack True (S n)
P b i x = Eq I (pack b i) target -> Vec Nat n
result  = (elim Entry 0 [] P {Flag ↦ flag, Zero ↦ zero, More ↦ more}
                [True, S n] t) (Eq.Refl I target)
```

Define `count : I -> Nat` by cases on the tag. At `True` it returns the natural-number index, and at `False` it returns zero for either Boolean index. This is Bool elimination with motive `λ b. Pick b -> Nat`, applied to the second field. Each branch below receives the equality `e` required by `P`.

| Branch | Checked result |
| --- | --- |
| `flag v e` | Congruence of the tag projection yields `Eq Bool False True`. Transport `unit` along this proof in the family that gives `Unit` at `False` and `Empty` at `True`. Eliminate the resulting `Empty` at `Vec Nat n`. |
| `zero e` | Congruence of `count` yields `Eq Nat 0 (S n)`. The [zero/successor discriminator](#returning-a-tail-at-a-refined-index) gives `Empty`, which eliminates at the same result type. |
| `more k xs e` | Congruence of `λ p. pred (count p)` yields `Eq Nat k n`. Transport `xs : Vec Nat k` along that proof in `λ j. Vec Nat j`. The vector field belongs to another family and contributes no recursive hypothesis. |

For a variable `t`, the result has type `Vec Nat n`. For `t = Entry.More n xs`, the recursor selects `more` and passes it the constructor fields. Its equality argument is reflexivity, so congruence and transport reduce and the result is `xs`. All three branches are present in checked core.

### Carrying equality through dependent indices

The same construction handles a result type that mentions the scrutinee. Let `D p = Entry p.b p.i`. For `target = pack b₀ i₀` and a result family `M : D target -> U ℓ`, use the following motive.

```text
P b i x = (e : Eq I (pack b i) target) -> M (transport D e x)
```

At a constructor, instantiate `b` and `i` with its result indices and `x` with the constructor applied to its fields. The branch receives `e` as an argument to its result function. For an omitted arm, derive `Empty` from the assumptions in that branch and eliminate it at the required result type. For a reachable arm, check its body with any needed transports. After applying the family recursor at the caller's indices and scrutinee `t`, apply its result to `Eq.Refl I target`. Transport reduces on reflexivity, so the checked result has type `M t`. Both endpoints at this last step are the same explicitly constructed record. For any index telescope that packs into `I : U 0`, build the record literal in dependency order and keep the family's uniform parameters fixed in `D`.

For example, if `e : Eq I p q`, congruence of the first projection gives `h : Eq Bool p.b q.b`. To compare the second projections, first transport `p.i` along `h` in `Pick`. The resulting equality has type `Eq (Pick q.b) (transport Pick h p.i) q.i`. Equality elimination on `e` proves it, with reflexivity in its sole branch. This proof works even when `p.b` and `q.b` do not reduce. It describes the evidence a branch can use. A checker that cannot construct a contradiction still needs a branch for the constructor. [Equality and transport](#equality-and-empty-elimination)

At a fixed higher finite level `u`, use the same one-constructor equality declaration with `A : U u` and result in `U u`. Write `Eqᵤ` for this declaration in core notation. A pack `I` with fields `A : U 0` and `x : A` lives in `U 1`, so `Eq₁ I p q` checks. The book's level-zero `Eq` cannot take this `I` as its carrier. If `M` returns a type in `U ℓ`, the product from `e : Eqᵤ I p target` to that result has level `max(u, ℓ)`. Use that level for the family recursor and apply its result to reflexivity as before. [Exact finite levels](universes.md#crossing-finite-universe-levels)

## Equality and empty elimination

Fix `A : (U 0)` and `x : A` in the book's equality family. Its index is `y : A`. The motive takes `y` and `p : Eq A x y` to a type `P y p`. The sole branch has type `P x Refl`. Given `p : Eq A x y`, the eliminator returns `P y p`, reducing to that branch when applied at `x, Refl`.

For transport along `p`, take `B : A -> (U ℓ)` and `b : B x`. The core elimination is `(elim Eq ℓ [A, x] (λ y p. B y) {Refl ↦ b} [y] p)`. Its type is `B y`, and transporting along `Refl` returns `b`. A proposed `Refl : Eq Nat 0 1` fails checking at the index, before elimination.

For a checked family `Empty : (U 0)` with no parameters, indices, or constructors, `(elim Empty ℓ [] P {} [] e)` has type `P e` under `e : Empty`. The empty branch map is complete. This term still requires an argument `e` to produce a result.

### Matching an equality with both endpoints fixed

A caller can have evidence `p : Eq A x x`. To eliminate it, the kernel still checks a motive at every endpoint `y : A` and every `q : Eq A x y`. For example, this function uses a constant motive and can apply the eliminator at `x, p`.

```sigmal
observe = \ (A : $ { 0 }) (x : A) (p : Eq A x x) -> Nat =
    ^ p : (\ (y : A) (q : Eq A x y) -> $ { 0 } = Nat) {
        Refl => 7;
    };
```

At reflexivity the match reduces to 7. At a variable `p` the recursor can stay neutral. Knowing that the endpoints coincide supplies neither a constructor for an unknown witness nor a reduction step on it.

Now suppose the claimed result is `Eq (Eq A x x) p (Eq.Refl A x)`, with `A`, `x`, and `p` all abstract. Trying the motive `λ y q. Eq (Eq A x y) q (Eq.Refl A x)` fails. Its last argument has type `Eq A x x`, but the motive requires `Eq A x y` for an arbitrary `y`. Checking only the reflexivity branch would miss this error and admit an instance of axiom K for every carrier. An elaborator must supply a well-typed motive and branches for the ordinary equality eliminator. A branch that happens to check after setting `p = Refl` is insufficient.

There is a related claim that the same eliminator proves directly. Fix `x : A` and form the record type `&{ y : A; path : Eq A x y; }`. The record containing `y, q` equals the record containing `x, Refl` by equality elimination on `q`. Both records have the same type for every `y`. This proof compares the endpoint together with its path. Projecting the path field from that equality requires accounting for the change of endpoint.

For `Nat`, a library can prove that any two witnesses of `Eq Nat m n` are propositionally equal. Define `Code m n` by recursion on the numbers, eliminating into `$ { 0 }` with the recursor’s result level at one. Two zeros give `Unit`, a zero and a successor give `Empty`, and two successors use the code for their predecessors. Induction on `m` gives a code at `m, m`, starting with `unit` at zero. Transporting it along an equality gives a code at `m, n`, and recursion on the numbers decodes each such code to an equality. Equality elimination and induction on `m` show that decoding an encoded witness gives back that witness propositionally. Since any two elements of `Code m n` are equal, so are the two original witnesses. This theorem can supply an explicit transport. Kernel conversion still treats an open witness as a variable. [Checked proof](../../examples/NaturalCoverage.agda) · [The Univalent Foundations Program, §2.13](https://homotopytypetheory.org/wp-content/uploads/2013/03/hott-online-611-ga1a258c.pdf#page=106)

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
