# Eliminating indexed families

A caller can know that a vector is nonempty from its length, even when the vector itself is a variable. To take its head, the kernel needs a motive that gives a type at every length and a branch for each constructor. For a tail, the caller also needs the result at a particular length. These derivations show how the recursor and equality proofs supply both guarantees. The notation for `elim`, its parameters, and its indices comes from the [core forms](kernel-inductives.md#core-forms).

## Vectors

Fix `A : (U 0)`. For `n : Nat` and `xs : Vec A n`, let `P n xs : (U ℓ)`. Each key determines a branch type.

| Key | Branch type |
| --- | --- |
| `Nil` | `P 0 Nil` |
| `Cons` | For `k : Nat`, `a : A`, `tail : Vec A k`, and `ih : P k tail`, return `P (S k) (Cons k a tail)`. |

With these branches, write `V n xs` for the eliminator. Its type is `P n xs`. The field type `Vec A k` supplies `k` to the recursive call. Only the branch conclusion uses `S k`. The same [index rule](kernel-inductives.md#which-indices-reach-the-hypothesis) applies when a callback selects the child.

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

### Proving a property of one byte

The [C string reconstruction proof](../../examples/c-string-proof.sigmal) needs a result that depends on the position itself. For `b : Fin (Nat.S k)`, let `F` assign a type to each position. Given a proof of `F (Fin.First k)` and a function taking any `i : Fin k` to a proof of `F (Fin.Next k i)`, the caller can obtain a proof of `F b`.

```sigmal
{{#include ../../examples/c-string-proof.sigmal:54:66}}
```

The motive `Cases` covers every bound. At zero, no constructor needs a branch, so the definition can choose `$ { 0 }` as a type in `$ { 1 }`. At a positive bound, `cases` selects the appropriate proof. The caller fixes the bound at 256 and takes `F b` to mean that a successful scan of the list starting with byte `b` preserves all its bytes.

```sigmal
{{#include ../../examples/c-string-proof.sigmal:67:74}}
```

For zero, the scan returns an empty string and the untouched tail. Encoding that string puts the zero back. For a nonzero byte, `extend` uses the induction hypothesis for the tail and prepends the same byte to each side of the equality. [Running the decoder](../running-compiler.md#reading-a-terminated-c-string)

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

### Inspecting a constructor inside an index

Consider [a stack indexed by its shape](../running-compiler.md#a-stack-whose-type-records-each-element). The input to `popByte` has index `Shape.Byte s`. A case expression on shapes can return `Unit` for `Shape.Byte` and the empty type for `Shape.Empty` and `Shape.Word`. Transporting `unit` along the index equality rules out the two constructors that would produce those shapes.

In the `PushByte` branch we have `e : Eq Shape (Shape.Byte s) (Shape.Byte t)`. Define a total function on shapes that returns `u` on `Shape.Byte u` and `s` otherwise. Applied to the two endpoints, it gives `s` and `t`. Transport with this function lets the branch use the tail at the requested shape. The fallback makes the function total and disappears at both endpoints.

For a constructor with several fields, the compiler groups the fields it can inspect into a dependent record. Other arms return the corresponding fields of the requested constructor. A vector’s tail keeps the length supplied by its first field, so the checker can inspect another constructor inside that tail.

The record needs a well-typed fallback at every index. Suppose `Tag n` stores a proof of `Eq Nat n n` and a separate natural number. The caller’s proof at zero cannot serve as the fallback proof for an arbitrary `n`. The prototype leaves out that field and any fields that depend on it. It can still compare the independent numbers.

If a Boolean field determines the type of another field, the checker [eliminates the tag](#eliminating-at-two-dependent-indices) before testing the payload. For example, it can distinguish `1` from `2` in a branch where the payload type reduces to `Nat`. Two paths to a [repeated index](#when-a-constructor-repeats-an-index) can select a payload type through different projections of the tag. Each case expression inspects its own tag. Both use the same result type and fallback. The resulting observations must agree by conversion on the constructor side of the equation.

### Comparing indices through a record field

A nominal record has one constructor. To tell two values of that type apart, the checker can examine the constructor’s payload. In this example `Blank` requires an empty byte string and `Nul` requires a string containing one zero.

```sigmal
{{#include ../../examples/byte-tag.sigmal}}
```

Suppose `Blank` could produce the input to `get`. The branch would have an equality between `b"\0"` and `b""`. Matching `Wrap` and projecting `octets` would give an equality between a `Cons` and a `Nil` in the same list family. A case expression that distinguishes these two constructors gives the contradiction. The compiler checks this proof before it accepts the missing arm. If `Blank` instead requires `b"\x00"`, both arms are possible.

The projection uses the field key on each side. When a field type refers to earlier fields, the checker computes its type along each path. The observations must agree in type or the checker needs a separate justification for comparing them, such as [eliminating a Boolean tag](#eliminating-at-two-dependent-indices). [Byte string expansion](kernel-literals.md#replaying-text-and-byte-strings)

### Transporting the remaining fields together

The reference compiler uses the same eliminators with the equality oriented from the requested index to the constructor index. For `tailOf`, its motive is `Q i ys = Eq Nat (S n) i -> Vec A n`. In the `Nil` branch the discriminator now returns `Unit` at a successor and `Empty` at zero.

In the `Cons` branch, the compiler checks the source body at `k = n`. It abstracts over all the fields after `k`, giving a function that takes `a : A` and `tail : Vec A n` and returns `tail`. To use that function with the actual constructor fields, it transports the function along `e : Eq Nat (S n) (S k)` in the following family.

```text
F i = (a : A) -> (tail : Vec A (pred i)) -> Vec A n
```

At `S n`, the function has exactly the type just checked. At `S k`, it accepts the actual tail of length `k`. Keeping the fields together also preserves dependencies between later fields. Applying the complete match to reflexivity makes the transport reduce when the constructor is known. The [lookup proofs](../../examples/vector-lookup-proof.sigmal) exercise this reduction. The `sameTail` proof compares a match with a standalone constructor binding while the vector is still unknown.

The prototype uses this field substitution for a common result type. With an explicit motive it checks each supplied arm at the constructor’s own index. In both cases it must construct a contradiction for every omitted arm.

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
{{#include ../../examples/repeated-index.sigmal:4:7}}
```

Consider a reader for `w : Reading2 0 (S m)`. Comparing the first index of `Same k` with zero in isolation allows `k = 0`. Comparing its second index with `S m` in isolation allows `k = S m`. A single constructor occurrence must satisfy both equations with the same `k`. The following kernel motive keeps the two pieces of evidence in scope together.

```text
P i j w = Eq Nat i 0 -> Eq Nat j (S m) -> Nat
result  = (elim Reading2 0 [] P {Same ↦ same, Stored ↦ stored} [0, S m] w)
              (Eq.Refl Nat 0) (Eq.Refl Nat (S m))
```

In `same k p q`, reverse `p : Eq Nat k 0` and compose it with `q : Eq Nat k (S m)`. The result has type `Eq Nat 0 (S m)`. Transport in the zero/successor discriminator gives `Empty`, which eliminates at `Nat`. In `stored i j v p q`, return `v`. At `Reading2.Stored 0 (S m) 42`, the reader reduces to 42. The motive `P` returns types at level zero. Defining the discriminator by natural-number elimination uses the motive `λ _. U 0` at level one. Both index types are the fixed type `Nat`. If one index determines the next index’s type, the [dependent-index motive](#carrying-equality-through-dependent-indices) accounts for transport first.

The [checked fixture](../../examples/NaturalCoverage.agda) constructs this reader for any pair of indices for which the successor search supplies a clash. The branch map contains both constructors. This derivation justifies an omitted source arm when the elaborator builds the proof. For a reader at `Reading2 n n`, `Same n` is reachable. Changing the constructor to return indices `k, S k` also makes it reachable at `0, 1`. At `0, 1` the two equalities now start at different terms, `k` and `S k`, so the composition used for `Same` is unavailable.

The [reference compiler](../running-compiler.md#checking-several-indices-together) uses one equality on the pair of indices. Call the projections `first` and `second`, and define `Z 0 = Unit` and `Z (S _) = Empty`. In the `Same` branch the proof runs from `(0, S m)` to `(k, k)`. Transporting `unit` in the family `λ p. Z p.first` gives a value of `Z k`. Transporting the identity on `Empty` in `λ p. Z p.second -> Empty` gives a function from `Z k` to `Empty`. Apply the function to the value. Neither step needs to know which constructor produced `k`.

For [two distinct positive numerals](../running-compiler.md#proving-a-lower-bound-from-an-open-expression), let `h` be the larger one. First apply `distance h` to each projection. This function starts at `h` and takes one predecessor per successor of its argument, stopping at zero. The [distance proof](../../examples/ScalarDistance.agda) shows that the larger number gives zero and the smaller gives a successor. At `Same k` the projections both give `distance h k`. The same transport therefore suffices, with the roles of the projections exchanged if the larger number comes second. Equal numerals give no contradiction.

The same argument works when the repeated expression is still waiting for a tag. Suppose `Dup b i` has result `F b i i`, with both positions of type `Pick b` as in [the dependent-index example](type-system.md#when-one-index-determines-the-type-of-the-next). At `F Bool.True 0 1`, observe each position as a natural number, returning zero for a false tag. Both observations at `Dup b i` reduce to the same expression, even with `b` unknown. At the requested indices they give zero and one. If the constructor instead stores two independent fields, the observations need not agree and this proof fails.

### When a number would equal its own successor

Comparing constructor heads alone stops on `n` and `S n` while `n` is unknown. Induction on `n` proves `noNext : (n : Nat) -> Eq Nat n (S n) -> Empty`. The motive is `λ n. Eq Nat n (S n) -> Empty`.

- At zero, an argument `e : Eq Nat 0 (S 0)` lets us transport `unit` in the family that gives `Unit` at zero and `Empty` at a successor. Defining this family by Nat elimination uses the constant motive `λ _. U 0` at level 1, since `U 0 : U 1`. The transported value has type `Empty`.
- At `S k`, the argument has type `Eq Nat (S k) (S (S k))`. Applying congruence of `pred` to it gives `Eq Nat k (S k)`, exactly the argument the induction hypothesis needs.

The [reference compiler](../running-compiler.md#checking-several-indices-together) uses this proof when it compares result indices. For example, `Refl` cannot construct a value of `Eq Nat n (S n)`. The same argument rules out `Same k` at `Reading2 n (S n)`. Let `i` and `j` project the two indices from a pair `p`. The omitted branch receives evidence that the pair `(n, S n)` equals `(k, k)`. Transport `noNext n` along that evidence in the family

```text
P p = Eq Nat (i p) (j p) -> Empty
```

At the constructor pair the result accepts `Eq.Refl Nat k`, giving `Empty`. For a single index, one observation can instead be the constructor’s fixed result index. In either case the checker verifies the proof’s type at the requested indices and checks that the two observations agree at the constructor.

The compiler checks the proof in `compiler/src/check/cases/coverage/later.sigmal`. Its zero case transports `0` from `Nat`. Any inhabited type serves there. The same proof handles a longer chain. Suppose removing common successors leaves `t` on one side and `S (S (S t))` on the other. The compiler supplies `advance x = S (S x)` and checks the induction for `Eq Nat n (S (advance n)) -> Empty`. The induction step works because `advance (S k)` and `S (advance k)` reduce to the same term. The [Agda fixture](../../examples/NaturalCoverage.agda) proves this equation for an arbitrary number of steps and checks that the reader returns the stored value.

The two occurrences of `t` must agree by conversion. This works for `f n` and `S (f n)` even if `f` is unknown. For `f n` and `f (S n)`, a constant `f` makes the indices equal.

### When a tree would contain itself

In the [tree edit example](../../examples/tree-change.sigmal), `grow t` is `fork (fork leaf t) leaf`. A `Same` value at `Change t (grow t)` would equate `t` with that larger tree. We can rule this out even when `t` is unknown.

Follow the left child of the outer fork, then the right child of the inner fork. This reaches `t` after two steps. Counting only left children would miss it. The checker builds a fold that returns two natural numbers. The first starts on the left and the second starts on the right. Each changes direction at the next fork.

| Tree | First count | Second count |
| --- | --- | --- |
| `leaf` | `0` | `0` |
| `fork x y` | `S (second x)` | `S (first y)` |

Now `first (grow t)` reduces to `S (S (first t))`. The [induction on natural numbers](#when-a-number-would-equal-its-own-successor) rules out equality with `first t`. The checker transports the contradiction to the `Same` arm just as it does for a repeated natural index.

The repetition can also be on the caller’s side. Suppose `K t` has result `F t (grow t)`, and we match at `F x x`. The two counts agree at the requested indices, so start with reflexivity. Transport that equality to the constructor’s indices, then apply the induction proof there. In both directions the checker verifies the two endpoints by conversion.

For a longer path the fold can return one count per step. Each count follows the selected recursive field of the selected constructor, adds one to the next count and returns zero on other constructors. The last step uses the first count again. A path that always takes the same field of the same constructor needs only one count. The [Agda fixture](../../examples/NaturalCoverage.agda) proves the count equation for binary trees whenever the path comes back to its starting direction or, more generally, its starting state.

The compiler follows recursive fields in the checked constructor signature, including children inside records. A child can have different indices from its parent. The descendant at the end of the path must have the type of the other endpoint and agree with it by conversion. An arbitrary function `f` can ignore its argument, so `f t` and `f (grow t)` can still coincide. Reaching a child through a function field would require an argument of its domain, which might be empty. The search stops at such a field.

### When a constructor carries the equality as a field

The [complete example](../../examples/no-next.sigmal) defines `noNext` with an empty match. The compiler constructs the induction proof for the missing `Refl` arm.

```sigmal
{{#include ../../examples/no-next.sigmal:1:14}}
```

Both `n` and `m` are uniform parameters of `Reading`. Matching on `w` alone cannot exclude `Step` by its result indices. Inside that arm, `noNext n e` has type `Empty`. The inner match therefore has no arms and checks at the expected type `Nat`.

For every `w : Reading n n`, rebuilding `Reading.Payload n n (readSame n w)` gives a value provably equal to `w`. The explicit motive states this equality for each constructor. In the `Payload` arm it holds by reflexivity. In the `Step` arm the same contradiction supplies the equality proof.

```sigmal
{{#include ../../examples/no-next.sigmal:15:}}
```

Run `target/release/sigmalc check < book/src/examples/no-next.sigmal` to check the proof and evaluate the reader on a payload of `42`. Changing the last `x` in the reflexivity proof to `(S x)` makes that arm fail. [Agda proof](../../examples/NaturalCoverage.agda)

Keeping the parameters independent changes what can be proved. For any `m`, `Reading.Step (S m) m (Eq.Refl Nat (S m))` is a value of `Reading (S m) m`. A generic reader for `Reading n m` cannot apply `noNext n` to its field `e : Eq Nat n (S m)`. [Empty elimination](#equality-and-empty-elimination)

### An accumulator with a dependent type

Consider reversing a vector onto an existing vector. Fix `A : U 0` and write `revInto n xs m acc` for reversing `xs : Vec A n` onto `acc : Vec A m`. Define its output length `advance n m` by Nat elimination on `n` with result type `Nat -> Nat`. The zero branch returns `λ m. m` and the successor branch returns `λ k ih m. ih (S m)`. Thus `advance (S k) m` reduces to `advance k (S m)` even when both lengths are variables.

```text
P n xs   = (m : Nat) -> Vec A m -> Vec A (advance n m)
nil      = λ m acc. acc
cons     = λ k x tail ih m acc. ih (S m) (Vec.Cons A m x acc)
revInto  = λ n xs. elim Vec 0 [A] P {Nil ↦ nil, Cons ↦ cons} [n] xs
```

In the cons branch, `ih` accepts any length and an accumulator of that length. Prepending `x` gives it a vector of length `S m`. The result has length `advance k (S m)`, which converts to the required `advance (S k) m` by the defining equation. For input elements `a` then `b`, reduction yields `Vec.Cons A (S m) b (Vec.Cons A m a acc)`. This holds for an unknown original accumulator. The input tail supplies the recursive hypothesis while the accumulator grows. [Source rule for function-valued results](type-system.md#a-recursive-call-with-a-changing-accumulator) · [Run the reversal and its proof of element order](../running-compiler.md#reversing-a-vector-onto-another-vector)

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

The [Rust implementation](../running-compiler.md#checking-several-indices-together) orients the equality from the requested pair to the constructor’s pair. It uses the same `count` to form the family `λ p. Vec Nat (pred (count p)) -> Vec Nat n`. Transporting the identity on `Vec Nat n` gives a function that accepts the stored vector. The [source proofs](../../examples/indexed-entry-proof.sigmal) check that both the vector and its stored length survive the match unchanged.

The tag can also select a function that computes an index type. Suppose `Cur b : Pick b -> U 0` and the last index has type `Cur b x`. Passing the same `x` into both arms would require it to have type `Nat` in one arm and `Bool` in the other. Instead the compiler uses the following motive for an observation at `Nat`.

```text
P b = (x : Pick b) -> Cur b x -> Nat
```

Each arm binds its own argument at the selected type. After eliminating `b`, the compiler applies the resulting function to the caller’s `x` and the last index. A nested Boolean choice uses the same construction again.

### Carrying equality through dependent indices

The same construction handles a result type that mentions the scrutinee. Let `D p = Entry p.b p.i`. For `target = pack b₀ i₀` and a result family `M : D target -> U ℓ`, use the following motive.

```text
P b i x = (e : Eq I (pack b i) target) -> M (transport D e x)
```

At a constructor, instantiate `b` and `i` with its result indices and `x` with the constructor applied to its fields. The branch receives `e` as an argument to its result function. For an omitted arm, derive `Empty` from the assumptions in that branch and eliminate it at the required result type. For a reachable arm, check its body with any needed transports. After applying the family recursor at the caller's indices and scrutinee `t`, apply its result to `Eq.Refl I target`. Transport reduces on reflexivity, so the checked result has type `M t`. Both endpoints at this last step are the same explicitly constructed record. For any index telescope that packs into `I : U 0`, build the record literal in dependency order and keep the family's uniform parameters fixed in `D`.

For example, if `e : Eq I p q`, congruence of the first projection gives `h : Eq Bool p.b q.b`. To compare the second projections, first transport `p.i` along `h` in `Pick`. The resulting equality has type `Eq (Pick q.b) (transport Pick h p.i) q.i`. Equality elimination on `e` proves it, with reflexivity in its sole branch. This proof works even when `p.b` and `q.b` do not reduce. It describes the evidence a branch can use. A checker that cannot construct a contradiction still needs a branch for the constructor. [Equality and transport](#equality-and-empty-elimination)

At a fixed higher finite level `u`, use the same one-constructor equality declaration with `A : U u` and result in `U u`. Write `Eqᵤ` for this declaration in core notation. A pack `I` with fields `A : U 0` and `x : A` lives in `U 1`, so `Eq₁ I p q` checks. The book's level-zero `Eq` cannot take this `I` as its carrier. If `M` returns a type in `U ℓ`, the product from `e : Eqᵤ I p target` to that result has level `max(u, ℓ)`. Use that level for the family recursor and apply its result to reflexivity as before. For a source example, see [equality at a level stored in a record](kernel-records.md#reading-an-item-at-a-requested-type). [Exact finite levels](universes.md#crossing-finite-universe-levels)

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
