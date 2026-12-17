# Checking closed literals

A resolver can supply a checked term containing a number or a string without supplying its source spelling. The reference meaning of a literal is an ordinary checked value of its carrier type. A compact payload abbreviates that value only if the selected kernel profile specifies how to validate and expand it. The same expansion must work for a checker that has no native implementation of the carrier. [Kernel profiles](index.md#trusted-reduction-rules)

## Replaying a payload

1. Resolve the carrier and the expansion’s dependencies under the producer’s identified profile. A local binding called `Rat` cannot select the rational expansion. A transparent alias of the checked rational type can use it by conversion.
2. When checking a term, validate each literal in it, including a literal bound to an unused local. An unknown abbreviation requires its profile or a separately supplied ordinary term that the consumer can check under the applicable rules. A resolver may still load unrelated units on demand.
3. Check the expansion at the carrier type. If the interface claims another type, check conversion against it in the usual way. The checker may keep a literal compact if its typing, comparisons, and eliminations agree with the expansion, including comparisons between compact and ordinary terms.

Write `compact(k, p)` for the abbreviation identified by carrier entry *k* and payload *p*. After validation, let *v* be the profile’s expansion and *T* the carrier. The checker must establish `⊢ v : T` against the profile and checked dependencies. Inside any well-formed local context the abbreviation then stands for that same closed *v*. An import cannot supply its own expansion rule or use an unrecognized tag as an opaque axiom.

The table describes logical inputs. A profile that permits a compact form must identify the checked declarations that construct the value. File layouts, machine byte order, and the choice of bignum limbs are implementation details. Running out of time or memory can leave a check incomplete. Only a completed check can establish the claimed judgment.

| Carrier | Validation and expansion |
| --- | --- |
| `Nat` | A finite nonnegative integer *n* stands for zero followed by *n* successors. At 4, matching the successor constructor exposes predecessor 3. [Natural-number elimination](kernel-inductives.md#natural-numbers) |
| `Int` | The two cases are *n* and −(*n* + 1), with a natural payload in either case. The negative case with payload zero expands to −1. |
| `Rat` | Supply a signed numerator *p* and a positive denominator *q* with `gcd(abs(p), q) = 1`. Thus zero has denominator 1. Construct the checked rational for that pair. |
| Fixed-width integer | Check the exact integer against the signed or unsigned range of the selected carrier. A [target-sized word](../checked-interfaces.md#replaying-a-proof-about-a-target-sized-word) uses the producer’s checked width on replay. |
| `Text` | Construct the sequence of Unicode scalars in order. Reject surrogate code points and values above U+10FFFF. A leading U+FEFF in this payload is data. Only the [source decoder](source-tokens.md#source-text-and-bare-names) strips a unit’s initial mark. |
| `ByteString` | Construct the finite sequence of octets in order, preserving each zero byte. |
| `CString` | In the complete byte sequence, check that the last byte is zero and all earlier bytes are nonzero. `FF 00` is valid. An empty sequence and `41 00 42 00` fail. `00` represents the empty C string. |
| binary32, binary64 | Supply one complete bit pattern of the selected width. Every pattern is a value, including infinities, signed zeros, and NaNs. |

Source escapes, radix prefixes, decimal rounding, and lexical defaults have already been resolved. Replaying a `ByteString` containing the bytes `5C 6E` preserves both bytes. Replaying `CString` preserves the single terminator. A source decimal that rounds to infinity is still a [literal overflow](source-literals.md#exact-decimals-and-floating-point-rounding). Validating a binary32 payload checks that it denotes a value of that type. Establishing that it is the correctly rounded translation of a particular source decimal also requires checking that translation.

## The two signed integer constructors

The first profile defines standard `Int` as an ordinary nominal family in `$ { 0 }`. Check standard `Nat` first. In the checked declaration below, `nonnegativeKey` and `negativeKey` stand for the two resolved constructor keys. The profile identifies the defining site of `intBrand`.

```text
D (b : Sym) : U 0
  nonnegativeKey : Nat -> D b
  negativeKey    : Nat -> D b

Int = D intBrand
```

There is one uniform parameter and there are no indices. Each constructor stores one standard natural number. Its qualified type after applying the brand is `Nat -> Int`. An alias of `.std.core.prelude.Int` preserves this type across imports. A fresh brand gives a different type even with the same constructor keys and field types. [Checking the natural-number family](kernel.md#checking-nat-before-elaborating-source-numerals) · [Comparing family declarations](kernel-inductives.md#comparing-separately-declared-families)

The profile assigns two distinct constructor keys to the nonnegative and negative cases. A compact nonnegative payload *n* expands to the nonnegative constructor applied to *n*. A compact negative payload *n* expands to the negative constructor applied to *n* and represents −(*n* + 1). Thus zero and −1 both carry natural zero. A consumer obtains the assignment from the identified profile. For a compact value it uses the key assigned to the sign. For an ordinary constructor application it uses the key that the producer’s reference resolves to. A host may use a different declaration order or choose different numeric tags.

For example, suppose the two keys are spelled `Nonnegative` and `NegativeStep`, and `S` names natural-number successor. A client of the signed type can compute its magnitude with one match.

```sigmal
absolute = \ (x : Int) -> Nat = ^ x {
    Nonnegative(n) => n;
    NegativeStep(n) => S n;
};
absolute (Int.NegativeStep 0)
```

The result is 1. Even under a binder `n : Nat`, `absolute (Int.NegativeStep n)` reduces to `S n`. The outer constructor selects the branch before the checker knows the payload. With a dependent motive `P`, that branch takes just `n` and returns a value of type `P (Int.NegativeStep n)`. For an unknown `x : Int` the match waits for a constructor. The lexical binding of `-` governs the source expression `-1` independently of this expansion. [Match computation](kernel-inductives.md#generating-the-branch-hypotheses) · [Signed source expressions](source-literals.md)

Suppose a producer puts `NegativeStep` first in its table and `Nonnegative` second. Both entries have the same signature. Checking the family alone cannot tell whether the decoder uses the right slot for each sign. The [replay fixture](../../examples/IntegerProfile.agda) compares the signature of each entry by kernel conversion, then checks that its key resolves to the role the decoder uses.

Test the consumer with two values. It must read zero as nonnegative with payload 0 and −1 as negative with payload 0. Exchanging the references still gives well-typed `Int` values, but changes both results. For example, the numerator of −1/2 then becomes zero, and the rational decoder rejects 0/2. The fixture uses Agda’s signed constructors to model the values. When each sign has a fixed reference and the payload passes through unchanged, the two observations determine correct decoding for *every* signed payload. The [package examples](../checked-interfaces.md#where-the-integer-encoding-changes) show why the negative case needs one more unit of magnitude before its payload switches to bytes. [Agda’s integer type](https://agda.readthedocs.io/en/v2.8.0/language/built-ins.html#integers)

### Checking a signed value against a request

Suppose a client asks for −2. Its request names `NegativeStep` and supplies the natural number `S Zero`. Both `NegativeStep (S Zero)` and `Nonnegative (S Zero)` have type `Int`. Only the first has the requested value.

The [declaration test](../../examples/NumberDeclarations.agda) starts with the [symbol type and the Boolean and unit families](kernel-inductives.md#checking-both-families-with-a-definition-of-sym). It keeps the site type abstract and reserves two more site variables for the numeric brands. It checks the natural-number family and binds `Nat` to that family applied to the designated natural-number brand. Both signed constructors take one field of this fixed type.

The client lists `Nonnegative` first. The producer lists `NegativeStep` first. The checker [matches the keys](kernel-inductives.md#comparing-separately-declared-families) before comparing the two values.

| Producer supplies | Result |
| --- | --- |
| Its first constructor applied to `S Zero` | Matches −2 |
| Its second constructor applied to the same argument | Checks at `Int` but gives +1, so the value differs |
| Its first constructor at the natural-number brand | Fails at the requested signed type |
| Its first constructor at the signed brand, with both `S` and `Zero` at the signed brand too | The argument fails at the required `Nat` type |

A producer could make the last example check locally. Write `N` for the underlying natural-number family and `b` for the signed brand parameter. Change the field type of both signed constructors from `Nat` to `N b`. Now the producer accepts the argument. The client still rejects the declarations because `N b` does not convert to the fixed `Nat` under the parameter `b`.

## Rational examples

At expected type `Rat`, the source literals `0.5` and `0.50` both produce the payload (1, 2). A purported canonical payload (2, 4), (0, 7), or (1, 0) fails validation. An ordinary checked function can of course compute one half from two and four using the arithmetic declared by its library.

For example, a profile can use a nominal inductive family with one constructor taking `p : Int`, then `q : Nat`, then a witness of `Eq Bool (valid p q) Bool.True`. Here `valid` is a checked total test of the denominator and gcd conditions above. For a canonical closed pair, its test reduces to `Bool.True`. The expansion fills the witness with `Eq.Refl Bool Bool.True` and checks the application. Both spellings of one half then produce the same constructor, numbers, and witness. This argument requires no rule making arbitrary proofs definitionally equal. The validator can use Euclid’s algorithm. A definition checked by structural recursion can give it natural-number fuel. For nonnegative inputs (*a*, *b*), each step with *b* > 0 replaces *b* by *a* mod *b*, which is strictly smaller. The initial *b* bounds the number of such steps.

The [Agda decoder](../../examples/RationalLiteral.agda) uses the [decrease-proof implementation of Euclid’s algorithm](well-founded-recursion.md). It constructs the ordinary checked value for `1/2`, `−1/2`, and `0/1`. For `2/4`, `0/7`, or any numerator over zero it returns no value. The equality checked for `1/2` compares the entire decoded record with the ordinary constructor applied to 1, 2, and reflexivity.

For every signed numerator `p` and natural denominator `q`, the decoder succeeds exactly when `q` is positive and every common divisor of `abs(p)` and `q` is 1. The [gcd proof](well-founded-recursion.md#why-the-result-is-a-greatest-common-divisor) gives both directions. If the gcd is 1, any common divisor divides 1 and so equals 1. Conversely, the gcd itself is a common divisor. In particular, `q` divides both zero and `q`, so an accepted payload with numerator zero has denominator 1. These judgments concern the supplied pair. The [source reduction](source-literals.md#why-equivalent-decimals-give-the-same-rational) constructs a canonical pair and proves uniqueness for equivalent nonnegative fractions.

### Checking the rational constructor

This example defines the type before assembling the prelude. Suppose `.arithmetic` supplies the checked `Nat`, `Int` and `Bool` families and a transparent [Euclidean algorithm](well-founded-recursion.md#euclids-algorithm) as `gcd`. The prelude can then import this unit’s `R` as `Rat`. Opening that prelude inside the unit would [create a cycle](../compile-units.md#requests-dependencies-and-cycles).

```sigmal
{{#include ../../examples/rational-profile.sigmal}}
```

The unit also exports `witness` at `Eq Bool Bool.True Bool.True`. The [reference compiler](../running-compiler.md#checking-signed-integers-and-exact-fractions) passes that value as the last argument to `Make` when expanding a decimal literal. For `Make 2 4`, the argument would need type `Eq Bool Bool.False Bool.True`, so the same witness fails.

Why does `invariant` check for an unknown `r`? In the `Make` arm, `numerator` and `denominator` reduce to the stored `p` and `q`. The goal becomes `Eq Bool (valid p q) Bool.True`, exactly the type of `h`. This step works without evaluating the test. The [arithmetic proof](../../examples/RationalLiteral.agda) uses the definition of `valid` to prove that the denominator is positive and the pair is in lowest terms. The explicit zero case matters because `gcd 1 0` is 1.

Now change the witness type to `Eq Bool (valid p q) (valid p q)`. The declaration still checks. A caller can construct 2/4 with `Eq.Refl Bool Bool.False` because both endpoints reduce to `Bool.False`. The `invariant` function fails at `h`. Its goal still ends in `Bool.True`.

The [constructor check](../../examples/RationalFamily.agda) compares the two `Make` signatures under the same family binder. With `p` and `q` unknown, the original accepts a witness of the required type and rejects reflexivity at `valid p q`. The altered constructor accepts that reflexivity proof. This check treats `valid` as a parameter.

#### What the rational test needs from gcd

A function that always returns one can have the type `Nat -> Nat -> Nat`. Pass it as `gcd` and the test still rejects every zero denominator. It also accepts 2/4.

The [predicate fixture](../../examples/RationalCheck.agda) checks the body of `valid` against the prelude’s `Int`, `Nat` and `Bool` declarations. Both magnitude branches have type `Nat -> Nat`, so a type check alone could miss a swap. The fixture checks that `Nonnegative n` gives `n` and `NegativeStep n` gives `Nat.S n` by matching each key to its branch.

In the successor arm for the denominator, the second argument to `gcd` is the whole denominator `q`. The [linking proof](../../examples/PreludeRationals.agda) substitutes that body into the prelude and checks that the witness in `Make` compares its result on `p` and `q` with `Bool.True`.

When can a function `g` replace `gcd` in this test? For every natural `n` and every positive `q`, these Boolean results must agree.

```text
isOne (g n q)
isOne (gcd n q)
```

This condition suffices because the zero branch returns false and the successor branch uses only the result of `isOne`. It is necessary because a caller can choose `Int.Nonnegative n` for every `n`. Under that condition the Agda proof shows that the test accepts exactly the pairs with a positive denominator and coprime magnitudes. A public `gcd` still has to return the [greatest common divisor](well-founded-recursion.md#why-the-result-is-a-greatest-common-divisor).

#### Computing the rational test

For −1/2 the signed payload is `NegativeStep 0`. Its magnitude is 1. At denominator 2 the match binds the predecessor 1, but the call must still pass 2. For −2/2 the difference changes the answer. Passing the predecessor tests `gcd 2 1` and admits an unreduced pair.

The [constructor steps](../../examples/ArithmeticSteps.agda) recover both signed branches by key and reuse the two equations of the natural recursor. When inspecting `S k`, the successor branch gets both `k` and the recursive answer. The matches in `valid` and `isOne` ignore that answer. Their reductions need no hypothesis about its value.

The [evaluation proof](../../examples/RationalEvaluation.agda) starts with the checked predicate. With `gcd` still a parameter, it gives two results.

| Denominator | Expression reached |
| --- | --- |
| `Zero` | `Bool.False` for any numerator |
| `S k` | `isOne (gcd m (S k))`, where `m` is the numeral for the signed numerator’s magnitude |

There is no equation for an unknown function. After substituting a definition, a reduction of the call to a numeral suffices to finish the second case. The proof checks zero, one and every number of the form `S (S j)` separately. Only one produces `Bool.True`.

The constant-one example above uses an ordinary checked function in the same slot. Its test reduces to true at 2/4 and false at −1/0. The function’s type alone cannot rule it out.

In the [prelude fixture](../../examples/PreludeRationals.agda), `.arithmetic.gcd` corresponds to the function returned by [a bounded implementation of Euclid’s algorithm](well-founded-recursion.md#computing-gcd-before-the-prelude-is-available). Both units use the same `Nat` declaration. The fixture substitutes the function into `valid` before checking the witness type in `Rat.Make`. Neither `valid` nor `gcd` remains an open parameter.

The [computation proof](../../examples/EuclidEvaluation.agda) checks that the function it evaluates is the predicate installed at the declaration of `Rat`. After substitution, the site of `Rat` occupies the former `gcd` slot. The proof follows the predicate from the function grammar into the record grammar and past six binders for `Eq`, `Refl`, `Rat`, the brand, `p` and `q`. There, the call on `p` and `q` is exactly the left side of the equality that `Make` requires.

Using the generated equations for `Nat` and `Int`, the function term reduces to the reference validator’s answer for every signed numerator and natural denominator built from constructors. For example, −1/2 reduces to true and −2/2 to false. The proof checks the types of both endpoints in the record context.

#### Why each arithmetic step preserves the type

For the successor case, suppose the recursor must return a value of type `T`. Its step function takes the predecessor and the recursive answer. From a typing of the original call, the [preservation proof](../../examples/ArithmeticPreservation.agda) recovers the predecessor’s type `Nat`, the recursive answer’s type `T` and the step function’s type `Nat -> T -> T`. Applying that function to both arguments therefore gives another term of type `T`. Type uniqueness and conversion recover the type at which the caller checked the original expression.

The same proof covers zero, both signed constructors and beta reduction. It checks the natural recursor at each result type the calculation needs. The denominator test returns `Bool`, the remainder calculation returns `Nat`, and the outer iteration returns a function of type `Nat -> Nat -> Nat`.

For a dependent function, replacing `f x` by `f y` changes the result type from `B x` to `B y`. The checker would need to know that those types convert. At all seven places where the calculation reduces an argument, the trace shows that the function has a fixed result type. For example, `isOne` returns a `Bool` whether its input is a call to `gcd` or the numeral that call computes. The proof passes the typing of each intermediate expression to the next step.

#### When the fold result depends on the input

Suppose a fold returns evidence of `Eq Nat n n` at input `n`. At zero the base case can return `Refl Nat Nat.Zero`. In the successor branch the recursive answer proves `Eq Nat k k`. The branch must prove `Eq Nat (Nat.S k) (Nat.S k)`. The [dependent fold](../../examples/DependentFold.agda) accepts `Refl Nat (Nat.S k)` and rejects a branch that returns the recursive answer unchanged.

The example first binds six parameters for `Nat`, its two constructors, the recursor, `Eq Nat` and `Refl Nat`. A checked substitution then supplies all six from the prelude through `Make`, before and after the reduction under the lambda.

For an arbitrary `M : Nat -> $ { 0 }`, write `r` for the recursor applied to the motive `M`, base `z` and step `h`. The [preservation proof](../../examples/ArithmeticRoots.agda) starts from any typing of the call in the ordinary record fragment. It recovers the argument types from the declared type of the recursor, even if the typing used conversion along the way.

| Original call | Branch result | Shared type |
| --- | --- | --- |
| `r Nat.Zero` | `z` | `M Nat.Zero` |
| `r (Nat.S k)` | `h k (r k)` | `M (Nat.S k)` |

In the second row, `r k` has type `M k` and `h k` takes that type to `M (Nat.S k)`. The checker can leave both applications of `M` unevaluated. Type uniqueness and conversion give the branch result any type assigned to the original call.

This proof applies in every valid extension of the prelude through `Make`. It also covers the two branches of `magnitude`. A step can occur in the body of a lambda or local definition with its annotations unchanged, in function position, or in an argument when the function’s result type is independent of that argument.

The ordinary record checker can assign both terms in each row the same type while treating the recursor as a parameter. The [arithmetic proof](#why-arithmetic-conversion-respects-function-types) extends this result to callers that use the four arithmetic equations during conversion.

#### Why the record checker alone stops at the rational test

For −1/2, `Make` needs a witness that `valid p q` equals `Bool.True`. The arithmetic proof above follows the generated equations. The record checker used in these fixtures treats each recursor as a function parameter. Increasing its reduction budget cannot establish this conversion.

After two beta steps, the test calls the natural recursor with four arguments. They are the motive, the zero branch, the successor branch and the denominator. Each Boolean constructor takes just its brand. In this fragment, [applications of a parameter](kernel.md#comparing-applications-of-an-assumed-function) retain their argument count during reduction. The [proof](../../examples/RationalSpine.agda) shows that the installed test converts to neither Boolean in the record context, even after unfolding local definitions.

#### Checking reflexivity in `Rat.Make`

For −1/2 the fourth argument of `Make` must prove `Eq Bool (valid (NegativeStep 0) 2) Bool.True`. The supplied witness, `Eq.Refl Bool Bool.True`, proves `Eq Bool Bool.True Bool.True`. The checker must establish that the two left endpoints convert.

The [witness fixture](../../examples/RationalWitness.agda) starts in the [checked prelude](../compile-units.md#checking-all-thirteen-exports-together) just after the declaration of `Make`. It applies `Make` to the brand, the signed numerator and the natural denominator. Substitution in the constructor’s signature gives the required equality. The result type carries the same brand as the exported `Rat`.

The fixture evaluates the left endpoint using the [bounded Euclidean calculation](#computing-the-rational-test). The carrier and the right endpoint stay fixed. The [preservation proof](#why-each-arithmetic-step-preserves-the-type) shows that the equality type still inhabits `$ { 0 }` after evaluation. The fixture then checks reflexivity against the resulting equality in the ordinary record fragment.

| Numerator and denominator | Computed left endpoint | Does reflexivity check? |
| --- | --- | --- |
| −1 and 2 | `Bool.True` | Yes |
| 2 and 4 | `Bool.False` | No |
| Any signed numerator and 0 | `Bool.False` | No |

For inputs built from the signed and natural constructors, **this check succeeds exactly when the denominator is positive and the magnitudes are coprime**. A separate proof connects the bounded calculation to the mathematical gcd. If the checker accepted reflexivity at the false result, type uniqueness would force the two distinct Boolean constructors to convert.

#### Using the generated equations for conversion

How does reflexivity acquire the type that `Make` requires? The [conversion proof](../../examples/ArithmeticConversion.agda) starts with ordinary record conversion and adds four equations in the prelude prefix through `Make`. Two describe a natural-number fold with a constant result type. The other two describe the branches of `magnitude`.

| Call | Result |
| --- | --- |
| `fold T z h Nat.Zero` | `z` |
| `fold T z h (Nat.S n)` | `h n (fold T z h n)` |
| `magnitude (Nonnegative n)` | `n` |
| `magnitude (NegativeStep n)` | `Nat.S n` |

The last two rows include the beta step that applies the selected branch to `n`. Each equation comes from a generated constructor step. Its inputs must already check in the arithmetic context, before `Eq`, `Refl`, `Rat` and `Make` enter scope. The proof shifts the variable references past those four declarations.

In the second row, the step function receives both `n` and the fold on that same `n`. The [substitution proof](../../examples/ArithmeticAssignments.agda) recovers `n : Nat`, `z : T` and `h : Nat -> T -> T` from the call. It obtains `T : $ { 0 }` from the motive. The same checked substitution supplies both sides of the equation.

The fixture closes ordinary record conversion and these four equations under symmetry, transitivity and application. This lets the proof replace the left endpoint inside `Eq`. The [application rule](../../examples/RawTyping.agda) then gives the complete call type `Rat`. A [second comparison](#applying-an-equation-to-a-new-variable) tests what happens when a later binding supplies an input.

#### Why another typing cannot admit 2/4

The test for 2/4 returns `Bool.False`. Could another sequence of conversions still make the witness fit?

The [separation proof](../../examples/ArithmeticSeparation.agda) expands local definitions and interprets the two eliminators and four constructors as [untyped functions](../../examples/ArithmeticModel.agda). In this interpretation, each equation follows from beta conversion. The interpretation leaves the heads of `Eq`, `Bool.True` and `Bool.False` unchanged. An equality that fails in this model cannot follow from those conversion rules.

Both `Make` and `Refl` start with a variable of known type. Each application substitutes the argument into the result type. The proof follows both calls, including any intervening conversions. Any derivation in this fragment must make the supplied and required witness types convert in the model. For 2/4 this would force the distinct Boolean constructors to convert.

**The complete call with reflexivity has a type exactly for canonical pairs.** This result covers the displayed witness, constructor numerals and the prelude prefix through `Make`. Another comparison can reuse the rejection proof if every equality it admits in this prefix holds in the model.

#### Passing a rational to a client

A client can check an identity function using only the [thirteen-field prelude signature](../compile-units.md#checking-all-thirteen-exports-together). Passing a literal to it also requires the type of the expanded literal to agree with the actual `p.Rat` field.

```sigmal
{{#include ../../examples/rational-client.sigmal}}
```

The [client proof](../../examples/RationalClient.agda) checks `pass` with an unknown prelude record. It then substitutes the concrete record and supplies the core expansion of one half. In one projection step, `p.Rat` reduces to the same family applied to the same brand as the result of `Make`. The client needs no binding for `Make`.

The prelude adds 29 declarations after `Make`. The [weakening proof](../../examples/PreludeArithmetic.agda) shifts references past them, including those in the four equations. This preserves the typing of a canonical literal. To show that the extra declarations cannot admit 2/4, the proof maps comparisons back to the earlier context. It replaces each new local definition with its body and maps each new parameter to a fixed raw term. This map only tests equality. Applying it to a shifted term recovers the original term exactly.

With this record, `pass` accepts the fixed constructor expansion at `p.Rat` exactly for canonical pairs. The proof covers all signed numerators and natural denominators.

Neither the expanded literal nor the result of `pass` can have type `p.Nat` or `p.Int`. The literal starts with a constructor of known type. The lambda for `pass` gives its argument and result types explicitly. For either expression, an integer typing would force two distinct family heads to agree in the [separation model](#why-another-typing-cannot-admit-24). This also rules out an integer typing when the denominator is one. A [source numeral](source-literals.md#reading-a-numeral-at-an-expected-integer-type) such as `2.0` can still elaborate directly at an expected integer type.

The [inlining proof](#inlining-with-arithmetic-equations-in-scope) explains how the four equations keep referring to the original declarations as the client adds and removes bindings.

#### Reading the rational client from source

Changing `pass 0.5` to `pass 0.6` preserves the type of the application. A test that only checks for `p.Rat` would miss the change. The [source replay](../../examples/RationalSource.agda) also checks which rational the call returns.

The [Rust reader](../../examples/read-rational.rs) reads the [unit above](../../examples/rational-client.sigmal). It counts local references from the nearest binder. In the parameter type, `p` is at position 0. In the result type, `x` occupies position 0 and `p` moves to position 1. Both projections select field 2, the prelude’s `Rat`.

For the numeral, the reader supplies a significand *m* and the number of decimal places *k* after applying the exponent. Agda [reduces the fraction](source-literals.md#why-equivalent-decimals-give-the-same-rational) *m* / 10<sup>*k*</sup>. This calculation supplies the evidence of coprimality that the client proof needs.

| Source | Reader output (*m*, *k*) | Fraction | Expected result |
| --- | --- | --- | --- |
| `0.5` | (5, 1) | 5/10 | 1/2 |
| `0.50` | (50, 2) | 50/100 | 1/2 |
| `5e-1` | (5, 1) | 5/10 | 1/2 |
| `0.6` | (6, 1) | 6/10 | 3/5 |

The replay represents the bindings of `p` and `pass` as two nested `Let` terms. The expanded literal refers to earlier declarations, so its variable indices increase by two. Agda proves that substituting both definitions restores the original literal. The application then takes one beta step to the exact expansion of the expected pair.

Changing either projection, the body or the callee breaks the match with this identity. So does naming the parameter `p` and projecting `p.Rat` in the result type. These tests detect a change to the function. They leave the typing of the changed program open.

The Rust test compares its output byte for byte with the [cases Agda checks](../../examples/RationalExamples.agda). Only the reader distinguishes `5e-1` from `0.5`. The proof relies on the reader for tokenization, name resolution and decimal parsing. This fixture uses ASCII word names, 0 ≤ *m* ≤ 255 and 0 ≤ *k* ≤ 2. Sigmal places no such bounds on rational literals.

#### Checking both bindings before inlining

In `pass 0.5`, the nearest binding is `pass`. Its argument type mentions `p`, one position further out. Inlining first would hide which definition supplied the identity. It could even erase an unused definition before anyone checked it.

The [binding proof](../../examples/RationalBindings.agda) checks the prelude signature in an empty context and uses it to check the binding of `p` in the assembled prelude. With `p` in scope, it checks the signature and body of `pass`. The proof compares the resolved function and the callee with the expected terms before it substitutes either definition.

At the call, the number of declarations since `Make` has grown from 29 to 31. Shifting the literal by 29 and then past the two bindings gives the same term as shifting it by 31. To compare the argument type with `p.Rat`, the proof unfolds `p` past the binding of `pass` and projects field 2. Both types now name the same branded family.

One typing judgment covers the whole unit and the inlined application. The [arithmetic equations](#using-the-generated-equations-for-conversion) refer to the same declarations at each depth. Neither binding needs these equations to check its own definition.

**In this judgment the unit has a type exactly when the expanded pair is canonical.** For a canonical pair, the argument proof gives a typing of the call. Two uses of the ordinary `Let` rule give the whole unit type `p.Rat` with the concrete prelude substituted for `p`.

For the converse, any conversion at the outside of a `Let` still requires a typing of that `Let`. The proof peels off such conversions and follows each binding into its body. At the application it recovers the typing of the argument. The [canonicality proof in that context](../../examples/PreludeArithmetic.agda) rules out `2/4` regardless of the proposed type for the unit.

Could the whole unit have type `p.Nat` or `p.Int` when the rational represents an integer? The [source proof](../../examples/RationalSource.agda) rules out both types. Inlining the two definitions would preserve the proposed type and give it to the [identity call](#passing-a-rational-to-a-client), which cannot have either integer type.

#### Inlining with arithmetic equations in scope

The index of `Make` changes twice when the client inlines its definitions. In each row, index 0 names the most recent declaration.

| Expression being checked | Declarations after `Make` | Index of `Make` |
| --- | --- | --- |
| `pass 0.5` | The rest of the prelude, `p` and `pass` | 31 |
| The application after substituting for `pass` | The rest of the prelude and `p` | 30 |
| The application after substituting for `p` | The rest of the prelude | 29 |

If the checker kept index 31 at the second step, the literal would refer to the declaration before `Make`. The [scope proof](../../examples/ArithmeticScope.agda) shifts the four equations by the same amount as the literal. The shift is unique because each declaration increases the depth by one.

**The checker must verify the typed context through `Make`.** In the fixture, `Prefix k Γ` says that removing the last *k* declarations from Γ recovers that context exactly. The conversion environment records definitions and parameter positions but omits their declared types. In the [signature test](../../examples/SavedLiteral.agda), replacing the type of `Make` with `U 0` leaves this environment unchanged. The separate `Prefix` check rejects the replacement. The typing judgment alone cannot certify the prelude.

The [substitution proof](../../examples/ArithmeticSubstitution.agda) allows the later declarations to change. Suppose their count changes from *k* to *j*. Each original reference *k* + *i* must become *j* + *i*. Each variable must receive a term of the substituted type. The substitution must also respect local definitions under ordinary record conversion. With these conditions, substituting on either side of a generated equation gives the corresponding side in the new context.

**Inlining a local definition preserves the type of the whole `Let` expression in this fragment.** The proof substitutes the actual initializer, so each use of the local unfolding equation now compares the initializer with itself. When two definitions are adjacent, the proof first substitutes the inner definition and then the outer one. The [client replay](../../examples/RationalSource.agda) uses this result to derive the type of the inlined call from the typing of the whole unit.

The initializer itself can need arithmetic conversion. Consider this function in a scope where `Rat` names the prelude type.

```sigmal
half : Rat = 0.5;
\ (x : Rat) -> Rat = half
```

The [capture example](../../examples/SavedLiteral.agda) checks the function before and after inlining `half`. Moving the literal under `x` increases each of its variable indices by one. This keeps the references to earlier declarations intact. Two negative tests rule out keeping the old indices after removing a definition and removing `Make` itself.

#### Applying an equation to a new variable

Suppose a client binds `n : Nat` after `Make`. The constructor in `magnitude (NegativeStep n)` tells the checker which branch to take. The checker can return `Nat.S n` without learning the value of `n`. Shifting an earlier calculation alone cannot do this. Every input to that calculation was already in scope before the client introduced `n`.

A [second comparison](../../examples/ArithmeticFunctions.agda) adds four pairs of functions. Each pair binds the inputs that the caller supplies. The two `magnitude` pairs bind just `n`. The two recursor pairs share a motive `M : Nat -> $ { 0 }`. It determines which types the arguments must have.

| Argument | Required type |
| --- | --- |
| Base `z` | `M Nat.Zero` |
| Step `h` | `(i : Nat) -> M i -> M (Nat.S i)` |
| Predecessor `n` in the successor case | `Nat` |

The [dependent fold fixture](../../examples/DependentSteps.agda) asks the step generator to use the same family and constructor keys as the [constant fold](#using-the-generated-equations-for-conversion). With `M` unknown, the checker rejects the recursive answer of type `M n` where the step must produce `M (Nat.S n)`. The proof checks each function pair at a common type using the same substitution for both bodies.

Write `r` for the recursor applied to `M`, `z` and `h`. The [client proof](../../examples/ArithmeticVariables.agda) applies the function pairs to fresh variables. With `M`, `z` and `h` unknown, `r Nat.Zero` converts to `z`. For a fresh `n`, `r (Nat.S n)` converts to `h n (r n)`. On `r n` the step generator waits for a constructor.

For the negative constructor, `Refl Nat (Nat.S n)` checks at `Eq Nat (magnitude (NegativeStep n)) (Nat.S n)`. Could the same calculation also return `n`? The proof interprets `n` as a universe in the untyped model. The interpretation of `Nat.S n` reduces to a lambda. A universe and a lambda cannot have a common reduct, even after reordering record fields. This rules out the wrong branch.

**The stronger comparison still rejects the literal expansion of 2/4.** In the [separation model](#why-another-typing-cannot-admit-24), the bodies of each function pair agree by beta conversion under their parameters. The [proof for the literal](../../examples/ArithmeticVariables.agda) rules out the required validity witness even with `n` in scope. The inlining proof works for both comparisons.

This comparison allows application to any raw argument, so its intermediate terms can be ill-typed. That makes it useful for ruling out unwanted equalities. A successful comparison alone cannot certify an application. The kernel rules are unchanged.

#### Checking a fold with a rational base

Consider `fold Rat half keep Nat.Zero`, where `keep` takes a predecessor and a rational and returns the rational. The call reduces to `half`. Before accepting the call, the checker must verify the validity witness inside `half`. That requires arithmetic conversion.

In `fold T z h`, the motive returns `T` at every input. For `T = Rat`, the expected type of the base reduces to `Rat`. The step takes a predecessor `n` and the previous answer. Both `M n` and `M (Nat.S n)` reduce to `Rat`, so `keep : Nat -> Rat -> Rat` can return that answer unchanged. The [proof for caller-supplied arguments](../../examples/ArithmeticInstances.agda) checks the arguments in order, substituting earlier ones into each later type.

The proof keeps two judgments separate. Both the call and its result typecheck using the caller’s conversion rules. The [stronger comparison](#applying-an-equation-to-a-new-variable) relates the two expressions. This lets the rational client keep its original checks on the arguments to `Make`.

The [rational fold](../../examples/RationalFold.agda) uses the original four equations for typing and takes `Rat` from the prelude record. With the constructor expansion of 1/2 as its base, the fold checks at `Rat`. **Under this judgment the call has a type exactly when the supplied pair is canonical.** The base inherits every type assigned to the fold. The [earlier rejection proof](#why-another-typing-cannot-admit-24) therefore excludes 2/4. The [integer exclusion](#passing-a-rational-to-a-client) also rules out `Nat` and `Int` for the fold.

#### Why arithmetic conversion respects function types

A caller can convert the type of `fold Rat half keep` before passing `Nat.Zero`. Does the converted function still expect a `Nat`?

**If two function types convert, their domains convert and their result types convert under a fresh argument.** The [product proof](../../examples/ArithmeticProducts.agda) establishes this separately for the [four original equations](#using-the-generated-equations-for-conversion) and for the [stronger comparison](#applying-an-equation-to-a-new-variable) that adds four pairs of functions. It requires the checked prelude prefix through `Make`. A conversion may pass through expressions that look nothing like a function type.

After expanding local definitions, the two eliminators and four constructors must still be parameters. The proof checks their positions in the prelude through `Make`, counting the nearest declaration as zero.

| Operation | Eliminator | First constructor | Second constructor |
| --- | --- | --- | --- |
| Natural fold | 9 | `Zero` at 11 | `S` at 10 |
| Signed magnitude | 5 | `Nonnegative` at 7 | `NegativeStep` at 6 |

Each later binder adds one to every position. The inputs to the original equations come from the earlier arithmetic context. The function pairs let a client supply new arguments.

The [context proof](../../examples/ArithmeticContexts.agda) represents each use of an equation by an expression with a hole. The expression can use the hole several times or put it under a binder. Conversely, make that expression the body of a lambda. Applying the lambda to each side of the equation fills the hole with that side. This argument takes place in raw conversion, where intermediate expressions can be ill-typed.

Consider two ways to reduce `fold T z h (Nat.S n)`. One changes `n` first. The other returns `h n (fold T z h n)`, which uses `n` twice. To join the paths, both copies must take the same step. The [parallel arithmetic relation](../../examples/ArithmeticParallel.agda) allows the constructor step only with evidence that the two sides already convert. When an argument changes, congruence and transitivity supply that evidence again.

To handle an equation between two functions, the proof applies both functions to the same fresh variable. A beta step on each side recovers the two bodies with the variable in scope. Repeating this for all four parameters of the successor case gives the evidence needed for the parallel step inside the lambdas.

The [overlap proof](../../examples/ArithmeticOverlap.agda) checks the other ways reductions can interact, including substitution, projection and reordering literal entries. The [confluence proof](../../examples/ArithmeticConfluence.agda) then gives a common reduct for two convertible terms after expansion. A product can reduce only inside its domain and result type. Reading those two paths separately proves the claim. A universe stays at the same level throughout reduction. Different finite levels therefore remain distinct, and a function type cannot convert to a universe.

The arithmetic step relies on evidence of conversion. The proof leaves open how to decide that premise and how to bound the computation. It adds no trusted reduction rule.

#### Which conversions preserve the result type?

**Under either comparison, each constructor step of the natural fold or `magnitude` preserves every type assigned to the call.** This holds even when an argument, a partial application or the complete call needs arithmetic conversion. The [typing proof](../../examples/ArithmeticTyping.agda) requires the checked prelude prefix and a well-formed type for every variable in scope. Those types can themselves require arithmetic conversion. The [dependent motive](#when-the-fold-result-depends-on-the-input) may vary with the natural input.

The [proof for applications](../../examples/ArithmeticTyping.agda) follows the operator through its successive applications. At each call it compares the function type used by the caller with the one obtained from the declaration. The [function type result](#why-arithmetic-conversion-respects-function-types) justifies checking the argument at either domain. Substituting that argument gives convertible result types. This recovers the types of the branches directly from a typing of the complete call.

In a second [rational example](../../examples/RationalFold.agda), the base of the fold is the validity witness itself. Let `T` be `Eq Bool Bool.True Bool.True` and `X` the equality that `Make` requires. The caller can convert `Nat -> T` to `Nat -> X` before passing `Nat.Zero`, or convert `T` to `X` afterwards. In both cases the returned `Refl` checks at `X`.

The typing proof alone cannot justify replacing a call inside a type. For instance, the original equations have no parameter for a type such as `Rat` that a later declaration introduces. The function pairs supply that conversion even for a [dependent motive](#reducing-an-argument-in-a-dependent-call).

The typing proof also covers beta reduction of a lambda with explicit argument and result types. In the [identity client](#checking-both-bindings-before-inlining), both local definitions can be inlined and the function applied while preserving any type assigned to the whole unit.

#### Reducing an argument in a dependent call

Let `x` stand for `magnitude (NegativeStep n)`, where the client has just bound `n : Nat`. The [example](../../examples/ArithmeticVariables.agda) checks `Eq.Refl Nat x` at `Eq Nat x x`. Reducing the argument gives `Eq.Refl Nat (Nat.S n)`. Its inferred type mentions `Nat.S n` twice. Can the caller still use it at `Eq Nat x x`?

**Yes, provided the argument step preserves typing and the caller’s comparison equates the two arguments.** In this example the negative branch preserves the type, and applying the negative function pair to `n` supplies the conversion.

More generally, suppose `f x` has type `B x` and `x` reduces to `y`. Preservation for the argument lets the checker derive `f y : B y`. Applying the same type family to the two convertible arguments gives a conversion from `B y` back to `B x`, however often the argument occurs. The [formation proof](../../examples/ArithmeticSubstitution.agda) supplies the universe of `B x` from the original typing. The checker can then replay any conversions on the whole call.

The proof works for any well-typed operator in this fragment, including a function obtained by projection. Suppose its argument is a complete fold at `Nat.Zero` or `Nat.S n`, with `M : Nat -> $ { 0 }`. The [argument proof](../../examples/ArithmeticInstances.agda) substitutes the same inputs into both sides of the stronger comparison’s equation. This gives the raw conversion. The [typing proof](#which-conversions-preserve-the-result-type) checks that the selected branch preserves every type assigned to the fold.

For example, take [the fold that proves reflexivity](../../examples/DependentFold.agda), with `M i = Eq Nat i i`. Write `r` for the fold with both branches supplied. Let `p` be `r (Nat.S n)` and `P` its type `Eq Nat (Nat.S n) (Nat.S n)`. The term `Eq.Refl P p` proves `Eq P p p`. Replacing its proof argument with `h n (r n)` preserves that exact claim. The client can leave `n` unknown throughout.

#### Reducing a call before inlining a binding

A function can return a captured value while its definition is still in scope.

```sigmal
half : Rat = 0.5;
(\ (x : Rat) -> Rat = half) 0.6
```

**The call reduces to the name `half`.** Both 1/2 and 3/5 have type `Rat`. The [proof for this call](../../examples/SavedLiteral.agda) checks the beta step itself to establish which value the function returns. It also checks the argument and the initializer using the original four arithmetic equations. The result keeps its type `Rat` while the definition of `half` stays in scope.

To check a step inside the body, the [extension proof](../../examples/ArithmeticSubstitution.agda) shifts earlier types past the new binding and uses the checked annotation for the new name. This gives each variable a well-formed type. Checking a local definition also requires a typing of its initializer, which the proof keeps from the original term.

The [reflexivity example](../../examples/DependentFold.agda) uses the stronger comparison to reduce a fold in a proof argument. With `n` bound by a lambda, the result annotation still mentions `r (Nat.S n)` twice. The same step works when a local definition supplies `n`. The result type of the whole expression then substitutes the initializer for every use of `n`.

#### When a binding’s type or value changes

Suppose `n : Nat` is unknown. Write `m` for the expression `magnitude (Int.NegativeStep n)` and `s` for `Nat.S n`. Consider this body.

```sigmal
x = magnitude (Int.NegativeStep n);
y = x;
Eq.Refl Nat y
```

While both names are in scope, the [alias example](../../examples/ChangedBinding.agda) checks the last line at `Eq Nat y m`. The checker can unfold `y` to `x` and then to `m`. If the first initializer reduces to `s`, unfolding the same names now yields `s`. The checker needs the equation between `s` and `m` to recover the original claim.

**The proof requires two facts about a replacement.** The new expression must keep every type assigned to the original, and their raw terms must convert. The [stronger comparison](#applying-an-equation-to-a-new-variable) supplies the equation between `m` and `s` even for a fresh `n`. The [constructor proof](#which-conversions-preserve-the-result-type) supplies preservation. Replacing `m` with `n` would also give a natural number, but it fails the comparison.

The [binder proof](../../examples/ArithmeticBinders.agda) keeps each variable at its original position. Each must still check at its old type, and its old and new expansions must be convertible. When the proof reaches `y = x;`, comparing the two expansions of `y` uses the comparison already established for `x`. This lets the proof carry the typing of the body across the change. Substituting the new initializer gives the whole expression type `Eq Nat s m`, which converts back to `Eq Nat m m`. The whole expression therefore retains the claim about `m`.

When both initializers change, the proof checks the inner change in the original scope. For example, it can unfold `x` in `y = x;` while reducing the initializer of `x` to `s`. The new definition of `y` contains `m`, the value that `x` had when the proof unfolded it.

The same proof covers changes to annotations. Let `P = Eq Nat m m` and `Q = Eq Nat s s`. A function that takes `p : P` and returns `p` at `P` can change its parameter annotation to `Q`. The body uses conversion to return `p` at `P`. The [function example](../../examples/ChangedBinding.agda) checks this change under the binder for `n` and retains the original function type.

The binder proof covers applications, products, lambdas and local definitions. Either arithmetic comparison works if the caller supplies both proofs for each change. The examples with a fresh `n` use the stronger one.

#### When a record field changes

Keep `m` and `s` from the [binding example](#when-a-bindings-type-or-value-changes). Suppose `count` reduces from `m` to `s` while the proof still mentions `m`. Can we keep the same record type?

```sigmal
Packet = &{ count : Nat; proof : Eq Nat count count; };
r : Packet = &{ proof = Eq.Refl Nat m; count = m; };
r.proof
```

**Yes.** The [record example](../../examples/ChangedRecord.agda) uses the stronger comparison and projects directly from the annotated core literal. We use `Packet` and `r` here to name the type and the literal. The proof follows the declaration in dependency order and finds `count` by key in the second position. With the old initializer, `proof` must have type `Eq Nat m m`. With the new one, it must have type `Eq Nat s s`. The same proof term works because the checker can convert both occurrences of `m` to `s`. The [scope of names in source](syntax.md#scope-of-record-initializers) still follows the written order.

Call the updated record `r2`. The projection `r2.proof` has type `Eq Nat r2.count r2.count`. The proof recovers the old result type `Eq Nat r.count r.count` and retains it when the projection reduces to the `proof` initializer.

The [shared lookup proof](../../examples/RawRecordTransport.agda) works with [ordinary conversion](kernel-records.md#reducing-an-initializer) and both arithmetic comparisons. For arithmetic lookup, the context must begin with the checked declarations through `Make`. The [preservation proof](../../examples/ArithmeticRows.agda) also requires a well-formed type for each variable.

**The arithmetic proof fixes declaration order.** Conversion can exchange entries in a literal. The proof of an initializer change keeps those entries in place. Within this fragment, two convertible nonempty declarations start with the same key. Their first types convert, and the remaining fields convert under the first binder. The [proof of type uniqueness](../../examples/ArithmeticUniqueness.agda) derives these facts from a common reduct and rules out conversion between empty and nonempty declarations. Sigmal’s [structural comparison](kernel-records.md#structural-comparison) also matches independent declarations in different orders. That case needs a [separate proof](kernel-records.md#exchanging-independent-fields).

A field type can also change. Let `P = Eq Nat m m` and `Q = Eq Nat s s`. In `&{ p : P; same : Eq P p p; }`, change the first field to `p : Q`. The second field still uses `P`. The example checks that the new record type still inhabits `$ { 0 }`. Conversion lets the checker use the new `p : Q` at `P` in the second field.

The rule for changing a field type keeps the rest of the declaration in record syntax. This matters even at the last field. An empty literal can have an annotation that reduces to the empty record type. The formation rule for the end of a declaration requires the empty record type itself.

#### Can the same term have two different types?

**In the annotated fragment, any two types of the same term convert.** Fix the context, the arithmetic declarations through `Make`, and one of the two comparisons. The [uniqueness proof](../../examples/ArithmeticUniqueness.agda) covers both choices separately. It compares two derivations for a single core term. It says nothing about two ways to fill a source hole.

For example, take `r2.proof` from the [record example](#when-a-record-field-changes). The preservation proof gives it a type that mentions `r.count`. Direct lookup gives it a type that mentions `r2.count`. We could compare those types by reducing both projections. The [Agda example](../../examples/ChangedRecord.agda) gets the same result by applying uniqueness to the two derivations.

Why does this work for a projection? The two derivations might use different declarations for the receiver. By induction, those declarations convert. The proof transfers the first lookup to the second declaration. Now both lookups must stop at the same field. If one passed that key, it could find it again only if the declaration admitted a duplicate.

The same induction fixes the universe of a record type in this fragment. Each field type has a unique finite level. The record takes their maximum, starting at zero. The updated declaration with fields `p` and `same` checks at `$ { 0 }`. Given a second derivation at `$ { 1 }`, the [level proof](../../examples/ArithmeticProducts.agda) would force `0` and `1` to agree. The [example’s `wrongLevel` proof](../../examples/ChangedRecord.agda) rules out that equality.

This result covers fixed declaration order and finite numeral levels. Extending it to the full structural comparison and symbolic levels remains open. We also need a decision procedure for arithmetic conversion.

### When two signed pairs represent the same rational

For positive denominators *b* and *d*, two fractions *p* / *b* and *q* / *d* have the same mathematical value exactly when their signed cross products *p* × *d* and *q* × *b* agree. A positive factor preserves the numerator's sign. Multiplying a negative numerator with payload *n* by *k* + 1 gives a negative result with payload (*k* + 1)*n* + *k*. For example, multiplying −1 by three gives −3, whose payload is two.

When both pairs pass validation, equal cross products give equal numerators and denominators. Their signs agree, and their absolute cross products agree. The [uniqueness proof for coprime natural pairs](source-literals.md#why-equivalent-decimals-give-the-same-rational) then fixes both magnitudes and denominators. This includes zero, whose only accepted denominator is one. Applying the same decoder to the equal signed pairs gives equal decoded records, including their witnesses. A valid pair for −1/2 and the pair for −2/4 have equal cross products, but the second input fails validation. [Checked signed-pair proof](../../examples/RationalReduction.agda)

### Replacing an ordinary rational with a compact literal

An encoder can replace a transparent rational value with a compact literal when the original value converts to the profile’s expansion in the export’s checking context. In the example family that comparison includes the validity witness. Comparing just the numerator and denominator can change which clients typecheck.

Let `.fractions` supply the [unit above](#checking-the-rational-constructor). Its transparent function `half` constructs `R.Make 1 2 h`. The validity test at 1 and 2 computes to true. With the standard `Bool` and the same structural family `Eq` in scope, this client checks by reflexivity.

```sigmal
R = .fractions.R;
half = .fractions.half;
\ (h : Eq Bool Bool.True Bool.True) -> Eq R (half h) (R.Make 1 2 h)
= Eq.Refl R (half h)
```

If the producer emits the compact pair (1, 2) as the body of `half`, its expansion puts reflexivity in the third argument. In the client, `h` is still a variable. The two constructor applications have the same numeric arguments, but conversion compares `h` with reflexivity and the client fails. Specializing `h` to reflexivity makes both versions pass. A producer can keep the constructor application with `h` and compact its numeric arguments individually. [Separate checking](../checked-interfaces.md#checking-a-separately-supplied-value)

For a Boolean `b`, any two proofs of `Eq Bool b Bool.True` are propositionally equal. To see why, choose reflexivity when the two Boolean endpoints agree and eliminate the impossible equality when they differ. Equality elimination with a varying endpoint proves that this choice equals the original witness. Applying congruence to `R.Make 1 2` gives the equality of the halves. A client needing that equality can use the proof explicitly. [Checked witness proof](../../examples/RationalLiteral.agda) · [Equality elimination with a varying endpoint](indexed-elimination.md#matching-an-equality-with-both-endpoints-fixed)

For every value of this three-argument family, decoding its numerator and denominator returns a value propositionally equal to the original. Match on the constructor to obtain its three arguments, then use uniqueness of the Boolean witness. Consequently two ordinary values in this family are propositionally equal exactly when their signed cross products agree, even when a caller supplied either witness. In the fixture, changing `makeHalf` to discard its argument and always store reflexivity makes `keeps-witness` fail. [Cross-product proof](../../examples/RationalReduction.agda)

### Negating a checked rational

An ordinary negation function can keep the denominator and its canonicality witness. It fixes a zero numerator. A positive numerator *n* + 1 becomes negative with payload *n*, and a negative numerator with payload *n* becomes positive *n* + 1. The validity test depends only on the numerator's magnitude and the denominator, so the same witness checks after each change. The [checked implementation](../../examples/RationalLiteral.agda) proves that applying negation twice to any decoded rational gives back the entire value.

With `ratNeg : Neg Rat` supplying this function, the following compile unit returns −1/2 in `half` and 0/1 in `zero`. The binding supplies the expected type `Rat` to both decimals. Rebinding `-` to the identity on `Rat` makes `half` positive. [Lexical negation](../typeclasses.md#negation)

```sigmal
- = ratNeg.neg;
&{ half = -0.50; zero = -0.0; }
```

## Replaying text and byte strings

One ordinary expansion uses a list of checked scalars for `Text` and a list of `Fin 256` for `ByteString`. The element type fixes the carrier even when the list is empty. Here `validScalar` is a total function on `Nat`. It returns true for 0 through 0xD7FF and 0xE000 through 0x10FFFF, inclusive. This accepts unassigned code points and noncharacters within those ranges. [Unicode 17.0, definition D76](https://www.unicode.org/versions/Unicode17.0.0/core-spec/chapter-3/#G25539)

```sigmal
Holds = \ (b : Bool) -> $ { 0 } = #{ Yes : Holds Bool.True; };
Scalar = #{ Make : \ (n : Nat) -> Holds (validScalar n) -> Scalar; };
Text = &@{} { scalars : List Scalar; };
ByteString = &@{} { octets : List (Fin 256); };
```

These example names stand for checked declarations in a profile. `Holds` and `Scalar` here are local helper families. The two public carriers wrap their checked lists at distinct standard brands. For each scalar number `n`, the decoder checks `validScalar n`. On success, `Holds.Yes` supplies the witness for `Scalar.Make n`. The expansion uses this constructor even if a producer can prove validity some other way. For each byte, the decoder checks the number against the bound 256 and retains the resulting finite index. One invalid element rejects the whole payload, even after a valid prefix.

The prototype exports `Scalar` and `Holds` from `.std.core`. As [public standard families](../compile-units.md#identity-of-standard-structs-and-enums), each has its own brand. The following declarations use the same fields as the local helpers above.

```sigmal
{{#include ../../examples/sequence-types.sigmal:25:27}}
```

The reference compiler keeps a text literal compact until a match, projection or comparison with a constructor needs the checked list. It decodes one scalar at a time and builds `Scalar.Make n Holds.Yes` for each. The [text example](../../examples/text-proof.sigmal) checks both directions of conversion and proves that rebuilding a scalar preserves its original witness.

The reference compiler checks the [`ByteString` declaration](../../examples/sequence-types.sigmal) and keeps source literals compact. To expose the byte `b` at type `Fin 256`, start with `First (255 − b)` and apply `Next` exactly `b` times, raising the bound by one each time. For example, byte 1 gives `Next 255 (First 254)`. A match on `Wrap`, a projection of `octets` or a comparison with an explicit constructor can request this expansion. The [Sigmal example](../../examples/byte-string-proof.sigmal) checks both directions of conversion between literal and constructor spellings.

The [symbol bootstrap example](symbols.md#keeping-invalid-payloads-out-of-keys) represents the same scalar values before these public carriers are available. For the resulting [text and byte keys](symbols.md#comparing-the-generated-text-and-byte-keys), the proof relates a successful read to a well-typed term with the same elements in the same order. A [separate conversion](symbols.md#converting-a-list-for-a-text-or-byte-key) checks how to build the private list from the public one given an encoder for each element. For text, the [scalar encoding proof](symbols.md#encoding-one-scalar) accounts for the gap between U+D7FF and U+E000. The [tree builder](symbols.md#building-the-scalar-tree) gives the reader’s term for each validated number. The [`BytesSym` definition](symbols.md#from-a-branded-byte-string-to-a-key) matches `Wrap` and selects `octets`. Applying the [byte encoder](symbols.md#encoding-one-byte) at each position gives the reader’s [exact key for the whole list](symbols.md#encoding-a-list-of-bytes).

| Carrier | Logical payload (hexadecimal numbers) | Result |
| --- | --- | --- |
| `Text` | `FEFF 0000 10FFFF` | Three scalars, including the leading U+FEFF and the NUL. |
| `Text` | `0061 D83D DE00` | Rejected at the first surrogate. A UTF-16 surrogate pair cannot occupy two scalar slots. |
| `Text` | `00E9` | One scalar, U+00E9. The sequence `00C3 00A9` would contain two scalars. |
| `ByteString` | `C3 A9 00 FF` | Four octets in order. Every octet value is allowed at every position. |
| `ByteString` | `00 FF 100` | Rejected because hexadecimal 100 is 256. Narrowing it to zero would change the payload. |

The table begins after any decoding required by the interface’s storage format. A profile that stores text as UTF-8 must decode `C3 A9` to the single scalar U+00E9 and reject ill-formed UTF-8. With the byte carrier those same two bytes remain two octets. Both carriers admit an empty payload, so the interface must still identify the carrier. A checker comparing an empty text with an empty byte string checks their types.

The [Agda fixture](../../examples/SequenceLiterals.agda) models the list payload and proves that replaying an encoding recovers the whole list, including the scalar witnesses. In the other direction, re-encoding any successful replay recovers exactly the supplied numbers in order. The profile expansion wraps the verified list once in the designated carrier. The proof uses the sole constructor of `Holds` and the ordinary [bounded-natural check](../collections.md#checking-an-element-index-or-a-split-point). A checker using packed storage must preserve these values in each supported operation. For instance, exposing the head of the text containing U+1F600 gives one scalar with that number, even on a host that uses two UTF-16 code units to store it.

### Checking a scalar number

The [branch function](symbols.md#choosing-a-subtree-by-structural-recursion) can decide whether a natural number represents a Unicode scalar. Write `choose x g k` for `cut k` with result type `Bool` and branches `x` and `g`. On an input below `k` it returns `x`. Otherwise it passes the remaining offset to `g`.

```sigmal
reject = \ (_n : Nat) -> Bool = Bool.False;
upper = choose Bool.True reject 0x102000;
afterLower = choose Bool.False upper 0x800;
validScalar = choose Bool.True afterLower 0xD800;
```

Each threshold counts from the start of its own range. For 0xD800 the first branch passes zero to `afterLower`, which rejects it. For 0xE000 the first branch passes 0x800, so `upper` receives zero and accepts. At 0x110000 the offset into the upper range is exactly 0x102000 and the test rejects.

The [Agda proof](../../examples/ScalarValidity.agda) checks the function at `Nat -> Bool` using the public brands of both types. At each split it proves that testing the remaining offset against a length gives the same answer as testing the original number against the end of the range. For every scalar the reader accepts, the function computes `Bool.True` on its number. For every number the reader rejects, it computes `Bool.False`.

The [Rust prototype](../running-compiler.md#reading-the-scalars-of-a-text) checks a [Sigmal definition](../../examples/sequence-types.sigmal) with the same three boundaries. It uses absolute limits instead of offsets. Its helper `distance limit n` starts at `limit` and applies the predecessor once for each successor of `n`, leaving zero at zero. The [distance proof](../../examples/ScalarDistance.agda) shows by induction on `n` that the result is the larger of `limit − n` and zero. A positive result means `n` is below the limit.

```sigmal
{{#include ../../examples/sequence-types.sigmal:14:23}}
```

The kernel recognizes the successor arm of this checked helper by identity. For two known numbers it computes the remaining distance by saturating subtraction. A user function named `distance` follows its own definition. The offset and distance proofs both establish agreement with `validScalar` in the [literal reader](../../examples/SequenceLiterals.agda) for all naturals. The compiler tests compare the shortcut with ordinary recursion on small inputs and test wide subtraction across word boundaries.

### Checking the scalar witness

`Scalar.Make n` expects a proof of `Holds (validScalar n)`. The only constructor, `Holds.Yes`, has type `Holds Bool.True`. The checker [replays the computation inside the expected type](kernel-inductives.md#when-the-constructor-step-also-appears-in-the-type). At 0xE000 the expected type reduces to `Holds Bool.True` and the witness checks. At 0xD800 it reduces to `Holds Bool.False` and the same witness fails.

The [Agda fixture](../../examples/ScalarWitness.agda) checks the declaration of `Holds` and proves that the witness check agrees with the reader for every natural number. It first checks the Boolean expression independently of the witness. Each [constructor step](../../examples/ScalarSteps.agda) in the two nested recursions uses the [same checked substitution](../../examples/ScalarAssignments.agda) on both sides of its equation. The [preservation proof](../../examples/ScalarPreservation.agda) carries the type through the computation, even when a step returns a function that receives another argument.

This proof follows the steps for `validScalar`. The function checker alone treats the recursor as opaque. It can check `Holds.Yes` against the reduced type, but it cannot find these steps on its own.

### Constructing a scalar and reading its number

A text decoder that accepts U+E000 can build `Scalar.Make 0xE000 Holds.Yes`. A consumer can recover the number with an ordinary match.

```sigmal
number = \ (s : Scalar) -> Nat = ^ s { Make(n, _) => n; };
number (Scalar.Make 0xE000 Holds.Yes)
```

The [family checker](../../examples/ScalarConstructor.agda) checks `Make` with `validScalar : Nat -> Bool` in scope. The predicate belongs to the surrounding scope, so `Scalar` itself takes no arguments. The checker can also derive the match before it knows how the predicate computes. For any `w : Holds (validScalar n)`, the arm of `number (Scalar.Make n w)` receives `n` and `w` and returns `n`.

The [instantiation proof](../../examples/ScalarInstance.agda) substitutes the four inputs `Nat`, `Bool`, `Holds` and `validScalar` throughout the checked declaration, its constructor and its eliminator. For each number the reader accepts, the [application proof](../../examples/ScalarApplication.agda) checks that the expected type of the second argument to `Make` is exactly where the witness replay begins. The replay ends at the type of `Holds.Yes`. Conversion lets the checker use that witness at the original expected type.

The fixture records this one conversion in the scope of the checked declarations. It uses the function checker for `Scalar.Make n`, the projection and the match arm, then supplies the argument with its conversion evidence. It covers the reader’s numeral for each scalar. An unknown `n : Nat` still requires a witness, since it could denote a surrogate.

## The terminator in a C string

At the source boundary, the literal decoder supplies the payload bytes after processing escapes and encoding scalars. At the interface boundary, a compact `CString` supplies the complete terminated sequence. Both conventions represent the same checked value.

| Source | Payload after escape processing | Candidate interface bytes | Result |
| --- | --- | --- | --- |
| `c""` | empty | `00` | Empty C string |
| `c"\0"` | `00` | `00 00` | Rejected. The source payload already contains a zero. |
| `c"\xff"` | `FF` | `FF 00` | One payload byte, which need not be UTF-8 |
| `c"\u{e9}"` | `C3 A9` | `C3 A9 00` | Two payload bytes |
| `c"A\0B"` | `41 00 42` | `41 00 42 00` | Embedded zero, rejected at either boundary |

Replaying `FF` as a complete C string fails because the required final zero is missing. Replaying `FF 00 00` fails because the first zero has a byte after it. Appending a missing terminator or dropping bytes after the first zero would accept malformed interfaces. Each sequence is a valid `ByteString`, whose carrier preserves every supplied byte.

The reference compiler checks this [nominal declaration](../../examples/sequence-types.sigmal) with the same [bounded natural numbers](../collections.md#indexing-a-vector-with-a-bounded-natural) that it uses for byte strings.

```sigmal
{{#include ../../examples/sequence-types.sigmal:12:12}}
```

`End` encodes the single byte `00`. `More i tail` stores the first payload byte minus one. It prepends the octet `Fin.Next 255 i` to the encoding of `tail`. The 255 possible indices encode bytes `01` through `FF`. Only `End` supplies a zero, even when a caller constructs the value directly.

With the ordinary `Fin` and `Eq` bindings in scope, a [client](../../examples/c-string-proof.sigmal) can check the order of two different bytes by reflexivity.

```sigmal
{{#include ../../examples/c-string-proof.sigmal:24:27}}
```

`Fin.First 254` represents zero at bound 255, so `one` encodes as `01 00`. The outer `More` stores index one, giving `02 01 00` for `pair`. The proof uses the profile’s designated carrier through the prelude. Copying its declaration into another logical unit gives the copy a different nominal identity. [Identity of standard types](../compile-units.md#identity-of-standard-structs-and-enums)

The compiler keeps source literals compact until a match or constructor comparison needs the expansion. For each nonzero byte, it reuses the argument `i` of the last `Fin.Next 255 i` in the [byte expansion](#replaying-text-and-byte-strings). Starting with `End`, it adds one `More` for each payload byte in reverse order. The [Sigmal decoder and proofs](../running-compiler.md#reading-a-terminated-c-string) exercise the same rule on ordinary byte strings.

An implementation can append one zero to the source payload and run the interface decoder. This gives exactly the source decoder’s result, including rejection. Replaying the encoding of any constructed string recovers that string, and re-encoding any successful replay recovers the supplied bytes in order. At a foreign boundary the caller can ask for the first terminated string in a larger readable buffer. Requiring that scan to consume the entire buffer recovers the interface replay rule. [Checked equations and round trips](../../examples/CStringLiteral.agda) · [Bounded foreign buffer](../ffi.md#reading-a-c-string-from-a-bounded-buffer)

### Checking the payload type of `More`

The empty string `c""` checks even if the provider changes the first argument of `More` to `Fin 256`. Its value is `End`, which takes no arguments. For a profile that selects the declaration above, compare the [constructor signatures by key](kernel-inductives.md#comparing-constructor-values-from-two-units) and the brand in the exported type.

| First argument of `More` | Largest index | Index plus one | Consequence |
| --- | --- | --- | --- |
| `Fin 254` | 253 | 254 | No index encodes `FF`. |
| `Fin 255` | 254 | 255 | Each nonzero byte has exactly one index. |
| `Fin 256` | 255 | 256 | The last index has no byte encoding. |

The [Agda fixture](../../examples/CStringFamily.agda) derives the signatures of `End` and `More` with a parameter for the field type. It supplies `Fin n` using the [byte encoder’s checked family and numerals](symbols.md#encoding-one-byte). At `n = 255`, every string returned by the decoder has a well-typed expansion. The installation uses the [local symbol constructor](symbols.md#witnesses-for-the-site-parameters) at two distinct sites. Only one supplies `CString`. The second tests a copy of the family, whose `End` fails at the requested type.

After substitution, two `More` signatures can convert only if the two `Fin` applications have the same bound. The same holds for a caller’s argument by uniqueness of typing. For example, the last position of `Fin 256` checks against the wider declaration. That declaration fails the profile comparison. Passing the same position to the profile’s `More` fails at the argument. The [prelude fixture](../compile-units.md#linking-the-c-string-declaration) checks the bound again after linking the two libraries and checks each expansion at the exported `CString` type.

## Distinguishing carriers of the same width

A binary32 value and a `U32` can contain identical bits. An interface that identifies its carrier only by the width 32 loses a distinction the checker needs. The same problem arises if a profile defines both names as transparent aliases of the same structural record. A source alias of `U32` must accept exactly the same literals as `U32`. Naming the same type twice cannot give those aliases different literal semantics.

One profile can distinguish its carriers using ordinary nominal types. Here the two [anonymous brands](syntax.md#nominal-type-expressions) belong to distinct declarations. The example assumes the checked `Vec` and `Bool` bindings.

```sigmal
Bits32 = Vec Bool 32;
Unsigned32 = &@{} { bits : Bits32; };
Binary32 = &@{} { bits : Bits32; };
fromBits = \ (x : Unsigned32) -> Binary32 = &{ bits = x.bits; };
toBits = \ (x : Binary32) -> Unsigned32 = &{ bits = x.bits; };
&{ unsigned = Unsigned32; float = Binary32; fromBits = fromBits; toBits = toBits; }
```

Passing an `Unsigned32` directly to a parameter of type `Binary32` fails. The `fromBits` function explicitly constructs a value of the second type with the same vector. A profile choosing this representation identifies the checked declarations that implement the two roles. Binding the same source names in another unit does not select those roles. An independent checker can replay both values using the wrapper and vector constructors. The vector’s first element here is the least significant bit. Foreign byte order is a separate [layout decision](../ffi.md#foreign-record-layout).

### Checking the integer payload against its width

For unsigned width *w*, an integer payload *n* fits exactly when 0 ≤ *n* < 2ʷ. Divide *n* by two repeatedly, taking one remainder bit per position starting at the low end. After *w* positions the remaining quotient must be zero. For a signed word of width *j* + 1, the integer is either a nonnegative *n* or −(*n* + 1). In either case require *n* < 2ʲ. In the nonnegative case, use the *j* bits of *n* and a clear sign bit. In the negative case, complement those *j* bits and set the sign bit. This gives unsigned bit magnitude 2ʲ⁺¹ − 1 − *n*.

| Integer payload | At `I8` | At `U8` |
| ---: | --- | --- |
| −129 | Out of range | Out of range |
| −128 | `80` | Out of range |
| −1 | `FF` | Out of range |
| 128 | Out of range | `80` |
| 255 | Out of range | `FF` |
| 256 | Out of range | Out of range |

The table shows the resulting bits in hexadecimal. These inputs are checked integers. In source, the spelling `-128` first checks the operand of the [lexical negation function](../typeclasses.md#negation). A function taking an `I8` cannot accept the positive literal 128.

The [checked word decoder](../../examples/WordCarriers.agda) proves that every in-range unsigned magnitude packs, an accepted input recovers its exact integer, and replaying a word’s integer recovers all its bits for either signedness. It also proves the magnitude equation for negative encodings. In particular, an implementation cannot make −129 fit in eight signed bits by discarding its high bits. None of the decoding steps needs a new trusted arithmetic rule. A packed implementation must agree with the ordinary checked operations at the identified carrier.

## Floating-point conversion

Compare closed floating-point values by format and bits. For binary32, `00000000` and `80000000` denote distinct zeros. The NaN with bits `7FC00001` converts to itself and differs from `7FC00002`. A checker can compare the bit vectors as integers without loading a signaling NaN into a floating-point register. A profile using an ordinary wrapper around bits must preserve all of those distinctions in its expansion.

A reflexivity proof about the first NaN therefore checks at identical endpoints. A program’s floating-point comparison can follow IEEE equality and return false on that NaN. [Program equality dictionaries](../typeclasses.md#equality-dictionaries) A machine operation that can return different NaN payloads across targets still needs its own execution or reduction contract. The [proof package fixture](../checked-interfaces.md#reading-words-and-floating-point-bits) checks byte order and format. The [LLVM and Wasm fixture](../llvm-lowering.md#passing-floating-point-bit-patterns) checks the bit-preserving case. [WebAssembly floating-point operations](https://www.w3.org/TR/wasm-core-1/#floating-point-operations)

A payload with binary32 bits `3F800000` expands to the floating-point value 1. If its interface claims `U32`, the carrier check fails. Replacing its carrier entry by the unsigned one and supplying the integer `1065353216` yields a valid, different term. Likewise, an integer literal `1 : U32` has unsigned value 1. On a target where both carriers occupy four bytes, reinterpreting their bits still requires an explicit operation. [Expected numeric carriers](source-literals.md#recognizing-the-expected-carrier) At expected binary32, the *source numeral* `0x3F800000` has magnitude 1,065,353,216. Rounding that integer to binary32 gives bits `4E7E0000`. Passing a `U32` with bits `3F800000` through the bit-preserving `fromBits` above gives binary32 1.

## Replaying a proof from another unit

A symbol constructor keeps the exact checked argument when forming the key. [Replaying a closed symbol key](symbols.md#replaying-a-closed-symbol-key) covers the text, natural, byte, and local cases across independent interfaces.

Suppose `.raw` resolves to a transparent unit whose value is `b"\xff"`. With the standard `Sym` and `Eq` in scope, this consumer proves an equality of byte-derived keys.

```sigmal
observed = .std.core.BytesSym (.raw);
expected = .std.core.BytesSym b"\xff";
p : Eq Sym observed expected = Eq.Refl Sym observed;
p
```

Check the consumer once with the producer’s ordinary term and once with its compact payload. Both runs compare the key made from the one byte `FF`. Replacing the payload by `FE` still supplies a valid `ByteString`, but the unchanged proof fails because its endpoints differ. Changing the claim and evidence together can yield a different valid theorem. Identifying the intended producer revision belongs to the [build snapshot](../compilation.md#comparing-build-inputs). [Separate checking](../checked-interfaces.md#checking-a-separately-supplied-value)
