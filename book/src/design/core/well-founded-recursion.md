# Recursion with a decrease proof

Euclid's algorithm recurses from `gcd a b` to `gcd b (a mod b)` when `b` is positive. The remainder is smaller than `b`, but it can be the result of an ordinary library call. It need not occur as a constructor field of `b`. Sigmal lets the call supply the decrease proof explicitly.

## The library construction

Fix a type `A` and a relation `R` where `R y x` is the type of evidence that `y` is smaller than `x`. The ordinary inductive family `Acc A R x` says that every smaller value is itself accessible. Here and in the equations below, the concrete finite universe arguments are implicit in the mathematical notation.

```text
Acc A R : A -> U(max(a,r))                 where A : U a, R : A -> A -> U r
Intro : (x : A) -> ((y : A) -> R y x -> Acc A R y) -> Acc A R x
```

The [positivity check](kernel-inductives.md#checking-a-directly-recursive-declaration) admits the child function. Its two domains are free of `Acc`. The standard `Acc` family carries its fixed brand in addition to the level arguments, uniform parameters `A, R`, and index `x`. Its qualified constructors and the equations above have that brand supplied. A witness for a particular `x` suffices for a call. A proof `(x : A) -> Acc A R x` supplies one for every input.

For a result family `P : A -> U p`, the ordinary library function `wfRec` has the following interface and constructor equation.

```text
step  : (x : A) -> ((y : A) -> R y x -> P y) -> P x
wfRec A R P step : (x : A) -> Acc A R x -> P x

wfRec A R P step x (Intro x children)
  → step x (λ y edge. wfRec A R P step y (children y edge))
```

Define `wfRec` by the [generated recursor](kernel-inductives.md#generating-the-branch-hypotheses) for `Acc` with motive `λ x cert. P x`. Its branch receives `x`, `children`, and the recursive results indexed by `y` and `edge`. It passes those results to `step x`. Each recursive use follows a child of the current witness. At a neutral witness the elimination can stay stuck. Substituting a different proof of accessibility for the same input does not supply a conversion equation between the two calls. A proof or a compiler optimization relying on that substitution needs its own justification. [Agda's accessibility construction](https://agda.github.io/agda-stdlib/master/Induction.WellFounded.html)

## Surface shorthand

```sigmal
\ (x : A) ^ (down = certificate) -> B = body
```

The clause follows the last named parameter in a function **value**. Parameters before `x` stay fixed. Check `certificate` in their scope and that of `x`. Its type must expose the checked family `.std.core.Acc a r A R x`, up to conversion. The carrier and relation must be well formed in the fixed context before `x`. Choose the finite motive level `p` in the fixed context **before** `x`. With `x` in scope, check `B : $ { p }` by conversion. The result type may depend on `x`. For example, `Vec Nat x` lives at level zero for every `x`. The result annotation `$ { x }` for `x : Nat` would need level `S x`, which varies with the recursive input. It cannot supply the single `p` required by this `wfRec`. The name `down` binds an ordinary argument in `body` only. At current input `x`, `down y edge` checks `edge : R y x` and returns `B[y/x]`.

Let `P = λ x. B`. With fresh internal binders, elaborate the displayed value to this one term. Here λ abbreviates a checked lambda with the annotations determined above.

```text
λ x. .std.core.wfRec a r p A R P
       (λ current recur. body[current/x, recur/down])
       x certificate
```

The substitution is capture-avoiding. Earlier parameters remain ordinary outer lambdas. A trailing argument that can change at the recursive call belongs in the result function, as in `Nat -> Nat` below. The two resolver-rooted library names refer to checked declarations and require no open prelude or lexical default. For each concrete level instantiation the consumer can replay the ordinary inductive and function definitions. The shorthand introduces no new kernel term, trusted reduction rule, or binding for the function being defined.

The parser recognizes the exact token `^` followed by `(name = expression)` between the last parameter and the result arrow. The binder must name a variable. Recognize at most one such clause, and require a function body. Its parenthesized `=` belongs to the clause. A clause in a function type annotation is an error. In an expression, `^ x { … }` still starts a match, and `^^` still names an ordinary identifier.

The [generic equivalence proof](../../examples/decrease-equivalence.sigmal) compares the clause with this expansion by reflexivity. Its carrier, relation and result live at three independent levels. The proof checks before the caller supplies a level, a step or an accessibility witness.

### What a caller can reduce

The following unit returns 7. It constructs a certificate for a relation with no edges. For each `x`, the constructor needs a function that supplies a certificate for any smaller `y`. Eliminating the empty edge supplies that function’s result. [Source fixture](../../examples/accessibility-clause.sigmal)

```sigmal
{{#include ../../examples/accessibility-clause.sigmal}}
```

The concrete call exposes `Intro` in `certify 0`. The recursor selects its branch, which returns 7. Now take a parameter `proof` of the same type as `certify`. In `seven proof x`, the scrutinee `proof x` is neutral. The body still ignores `down`, but the match must expose the witness constructor before it reduces. Reflexivity alone therefore fails at `Eq Nat (seven proof x) 7`. To prove the equality, first abstract over the witness at `x` and match on it. The constructor arm checks by reflexivity. Applying that proof to `proof x` gives the requested equality.

This gives a test for a resolver supplying `.std.core.wfRec`. A different pure function of the same type could apply `step x` immediately and pass it a callback that projects the child witness only when called. With the step above, that function reduces to 7 even at a variable witness. On a constructor, the two definitions agree if the callback uses the ordinary recursor on each child. For any witness, case analysis proves the two results equal. Accepting the alternative as the standard definition would nevertheless change which proofs typecheck by reflexivity. A checker replaying the shorthand uses the standard definition for conversion. A runtime backend can return 7 directly for this specialized call under the [host replacement rules](index.md#host-implementations-and-definitional-equality). The [checked comparison](../../examples/WellFounded.agda) gives both functions and their pointwise equality.

### Taking a computed step

The [pair counter](../../examples/decrease-two.sigmal) consumes two items per step, or one when a single item remains. Its relation permits a step from `Nat.S k` to `pred k`. The value `pred k` comes from an ordinary function call. The constructor pattern exposes only `k`.

The function `certs n` uses structural recursion to build two accessibility proofs, one for `n` and one for `pred n`. At zero both are the same proof. At `Nat.S k`, the previous pair supplies the proof for `k` and the proof for the only permitted next input, `pred k`. Matching on the equality witness puts that second proof at the requested index.

The counter supplies `(certs n).here` as its certificate. Its step receives the callback as `go` and calls `go (pred k) (Eq.Refl (pred k))`. Changing the argument to `k` leaves a proof for the wrong input. [Compile the counter](../running-compiler.md#using-a-decrease-proof)

## Euclid’s algorithm

The [complete Sigmal example](../../examples/proved-euclid.sigmal) defines `accessible b` for strict less-than on `Nat`. It also defines `divide a b`, which returns `None` at zero divisor and `Some r` otherwise. The record contains `r.value`, the remainder of dividing `a` by `b`, and `r.smaller`, evidence that the remainder is less than `b`.

```sigmal
{{#include ../../examples/proved-euclid.sigmal:gcd}}
```

Here `down r.value r.smaller` returns a function that takes the next dividend. Calling it with `b` takes the next step. The divisors are 15, 6, 3, and 0, giving result 3. Replacing `r.value` with `b` in the call would require evidence that `b < b`. The stored proof has the wrong type. An abstract user comparison returning a Boolean supplies no such proof either.

The Sigmal example uses the same observation twice. If `y < S k`, either `y` is `k` or `y < k`. To build the accessibility witness for `S k`, use the witness for `k` in the first case and one of its children in the second. To increment a remainder modulo `S k`, reset `y` to zero in the first case. In the second, `y < k` proves that `S y < S k`. The final `Eq.Refl` checks the result for these inputs. [Run the example](../running-compiler.md#using-a-decrease-proof)

The [standalone Agda fixture](../../examples/WellFounded.agda) checks the library expansion, constructs the accessibility and remainder witnesses, and reduces `gcd 21 15` and `gcd 21 0` by reflexivity. Run `agda --no-libraries WellFounded.agda` in a scratch directory containing the fixture.

A smaller number alone would justify termination even if it were the wrong remainder. For every dividend `a` and positive divisor `b`, the fixture also constructs a quotient `q` and proves `a = q × b + r` for the remainder `r` it returns. On the next dividend, it increments `r` if the result is still below `b`. When the increment reaches `b`, it sets the remainder to zero and increments `q`. Together with `r < b`, the equation identifies the Euclidean remainder.

### Why the result is a greatest common divisor

Write `d ∣ a` for a natural number `t` together with an equality `a = d × t`. The result `g` must divide both inputs, and every common divisor of the inputs must divide `g`. With divisor zero the algorithm returns `a`, which divides both `a` and zero. This also gives `gcd 0 0 = 0` under the same specification.

For positive `b`, use the quotient and remainder equation `a = q × b + r`. A divisor of `b` and `r` divides the sum on the right, hence divides `a`. Conversely, a divisor of `a` and `b` divides the prefix `q × b`. Removing that prefix from `a` leaves a multiple of the same divisor. Thus the recursive call on `b, r` has precisely the common divisors of the original inputs. Induction on the supplied accessibility witness establishes the result for every call.

The [divisibility proof](../../examples/GreatestDivisor.agda) constructs the multiplier in each direction. To remove a prefix, it starts with `d × u + r = d × v`. When both multipliers are successors it cancels one copy of `d` on each side. At `u = 0` the right-hand multiplier witnesses `d ∣ r`. At `v = 0` the sum can only be zero and `r = 0`. These arguments also work for `d = 0`. This gives the [rational validator](kernel-literals.md#rational-examples) a proof about all inputs to its gcd test.

### Two witnesses for the same input

The numerical result of this Euclidean algorithm is independent of which accessibility witness the caller supplies. To prove that, fix the divisor `b` and compare the two result functions on the same dividend `a`. Both branches inspect `divide a b`. At zero divisor they both return `a`. On a nonzero divisor they call their respective continuations with the same remainder, the same decrease evidence, and the same next dividend `b`.

The general argument has one premise about `step`. Choose a relation expressing agreement of results at each input `x`. Suppose `step x f` and `step x g` agree whenever `f y edge` and `g y edge` agree for every smaller `y` and every `edge : R y x`. To compare two calls, open their accessibility witnesses. For each edge, induction on the first witness gives agreement between the two child calls. The premise then gives agreement at `x`.

For Euclid the relation is equality of numbers at each dividend. The [fixture](../../examples/WellFounded.agda) checks that premise and proves the resulting equality for arbitrary inputs and witnesses. It needs neither function extensionality nor equality between accessibility witnesses. Both continuations receive the same decrease evidence. A step that inspects that evidence requires a separate argument before a compiler can erase it. At an opaque witness, kernel reduction can still stop. A backend that omits the witness would also have to justify its replacement computation under the [lowering rules](../compilation.md#erasure-and-storage-at-an-entry-point).

### Computing gcd before the prelude is available

The prelude must supply a gcd test before it can export `Rat`. The natural family and its recursor already suffice to implement Euclid’s algorithm. This version uses a bound on the number of steps and needs no accessibility witness in the program.

The [compile unit](../../examples/bounded-euclid.sigmal) takes the standard `Nat` from [`.naturals`](../../examples/naturals.sigmal) and returns a function. The [compiler example](../running-compiler.md#computing-a-bound-before-code-generation) uses that function to compute a bound before generating machine code.

```sigmal
{{#include ../../examples/bounded-euclid.sigmal}}
```

For divisor `S k`, start a counter at `k`. Each tick subtracts one, except that a tick at zero resets the counter to `k`. For division by 3 the successive values are 2, 1, 0, 2, 1, 0. Subtracting each from 2 gives remainders 0, 1, 2, 0, 1, 2.

The [arithmetic proof](../../examples/BoundedEuclid.agda) shows that the counter plus the remainder from the division proof above always equals `k`. At a wrap the previous remainder was `k`. At any other step the counter decreases by one as the remainder increases by one. This proves that `rest a k` returns the same remainder as the `value` field returned by `divide a (Nat.S k)`.

The second argument of `gcd` bounds the number of Euclidean steps. For all `a` and `b` with `b ≤ n`, `run n a b` gives the same result as the version that recurses on accessibility. At `b = 0` both return `a`. For `b = S k` the remainder is at most `k`, so the next call fits the smaller bound. The induction covers every dividend because the old divisor becomes the next dividend.

Using the dividend as the bound fails. For inputs 1 and 5, one step reaches `run 0 5 1` and returns 5. Starting at `run 5 1 5` gives 1. A rational validator using the shorter bound would reject the reduced fraction 1/5.

The [term fixture](../../examples/EuclidTerm.agda) uses the natural recursor at two constant motives. Counting and subtraction produce a `Nat`. Recursion on the step bound produces a function of type `Nat -> Nat -> Nat`, so each step can change both arguments. The [reduction proof](../../examples/EuclidEvaluation.agda) follows the checked term on all numeral inputs. It links this version to the [rational test](kernel-literals.md#computing-the-rational-test).
