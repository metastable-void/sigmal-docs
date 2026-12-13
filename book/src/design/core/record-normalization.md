# Termination with dependent records

When checking a projection such as `r.item`, the [record checker](kernel-records.md#checking-a-complete-record-from-raw-terms) may have to reduce a type that mentions `r`. Even a checker that accepts only closed compile units must handle such open types under binders.

**The open question** is whether the reducer always finishes on a well-formed type. For the finite fragment with functions, local definitions and dependent records at resolved keys, the question has an equivalent form. Does the reducer finish on every `T` with `T : U 1` in the empty context? The equivalence is proved below. The [termination argument for functions](finite-normalization.md) alone does not settle either form.

## Closing the context

Start with a type `T` in a valid context. Remove the last entry and put it around `T`. Repeat until the context is empty.

| Last entry | Enclosing type | Level if `T : U i` and `A : U j` |
| --- | --- | --- |
| Assumption `x : A` | `(x : A) → T` | `max(j, i)` |
| Definition `x : A = v` | `let x : A = v in T` | `i` |

A definition must keep its initializer. Checking `T` may have used the equation `x = v`. Both entries bind exactly one variable, so references in `T` keep their positions. The two rows cover every [context entry](kernel.md) in this fragment, including the assumptions introduced while checking a record declaration.

For example, suppose `X : U 4` and `Y : U 4 = X`. Take `T` to be `let Z : U 4 = Y in Z`. Closing the context gives the following type `C : U 5`.

```text
(X : U 4) → let Y : U 4 = X in
            let Z : U 4 = Y in Z
```

Now form `let ignored : U 5 = C in U 0`. The whole type belongs to `U 1` because the body is `U 0`. The [example](../../examples/InitializerBudget.agda) exhausts two steps and finishes in three. The reducer contracts the binding of `Z`, then the binding of `Y`, then the unused outer binding. The low level of the result places **no bound on levels inside the term**.

### Recovering the run on a subterm

The [reducer](../../examples/RecordConversion.agda) visits the immediate subterms from left to right before trying the outermost contraction. It does this even under binders. A variable stays inert during this traversal. [Expansion of local definitions](kernel-records.md#finding-the-record-type-behind-an-alias) is a separate operation.

The [allowance proof](../../examples/InitializerBudget.agda) recovers a finite allowance for every immediate subterm from a successful run on its parent. If all children are already normal, each needs zero steps. Otherwise the first step changes one child, leaving all its siblings untouched. Apply induction to the remaining run. Add one step to the allowance recovered for the changed child. This works because the step inside the child is exactly the one its own reducer would choose.

So a successful run on the unused binding gives one on `C`. Each enclosing product or local binding then gives one on its body, down to the original open `T`. Conversely, termination on all well-formed types already covers the closed ones in `U 1`. The [unused binding argument](kernel-records.md#why-the-termination-premise-covers-terms-too) also covers arbitrary checked terms.

## One reduction order and all reduction orders

Strong normalization means that every sequence of ordinary contractions is finite. It implies termination of the checker’s strategy. The [accessibility proof](../../examples/RecordAccessibility.agda) follows the step the reducer chooses at each term to obtain a finite allowance. The same closing argument works for strong normalization because every step in a subterm is also a step inside its parent.

The converse fails on raw terms. Here `D` abbreviates a lambda whose body applies its argument to itself. These are intentionally ill-typed examples.

```text
D = λ (w : U 0) → w w

let y : U 0 = D in
    let x : U 0 = y y in U 0
```

With `y` still a variable, `y y` is inert. The checker’s strategy discards the inner binding and then the outer one. Contracting the outer binding first gives `let x : U 0 = D D in U 0`. Now the initializer can reduce to itself forever. The [test](../../examples/HeadExpansion.agda) checks both reduction orders and confirms that replay rejects the original claim at `U 1`.

### When a head step suffices

A head step contracts a call of a lambda, a local binding or a projection from a literal. It may follow the function of a call or the receiver of a projection to find that contraction.

Suppose `t` has a head step to `u`. If `u` and **all immediate subterms of `t`** are strongly normalizing, then so is `t`. For instance, projecting one field can discard work in every other field and in the annotation. The example above shows why checking only the result of a head step would be insufficient.

The [proof](../../examples/HeadExpansion.agda) considers any competing first contraction inside a child. It either reaches `u` directly or leaves a head step whose result is reachable from `u`. Contracting inside an argument can change several copies after substitution, so the proof uses a [parallel step](kernel-records.md#how-projection-interacts-with-function-reduction) to account for all copies. A discarded argument can leave the result unchanged. In that case the step still made progress in the children. Induction on their reductions covers both cases.

## Reductions in the comparison representation

The [representation used for comparison](kernel-records.md#comparing-nested-declarations-by-key) collects a declaration’s field types under a single receiver binder. A reference to a preceding field becomes a projection. For example, take fields `X : U 0` and `item : (let Y : U 0 = X in Y)`. With receiver `r`, the second type is represented by `let Y : U 0 = r.X in Y`. The contraction that exposes `X` in the declaration exposes `r.X` in the representation.

- [From the term to its representation](../../examples/CodeTermination.agda), each ordinary contraction gives exactly one ordinary contraction. Shifting variables and substituting projections preserve a contraction even deep in a field type.
- [From the representation to the term](../../examples/CodeReflection.agda), each ordinary contraction also has a source step. The wrapper cannot contract. Substituting a projection from a fresh variable cannot introduce a lambda or a literal at the head of a reference.

Consequently a term with a representation is strongly normalizing exactly when its representation is. Exchanging entries is part of conversion. Counting exchanges as contractions would let two entries trade places forever.

It would therefore suffice to prove strong normalization for the representations of all closed types in `U 1`. The source typing derivation matters here. The wrapper alone gives no evidence that the original field types formed a valid telescope. This strong-normalization proof remains open.
