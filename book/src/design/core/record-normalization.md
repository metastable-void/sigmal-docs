# Termination with dependent records

When checking a projection such as `r.item`, the [record checker](kernel-records.md#checking-a-complete-record-from-raw-terms) may have to reduce a type that mentions `r`. Even a checker that accepts only closed compile units must handle such open types under binders.

**Every well-typed term in this fragment is strongly normalizing.** The [Agda proof](../../examples/RecordNormalization.agda) covers finite universe levels, dependent functions, transparent local definitions and dependent records with resolved keys. It allows β, let and projection contractions anywhere, including inside unused initializers and annotations. Conversion compares records by key at every depth. The checker expands local definitions separately.

The proof first reduces the problem to closed types in `U 1`. It then shows that the representation of each such type used for comparison is strongly normalizing. This gives a [decision procedure for raw interfaces](#deciding-a-raw-claim). Inductive elimination, computed keys and inferred higher levels lie outside this proof.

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

So a successful run on the unused binding gives one on `C`. Each enclosing product or local binding then gives one on its body, down to the original open `T`. Conversely, termination on all well-formed types already covers the closed ones in `U 1`. The [unused binding argument](kernel-records.md#why-termination-on-types-covers-terms-too) also covers arbitrary checked terms.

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

It now suffices to prove strong normalization for the representations of closed types in `U 1`. We need the source typing derivation because the wrapper alone gives no evidence that the field types form a valid telescope.

## Interpreting a type

Consider a call `f x`. Knowing that `f` and `x` each terminate tells us too little. In the example above, `D` is already normal, yet `D D` contracts to itself. The proof associates each type with a stronger condition on terms, called a **reducibility candidate**.

Every [candidate](../../examples/RecordCandidates.agda) has three properties.

1. Every member is strongly normalizing.
2. A strongly normalizing variable, or a strongly normalizing chain of calls and projections headed by a variable, belongs to the candidate. This lets the proof work under binders.
3. If a strongly normalizing term takes a head step to a member, the original term also belongs. The [head-step lemma](#when-a-head-step-suffices) supplies the required termination evidence from the children and the result.

For a [function](../../examples/ComputableFunctions.agda), require strong normalization and one more property. For every argument in the domain candidate, the call belongs to the candidate for the result type at that argument. For a lambda, the proof checks the body at every such argument and uses the third property to go back from the substituted body to the call.

For a [universe](../../examples/CandidateUniverses.agda), membership means the term is itself a strongly normalizing type with an interpretation. At stage zero the proof interprets no universe constants. Stage `n + 1` adds `U n` using the interpretations built at stage `n`. The proof can reuse an interpretation at a higher Agda level. The Sigmal type keeps its exact universe index.

### A record with two declaration orders

Suppose a function accepts a record of type `S` and its caller supplies a record of type `R`.

```text
R = { X : U 0, Y : U 0, transform : X → Y }
S = { Y : U 0, X : U 0, transform : X → Y }
```

The [record candidate](../../examples/ComputableRows.agda) for `R` requires each projection of `r` to belong to its field’s candidate in declaration order. In particular, `r.transform` must take arguments at `r.X` to results at `r.Y`. At the end of the declaration the remaining obligation is strong normalization of `r` itself. This also covers the empty record.

To use the record at `S`, start with membership for the **whole** record at `R`. Walk `S` in its own order. For each field, [look up the same key](../../examples/CandidateRows.agda) in the complete evidence for `R`. Compare the two field types after substituting the same receiver `r` for both receiver binders. This works even [when a dependency reduces away](kernel-records.md#when-a-field-dependency-reduces-away). The proof never tries to put both declarations in a common dependency order.

The [agreement proof](../../examples/ComputableTypes.agda) shows that two interpretations of convertible types accept the same terms. It compares the derivations directly, including when they use different universe stages. For a record it uses the lookup argument in each direction. For a product it transfers the argument to the other domain and compares the result types at that same argument.

### Checking the initializers first

For a literal, using a projection to justify its own initializer would be circular. The [literal proof](../../examples/ComputableEntries.agda) proceeds in three steps.

1. Use each initializer’s typing derivation, with the preceding values substituted into its expected type. Check the annotation separately. Exact key coverage gives strong normalization of **every** initializer, including any field a later projection discards.
2. Combine those results to establish strong normalization of the entire literal. Source bindings between initializers have already become [local definitions in written order](kernel-records.md#exchanging-entries-in-a-typed-term).
3. Establish membership for each projection. It contracts to the selected initializer. Earlier projections in its type contract to the same values used in step 1, so agreement lets the proof use the initializer at the projected type.

## From typing to termination

The [fundamental lemma](../../examples/RecordNormalization.agda) proceeds by induction on the typing derivation. Replace the variables by terms in their assigned candidates. The [substitution](../../examples/ComputableEnvironment.agda) must also respect every local defining equation. The resulting representation belongs to the candidate for its assigned type. This proves termination of the term. Whenever the proof needs termination of an annotation, it uses the annotation’s own typing derivation.

Apply the lemma in the empty context to a closed type in `U 1`. Membership gives strong normalization of its representation. The [simulation](#reductions-in-the-comparison-representation) transfers that result to the source type. Removing the enclosing binders and the unused binding recovers strong normalization of the original open term.

## Deciding a raw claim

A caller may submit an ill-typed term, including one that would loop if evaluated. The [checker](kernel-records.md#checking-a-complete-record-from-raw-terms) asks for reduction only on types it has already established in a valid context. Strong normalization supplies a finite allowance for each such request. The [bound for the whole check](../../examples/NestedBudget.agda) follows the path selected by the answers. Computing this bound can itself require performing the checks.

The [decision procedure](../../examples/RecordDecisions.agda) runs the bounded checker at that allowance. It returns a derivation or a proof that the claim has no derivation. The latter relies on [completeness of the checks](kernel-records.md#why-a-failed-check-rules-out-other-declarations). For example, a literal with the sole field `3 : U 0` containing the empty record type passes a claim that projection `3` has type `U 0`. Changing just the projection key to `4` gives a refutation.

An implementation may still impose a resource limit. Reaching that limit leaves the claim undecided.
