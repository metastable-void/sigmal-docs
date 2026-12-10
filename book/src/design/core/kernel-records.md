# Kernel rules for records

A record type binds a variable for each field. Looking up a field on a record substitutes projections of that record for the earlier field variables. For example, if `d` has fields `A : $ { 0 }` and `default : A`, the type of `d.default` is `d.A`. This rule also works when `d` is a variable and its contents are unknown. [Dependent fields](type-system.md#records-and-dependent-fields)

## Terms and scope

The following forms extend the [kernel term grammar](kernel.md). The keys in these forms have normalized to concrete `Sym` values. The labels `A` and `default` below stand for those symbols. A [generic key justified by equality evidence](index.md#generic-projection-keys) can reach this form after branch refinement.

```text
(RecT [(k₁, x₁, A₁), …, (kₙ, xₙ, Aₙ)])
(rec R [(k₁, v₁), …, (kₙ, vₙ)])
(get r k)
```

In `RecT`, field binder `xᵢ` scopes over the types of subsequent fields. The public key `kᵢ` survives renaming its binder. In `rec`, the annotation `R` names the whole record type. Each initializer is a term in the surrounding context. The [surface initializer scope](syntax.md#scope-of-record-initializers) elaborates earlier fields to fresh local definitions. A later initializer can use one of those bindings even though the core `rec` entries introduce no binders of their own. Storage offsets and foreign field order are specified at the [ABI boundary](../ffi.md#foreign-record-layout).

## Formation, introduction, and projection

1. **Record type.** Start in the enclosing context. For each field, check that its key is distinct from all preceding keys and that its type belongs to a universe. Extend the context with the fresh field variable at that type. For concrete finite field levels, the record type belongs to their maximum, taking zero for an empty list. A reference to a later field binder is out of scope.
2. **Record value.** Reduce `R` to a record type. Require one initializer per declared key, with no duplicate or extra key in the core literal. Visit fields in the type's declaration order, looking up each initializer by key. Check `vᵢ` against `Aᵢ[v₁/x₁, …, vᵢ₋₁/xᵢ₋₁]`. The literal has type `R`. The order in which the elaborator supplied the key-value pairs does not affect this judgment.
3. **Projection.** Infer the type of `r` and reduce it to a record type. Look up `kᵢ`. Start from `Aᵢ` and substitute `(get r kⱼ)` for each earlier field variable `xⱼ`. The resulting term is the type of `(get r kᵢ)`. An absent key fails checking. Projecting a literal reduces to the initializer for the matching key. Projecting a variable can remain stuck at a known type.

All substitutions preserve binding. A checker can keep a substitution environment instead of repeatedly copying terms.

## Structural comparison

First check that each record type is well formed in its own declaration order. Require equal key sets. Compare the types at matching keys by conversion, identifying the field binders by key and preserving the identities of outer variables. One way to perform the comparison is to normalize each field type in its own context, representing earlier field variables by neutral references to their keys in *this* record. Compare those terms with corresponding field references identified. A nested record introduces its own binders, even if it reuses a key from the enclosing record. Two literals at the same record type compare at corresponding keys by conversion of their initializers.

For example, `A : $ { 0 }`, `item : A`, and `count : Nat` permit `count` to move before `A`. Moving `item` before the field it refers to fails formation. Replacing the type of `item` with `Nat` changes the record type. In the original, `item` refers to a bound type that can vary with the record.

## A projection with a dependent result

Assume checked declarations `Nat : (U 0)` and `zero : Nat`. Let `R` abbreviate this core type. The variable `a` binds the type of the second field.

```text
(RecT [(A, a, (U 0)), (default, v, a)])
```

The first field type belongs to `(U 1)` and the second to `(U 0)`, so `R : (U 1)`. In a context containing `d : R`, the following term checks with type `(get d A)`.

```text
(get d default)
```

Take `d` to be `(rec R [(default, zero), (A, Nat)])`. Substituting into the second field's type gives `Nat`, so the initializer `zero` checks. The projection reduces to `zero`, and its type reduces to `Nat`. Replacing `zero` with `(U 0)` fails the initializer check. Replacing the key `default` with a second `A` fails the key check before projection.
