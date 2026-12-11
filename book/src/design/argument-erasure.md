# Erasing arguments after specialization

A universe argument can matter twice in the same call. In the following unit, `u` fixes the universe of `A` and supplies the value of the `seen` field. The unit returns the function together with its seed. [Producer source](../examples/level-report.sigmal)

```sigmal
{{#include ../examples/level-report.sigmal}}
```

Suppose the resolver exposes this unit as `.reporter`. A consumer can use the [explicit lift from level zero to one](core/universes.md#a-lift-as-an-ordinary-library-type) to pass the same natural-number payload at two levels.

```sigmal
api = .reporter;
small = api.report 0 Nat api.seed;
large = api.report 1 (Lift01 Nat) (up01 Nat api.seed);
&{
    first = small.seen;
    second = large.seen;
    firstItem = small.item;
    secondItem = down01 Nat large.item;
}
```

The result has `first = 0`, `second = 1`, and both items equal to 42. Both calls also return 42 in their `seed` field. A compiler can specialize each call and put a constant in `seen`. If it instead generates one function whose only input is the unwrapped payload 42, that function cannot recover which of the two levels to return. The same constraint applies to a closure that returns `seen` after its creator has returned.

The level can exceed a target word. Consider this call with `api` still in scope.

```sigmal
big = api.report 0x1_0000_0000_0000_0000
                 ($ { 0xffff_ffff_ffff_ffff })
                 ($ { 0xffff_ffff_ffff_fffe });
big.seen
```

Each universe argument here lives in the next universe. The type argument lives at 2⁶⁴, and the item has exactly that type. The result is the natural number 2⁶⁴. Reducing the level modulo 2⁶⁴ would return zero. The [universe fixture](../examples/UniverseBounds.agda) checks both lifted calls and the result for every level of the form `S (S n)`, including this one. A program can expose such a result through a foreign boundary only with an agreed [representation for the value](ffi.md#logical-binding-description).

## Keeping the outcome of a comparison

Suppose every row in the [symbol-keyed list](collections.md#searching-a-list-by-a-symbol-value) stores a `Nat`. On a successful comparison the source function transports that natural along an equality of keys. Equality elimination proves that the transported natural equals the stored one for every witness. In the reflexivity arm both sides reduce to that value. Conversion may still leave the transport stuck when the witness is opaque.

At this specialization, a lookup can use a Boolean to distinguish a hit from a miss. On a hit it returns the stored natural directly. On a miss it continues with the tail. For any list and key, induction on the list gives the same optional result as the source lookup, provided the Boolean records the outcome of the supplied test.

A caller comparing numeric zero with the sole key `NatSym 0` in a list containing 17 gets `Some 17` with the exact test. The test that recognizes only text keys gives `None` on the same input. Replacing both tests with machine key equality would change the second call. [Erasure proof and both results](../examples/PacketLookup.agda)

This proves preservation of the pure return value. A separately compiled test still uses its published result representation. Changing an internal representation requires accounting for any storage or cleanup the chosen calling contract makes observable. [Erasure at an entry point](compilation.md#erasure-and-storage-at-an-entry-point)

## Checking which arguments a residual function needs

After type checking and choosing runtime representations, consider a pure function body expressed with naturals, variables, functions, application, local definitions, and natural-number recursion. A backend can try a proposed change to the body's arguments as follows.

| Choice for an original argument | Translation of a reference to it |
| --- | --- |
| Keep its runtime slot | Read the corresponding slot in the smaller environment. |
| Omit it at a specialization with known natural value `n` | Return the exact numeral `n`. Selecting this specialization requires establishing that the original argument equals `n`. |
| Omit it with unknown value | Decline this translation if the body still refers to the argument. |

Under a lambda or local binding, extend the correspondence with the new binder and shift the older references. For example, if the body returns a lambda that reads the outer level, retaining the lambda's own parameter cannot satisfy that read. The translator can keep the outer value in the closure or substitute the level known at specialization.

The [checked translation](../examples/RetainedArguments.agda) returns a smaller term and a derivation for every successful translation. The proof follows the [evaluator](core/kernel-inductives.md#evaluating-closed-natural-number-programs) through application, local definitions, and every iteration of a recursor. Related closures carry corresponding bodies and captured environments. Applying them to related arguments yields related results. At `Nat`, related results are the same numeral. For inputs that agree with the choices in the table, evaluation before and after translation gives that numeral.

This test is sufficient for removing slots in this fragment. For example, `{ ignored = u; x }` still mentions `u`, and the test declines to omit an unknown `u`. The evaluator returns `x` for every `u`. Once an optimizer removes the unused pure initializer, the translation can omit the slot. Checking type-dependent layouts, safe captures, observable cleanup, and storage limits remains part of the [entry contract](compilation.md#erasure-and-storage-at-an-entry-point).
