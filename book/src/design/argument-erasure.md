# Erasing arguments after specialization

A universe argument can matter twice in the same call. In the following unit, `u` fixes the universe of `A` and supplies the value of the `seen` field. The unit opens `Nat` from the standard prelude and returns the function together with its seed. [Producer source](../examples/level-report.sigmal)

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

## Erasing a permit that still owes a return

Suppose an owning scope receives a pair of independently owned permits. Each permit occupies zero payload bytes on this target. One belongs to the left issuer and the other to the right issuer. Each issuer expects one return. The body chooses which permit to move into its result. Here `p` is the pair, and `Kept` has one constructor for each permit type.

```sigmal
^ keepLeft {
    True => Kept.Left p.left;
    False => Kept.Right p.right;
}
```

The scope’s explicit resource handler returns the remaining permit on normal exit, before delivering the result. The caller records a mark and then returns the permit it received. Both returns complete synchronously and succeed in this example. Checking the match constructs no issuer event. The events arise when the handler executes the computation. [Partial moves](owned-fields.md#moving-one-field-of-a-record) · [Scope-exit cleanup](ownership.md#scope-exit-cleanup)

| Choice | At producer exit | Caller’s next event | On releasing the result |
| --- | --- | --- | --- |
| Keep left | Return right | Mark | Return left |
| Keep right | Return left | Mark | Return right |

The lowered producer can omit the pair’s empty payloads from its internal call and return the selected side as a Boolean. Its consumer can then call the correct issuer. The checked transfer accounts for who owns each permit. If two results are live, each must retain its own choice or the consumer must be able to recover it. For example, keep left in the first call and right in the second. After the mark, releasing the results in their original order must return left and then right. Using the most recent choice for both would return right twice.

A specialization that knows the side can call the issuer directly. Across a boundary that accepts either result, the implementation must preserve enough information to distinguish the two calls to the release operation. It can use a tag, a captured issuer, or a specialized continuation if the agreed calling convention permits it. The empty payload alone conveys no such information. [Zero-stride elements](buffers.md#elements-with-zero-storage-stride) · [Published ABI versions](ffi.md#published-abi-versions)

The [Rust fixture](../examples/permit-erasure.rs) implements the owning pair and the lowered calls. A separately compiled [C caller](../examples/check-permit-erasure.c) supplies the issuer callbacks and their log. The caller passes a C Boolean for the side and lends a live, aligned `uint32_t` log exclusively for each call. It checks the two traces above and all four pairs of choices in both release orders. From a directory containing both files, run the native check as follows.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 permit-erasure.rs -o permits.o
cc -std=c99 -O2 check-permit-erasure.c permits.o -o check-permits
./check-permits
```

For bare wasm32, compile both objects for that target and export the same check.

```sh
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 permit-erasure.rs -o permits.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c99 -O2 -c check-permit-erasure.c -o caller.o
wasm-ld --no-entry --export=check_permits permits.o caller.o -o permits.wasm
wasm-interp permits.wasm --run-all-exports
```

The native caller exited with zero and the Wasm export returned zero. As a control, pass the second result’s tag to both final calls in the C caller. Both targets then report 2 at the trace comparison.
