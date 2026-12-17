# A two-byte format and its proof

This example connects a pure parser, a proof about its result, and a function a C or Wasm caller can use. The [wire format](ffi.md#encoding-constructor-values-at-a-foreign-boundary) stores `None` as the two bytes `00 00` and `Some b` as `01 b`. A different tag or nonzero padding after tag zero is a decoding error.

## The compile unit

The resolver supplies seven fields at `.wireInputs`. They are the standard `U8`, `Unit`, `unit`, `Option` and `Result`, a local identity family `Eq`, and a checked function `sameByte : U8 -> U8 -> Bool` that compares unsigned byte values exactly. The comparison’s body is available for conversion. The unit returns two functions and a theorem about them. [Sigmal source](../examples/option-codec.sigmal)

```sigmal
{{#include ../examples/option-codec.sigmal}}
```

In the `None` arm of the proof, the two comparisons of zero with zero reduce to `True`. In the `Some(b)` arm the tag comparison first gives `False` for one against zero and then `True` for one against one. The payload comes back as the same bound `b`, so reflexivity proves the result even before a caller supplies a byte. An opaque comparison with the same function type leaves the match stuck. Using that comparison would require explicit evidence and a proof that uses it. [Program equality and kernel conversion](typeclasses.md#equality-dictionaries)

A consumer given this unit as `.codec` can bind `&{ Option; U8; } = .wireInputs;` and then apply `.codec.roundTrip (Option.Some U8 255)`. Its local bindings come from its own resolver root. Checking the proof needs the same transparent definitions whether the producer comes from source or a [checked interface](checked-interfaces.md#checking-a-separately-supplied-value). The round trip says what happens to bytes produced by `encode`. A decoder that also accepts `00 FF` can still satisfy it.

A second property rules out those extra encodings. Whenever `decode w` succeeds with `x`, encoding `x` gives back exactly `w`. The [Agda fixture](../examples/OptionWire.agda) proves both properties for the two-byte value model. It represents a byte by one of 256 inhabitants and uses exact comparison. Splitting on the tag and, for tag zero, the padding byte leaves exactly 257 accepted pairs.

## Checking the foreign caller’s observations

The test adapter borrows exactly two initialized bytes for a successful read. Its C signature is `uint32_t decode_option(const uint8_t *input, size_t len)`. When `len` differs from two it returns 258 before accessing the pointer. At length two it requires both bytes to be readable for the call. On wasm32 the pointer is an offset in the instance’s supplied linear memory. The test uses these scalar results.

| Input (hex) | Returned word |
| --- | --- |
| `00 00` | 256 for `None` |
| `01 00` through `01 FF` | 0 through 255 for `Some` |
| `00 FF`, `02 00`, or any other malformed pair | 257 |
| Length zero, one, or greater than two | 258 |

The matching test export, `uint32_t encode_option(uint32_t value, uint8_t *out)`, writes the two bytes and returns 2 for a value from 0 through 256. Its caller lends a writable two-byte range on that path. For any other value it returns zero without accessing `out`. These numbers belong to the fixture’s ABI. The Sigmal functions use ordinary constructors.

The [C caller](../examples/check-option-wire.c) supplies all 65,536 possible pairs and compares each result with an independent expectation. It also encodes every successful result and checks both bytes. The same caller passed against a [freestanding Rust implementation](../examples/option-wire.rs) on native x86-64 and bare wasm32. Allowing any padding byte after tag zero made both runs fail, even though every encoder-produced pair still round-tripped. A separate Wasm caller decoded `01 FF` from the last two bytes of a one-page memory. A length-one call starting at the end of that memory returned 258 without trapping.

To replay the native test, put the Rust and C files in one directory and run the following commands.

```sh
rustc --edition=2021 --crate-type=lib --emit=obj -C opt-level=2 -C panic=abort option-wire.rs -o codec.o
cc -std=c11 -O2 check-option-wire.c codec.o -o check-wire
./check-wire
```

For bare Wasm, compile the Rust file with `--target wasm32-unknown-unknown` and the C file with a freestanding wasm32 C compiler. Link both objects with `wasm-ld --no-entry --export=check_option_wire`. Calling that export must return zero. The C caller uses its own two-byte arrays in the instance’s linear memory.

The [reference compiler test](#running-the-reference-compiler) runs the same callers against exports built from the checked producer and an adapter with these grants. The Agda proof concerns the pure functions. The native and Wasm tests exercise concrete pointer, length, and result representations.

## Running the reference compiler

Run `sh compiler/check.sh --llvm` with the [embedded backend prerequisites](running-compiler.md#building-the-embedded-backends) and a Clang build that targets wasm32. Set `CLANG` to select the executable. The test uses the same [producer](../examples/option-codec.sigmal) and [C caller](../examples/check-option-wire.c) as the independent fixture below.

The [resolver unit](../examples/option-inputs.sigmal) re-exports `Option` and `Result` from `.std.core` and defines its own nominal `Eq`. It compares bytes by widening each operand and comparing two unsigned words. The [consumer](../examples/option-words.sigmal) can pass a value of `.std.core.Option U8` straight to the encoder. It specifies the expected signature of the codec and converts its results to words for the foreign callers.

```sigmal
{{#include ../examples/option-words.sigmal}}
```

The left side of the requested equality applies the exported decoder to the output of the exported encoder. Replacing the producer’s law with `Eq Out (ok x) (ok x)` still gives a valid proof in the producer. The consumer rejects the changed claim before it requests machine code. It also rejects a producer that proves the original claim and then exports a different encoder. The claim must hold at an unknown `x`, where the checker cannot yet reduce either function by choosing a constructor.

The consumer makes two functions available to the [C adapter](../examples/option-adapter.c).

| Function | Input | Result |
| --- | --- | --- |
| `decodePair` | A tag and payload as unsigned words | The decoder’s result code. Either input above 255 gives 257. |
| `encodePair` | A payload from 0 to 255, or 256 for `None` | The tag times 256 plus the payload. Inputs above 256 give 65536, outside the two-byte range. |

The adapter checks the length before reading either input byte. It checks for the out-of-range result before writing either output byte. Storing the tag first and the payload second fixes the byte order independently of native endianness. The Sigmal functions call the checked `encode` and `decode`. A [runtime choice](running-compiler.md#choosing-a-function-while-reading-bytes) of constructor or record reduces to selections on scalar values during emission.

On x86-64 the host links the ordinary C caller against the generated shared library. For Wasm the [test script](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/option.sh) supplies the C caller itself as a link input. The exported `runWire` returns its status through a [single imported call](running-compiler.md#linking-a-separately-compiled-function). The linked module has no imports.

Both callers must accept exactly 257 of the 65,536 pairs. Changing the encoder’s tag for `Some` to 2 breaks the proof and produces no object. Accepting nonzero padding after tag zero preserves the proof, but both callers then return 1 for the first mismatch at `00 01`.

## Running the callers from the Sigmal source

Run `sh book/src/examples/check-option-source.sh` from the repository root on an x86-64 Linux host with a C compiler, a wasm32-capable Clang, WABT, and Rust with the `wasm32-unknown-unknown` target. The script reads the unit printed above. [Replay script](../examples/check-option-source.sh)

The [fixture reader](../examples/read-option-codec.rs) evaluates each definition with a fresh variable for every parameter. A match on a constructor selects its arm. A match on a variable stays stuck and keeps its evaluated arms. In `roundTrip`, the reader refines `x` to each constructor, applies `Law`, and requires both sides of the resulting equality to reduce to the value named by the arm’s `Eq.Refl`. At `Some(b)` both sides reach `ok (some b)` with `b` still a variable.

The reader evaluates the returned record in field order and checks that its keys are exactly `encode`, `decode`, and `roundTrip`. It checks the parameter and result annotations against the adapter’s types. The functions it tests and translates are the values of those fields. A local alias of `encode` works. Exporting a different encoder that always writes tag 2 fails even if the original definitions of `Law` and `roundTrip` remain untouched.

The adapter builds the [requested theorem](checked-interfaces.md#checking-the-theorem-the-caller-asked-for) from those two functions and the standard types and constructors supplied by the resolver. It checks both the declared result of `roundTrip` and the match motive with `x` still unknown. It then checks the witness for `None` and for `Some(b)` with a fresh byte `b`.

Why check the claim before splitting on `x`? Replace the body of `Law` with `Eq Out (ok x) (ok x)`. Both original proof arms still work. But at an unknown `x`, the requested left endpoint `decode (encode x)` contains a stuck match. It does not convert to `ok x`. The changed unit proves a different theorem. An alias of the original `Law` still passes.

Encoding `Some` with tag 2 and returning `ok none` from the last successful arm of `decode` both break the `Some` arm. So does a proof arm that claims `ok none`. A `None` arm that proves a different equality fails, as do a match without its `None` arm, a motive over a scrutinee that is not a variable, and a projection of an undeclared field. With the `--opaque` flag, `sameByte` never reduces, and the `None` arm fails because the tag comparison stays stuck.

The reader translates the normal forms of `encode` and `decode` to Rust and appends the adapter with the two C signatures above. With rustc 1.100.0, the C caller returned zero on x86-64 Linux and through the bare Wasm export, whose module has no imports. The script then changes the first `False => invalid;` to `False => ok none;`. The reader accepts this unit, because every encoded value still round-trips. Both callers return 1 at the pair `00 01`. The round-trip proof alone does not make the decoder reject extra encodings.

This reader handles byte numerals, annotated lambdas, records and projections, constructors of four known families, and matches with at most one binder per arm. It requires a one-argument definition for each export and a proof by an explicit match on the argument with the declared motive. It diagnoses a partially applied constructor in the scrutinee and an equality missing an endpoint. The reader compares first-order values under corresponding binders. It checks the proof’s motive and arms separately. Comparing functions or two stuck proof terms requires a more general checker. The [reference compiler](#running-the-reference-compiler) checks this producer with the same frontend it uses for other Sigmal programs.

### Checking the branches the encoder never reaches

The encoder always puts zero after tag zero. Replace the decoder’s response to nonzero padding with `Result.Err U8 Unit unit`. The round trip still succeeds on both constructors. But this arm returns `Result U8 Unit`, where the other arm returns `Result MaybeByte Unit`. Translating both error values as Rust’s `Err(())` would hide the discrepancy.

Before emitting Rust, the reader infers the type of each normalized function body and compares it with the export signature. For a match that remains in the body, it checks the scrutinee’s family, gives each pattern variable its type from the constructor parameters, and compares the result types of all arms. An intermediate `Result U8 U8` gives both `Ok` and `Err` a byte field, even inside a function that returns `Result MaybeByte Unit`.

The [script](../examples/check-option-source.sh) checks that the wrong error type produces a diagnostic and no Rust output. It also tests a valid decoder with an inner match whose two arms return `Option.None U8`. Neither arm supplies a payload from which Rust could infer the type. The reader emits `Option::<u8>::None` and both target callers pass.

The [common result type rule](core/type-system.md#checking-a-match-result) still applies when the scrutinee is known. For example, `^ (sameByte 0 0) { True => invalid; False => 7; }` reduces to `invalid`. Its two arms would return a result and a byte. The reader rejects the match.

The reader checks each definition and the final expression in two passes. The first keeps every arm of an ordinary match even at a known constructor. The second evaluates the expression normally. Both passes use the same type comparison. Only ordinary evaluation supplies values to later definitions, the proof comparison and the generated Rust. Replacing `7` above with `ok none` makes the match check and leaves the generated Rust identical to that for `invalid` alone.

### Checking an argument the function discards

Define `zero = \ (a : U8) -> U8 = 0;` before `encode` and write `payload = zero unit;` in its `None` arm. The call reduces to `0`, so the proof and every test of the generated bytes could still pass. The [application rule](core/kernel.md#why-the-application-and-let-equations-preserve-types) requires a byte at the call. The reader rejects `unit` there.

For a call to a helper, the reader checks each data argument against its parameter type before substitution. Even an unused binding such as `saved = zero unit;` fails. It also checks the result of a named helper against its annotation when it opens the definition.

For `zero = \ (A : $ { 0 }) (a : A) -> U8 = 0;`, applying `zero U8` fixes the next parameter’s type to `U8`. Inside `Some(b) => zero U8 b;`, the scrutinee supplies the type of `b`. Passing a byte succeeds and passing the payload of `Option Unit` fails.

### A match that selects a constructor to call

In the decoder’s padding check, `ok` is `Result.Ok MaybeByte Unit` and `none` has type `MaybeByte`. Consider the following replacement for `invalid`.

```sigmal
(^ (sameByte 0 0) { True => ok; False => 7; }) none
```

The comparison selects `ok`, but the other arm supplies a byte. Before reducing the match, the reader checks that the alternatives agree on a function type, then checks `none` against the common parameter type. It can infer that function type for a constructor with all its type arguments and one remaining field. Even if the caller discards the result, the call must check.

| Alternative to `ok` | Result of checking the call |
| --- | --- |
| `Result.Ok MaybeByte Unit` | Both arms accept `none` and give `Out`. |
| `Result.Err MaybeByte Unit` | The result type would agree, but `Err` requires a `Unit` argument. |
| `Result.Ok MaybeByte U8` | Both arms accept `none`. Their result types disagree on the error type. |

Two different constructors can have the same type. Both `Result.Ok U8 U8` and `Result.Err U8 U8` take a byte and return `Result U8 U8`. The ordinary pass selects the actual constructor for the proof and generated code. Switching the selected arm changes the result on the same byte.

### Calling a constructor through a record field

A projection needs the type of the whole record. The reader rejects this call for the same reason it rejects the direct call above.

```sigmal
(^ (sameByte 0 0) {
    True => &{ f = ok; };
    False => &{ f = 7; };
}).f none
```

Even if both arms supply `ok`, they must agree on the [other fields](core/kernel-records.md#structural-comparison) too. The [script](../examples/check-option-source.sh) checks a case where the arms write the fields in opposite orders. In the `Some` arm the pattern gives `b` type `U8`, the same type as the byte in the `None` arm.

```sigmal
(^ (some 3) {
    Some(b) => &{ f = Result.Err MaybeByte Unit; tag = b; };
    None => &{ tag = 0; f = Result.Err MaybeByte Unit; };
}).f unit
```

With this replacement the reader emits exactly the same Rust as it does for `invalid`. Removing `tag` from one arm or changing its value to `unit` in just one arm breaks the common record type.

The fixture needs a concrete choice before it can emit the call. It rejects a choice between helper functions or partially applied `sameByte` calls. A record that survives into the generated code can contain only runtime data.

### Selecting a type argument

A constructor can take a type from a field too. In this example both alternatives for `A` live in `$ { 0 }`. They can name different types.

```sigmal
Result.Err MaybeByte ((^ (sameByte 0 0) {
    True => &{ A = Unit; };
    False => &{ A = U8; };
}).A) unit
```

The comparison selects `Unit`, so `unit` checks as the payload. Changing `U8` to `7` leaves the selected type alone but gives the two records incompatible field types. The script requires a diagnostic and no Rust output for this error and for a byte in place of a constructor.

The reader also checks type arguments inside `Option` and `Result`, in record field types, and at calls to helpers with a parameter declared at `$ { 0 }`. A constructor still needs a type the reader can reduce. An unknown byte comparison cannot choose that type for it.

### Checking a definition before using its value

Move the expression above into the definition of `invalid`. If the reader saved only the reduced result, the decoder would see `Result.Err MaybeByte Unit unit` even with `A = 7` in the other arm. The first pass reports the error at `invalid` before the decoder can use it. This follows the [rule for a closed match](core/kernel-inductives.md#checking-the-branch-a-closed-match-will-skip).

A helper can hide the same error even if nothing calls it.

```sigmal
saved = \ (x : U8) -> U8 =
    ^ (sameByte 0 0) { True => x; False => unit; };
```

The reader checks the body at a fresh byte `x` and rejects the `False` arm. It also checks helpers written inside a record. A unit can group the three checked functions in a record called `helpers` and return `helpers` or re-export its fields. Both versions produce the same Rust.

Partial application still works. For example, `equalZero = sameByte 0;` checks its first argument immediately. The reader rejects `sameByte unit` at the binding even if the program never supplies the second byte.

### When a numeral gets its type

In the encoder, `Wire` gives `tag` the expected type `U8`. Replacing `tag = 1;` with `tag = 100e-2;` works because the [exact value](core/source-literals.md#reading-a-numeral-at-an-expected-integer-type) is one. The reader rejects `1.5` because it has a fractional part and `2.56e2` because 256 exceeds the byte range.

Move the literal to a separate definition, `one = 1;`, and write `tag = one;`. Now `one` has already defaulted to `Nat`. With `one = 1.0;` it would have type `Rat`. The same rule applies to the field of `(&{ one = 1; }).one`. The fixture can store only bytes as numeric data, so it rejects even an unused definition of either kind. A helper’s result annotation can supply the missing type.

```sigmal
byte = \ (u : Unit) -> U8 = 1.0;
one = byte unit;
```

A match can supply a type before the projection. Try this initializer for the tag in the encoder’s `Some` arm.

```sigmal
tag = (^ (some 1) {
    None => &{ x = 1.0; };
    Some(n) => &{ x = n; };
}).x;
```

Here `n : U8` fixes the type of `x` in both arms, in either order. If both arms use bare numerals, projecting `.x` cannot make the surrounding `tag` annotation apply to those earlier initializers.

The reader checks each reference to an earlier field at the type its initializer established. In `(&{ n = 1; m = ^ (some 1) { Some(b) => b; None => n; }; }).m`, the `None` arm refers to a natural. The other arm supplies a byte. Writing `1` directly in the `None` arm lets the arms agree on `U8`. The fixture can leave an unrelated numeral in a discarded field, but every numeric field of a record that it saves or projects must have a byte type.

### Checking the signature and the claim

Try this [computed annotation](core/function-expressions.md#checking-an-annotation-that-computes-a-type) in place of `Wire` in the encoder’s result type or the decoder’s parameter type.

```sigmal
(^ (sameByte 0 0) { True => Wire; False => U8; })
```

Both arms supply types. With the transparent comparison the match reduces to `Wire` and the reader emits the original Rust. Changing `U8` to `7` makes the annotation fail even if the comparison always selects `Wire`. With the opaque comparison the reader still checks both arms. The original match stays stuck, so the reader cannot establish that the signature uses `Wire`.

A parameter can name its universe through a binding. In the following definition, the reader reduces `Small` to determine what kind of argument `select` expects.

```sigmal
Small = $ { 0 };
select = \ (A : Small) (x : A) -> A = x;
saved = select U8 7;
```

The call returns `7`. Passing `7` as the first argument fails because it is a byte. Passing `Small` there fails because `$ { 0 }` itself lives one level higher.

The same check applies inside `Law`. In `Eq Out (decode (encode x)) (ok x)`, the reader checks that `Out` is a data type and that both endpoints have that type. In `Eq.Refl Out (ok x)`, it checks the type and the single endpoint. Only then does it compare reduced terms for the round trip. Substituting `(^ (sameByte 0 0) { True => ok x; False => 7; })` for `ok x` in the claim fails with either comparison.

### Checking equality proofs in helpers

Try adding this definition before `encode` in the unit.

```sigmal
bad = \ (u : Unit) -> Eq U8 0 1 = Eq.Refl U8 0;
```

The reader rejects `bad` even if the encoder never calls it. The witness proves `Eq U8 0 0`. Changing the last endpoint of the result type to `0` fixes the definition. Replacing its body with the byte `0` fails again. Both endpoints now agree, but a byte cannot serve as evidence.

The reader checks proof arguments the same way. A proof variable carries its declared equality. For an annotated match, each arm must prove its own case by reflexivity. The reader also applies the motive to the original variable and compares that claim with the expected equality. This catches a change to the motive that preserves every constructor case but changes the claim at an unknown input.

A call can change which equality a helper proves. Suppose `refl` takes `b : U8` and returns `Eq.Refl U8 b`. In `refl (^ (sameByte 0 0) { True => 0; False => 1; })`, the reader checks both arms at `U8` before substituting `0` for `b`. The result proves `Eq U8 0 0`. Putting `unit` in the `False` arm fails the argument check before the match reduces.

### Comparing two encoders under a binder

Suppose the exported encoder stays as written, but `Law` refers to a separately written copy. Replace the original binding of `Law` with these two definitions.

```sigmal
copy = \ (y : MaybeByte) -> Wire = ^ y {
    Some(byte) => &{ payload = byte; tag = 1; };
    None => &{ tag = 0; payload = 0; };
};
Law = \ (x : MaybeByte) -> $ { 0 } = Eq Out (decode (copy x)) (ok x);
```

At an unknown `x`, both encoders leave a match on `x`. The reader pairs the arms by constructor key and the record fields by field key. Inside `Some`, it compares `b` and `byte` as references to the corresponding payload binders. That correspondence ends with the arm. Both definitions give the requested claim.

Now let both encoders match on their argument again inside `Some`. Suppose one returns the outer payload and the other returns the inner payload in the nested `Some` arm. They agree on every input a caller can supply. At the unknown argument, the nested matches still contain references to different binders. The [conversion rule](core/kernel.md#conversion-in-this-fragment) distinguishes them, so the proof of the modified claim cannot stand in for the requested one.

### Selecting the comparison through the resolver

The reader asks for the root field written in the opening binding. Its command-line resolver supplies `wireInputs`. The `--opaque` flag selects the version with an opaque comparison. The evaluator learns whether `sameByte` can reduce from that binding alone.

The test `the_root_selects_the_comparison` replaces the direct lookup with two in-memory tables. One maps a root field to a revision. The other holds the available inputs. Revision 1 has the opaque comparison and revision 2 exposes the body.

| Request | Result |
| --- | --- |
| Select revision 2 at `.wireInputs`. | The generated Rust matches the direct lookup byte for byte. |
| Select revision 1 at the same key. | The `None` arm fails as it does with `--opaque`. |
| Keep that selection but open `.api` bound to revision 2. | The generated Rust again matches the original. |
| Select revision 3, which the second table lacks. | The provider reports that revision 3 is unavailable. Neither older revision can replace it. |
| Request `.missing`, which the first table lacks. | Resolution reports an absent field. |
| Select revision 2 again. | The earlier failures leave the result unchanged. |

An unrequested field also selects revision 3. Its missing input affects none of the checks. The two fixture values stand for already checked records. The test covers [selection before retrieval](compile-units.md#selecting-a-unit-before-fetching-its-source). Verifying the library declarations and reproducing a linked artifact through independent storage providers still require the reference implementation.
