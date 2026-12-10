# Compile units and imports

A compile unit evaluates to an arbitrary value in any universe. It consists of zero or more local definitions followed by an optional expression. When present, that final expression gives the unit its value. An empty unit or a trailing definition with no final expression yields [the standard `unit` constructor](core/kernel-inductives.md#unit). Its definitions are lexically scoped. A [block expression](core/syntax.md#block-expressions) uses the same binding and result rules in a nested scope. Sigmal has no source-language module construct or global namespace.

For example, with `+` bound to natural-number addition, a unit can return an increment function directly.

```sigmal
\ (x : Nat) -> Nat = + x 1
```

If that unit is available as `.inc`, another unit can evaluate `.inc 41` to obtain `42`. A unit whose final expression is `Nat` supplies a type. A unit whose final expression is the following record supplies two fields.

```sigmal
zero = 0;
&{
  start = zero;
  next = .inc;
}
```

A consumer can project `start` and `next` from this value. The binding `zero` is local to the unit. Returning a record is one way of choosing which names to expose. Passing a value between units is separate from exporting a native or WebAssembly symbol across an [ABI](ffi.md).

A unit can return the [universe-generic identity function](core/universes.md#functions-over-finite-universe-levels) as its final expression.

```sigmal
\ (u : Nat) (A : $ { u }) (x : A) -> A = x
```

If the resolver supplies this unit as `.id`, a second unit can return `&{ id = .id; }`. Given that record as `.api`, a consumer can use `.api.id 0 Nat 3` to obtain `3` and `.api.id 1 ($ { 0 }) Nat` to obtain `Nat`. Both projections select the same function.

## Returning a locally defined type

A unit can return a type defined inside a block, including one whose constructors mention an outer argument. The local binding leaves scope at the closing brace. The returned value still carries the checked family and the arguments captured by its definition.

```sigmal
makeBox = \ (A : $ { 0 }) -> $ { 0 } = {
    Local = #@{} { Wrap : A -> Local; };
    Local
};
makeBox
```

Suppose the resolver supplies this unit as `.boxes`. A consumer can use the returned family without the producer's local name.

```sigmal
Small = .boxes Nat;
Flag = .boxes Bool;
box : Small = Small.Wrap 7;
^ box { Wrap(n) => n; }
```

The result is `7 : Nat`. Both calls to `.boxes` reach the same anonymous brand site. The constructor in `Small` takes a `Nat`; the one in `Flag` takes a `Bool`. Checking `b : Flag = box;` therefore fails. Calling `.boxes Nat` again yields the same type as `Small`.

To close a result, substitute transparent local bindings into its type where needed and retain a checked declaration for each local family the result still references. Abstract the free enclosing variables required by that declaration or its interface, together with the variables needed by their types, in dependency order. Apply the captured arguments to the declaration and to its constructor and eliminator references. Here `Small.Wrap` already carries the brand and `A = Nat`, so its only source argument is the payload. The consumer needs the resulting declarations and dependencies for [separate checking](#checking-a-separately-supplied-value). It needs no access to the producer's lexical scope. Any runtime borrow captured by a returned value still has to satisfy its [ownership contract](ownership.md#ownership-at-a-compile-unit-boundary).

### Passing a nominal type through a record

A producer can return a record containing a type and the operations available on it. Suppose `.idOps` supplies this record type, with `Nat` in scope.

```sigmal
&{ T : $ { 0 }; make : Nat -> T; read : T -> Nat; }
```

A producer can choose a nominal record for `T` and use its public field in the implementation of `read`.

```sigmal
UserId = &@{} { value : Nat; };
ops : .idOps = &{
    T = UserId;
    make = \ (n : Nat) -> UserId = &{ value = n; };
    read = \ (u : UserId) -> Nat = u.value;
};
ops
```

Given that producer as `.userIds`, the following consumer returns `7`.

```sigmal
readBack = \ (ops : .idOps) (n : Nat) -> Nat = ops.read (ops.make n);
readBack (.userIds) 7
```

Inside `readBack`, `ops.make n` has type `ops.T`. Projecting `(ops.make n).value` there fails because the parameter's interface specifies no fields for `T`. With a second parameter `other : .idOps`, `other.read (ops.make n)` also fails. Its argument has type `ops.T`, and the checker expects `other.T`. A caller with an equality proof can explicitly transport the argument.

For the concrete producer above, reduction exposes `UserId` and its public field. A theorem of type `Eq Nat (readBack ops n) n` for every implementation would need a law relating `read` and `make`. Their function types alone admit an implementation of `read` that always returns zero. [Nominal destructuring](core/syntax.md#destructuring-nominal-values) · [Equality evidence](core/type-system.md#conversion-and-proofs)

## Importing a theorem

Suppose the resolver supplies the [function over a dictionary of facts](core/type-system.md#host-supplied-evidence) as `.fromFacts`. Then `.fromFacts 0 (&{ zero = Eq.Refl Nat 0; })` proves `Eq Nat 0 0`. Replacing the first argument with `1` fails because the same proof cannot fill a field of type `Eq Nat 0 1`. An executable host dictionary with only a declaration for that field also leaves the premise outstanding.

A consumer can pass the premise on explicitly. The following unit returns a theorem whose type exposes `p`, even though the imported function receives the evidence inside a record.

```sigmal
\ (n : Nat) (p : Eq Nat 0 n) -> Eq Nat 0 n
= .fromFacts n (&{ zero = p; })
```

The [proof replay rules](core/index.md#checking-an-imported-declaration-again) specify how a consumer checks imported evidence, including when a dependency keeps its name but changes its definition.

## Checking a separately supplied value

A consumer checking the same logical unit revision under the same profile must obtain the same type, conversion judgments, and usable constructors whether the resolver supplies source or checked core. A checked interface identifies the unit's result and type, and carries or references the declarations needed by the consumer. What must travel depends on the use.

| Consumer use | Information needed |
| --- | --- |
| Typecheck a call | The checked function type, including dependent parameter and result types, and the declarations needed for conversion. |
| Reduce a transparent definition in a type or specialize a static argument | Its checked body and the definitions needed by that reduction. Machine code alone cannot decide a static argument. |
| Replay a compact literal | Its checked carrier, the profile’s validation and expansion, and the dependencies of the ordinary value. A [byte-key proof](core/kernel-literals.md#replaying-a-proof-from-another-unit) exercises both representations. |
| Construct or eliminate a value of an imported family | The checked parameter and index telescopes, result universe, constructor keys and signatures, and the self and local-symbol references they use. Recheck which fields contain recursive children under the declaration's own self binder before deriving its recursor. |
| Use a nominal record's public fields | Its brand and checked wrapper and payload interface. Preserve the introduction and projection elaborations of the producing type. |
| Expand a wildcard binding | The complete immediate key set from the checked record type and the dependent types of the projections it introduces. |
| Apply an imported proof or use an ownership grant | The proof's explicit premises and transitive evidence, or the safe interface's [checked usage of the same typed interface](ownership.md#one-typing-judgment-with-usage-information), respectively. |

For example, let `.ids` and `.again` resolve to the same revision of a unit returning `&@{} { value : Nat; }`. With `Nat` in scope, this consumer returns `7` through either resolver representation.

```sigmal
x : .ids = &{ value = 7; };
y : .again = x;
y.value
```

If `.again` instead names a *different logical unit* with identical source, checking the initializer of `y` fails. If both producers intentionally use the same imported key for the same payload, the initializer checks. A consumer can also qualify a constructor of a returned inductive family directly. When `.vectors` supplies the book's `Vec`, `.vectors.Nil Nat` has type `.vectors Nat 0`. The consumer gains a lexical name for that value only by binding it or importing a record field.

Compare two builds of the *same* logical `.ids` unit. The first defines `User = &@{} { value : Nat; };` and a sibling `version = 1;`, then exports both in a record. In the second, spell the same declaration `User = &@ @{} { value : Nat };`, add a doc comment, and change `version` to `2`. An imported value of the first `User` still has the second `User` type. In either build, adding `Order = &@{} { value : Nat; };` creates a distinct type. Replacing that initializer with `Order = User;` makes it an alias. The two builds can have different dependency snapshots and different output bytes.

A cache hit must preserve these judgments. Check or replay a missing dependency when it becomes necessary. If the required evidence cannot be recovered, report that the use could not be checked. A resolver may still supply an explicitly opaque execution binding wherever its checked interface permits one. [Proof replay](core/index.md#checking-an-imported-declaration-again) · [Stable local symbols](core/type-system.md#identity-of-a-local-symbol) · [Safe interfaces](ownership.md#what-a-safe-interface-must-preserve)

### Replaying two nominal types with the same payload

Let `.src` expose the following producer from source and `.iface` expose its checked result. Both identify the same pinned logical unit. The result exposes its type fields transparently. [Producer fixture](../examples/nominal-sites.sigmal)

```sigmal
{{#include ../examples/nominal-sites.sigmal}}
```

The call to `twice` passes one type. Substituting its argument for both occurrences of `T` preserves that one introduction. In `separate`, each field introduces a type of its own. All three types have the same payload.

Check two clients separately. Check the first against the source and retain its result as `.made`.

```sigmal
s : .src.shared.first = &{ value = 5; };
a : .src.separate.first = &{ value = 7; };
b : .src.separate.second = &{ value = 11; };
&{ shared = s; first = a; second = b; }
```

In a fresh checker, load the producer’s checked interface and expose this second client as `.read`.

```sigmal
&{
    shared = \ (x : .iface.shared.second) -> Nat = x.value;
    first = \ (x : .iface.separate.first) -> Nat = x.value;
    second = \ (x : .iface.separate.second) -> Nat = x.value;
}
```

A third unit combines the two checked clients.

```sigmal
&{
    shared = .read.shared (.made.shared);
    first = .read.first (.made.first);
    second = .read.second (.made.second);
}
```

The result has fields `shared = 5`, `first = 7`, and `second = 11`. Checking `.read.first (.made.second)` or `.read.first (.made.shared)` separately must fail. If a reader interchanges the two independent sites, comparisons inside its copy still distinguish them. The call `.read.first (.made.first)` exposes the swap because its argument and parameter come through different clients.

An implementation can reorder its private site table if each reference still resolves to its producer’s introduction. The [Agda fixture](../examples/LocalSiteReplay.agda) checks a three-site table before and after renumbering. Swapping two resolved introductions changes the result. Erasing their origins during substitution loses the distinction between one introduction used twice and two independent introductions. Given the correspondence to binders, the fixture shows how to form each key from the owner’s normalized body and recover the same result on replay. [Forming keys from the normalized declaration](core/type-system.md#referring-to-a-site-in-its-own-normalized-declaration)

### Replaying a function with a transparent type dependency

Suppose a producer supplies a type `T : $ { 1 }`. A consumer claims to return a function of type `T -> $ { 0 }` and supplies the core body for `\ (x : T) -> $ { 0 } = x`. Whether that body checks depends on what the producer supplies.

| Dependency available on replay | Result |
| --- | --- |
| `T : $ { 1 } = $ { 0 };` | Accept. The body has type `T`, which unfolds to the declared result type. |
| `T : $ { 1 } = ($ { 0 } -> $ { 0 });` | Reject the consumer. The producer’s new definition still has its advertised universe, but a product cannot convert to `$ { 0 }`. |
| Only an opaque assumption `T : $ { 1 }` | Reject the consumer. Its body would have to typecheck for an arbitrary such `T`. |
| `T : $ { 0 } = $ { 0 };` | Reject the producer’s declaration. Its initializer lives in `$ { 1 }`. |

The [finite-kernel replay fixture](../examples/FunctionNormalization.agda) checks all four outcomes. Its input is the [ordered context, claimed result type, and result term](../examples/FunctionChecking.agda). It validates the needed declarations in order, checks that the result type has a universe, then checks the supplied term at that type. Opaque assumptions remain premises of the judgment. The fixture begins after decoding and resolving declaration references.

### Replaying a proof about a target-sized word

Suppose `.target.Word` supplies a checked unsigned word type and `.target.wrappingInc` supplies its transparent wrapping increment. These paths are example bindings for numeric carriers recognized by the profile. In one build the resolver supplies the 32-bit type and operation. In another it supplies their 64-bit counterparts. Both types live in `$ { 0 }`. With `Eq` in scope, check the same source in each build.

```sigmal
W = .target.Word;
x : W = 0xffff_ffff;
y = .target.wrappingInc x;
p : Eq W y 0 = Eq.Refl W y;
&{ value = y; proof = p; }
```

At 32 bits, `x` is the largest word and `y` reduces to zero. The proof checks. At 64 bits, the literal still fits, but `y` reduces to 4,294,967,296. The proof then fails. For comparison, changing the initializer of `x` to `0x1_0000_0000` makes the 32-bit build fail earlier, at the literal. These outcomes use the supplied wrapping operation. Natural-number arithmetic stays exact.

A consumer on a 64-bit host can replay the original 32-bit proof. Its interface must identify the producer’s carrier and operation, including the width on which they depend. If the consumer can recover those inputs, it checks the proof at the original type. To use its value at the wider word type requires a conversion. Zero-extending the original `y` gives a 64-bit zero. Zero-extending `x` and then incrementing it gives 4,294,967,296. Executing a compiled call at either width also requires backend support for the chosen representation.

The [Agda fixture](../examples/TargetWord.agda) uses a vector of exactly *w* bits as the payload. It proves that increasing the width by adding high zero bits preserves the represented natural number. It also checks that a successful increment adds exactly one and that carry past the last bit occurs precisely on the all-ones vector. In this fixture a packed payload supplies one bit per position. Its decoder rejects a 32-bit sequence supplied as a complete 64-bit payload. [Interface literal rules](core/kernel-literals.md#replaying-a-payload)

## Resolver

In reproducible mode resolution supplies one [identified input snapshot](compilation.md#comparing-build-inputs) even when the storage provider allows concurrent updates.

A resolver supplies the root for dot-starting projections. Given that root, `.std.core` means projecting `std` and then `core`. A binding such as `core = .std.core;` binds the resulting value by the ordinary binding rule. A dot-starting expression can appear anywhere a value is expected. A bare dot has no value of its own.

The resolver determines how to obtain the units and values represented by the root. One implementation might read files, another might fetch objects from object storage, and another might read rows from a relational database. The language assumes no filesystem, including on the development host. Record keys in an import do not prescribe paths, filenames, or a storage protocol. The reference compiler also accepts linker inputs and delivers artifacts without a filesystem. [Embedding the reference compiler](compiler-library.md)

Resolution must be deterministic for the same input units, resolver configuration, and target. Resolution supplies values for type checking and compilation. Resolving a name introduces no runtime lookup by that name. Switching between resolvers that supply the same logical identity and checked input for each consulted lookup preserves the artifact bytes in [reproducible mode](compilation.md#reproducible-builds) when the other build inputs agree.

### Requests, dependencies, and cycles

For each accessed field of the resolver root, obtain its logical identity, its type, and the input needed to check or replay its value. Check the portions of the root's record interface needed for that projection, including any earlier field on which the selected type depends. Applying further projections to the value uses ordinary record typing. A resolver can supply these parts on demand. A program using `.lib.parse` makes no assumption that every other root field is a small type or even that the entire root can be materialized as a source expression.

An absent key fails resolution of the requested path. A value present at the path but failing its claimed type fails checking. Neither failure can turn into a runtime lookup. Within a successful check, all uses of one identified definition must agree, including uses through alternate root keys.

A resolver can implement an override table that falls back to a base table when a key is absent. Suppose the base supplies `7` for `.seed`. A confirmed miss in the override selects 7. If the override table cannot answer, the base value alone cannot establish what `.seed` denotes. Conversely, an override that supplies `9` settles this lookup even if the base is offline. The compiler needs the outcome of the logical lookup under the resolver’s declared policy. [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup)

The first profile rejects cycles in the dependency graph needed to check an entry unit. An edge from A to B means that A needs B's checked type, value, or definition to check A. A mention inside a function body can introduce such an edge even if the function never executes. Account for import paths used during normalization as well as direct source references. Report the cycle with the logical keys or identities that form its chain.

For example, with A importing B and B importing an alias for A, checking the entry A fails with the chain A, B, A. With A importing B and C, both importing the same D, checking A can reuse D and succeeds if the declarations check. Concurrent requests for D are insufficient evidence of a cycle. The error requires a path of dependencies back to a unit on that path. A resolver can use files, rows, or objects for both cases. The [snapshot rules](compilation.md#comparing-build-inputs) additionally pin the inputs in reproducible mode.

### When a resolver redirects a dependency

Check the complete result of `Entry` under each of the roots below. Every root supplies the same five logical units with the same source bytes. The keys `.left` and `.right` always select `Left` and `Right`.

| Logical unit | Source |
| --- | --- |
| `Entry` | `&{ first = .left; second = .right; }` |
| `Left` | `.pickL` |
| `Right` | `.pickR` |
| `Seven` | `7` |
| `Nine` | `9` |

| Target of `.pickL` | Target of `.pickR` | Required outcome |
| --- | --- | --- |
| `Seven` | `Nine` | `first = 7`, `second = 9` |
| `Nine` | `Seven` | `first = 9`, `second = 7` |
| `Seven` | `Seven` | Both fields are 7. Either reference can reuse the checked `Seven`. |
| `Right` | `Seven` | Both fields are 7. The chain through `Right` ends at `Seven`. |
| `Right` | `Left` | Reject. The dependency chain `Left → Right → Left` closes a cycle. |

The first two roots even reach the same set of units. A cache that revalidates just those five source bodies could return yesterday’s fields in the wrong order. When reusing `Entry`, account for which unit each consulted lookup selected, including the lookups made while checking `Left` and `Right`. A pinned resolver root that determines those selections can establish the same fact. The provider can keep its internal redirects private. [Build inputs](compilation.md#comparing-build-inputs)

If two workers start on `Left` and `Right`, the first answer `.pickL → Right` can make one worker depend on the other. It does not yet establish a cycle. If the second answer is `.pickR → Left`, waiting for either worker to finish would leave both waiting forever. Report the dependency chain. With `.pickR → Seven`, both checks can finish. A single-threaded checker can distinguish the same cases by following each dependency to a completed unit or a repeated logical identity on its current path.

The [Rust fixture](../examples/resolver-aliases.rs) supplies both lookup answers in memory. It checks all sixteen assignments of the two keys to the two forwarding units or the two numbers, in both response orders. A partial answer stays pending unless the known links already settle it. Every reported cycle visits actual dependency edges and ends where it started. Run it with `rustc --edition=2024 resolver-aliases.rs -o check-aliases` and `./check-aliases`.

### Looking up a root field with an imported local symbol

Let `KeysA` and `KeysB` be distinct logical units with identical source.

```sigmal
first = @{};
second = @{};
&{ first = first; second = second; }
```

A resolver can use the four returned local symbols as root keys. Give `KeysA`'s two keys values 7 and 11, and `KeysB`'s two keys values 9 and 13. Give the text key `first` the value 17. The client `.@{ .pick.first }` obtains a record at `.pick`, projects its `first` field, and uses the resulting symbol for a second root projection. The producer's checked interface must preserve the introduction that symbol denotes. The two source copies can share parsed text, but their four sites still belong to their respective logical units. [Local symbol identity](core/type-system.md#identity-of-a-local-symbol)

In each row, `.again` selects `KeysA`. Each result column checks a separate client.

| Record supplied at `.pick` | `.@{ .pick.first }` | `.@{ .pick.second }` | `.@{ .again.first }` |
| --- | ---: | ---: | ---: |
| The record from `KeysA` | 7 | 11 | 7 |
| The record from `KeysB` | 9 | 13 | 7 |
| A unit forwarding `KeysB.second` as `first` and `KeysA.first` as `second` | 13 | 7 | 7 |
| A unit supplying `TextSym "first"` in both fields | 17 | 17 | 7 |

The forwarded field retains its original symbol even though its public name and position changed. A resolver can use private handles for the producer and its sites if both ends of the lookup agree on their meanings. Replaying a checked unit in a fresh request must recover the same logical keys under that request's mapping. [Separate checking](#checking-a-separately-supplied-value)

Suppose `.pick` selects `KeysB` and the provider confirms that the root lacks the local key returned by `.pick.first`. The client reports a missing key, even with the text field `first` present. A provider unable to answer that lookup leaves it unresolved. Retrying with a complete answer can still yield 9. A reproducible request pins the selection at `.pick`, the producer inputs it uses, and the lookup under the resulting key. [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup) · [Build snapshots](compilation.md#comparing-build-inputs)

If the selected local key routes back to the entry being checked, the entry depends on the key producer and on itself. The cycle is `Entry → Entry`. The key producer can finish independently. If `.pick` itself routes back to the same unfinished entry, the self-dependency arises while obtaining the record. These are dependencies of the check. Independent inputs can be fetched in any order.

The [Rust and C fixture](../examples/local-key-lookup.txt) begins with checked record fields and checks the result at `Nat`. Its C caller changes the resolver rows and repeats the checks with the two producer handles exchanged. The Rust library takes a callback with a request-specific context. On a successful call this adapter invokes the callback twice, passing each key and reply by value. One reply can refer to the single unfinished entry in the fixture. The public compiler ABI and the representation of site identities can use other encodings.

```sh
split-file local-key-lookup.txt inputs
cd inputs
rustc --edition=2024 --test lookup.rs -o rust-check
./rust-check
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 lookup.rs -o lookup.o
cc -std=c11 -O2 caller.c lookup.o -o check-keys
./check-keys
```

To exercise the same callback across the Wasm C ABI, build a module with both the caller and the Rust function.

```sh
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 -Ctarget-feature=+bulk-memory lookup.rs -o lookup-wasm.o
clang --target=wasm32-unknown-unknown -std=c11 -O2 -ffreestanding -mbulk-memory -c caller.c -o caller.o
wasm-ld --no-entry --export=check_roots lookup-wasm.o caller.o -o keys.wasm
wasm-interp keys.wasm --run-all-exports
```

The C caller passed on x86-64 System V and bare wasm32 at optimization levels zero and two. The Wasm build used bulk memory and exported `check_roots`, which returned zero without host imports. Reconstructing a local key from a record's first producer handle and the selected field number failed the forwarding case.

### Dots and embedded zeros in resolver keys

Suppose the resolver root supplies the standard core and the five lookups below. Each expression is a separate compile unit. Run each through both the Rust and C interfaces.

| Compile unit | What the resolver supplies | Expected `Nat` |
| --- | --- | --- |
| `.a.b` | Root field `a` holds a record with field `b`. | `11` |
| `` .`a.b` `` | One root field has the three-scalar text name `a.b`. | `12` |
| `.x` | A root field has the one-scalar text name `x`. | `13` |
| `` .`x\0y` `` | The text name contains `x`, U+0000, and `y`. | `14` |
| `.@{ .std.core.BytesSym b"x\x00y" }` | The byte key contains `78 00 79` (hex). | `15` |

The computed projection `.@{ .std.core.TextSym "a.b" }` also gives `12`. Its normalized key is one field name. Splitting that name on the dot would select the nested field and return `11`.

Repeat with a second root that omits only the byte key. The last unit fails resolution, while the quoted text key still gives `14`. With a third root that omits only the three-scalar text key containing U+0000, the quoted lookup fails and the byte key still gives `15`. In each case the provider confirms absence.

The compiler can fetch the record at `.a` and project `b` locally. A provider can also represent fields with opaque handles or database rows. Whichever side looks up the key must preserve the symbol and the boundary between projections. Joining names with dots, truncating them at the first zero, or discarding the symbol constructor would merge entries in this example. [Symbol identity](core/type-system.md#text-derived-symbol-identity)

### Using two resolver roots in one compiler

Suppose a compiler service checks the following source for two callers. Each supplies the standard `Nat` at `.nat` and its own value at `.seed`.

```sigmal
use = \ (x : .nat) -> .nat = x;
_ (.nat) = .seed;
use _
```

With `.seed = 7` the unit returns 7. With `.seed = 9` it returns 9. Interleaving those checks or running them in reverse order preserves both results. If a third root omits `.seed`, its check fails at that projection even after the first two succeed. The lexical registration belongs to this unit’s scope, and the root belongs to this check. A shared cache may reuse evidence for inputs that agree, including the type at `.nat`. Returning a previous value under the same path spelling alone would change the program’s result.

### Bootstrapping key notation

The front end can identify the three fields in `.std.core.TextSym` from their specified text-derived symbol values for `std`, `core`, and `TextSym`. These values are part of the contract between the resolver and the front end. Obtaining them does not recursively elaborate the source spelling of that path. The resolver can compare their [scalar sequences](core/type-system.md#text-derived-symbol-identity) directly.

The selected constructor must supply the standard pure mapping from text to those symbol values. A checked definition or an operation of the selected [kernel profile](core/index.md#trusted-reduction-rules) can provide it. An executable-only mapping that cannot normalize a required key fails that use. Once the constructor is available, bare and quoted key notation elaborate through the same resolver-rooted constructor as explicit source. A local binding named `TextSym` cannot change which constructor the notation uses.

A unit can also return a [local unique symbol](core/type-system.md#identity-of-a-local-symbol). Two consumers of that unit receive the same key. Re-export and specialization preserve the introducing site.

#### Two names exchanged by a resolver

Give a resolver root the canonical text keys `left` and `right`, holding 7 and 9 respectively. Supply the standard constructor at its bootstrap path. Checking `.left`, the quoted projection `` .`left` ``, and `.@{ .std.core.TextSym "left" }` must give 7 in each case. An implementation of the standard function can forward its argument to a checked constructor. Unfolding and applying that wrapper at `"left"` gives the same key.

Now keep the stored keys and values fixed and change only the function supplied as `.std.core.TextSym`. Have it exchange the keys for `"left"` and `"right"` and construct every other text key correctly. This function is pure, has type `Text -> Sym`, and still maps distinct texts to distinct keys. Yet its result on `"left"` selects 9. That result violates the standard binding’s contract. A conforming root must supply the text-tagged key with the original payload for each input. Checking only the signature or comparing two keys created by the same function misses this error. This case can be checked at a single concrete argument.

The same exchanging function is a valid user binding. Under a conforming root, a client that binds it as `chooseKey` can write `.@{ chooseKey "left" }` to request 9. The application computes an ordinary symbol value, and the explicit projection uses it. Storing the two rows in a database or interning symbols with private integers preserves the results if the resolver retains their logical keys. [Symbol constructors](core/type-system.md#symbols-and-static-keys)

## Bringing record fields into scope

`&{ ... } = expr;` binds the immediate named fields of a record in the current lexical scope. The three dots are a single wildcard in this binding pattern. The fields come from the static record type of `expr`. The right-hand side is evaluated once. A [nominal record](core/syntax.md#destructuring-nominal-values) supplies its public fields through the same projections. The original value keeps its nominal type.

For example, suppose the resolver supplies `.std.core.prelude` with exactly the fields `Nat` and `Bool`. Then

```sigmal
&{ ... } = .std.core.prelude;
```

desugars to the following bindings, where `preludeValue` stands for a fresh compiler-generated name.

```sigmal
preludeValue = .std.core.prelude;
Nat = preludeValue.Nat;
Bool = preludeValue.Bool;
```

The expansion binds each field through a projection of the same record, including when its type depends on an earlier field. Every text-derived key has a [quoted identifier spelling](core/source-tokens.md#quoted-identifiers), including the empty key. Reserved-looking keys such as `->` and `_` bind ordinary names. A nontext key or a duplicate binding in the current scope makes the whole wildcard binding fail. Bind the record itself and project the fields you want in that case. The wildcard opens only the record’s immediate fields.

Here the last line refers to the empty name. The unit evaluates to `7`.

```sigmal
r = &{ `` = 7; };
&{ ... } = r;
``
```

### Which fields a wildcard needs to know

A wildcard depends on the complete set of immediate keys in the checked record type. Returning the values of the fields the client mentions later cannot establish that expansion succeeds. For example, check this client against three versions of a unit available as `.bundle`.

```sigmal
busy = 9;
&{ ... } = .bundle;
picked
```

| Value returned by the producer | Result of checking the client |
| --- | --- |
| `&{ picked = 7; }` | The wildcard binds `picked` and the unit returns 7. |
| `&{ picked = 7; busy = 11; }` | The wildcard would introduce a second `busy` in this scope. Reject the binding. |
| `&{ picked = 7; @{ .std.core.NatSym 0 } = 11; }` | The numeric key has no text name for the wildcard to bind. Reject the binding. |

The client consisting only of `.bundle.picked` returns 7 for all three producers. Each producer here supplies a well-formed record. When a resolver delivers a checked interface in pieces, the wildcard client needs evidence that the field list is complete. That evidence can come from the checked record type even if the resolver stores field values separately. A failed read halfway through the list cannot establish that no other public field collides with `busy`. A cached wildcard expansion must account for this dependency when the producer changes. The ordinary projection client still checks the type and dependencies of the selected field. [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup)

## Standard library names

The standard library uses resolver-rooted names. `.std.core` provides the pure foundation, including symbol construction such as `TextSym`, on freestanding and hosted targets. The other standard library areas include `.std.low` for machine operations, `.std.alloc` for allocators, `.std.cap` for capability implementations, `.std.abi` for target ABI definitions, and `.std.high` for higher-level utilities. A stable library name does not imply that every target supplies the same devices or OS services.

### Checking source without an open prelude

The frontend obtains its standard declarations from the selected profile and resolver. Opening a prelude brings names into lexical scope. The following source forms work without that binding.

| Source form | What the frontend needs |
| --- | --- |
| A bare or quoted field key, as in `r.size` | The resolver-rooted `.std.core.TextSym` applied to the decoded name. The three segments of the constructor’s own path use the [bootstrap keys](#bootstrapping-key-notation). |
| A block or unit with no final expression | The checked [`Unit` family and its sole constructor](core/kernel-inductives.md#unit). Their standard names are `.std.core.Unit` and `.std.core.unit`. |
| A function with a decrease-proof clause | The [checked family and function](core/well-founded-recursion.md#surface-shorthand) at `.std.core.Acc` and `.std.core.wfRec`. |
| A numeral or a universe level | The [numeric carrier](core/source-literals.md#recognizing-the-expected-carrier) selected by the literal rules. The expression inside `$ { … }` checks at the profile’s `Nat`. |
| A text, byte, or C-string literal | The [carrier](core/source-literals.md#literal-contents) designated for that spelling, respectively `Text`, `ByteString`, or `CString`. |

For example, the following unit gives the local names `Nat` and `Rat` to the unit type and binds `unit` to seventeen.

```sigmal
Nat = .std.core.Unit;
Rat = Nat;
unit = 17;
&{ whole = 2; half = 0.5; block = {}; named = unit; }
```

The first two fields hold a natural two and the exact rational one half. The empty block returns the standard unit constructor. The field `named` holds seventeen because its initializer reads the local binding. Inserting `x : Nat = 2;` before the record makes the check fail. That annotation explicitly names the local alias of the unit type.

The standard operations `.std.core.NatSym` and `.std.core.BytesSym` are available to callers constructing keys explicitly. An ordinary numeral or byte string yields a value of its own carrier. For example, `r.@{ .std.core.NatSym 2 }` selects the field with the [numeric key](core/type-system.md#other-symbol-constructors) for two. On replay the consumer recovers the declarations on which the elaborated term depends. A producer’s lexical spellings alone cannot identify them. [Proof replay](core/index.md#checking-an-imported-declaration-again)

### ASCII names in the standard library

Every name in the standard `.std` interface uses ASCII. This includes every segment of a resolver path below `.std` and the named fields, constructors, and operations that the standard library exposes as its own vocabulary. Each such name is a text-derived symbol whose scalars are all in U+0000 through U+007F, and it must obey the ordinary rules for its use as a name. A byte-array symbol containing ASCII bytes is still a byte key and cannot serve as an ASCII text name.

For example, `.std.core.TextSym` is a valid standard name. Publishing an operation under `.std.core.⊕` would violate the standard naming rule, although `⊕` is a valid Sigmal identifier. A program may bind that name to a standard operation in its own scope. The restriction is on names supplied by `.std`. Calling `.std.core.TextSym "é"` still yields the Unicode key for U+00E9. Standard library operations can carry or return user-supplied non-ASCII keys as data. Quoting a standard name with escapes applies the same test to the decoded key. The all-ASCII source spelling `` `\u{e9}` `` still denotes a non-ASCII key.
