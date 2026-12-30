# Compile units and imports

A compile unit evaluates to an arbitrary value in any universe. A source unit consists of zero or more local definitions followed by an optional expression. When present, that final expression gives the unit its value. An empty source unit or a trailing definition with no final expression yields [the standard `unit` constructor](core/kernel-inductives.md#unit). Its definitions are lexically scoped. A [block expression](core/syntax.md#block-expressions) uses the same binding and result rules in a nested scope. Sigmal has no source-language module construct or global namespace.

For example, suppose the resolver supplies natural-number addition at `.addNat`. This unit binds two local names and returns an increment function. The selective binding takes `Nat` from the standard prelude. The next line gives `+` its meaning in this unit.

```sigmal
&{ Nat; } = .std.core.prelude;
+ = .addNat;
\ (x : Nat) -> Nat = + x 1
```

If that unit is available as `.inc`, another unit can evaluate `.inc 41` to obtain `42`. A unit whose entire source is `.std.core.prelude.Nat` supplies a type. A unit whose final expression is the following record supplies two fields.

```sigmal
zero = 0;
&{
  start = zero;
  next = .inc;
}
```

A consumer can project `start` and `next` from this value. The binding `zero` is local to the unit. Returning a record is one way of choosing which names to expose. Passing a value between units is separate from exporting a native or WebAssembly symbol across an [ABI](ffi.md).

## Raw byte units

A resolver can designate a compile unit as raw bytes. Importing it returns the immutable standard `ByteString` whose payload is exactly those bytes. The compiler does not decode, lex, check, or execute the payload as source. The same import and symbol rules apply to source and raw units; the resolver chooses the kind independently of the bytes or a file extension. An empty raw unit is `b""`, whereas an empty source unit returns `unit`. A raw unit containing the ASCII bytes `42` is `b"42"`, not the natural number `42`.

Both source and raw units may arrive as complete borrowed slices or from a [pinned stream](#streaming-a-pinned-unit). A stream can come from a file descriptor, an object store, flash, or another source of immutable bytes. Byte offsets and lengths must not wrap; a 64-bit target may accept units larger than 2 GiB when its storage and output formats support them. The language imposes no filesystem requirement or 2 GiB size boundary.

A compiler may keep a raw `ByteString` in external storage and load only the ranges a computation inspects. Its value is still the same byte sequence as an in-source literal. A build may place the bytes in read-only target data, with an explicit pointer and length for machine code. A target whose addressing or object format cannot represent that extent reports a target limit rather than silently narrowing the length. [Current reference limits](implementation-gaps.md#large-inputs-and-self-hosting)

A raw value can outlive the request that imported it. A compiler returning that value must retain either its exact bytes in compiler-owned storage or a readable handle that pins the bytes for the value's lifetime. If a later read fails or cannot establish that it belongs to the pinned revision, the operation reports a provider failure; it cannot yield a different byte. A compiler that cannot retain either form reports `SIGMAL_REQUEST_FAILED` before publishing the value. Checking whether two raw values convert requires comparing their bytes where the comparison depends on them. Equal lengths or matching digests alone do not establish definitional equality.

## Streaming a pinned unit

A lookup either confirms absence or selects one revision and its source or raw kind. A selected stream offers byte chunks in order and then confirms the end. An empty chunk is not the end; an immediate end is a present empty unit. The extent may be unknown until the end. A failed read, a lost selected revision, or a mismatch with a supplied extent or digest is a provider failure, not a missing unit. A complete borrowed slice follows the same rules as a stream with zero or one chunk.

A bounded self-hosted reader that accepts an empty chunk must either charge that response to a finite request allowance or return a pending state to its explicit handler. Repeated empty chunks never establish EOF or a successful check. This keeps each pure compiler step total without assuming that a provider makes progress.

The compiler may check a unit in one pass. Before releasing a chunk needed again, it must have either a replay guarantee for the selected revision or backing storage for its own copy. Before publishing a result based on a replay, it compares the complete pass's kind, byte count, and SHA-256 of its bytes in read order with the first pass. This verification digest is separate from the saved-interface snapshot digest. Range reads must also refer to that revision; the provider's pinned-range contract or retained storage must establish their contents. A changed replay is a provider failure. If another pass is needed and neither replay nor storage is available, the request reports `SIGMAL_REQUEST_FAILED` for unavailable resources. These rules permit a file-backed host and a freestanding host with external storage to use the same language semantics.

An absent replay or backing provider is an unavailable-resource request failure. Exhausting an explicit storage grant after a recoverable checkpoint is the separate `StorageIncomplete` result required by the [self-hosting contract](index.md#a-self-hosting-test). The current Rust and C APIs do not yet expose that result; they cannot claim this retry path.

A failure independent of every unread byte may end a request early. Otherwise observations from a prefix remain provisional, and an unrecovered read failure returns `SIGMAL_PROVIDER_FAILED`. A byte or work limit may stop the request as incomplete. A successful check, saved interface, or emitted artifact cannot use provisional source bytes. [Request outcomes](compiler-library.md#what-a-request-returns) · [Current storage gap](implementation-gaps.md#large-inputs-and-self-hosting)

## Using one import at two universe levels

The [producer](../examples/level-identity.sigmal) returns the [universe-generic identity function](core/universes.md#functions-over-finite-universe-levels) as its final expression.

```sigmal
{{#include ../examples/level-identity.sigmal}}
```

Supply the producer as `.id` and this [wrapper](../examples/level-api.sigmal) as `.api`.

```sigmal
{{#include ../examples/level-api.sigmal}}
```

The [consumer](../examples/level-client.sigmal) uses the same prelude as the producer. This check needs no target grants.

```sigmal
{{#include ../examples/level-client.sigmal}}
```

The producer’s `Nat` and the consumer’s `Count` denote the same type. A bare `Nat` in the consumer would need its own binding. The first call returns `3`. The second returns `Count` itself, since `$ { 0 }` lives in `$ { 1 }`. The final expression returns `3`.

Now give the consumer a parameter `api` with the same record type and replace `.api` by `api`. The signature still gives `number : Count` and `Selected : $ { 0 }`, so the partial application `again` has type `Selected -> Selected`. Checking `answer` requires `Count` to convert to `Selected`. The concrete producer supplies that equation by reduction. With an arbitrary parameter the application `api.id 1 ($ { 0 }) Count` stays stuck. The checker must reject the initializer of `answer` even though all three applications check.

### Reading the three units from source

The [Rust reader](../examples/read-levels.rs) starts with the consumer. It requests each root key on first use and reads each unit in a fresh scope. The command-line driver loads the three sources before it calls the reader. A [bare Wasm caller](embedded-backend-tests.md#reading-sigmal-source-in-a-bare-wasm-host) supplies them from memory and checks the lookup sequence on each call.

The reader takes the entry as decoded text. A source lookup returns a complete byte slice, a confirmed miss, or a provider error. The reader decodes the bytes in the imported unit so an encoding error points into that unit. If the producer never arrives in full, the reader can still identify the [reference that requested it](compiler-library.md#locating-a-diagnostic-in-source).

The [test script](../examples/check-identity-source.sh) translates the three units to Agda and compares `number`, `Selected` and `again` with the independently written [client](../examples/UniverseBounds.agda). Run it from the repository root with the [proof reader’s prerequisites](core/kernel.md#reading-the-proof-from-sigmal-source).

```sh
sh book/src/examples/check-identity-source.sh
```

| Input to the reader | Root keys requested in this run | Result |
| --- | --- | --- |
| The three units above | `std`, `api`, `id` | All four bindings agree with the model. The final expression reduces to `3`. |
| Same consumer, with the resolver supplying an abstract record at `.api` | `std`, `api` | The first three bindings check. The initializer of `answer` fails. |
| The test supplies a local parameter `api` and removes the leading dot from each `.api` in the consumer | `std` | The first three bindings check. The same initializer fails. |

For both failures the script first checks a shorter consumer ending in `number`, then requires a type mismatch on the line that initializes `answer`. Changing only the wrapper’s field name to `get` fails earlier, at field lookup in Rust. Renaming the projections to match restores the same translation. Changing `3` to `4` keeps the code well typed and fails the comparison with the model.

In the third row, the reader supplies the parameter’s type directly. The reader handles one prelude carrier, one exported identity field and [numerals](core/source-literals.md#reading-a-numeral-at-an-expected-integer-type) from `0` through `255`. Replacing `0 Count 3` with `0x0 Count 0b0_11` leaves both translations unchanged. Agda checks types and conversion with cumulativity disabled. Both prelude lookups use Agda’s `Nat`. The [general frontend](implementation-gaps.md#conformance-and-scope) still has to check the [standard carrier](core/kernel.md#recognizing-an-imported-natural-number-type) and infer the product’s [universe bound](core/universes.md#functions-over-finite-universe-levels) from the Sigmal declarations.

#### When an imported type determines a decimal’s meaning

Try changing two bindings in the client.

```sigmal
number = .api.id (0e0) Count 30e-1;
answer : Selected = (3.0);
```

The first parameter of `id` expects a natural number, so `0e0` selects level zero. The second argument fixes the third argument’s type at `Count`, the client’s name for `Nat`. The exact value of `30e-1` is three. The reader rejects `3.1` at this argument because it has a fractional part and `2.56e2` because it exceeds 255. Both translations give the same call as `.api.id 0 Count 3`.

The annotation on `answer` requires another check. The reader supplies the candidate natural number `3`. The checker must [establish by conversion](core/source-literals.md#recognizing-the-expected-carrier) that `Selected` is `Nat`. With the producer visible the binding checks. An abstract record gives the checker enough information to accept the first call, but the annotation fails. Changing the annotation to `$ { 0 }` fails even with the producer visible.

Removing the annotation makes `answer = 3.0;` a binding at `Rat`. This reader handles only `Nat` as a numeric carrier. It rejects an unconstrained decimal even under parentheses, in a discard or as a unit’s final expression. A consumer’s expected result type cannot change what a separately checked producer exports.

#### Inferring the client’s local types

The same reader also sends the resolved expressions to [Sigmal’s finite function checker](core/finite-normalization.md#which-call-needs-the-definition). This client specializes the producer at levels 0 and 1, including equivalent spellings such as `1e0` and [local names for those levels](#a-local-name-for-a-universe-level). A [second client](#using-the-identity-function-at-level-two) also uses level 2. The first run assumes the natural-number type, zero and successor.

The Rust reader passes each initializer and any written annotation to [Agda](../examples/SourceLets.agda). The finite checker follows the [ordinary local inference rule](core/lexical-defaults.md#inference-at-a-local-definition). It infers an unannotated initializer’s type. For an annotated binding, it checks the type and then the initializer against that type. It extends the context with the checked definition before processing the next binding. The result is an ordinary core `let` for each binding. The kernel checks the whole term at `Count`.

The script compares the inferred types of `number`, `Selected` and `again` with the model. All three bindings check with either, both or neither of the identity bodies visible. To isolate the fourth binding, change the final expression to `number`.

| Fourth binding | Both identity bodies hidden |
| --- | --- |
| `answer = number;` | Infer `Count`. The unit checks. |
| `answer : Selected = number;` | Reject. Checking the initializer requires `Count` to convert to `Selected`. |

In the first row, returning `again answer` instead moves the conversion to that call. It still fails with both bodies hidden. Exposing the level-1 body makes both versions check. Without the level-0 body the value calls remain unreduced. The script hides individual specializations to isolate these dependencies. The source imports one function.

With both bodies present and zero steps per reduction request, the first three bindings still check. The annotated fourth binding leaves the check unfinished. At 20 steps per request the full client returns `3`. The [Agda proof](core/kernel.md#computing-the-result-after-checking-local-bindings) covers every larger allowance too. Returning `Selected` after the first three bindings fails at all these allowances. The bindings are valid, but `Selected` is a type and the consumer expects a `Count`.

Now omit `answer`, return `number`, and insert two discards after `Selected`.

```sigmal
_ = .api.id 0 Count number;
_ = .api.id 0 Selected number;
```

Neither statement introduces a name. The first checks with both bodies hidden. The second needs the same conversion as the annotated `answer`. Changing the second call to `.api.id 0 Count Selected` fails even with both bodies present. The argument is a type where the call requires a natural number. [Dependencies of discarded expressions](checked-interfaces.md#when-a-discarded-expression-depends-on-an-import)

The [import check](checked-interfaces.md#reusing-a-computed-result-after-import) replaces the three assumed bindings with the checked natural-number family and its constructors. For this client, substituting into the original core term and inferring the local types again give identical terms. [A local type alias](checked-interfaces.md#when-an-imported-binding-gets-a-different-annotation) shows why this need not hold for every import.

The resolver still supplies the family and its brand together. By this point the reader has specialized the producer at `0` and `1`. The check covers the client’s `3` and leaves the producer’s original `Nat` lookup to the frontend.

#### A local name for a universe level

These declarations give the same two specializations as the original client.

```sigmal
low : Count = 0e0;
next = low;
first = 1;
high = first;
number = .api.id next Count 3;
Selected = .api.id high ($ { next }) Count;
again = .api.id low Selected;
```

The finite translator follows a chain of local definitions ending in a numeral when it reads the level of a universe or selects a specialization of `.api.id`. It keeps each binding and every ordinary reference to it. In `.api.id next Count next`, the first `next` selects level zero and the last one remains a reference to the local value.

To see why the binding must stay, keep `number` and `Selected` from the original client and end the unit this way.

```sigmal
k : Selected = 0;
again = .api.id k Selected;
number
```

The checker must establish that zero has type `Selected` even though the client returns `number` without calling `again`. With both bodies visible the unit returns three. Hiding the level-1 body makes the annotation fail. With both bodies visible and no steps for reduction, checking it remains unfinished. Changing `Selected` to `$ { 0 }` in the annotation fails even with both definitions available.

#### Checking a proposed level

In the [client with local names](#a-local-name-for-a-universe-level), replace `first = 1;` with `first = .api.id 0 Count 1;`. The definition of `high` still refers to `first`. To specialize `.api.id high` at level one, the checker now needs the body of the level-zero call.

The direct Agda translation computes the level. The finite checker works with numerals, so the [test script](../examples/check-identity-source.sh) supplies `1` as a proposal. At the use of `high`, the reader inserts an ordinary checked local definition around the proposed specialization. Its type and value have the following form.

```text
type    (P : Count -> $ { 0 }) -> P high -> P 1
value   λ P w. w
```

Under the two binders, `w` has type `P high`. Returning it at `P 1` requires the two applications to convert. Since `P` is a [fresh parameter](core/kernel.md#comparing-applications-of-an-assumed-function), this succeeds exactly when `high` converts to `1`. The [proof](../examples/NeutralConversion.agda) establishes both directions across the extra binders. The local definition binds no name in the source.

The same check applies inside a universe. With `Count` and `.api` as above, consider a discarded expression.

```sigmal
_ = $ { .api.id 0 Count 1 };
```

With the producer visible, the proposal `1` checks and `2` fails. Hiding the level-zero body prevents either conversion. Running out of reduction steps leaves the check unfinished. A failed proposal rules out that replay. The source may still check at another level or [keep a matching level symbolic](core/kernel-records.md#forwarding-a-stored-level).

In `--finite` mode the reader accepts one optional numeral after the three input paths. It tries this numeral at each computed level in that client. Literal levels and local aliases for numerals retain their own values. Programs need no extra argument or annotation.

#### Using the identity function at level two

Replace the definition of `Selected` in the original client with these four bindings.

```sigmal
two : Count = 2;
pick = .api.id two ($ { 1 });
Small = pick ($ { 0 });
Selected = .api.id 1 Small Count;
```

The argument `$ { 1 }` lives in `$ { 2 }`, so `pick` takes and returns a type in `$ { 1 }`. Applying it to `$ { 0 }` gives that universe back. The last call therefore has the same arguments, up to conversion, as in the original client. The full client returns `3`. Changing `two` to either `1` or `3` fails at the call that defines `pick`. [Finite levels are exact](core/universes.md#crossing-finite-universe-levels)

The finite replay fixture keeps levels 0 and 1 in the context so the tests can hide either definition. For higher levels the reader inserts a local definition at the call site. At level `k` it checks the producer’s specialized body against the type `(A : $ { k }) -> A -> A` and returns that binding. The [replay script](../examples/check-identity-source.sh) proves that this term has the indicated type and returns its value argument at every finite level. The proof uses the producer read from source. An unrelated record with a field named `id` supplies no such definition.

Even a discarded call needs that check. The fixture accepts `_ = .api.id 255 ($ { 254 }) ($ { 253 });` and rejects a producer fixed at level zero in its place. The reader’s numeral limit of 255 applies only to this experiment.

## Where an expected type comes from

A block receives an expected type from its enclosing expression. A consumer of a compile unit receives the producer’s checked value and type. For example, suppose the entire source of `.empty` is `&{}` and the producer has no expected result type. Its result is the empty record value. Check the following clients separately against that same producer. [Block results](core/syntax.md#block-expressions) · [Empty record notation](core/syntax.md#empty-record-notation)

| Client source | Outcome |
| --- | --- |
| `r : &{} = .empty; r` | Returns the imported empty record value. The annotation denotes its record type. |
| `R : $ { 0 } = .empty; R` | Fails. The imported value inhabits the empty record type. The consumer asked for a type in `$ { 0 }`. |
| `R : $ { 0 } = { &{} }; R` | Returns the empty record type. The local block passes its expected universe to its final expression. |

The first two clients must get the same outcomes whether the resolver supplies source or a checked interface, in either checking order. To export the type, the producer can write `E : $ { 0 } = &{}; E`. If it ends immediately after the semicolon, it instead returns the standard `unit` constructor. An invalid initializer still fails checking in that case. [Checking a separately supplied value](checked-interfaces.md#checking-a-separately-supplied-value)

## Values imported from another unit

A resolver can supply a unit as source or as a checked interface. For the same unit revision, resolved inputs, and kernel profile, a consumer must get the same typing judgments through either route. For instance, a value constructed with a producer's nominal type can be passed to another consumer of that type through either route. Checking the source can also depend on an import used only in a discarded expression. [Checking values across compile units](checked-interfaces.md) · [Reusing a source check](checked-interfaces.md#when-a-discarded-expression-depends-on-an-import)

| What the producer returns | What the consumer can check |
| --- | --- |
| <span id="returning-a-locally-defined-type"></span>[A locally defined type](checked-interfaces.md#returning-a-locally-defined-type) | The constructor keeps its captured arguments. <span id="passing-a-nominal-type-through-a-record"></span>[A record can carry a type and its operations together.](checked-interfaces.md#passing-a-nominal-type-through-a-record) |
| <span id="importing-a-theorem"></span>[A theorem](checked-interfaces.md#importing-a-theorem) | Each use supplies the premises of the theorem. |
| <span id="checking-a-separately-supplied-value"></span>[A checked value](checked-interfaces.md#checking-a-separately-supplied-value) | Source and interface agree on <span id="replaying-two-nominal-types-with-the-same-payload"></span>[distinct nominal types](checked-interfaces.md#replaying-two-nominal-types-with-the-same-payload), <span id="replaying-a-function-with-a-transparent-type-dependency"></span>[transparent type dependencies](checked-interfaces.md#replaying-a-function-with-a-transparent-type-dependency), and <span id="replaying-a-proof-about-a-target-sized-word"></span>[proofs at the producer's word width](checked-interfaces.md#replaying-a-proof-about-a-target-sized-word). |

## Resolver

In reproducible mode resolution supplies one [identified input snapshot](compilation.md#comparing-build-inputs) even when the storage provider allows concurrent updates.

A resolver supplies the root for dot-starting projections. Given that root, `.std.core` means projecting `std` and then `core`. A binding such as `core = .std.core;` binds the resulting value by the ordinary binding rule. A dot-starting expression can appear anywhere a value is expected. A bare dot has no value of its own.

The resolver determines how to obtain the units and values represented by the root. One implementation might read files, another might fetch objects from object storage, and another might read rows from a relational database. The language assumes no filesystem, including on the development host. Record keys in an import do not prescribe paths, filenames, or a storage protocol. The reference compiler also accepts linker inputs and delivers artifacts without a filesystem. [Embedding the reference compiler](compiler-library.md)

Resolution must be deterministic for the same input units, resolver configuration, and target. Resolution supplies values for type checking and compilation. Resolving a name introduces no runtime lookup by that name. Switching between resolvers that supply the same logical identity and checked input for each consulted lookup preserves the artifact bytes in [reproducible mode](compilation.md#reproducible-builds) when the other build inputs agree.

### Requests, dependencies, and cycles

For each accessed field of the resolver root, obtain its logical identity, its type, and the input needed to check or replay its value. Check the portions of the root's record interface needed for that projection, including any earlier field on which the selected type depends. Applying further projections to the value uses ordinary record typing. A resolver can supply these parts on demand. A program using `.lib.parse` makes no assumption that every other root field is a small type or even that the entire root can be materialized as a source expression.

An absent key fails resolution of the requested path. A value present at the path but failing its claimed type fails checking. Neither failure can turn into a runtime lookup. Within a successful check, all uses of one identified definition must agree, including uses through alternate root keys. For example, a ticket keeps its nominal type when a sibling definition changes, but a proof used by the caller can depend on that definition. [Replaying both import paths](checked-interfaces.md#when-two-import-paths-share-a-type-and-a-proof-dependency)

The first profile rejects cycles in the dependency graph needed to check an entry unit. An edge from A to B means that A needs B's checked type, value, or definition to check A. A mention inside a function body can introduce such an edge even if the function never executes. Account for import paths used during normalization as well as direct source references. Report the cycle with the logical keys or identities that form its chain.

For example, with A importing B and B importing an alias for A, checking the entry A fails with the chain A, B, A. With A importing B and C, both importing the same D, checking A can reuse D and succeeds if the declarations check. Concurrent requests for D are insufficient evidence of a cycle. The error requires a path of dependencies back to a unit on that path. A resolver can use files, rows, or objects for both cases. The [snapshot rules](compilation.md#comparing-build-inputs) additionally pin the inputs in reproducible mode.

### Selecting a unit before fetching its source

Suppose a resolver looks up each root field in an override table first, then in a base table on a confirmed miss. Each binding selects a whole unit at an identified revision. The base maps `.api` to `Base` revision 1, whose source is `&{ number = 7; }`. A client asks for `.api.number`.

| What the resolver can establish | Outcome for the client |
| --- | --- |
| The override has no `api` binding. | Select `Base` revision 1 and return 7. |
| The override table cannot answer. The only available evidence is the base binding. | The selection is unresolved. |
| The override selects `Patch` revision 2. Only `Base` revision 1 and `Patch` revision 1 are available. | Report the unavailable `Patch` revision 2 if the provider cannot recover the input or a checked interface valid for this projection at that revision. |
| A mirror supplies the pinned `Patch` revision 2 source, `&{ other = 11; }`. | `.api.other` gives 11. Checking `.api.number` fails because the selected record has no such field. |
| In a later snapshot, the override selects a complete zero-byte source. | `.api` gives `unit`. Projecting `number` from that value fails. |

The confirmed override settles `.api` even if the base table is offline. Both `.api.number` and `.api.other` project from that value, in either lookup order. Its checked record type can establish that `number` is absent. A failure fetching the necessary interface leaves the projection unresolved. If the pinned source is malformed, report the error in that unit. To combine exports, a unit can import the two producers through distinct root entries and return an ordinary record. [Typed resolver inputs](#requests-dependencies-and-cycles) · [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup)

In the [SQLite fixture](../examples/resolver-overlay.sql), the binding table is complete for each request and the local cache of source bytes can be partial. Priority zero wins over priority one.

```sql
{{#include ../examples/resolver-overlay.sql:select}}
```

After a successful query, no result row means the root key is absent. A row with a null `source` identifies the selected revision whose bytes are missing locally. A zero-length blob supplies the complete empty source. Joining to resident bytes before selecting the highest-priority binding would let cache contents change the program. With only the older sources present, an inner join followed by `ORDER BY priority LIMIT 1` returns `Base` and the client would get 7. Run `sqlite3 -batch -bail :memory: < resolver-overlay.sql` to check a root miss, base selection, a missing revision, recovery, and an empty source. [Comparing build inputs](compilation.md#comparing-build-inputs)

In a separate SQLite run, two connections shared an in-memory database with a table per layer. While one connection inserted the new override in a write transaction, the other could read `Base` but received a lock error on the override table. A fresh lookup after commit found `Patch`. Treating the lock error as a miss would have selected the base without establishing the override’s answer.

The fixture also interrupts a read of `.api` after two bytes. The pending request retains the selected unit, revision, and prefix. A fresh lookup sees the new revision immediately. The pending request can finish when a mirror restores its own revision to the cache. The query below uses a BLOB, so SQLite counts the prefix in bytes and the next byte has SQL position `length(prefix) + 1`. [Resuming the read](compiler-library.md#resuming-a-source-read-at-a-byte-offset) · [SQLite substring positions](https://www.sqlite.org/lang_corefunc.html#substr)

```sql
{{#include ../examples/resolver-overlay.sql:resume}}
```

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

#### Dependency edges belong to the check that discovered them

Consider two requests using the units in the table above. Both roots supply exactly the same source for `Left` and `Right`. Their answers to those units’ lookups differ.

| Request | Entry | First lookup answered | Second lookup answered | Result |
| --- | --- | --- | --- | --- |
| A | `.left` | `Left → Right` | `Right → Seven` | 7 |
| B | `.right` | `Right → Left` | `Left → Nine` | 9 |

After the first answer in each row, both checks can still be waiting. The two known edges would make a cycle if combined, but neither root supplied both edges. Once the remaining answers arrive, A reaches `Seven` and B reaches `Nine`. Change only B’s second answer to `Left → Right`. B must now report `Right → Left → Right` or the same cycle starting at `Left`. A still returns 7.

Shared work must preserve each request’s lookup answers, including those on the reported cycle. The compiler may share parsed source or reuse checked work when the dependencies agree. A matching unit name and source body alone do not establish that two unfinished checks can use the same result. The [resolver fixture](../examples/resolver-aliases.rs) tests all six interleavings that preserve the response order within each row. Combining both requests’ edges reports a false cycle as soon as the first two answers arrive. A single-threaded implementation can run the checks in sequence and obtain the same final results.

A third root with `Left → Right → Left` agrees with A on the first lookup from `Left` and with B on the first lookup from `Right`. Reusing either completed value after checking only that first lookup would hide the cycle. Two callers using the cyclic root can also enter it from opposite ends. Sharing an unfinished check must still let both callers receive a cycle diagnostic. A report can start at either end and must follow the dependencies of the caller’s own check.

A cycle elsewhere in a root also need not be a dependency of the entry. Under B’s cyclic mapping, let the independent root field `.seven` supply `Seven`. The unit `.seven` returns 7. The unit `_ = .left; .seven` fails because checking the discarded expression needs `Left`. Both use the same root. What matters is which declarations the entry needs for checking, including its unused initializers. [Discarded expressions](core/syntax.md#underscores-in-bindings-and-arguments) · [Checking every local definition](core/syntax.md#block-expressions)

### Looking up a root field with an imported local symbol

Let `KeysA` and `KeysB` be distinct logical units with identical source.

```sigmal
first = @{};
second = @{};
&{ first = first; second = second; }
```

A resolver can use the four returned local symbols as root keys. Give `KeysA`'s two keys values 7 and 11, and `KeysB`'s two keys values 9 and 13. Give the text key `first` the value 17. The client `.@{ .pick.first }` obtains a record at `.pick`, projects its `first` field, and uses the resulting symbol for a second root projection. The producer's checked interface must preserve the introduction that symbol denotes. The two source copies can share parsed text, but their four sites still belong to their respective logical units. [Local symbol identity](core/symbols.md#identity-of-a-local-symbol)

In each row, `.again` selects `KeysA`. Each result column checks a separate client.

| Record supplied at `.pick` | `.@{ .pick.first }` | `.@{ .pick.second }` | `.@{ .again.first }` |
| --- | ---: | ---: | ---: |
| The record from `KeysA` | 7 | 11 | 7 |
| The record from `KeysB` | 9 | 13 | 7 |
| A unit forwarding `KeysB.second` as `first` and `KeysA.first` as `second` | 13 | 7 | 7 |
| A unit supplying `TextSym "first"` in both fields | 17 | 17 | 7 |

The forwarded field retains its original symbol even though its public name and position changed. A resolver can use private handles for the producer and its sites if both ends of the lookup agree on their meanings. Replaying a checked unit in a fresh request must recover the same logical keys under that request's mapping. [Two paths to one introduction](core/symbols.md#referring-to-a-site-in-its-own-normalized-declaration) · [Separate checking](checked-interfaces.md#checking-a-separately-supplied-value)

Suppose `.pick` selects `KeysB` and the provider confirms that the root lacks the local key returned by `.pick.first`. The client reports a missing key, even with the text field `first` present. A provider unable to answer that lookup leaves it unresolved. Retrying with a complete answer can still yield 9. A reproducible request pins the selection at `.pick`, the producer inputs it uses, and the lookup under the resulting key. [Provider failures](compiler-library.md#when-the-provider-cannot-finish-a-lookup) · [Build snapshots](compilation.md#comparing-build-inputs)

If the selected local key routes back to the entry being checked, the entry depends on the key producer and on itself. The cycle is `Entry → Entry`. The key producer can finish independently. If `.pick` itself routes back to the same unfinished entry, the self-dependency arises while obtaining the record. These are dependencies of the check. Independent inputs can be fetched in any order.

The [compiler’s resolver tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/resolver.rs) check the four rows above from source. Its [callback](running-compiler.md#reading-source-on-demand) identifies the producer and the introduction within one pinned revision.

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

The [Rust and C interfaces](running-compiler.md#reading-source-on-demand) check these cases with a caller-supplied resolver. The computed projection `.@{ .std.core.TextSym "a.b" }` also gives `12`. Its normalized key is one field name. Splitting that name on the dot would select the nested field and return `11`.

Repeat with a second root that omits only the byte key. The last unit fails resolution, while the quoted text key still gives `14`. With a third root that omits only the three-scalar text key containing U+0000, the quoted lookup fails and the byte key still gives `15`. In each case the provider confirms absence.

The compiler can fetch the record at `.a` and project `b` locally. A provider can also represent fields with opaque handles or database rows. Whichever side looks up the key must preserve the symbol and the boundary between projections. Joining names with dots, truncating them at the first zero, or discarding the symbol constructor would merge entries in this example. [Symbol identity](core/symbols.md#text-derived-symbol-identity)

### Using two resolver roots in one compiler

Suppose a compiler service checks the following source for two callers. Each supplies the standard `Nat` at `.nat` and its own value at `.seed`.

```sigmal
use = \ (x : .nat) -> .nat = x;
_ (.nat) = .seed;
use _
```

With `.seed = 7` the unit returns 7. With `.seed = 9` it returns 9. Interleaving those checks or running them in reverse order preserves both results. If a third root omits `.seed`, its check fails at that projection even after the first two succeed. The lexical registration belongs to this unit’s scope, and the root belongs to this check. A shared cache may reuse evidence for inputs that agree, including the type at `.nat`. Returning a previous value under the same path spelling alone would change the program’s result.

A build may obtain its foreign objects from a separate provider. In reproducible mode, the snapshot covers both the resolved units and the object bytes supplied to the linker. [A resolver update between compilation stages](compilation.md#one-snapshot-from-resolution-through-linking)

### Bootstrapping key notation

The front end can identify the three fields in `.std.core.TextSym` from their specified text-derived symbol values for `std`, `core`, and `TextSym`. These values are part of the contract between the resolver and the front end. Obtaining them does not recursively elaborate the source spelling of that path. The resolver can compare their [scalar sequences](core/symbols.md#text-derived-symbol-identity) directly.

The selected constructor must supply the standard pure mapping from text to those symbol values. The [first kernel profile](core/index.md#the-primitive-signature-of-the-first-profile) requires a checked definition. A profile that adds a primitive operation must specify and justify its reduction rule. An executable-only mapping that cannot normalize a required key fails that use. Once the constructor is available, bare and quoted key notation elaborate through the same resolver-rooted constructor as explicit source. A local binding named `TextSym` cannot change which constructor the notation uses.

A unit can also return a [local unique symbol](core/symbols.md#identity-of-a-local-symbol). Two consumers of that unit receive the same key. Re-export and specialization preserve the introducing site.

#### Two names exchanged by a resolver

Give a resolver root the canonical text keys `left` and `right`, holding 7 and 9 respectively. Supply the standard constructor at its bootstrap path. Checking `.left`, the quoted projection `` .`left` ``, and `.@{ .std.core.TextSym "left" }` must give 7 in each case. An implementation of the standard function can forward its argument to a checked constructor. Unfolding and applying that wrapper at `"left"` gives the same key.

Now keep the stored keys and values fixed and change only the function supplied as `.std.core.TextSym`. Have it exchange the keys for `"left"` and `"right"` and construct every other text key correctly. This function is pure, has type `Text -> Sym`, and still maps distinct texts to distinct keys. Yet its result on `"left"` selects 9. That result violates the standard binding’s contract. A conforming root must supply the text-tagged key with the original payload for each input. Checking only the signature or comparing two keys created by the same function misses this error. This case can be checked at a single concrete argument.

The same exchanging function is a valid user binding. Under a conforming root, a client that binds it as `chooseKey` can write `.@{ chooseKey "left" }` to request 9. The application computes an ordinary symbol value, and the explicit projection uses it. Storing the two rows in a database or interning symbols with private integers preserves the results if the resolver retains their logical keys. [Symbol constructors](core/symbols.md#symbols-and-static-keys)

## Bringing record fields into scope

`&{ ... } = expr;` binds the immediate named fields of a record in the current lexical scope. The three dots are a single wildcard in this binding pattern. The fields come from the static record type of `expr`. The right-hand side is evaluated once. A [nominal record](core/syntax.md#destructuring-nominal-values) supplies its public fields through the same projections. The original value keeps its nominal type.

Suppose a unit at `.basic` returns a record with just `Nat` and `Bool`. A client can open it in its current scope.

```sigmal
&{ ... } = .basic;
```

Here `basicValue` stands for a fresh compiler-generated name.

```sigmal
basicValue = .basic;
Nat = basicValue.Nat;
Bool = basicValue.Bool;
```

The expansion binds each field through a projection of the same record, including when its type depends on an earlier field. Every text-derived key has a [quoted identifier spelling](core/source-tokens.md#quoted-identifiers), including the empty key. Reserved-looking keys such as `->` and `_` bind ordinary names. A nontext key or a duplicate binding in the current scope makes the whole wildcard binding fail. Select individual fields with a [destructuring binding](core/syntax.md#destructuring-bindings), or bind the record and project from it. The wildcard opens only the record’s immediate fields.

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

### Opening a record that contains a default value

A wildcard introduces ordinary field bindings. A default registration belongs to its lexical scope. For example, let `.tools` return this unit’s result, with the standard `Nat` in scope.

```sigmal
_ (Nat) = 11;
identity = \ (x : Nat) -> Nat = x;
&{ chosen = identity _; apply = identity; `_` = 7; }
```

Here is a consumer with the same `Nat` in scope.

```sigmal
_ (Nat) = 5;
&{ ... } = .tools;
&{ producer = chosen; caller = apply _; named = `_`; }
```

The consumer returns 11, 5, and 7. The producer already resolved the argument of `identity` to its own default. The new hole in `apply _` uses the consumer’s registration. The quoted name `` `_` `` reads the field introduced by the wildcard. Remove the consumer’s registration and `apply _` fails even though several imported values have type `Nat`. To use the exported seven as the default, open the record and then write `` _ (Nat) = `_`; `` in a scope with no existing registration for `Nat`. The same rules apply when the record comes from a prelude. [Lexical defaults](core/lexical-defaults.md#resolving-argument-holes)

## Standard library names

The standard library uses resolver-rooted names. `.std.core` provides the pure foundation, including symbol construction such as `TextSym`, on freestanding and hosted targets. The other standard library areas include `.std.low` for machine operations, [`.std.ownership`](ownership.md#writing-and-publishing-a-usage-contract) for usage contracts, `.std.alloc` for allocators, `.std.cap` for capability implementations, `.std.abi` for target ABI definitions, and `.std.high` for higher-level utilities. A stable library name does not imply that every target supplies the same devices or OS services.

The Rust prototype supplies [integer arithmetic](running-compiler.md#selecting-the-operations) under `.std.low`. For example, `.std.low.u64.checked.mul` returns a value of the same `Result` family as `.std.core.Result`. Importing the operation through a second compile unit preserves the identities of both the result and error types. The [prelude](#which-names-a-prelude-version-exports) still exports thirteen names and installs no defaults.

### Identity of standard structs and enums

Each distinct struct or enum defined by the standard library has its own nominal identity. This includes dictionary types and parameterized types. A source definition can use `&@{} { … }` for a struct or `#@{} { … }` for an enum. The existing [nominal expansion](core/kernel-inductives.md#nominal-type-expressions) supplies the brand. Callers use the type's ordinary fields, constructors, and parameters. An alias or re-export preserves the original type. A record that groups exports, such as `.std.core.prelude`, stays structural.

The selected library profile identifies the defining declaration for each standard type. Source, checked interfaces, and host implementations must agree on its brand and on its checked definition. An anonymous brand comes from the canonical declaration in its logical compile unit. Loading it from another store preserves its identity. Copying its source into a different logical unit creates a distinct type. A standard binding that re-exports a kernel carrier such as `Sym` uses the carrier already identified by the profile. Checking the first brand requires that symbol carrier to be available. [Site identity](core/symbols.md#identity-of-a-local-symbol) · [Bootstrapping key notation](#bootstrapping-key-notation)

For example, `Alias = .std.core.prelude.Bool;` lets a caller pass `Alias.True` directly to a consumer of standard `Bool`. A locally defined `Copy = #{ False; True; };` needs a conversion that matches each constructor and constructs its standard counterpart. The same applies to a separate branded enum with those two keys. A standard dictionary works the same way. A literal checked at the standard dictionary type constructs that dictionary. An already bound structural record with the same fields needs an explicit construction. [Constructing and destructuring branded values](core/syntax.md#destructuring-nominal-values) · [Typeclass dictionaries](typeclasses.md)

### Which names a prelude version exports

The first standard library version gives `.std.core.prelude` the following checked record type. The name `Prelude` is local to the example. The record type lives in `$ { 1 }` because it has fields of type `$ { 0 }`. Every hosted and freestanding implementation of this version supplies exactly these thirteen immediate fields. [Source fixture](../examples/core-prelude.sigmal)

```sigmal
{{#include ../examples/core-prelude.sigmal:interface}}
```

The library profile identifies the nine checked carrier declarations independently of this record. Each type field must convert to its designated carrier. For example, `CString` is the [checked type of terminated C strings](core/kernel-literals.md#checking-the-payload-type-of-more). Its bytes can share a storage layout with a `ByteString`, but the two types remain distinct. The `Bool` field exposes the standard nominal family with the two nullary constructors `Bool.False` and `Bool.True`. The value [`unit`](core/kernel-inductives.md#unit) re-exports `.std.core.unit` at `.std.core.Unit`. [Literal carriers](core/source-literals.md#recognizing-the-expected-carrier) · [Checked literals](core/kernel-literals.md#replaying-a-payload) · [Checking the standard Boolean and unit declarations](core/kernel-inductives.md#checking-the-standard-boolean-and-unit-declarations)

The last three fields re-export the checked values at `.std.core.TextSym`, `.std.core.NatSym`, and `.std.core.BytesSym`. A transparent alias of a binding exposes the same value, even when a caller passes the constructor as a function. The underlying standard constructor must compute its specified key for each input. A test on one string cannot establish that contract for all strings. [Symbol constructors](core/symbols.md#symbols-and-static-keys) · [A resolver that exchanges two names](#two-names-exchanged-by-a-resolver)

A client can project `.std.core.prelude.Int` directly or open the whole record with `&{ ... } = .std.core.prelude;`. Opening it binds the thirteen names in the current scope and installs no defaults. Callers can qualify a constructor as `Bool.True`. A host can supply additional names in a separate record. Changing the public keys, their checked types, or their specified meanings requires a different standard library version. For example, a client can bind `size = 7;` and then open this prelude. Adding `size` in a later version would make that client fail at the duplicate name. [Wildcard expansion](#which-fields-a-wildcard-needs-to-know)

#### Checking the first prelude from a client

For any parameter `p : Prelude`, the ordinary projection rule gives `p.NatSym : p.Nat -> p.Sym`. At the standard prelude, the checked interface must also expose what those fields denote. An opaque record of type `Prelude` leaves `p.Nat` unknown. Likewise, `p.Bool : $ { 0 }` alone gives no constructor named `True`. Checking `p.Bool.True` requires a [visible family with that constructor](core/matches.md#selecting-a-family-from-a-record). The profile separately requires the standard `Bool`. A provider writing a record literal can check it against `Prelude` to retain the declared field dependencies. [Record synthesis and checking](core/syntax.md#inferring-a-record-values-type)

For example, a function over an arbitrary `p : Prelude` can return `p.unit` at type `p.Unit`. Returning `{}` there would require `p.Unit` to convert to the profile’s unit type. Likewise, the field declaration `Bool : $ { 0 }` alone gives the function no constructor to select with `p.Bool.True`.

The following client continues the same compile unit. It must check with the standard prelude supplied as source or as a checked interface.

```sigmal
{{#include ../examples/core-prelude.sigmal:client}}
```

The first three result fields return 11, 17, and 19. They select three distinct keys whose payloads describe the letter A, the number 65, and the byte `41` (hex). The two matches return 23 and 31. Resolving `Bool.True` requires the public family interface, and reducing the matches requires the constructors of the supplied values. [Qualifying a constructor](core/matches.md#referring-to-constructors)

Suppose an ordinary resolver field `.candidate` supplies the same record except that `Bool` is a separately branded enum with constructors `False` and `True`. Changing the client’s first line to `p : Prelude = .candidate;` still gives 23 for `choice`. Both `flag` and the match use the candidate’s family. To see the difference, take a consumer whose parameter type was checked against the profile’s defining declaration for `Bool` independently of the candidate. Passing `flag` to that consumer fails at the argument. A transparent re-export of the standard `Bool` passes. A provider claiming to supply the standard prelude must pass this type comparison even though both records check at `Prelude`. [Standard Bool](core/kernel-inductives.md#standard-bool) · [Checked prelude fixture](../examples/PreludeReplay.agda)

Exchange just the values stored in `Int` and `Rat`. Both inhabit `$ { 0 }`, so the altered record still checks at `Prelude`. The standalone `decimal` already has the profile’s exact rational type. The annotation `half : Rat = decimal;` now asks for an integer and the client fails. A transparent alias of the designated rational type passes the same check. [Two-carrier checker fixture](../examples/RecordLiteralChecking.agda)

Adding a fourteenth field such as `size` fails earlier, when checking the record’s type against `Prelude`. The same holds for an extra field with a nontext key. [Exact field sets](core/syntax.md#scope-of-record-initializers)

#### Checking the prelude against the defining families

Keep the Boolean family and both its constructor names, but give it the brand of `Unit`. A function that takes the standard `Bool` can no longer accept the candidate’s `True`. The two types have the same family head and differ at its symbol argument.

The [combined fixture](../examples/PreludeDeclarations.agda) starts from the [key family and four resolved sites](core/symbols.md#comparing-all-four-kinds-of-keys), one for each of `Bool`, `Unit`, `Nat` and `Int`. It checks the [Boolean and unit families](core/kernel-inductives.md#checking-both-families-with-a-definition-of-sym), the [natural and signed families](core/kernel-literals.md#checking-a-signed-value-against-a-request), and the [body of `NatSym`](core/symbols.md#checking-the-conversion-from-nat-to-a-numeric-key) with the derived natural-number eliminator. The signed constructors take a payload of the designated `Nat` type.

A fifth site supplies the brand for [the rational family](core/kernel-literals.md#checking-the-rational-constructor). Its constructor takes an `Int` numerator, a `Nat` denominator and a proof about that pair. The fixture checks `Eq` and `Refl` and uses the original `Bool.True` in the proof type. Changing the candidate’s `Bool` field later leaves this reference intact. At this stage the check takes the predicate `valid : Int -> Nat -> Bool` and five exports as inputs. Those exports are `Text`, `ByteString`, `CString`, `TextSym` and `BytesSym`.

First check all thirteen initializers at the dependent record type. Then, for each key, compare the projected field’s type with the type in the independent profile. Compare the two values when their types agree.

| Candidate | Checks at `Prelude` | Disagrees with the profile at |
| --- | --- | --- |
| Forward the transparent `NatSym` through a lambda | Yes | No fields |
| Change only the brand argument of `Bool` | Yes | `Bool` |
| Exchange the brands of `Bool` and `Unit`, keeping the original `unit` | No. The initializer of `unit` has the old type. | Comparison never starts |
| Exchange both brands and rebuild `unit` at the new type | Yes | `Bool`, `Unit`, `unit` |

In the last row, the candidate’s `unit` still comes from the one constructor named `unit`. Its type differs from the type of the profile’s value. The schema requires only that `unit` belong to the candidate’s `Unit`.

#### Linking the C string declaration

A client can use `c"\xff"` at the type it reads from `.std.core.prelude.CString`. The expansion stores index 254 in a [payload of type `Fin 255`](core/kernel-literals.md#checking-the-payload-type-of-more). The number 255 must use the same `Nat` as the rest of the prelude.

The [linking fixture](../examples/PreludeLink.agda) checks that the numeric and string declarations share a context through `Nat.S`. It keeps the numeric declarations and adds the string declarations in order, adjusting references to the shared context. The byte library’s local name for `Nat` still unfolds to the prelude’s type. Both encoders build the same term for every natural number.

The fixture looks up `CString` by key in the checked prelude. It substitutes the branded string type for the open input in both the field’s type and its value. The field has type `$ { 0 }`. Every decoded C string checks at the type the client receives.

The reference compiler checks the two constructor signatures when it loads the [standard declarations](../examples/sequence-types.sigmal). To test this check, build a copy with `Fin 254` or `Fin 256` in the first argument of `More`. Even `s : .std.core.prelude.CString = c""; s` must fail with `invalid CString constructors`. The empty string itself uses only `End`, so testing its expansion alone would miss both errors.

To test the brand alone, keep the family and the payload fixed. Apply the local symbol constructor to a second site and use that symbol as the brand of a copy. Its `End` checks at the copy’s type and fails at the exported type. Comparing the types would require the two sites to agree.

#### Checking all thirteen exports together

An empty text and an empty byte string contain no elements. They still have different types. A client can ask the prelude for a key of each kind.

```sigmal
p = .std.core.prelude;
text : p.Sym = p.TextSym "";
bytes : p.Sym = p.BytesSym b"";
&{ text = text; bytes = bytes; }
```

The type of `p.TextSym` is `p.Text -> p.Sym`. A client that knows only the `Prelude` signature can call it with any `p.Text` it receives. Passing `""` also requires the type projected from `p.Text` to agree with the profile’s type for text literals. The same reasoning applies to `b""` and `p.ByteString`.

The [record fixture](../examples/PreludeExports.agda) checks the original thirteen initializers against the dependent record type. It then supplies the [C string family](#linking-the-c-string-declaration), the [two branded string types and both key converters](core/symbols.md#checking-both-string-wrappers-together) in one typed substitution. Each field projection reduces to its designated value. In particular, the type of `p.unit` still refers to the supplied `p.Unit`.

The fixture checks both calls on the expanded empty strings. The same empty text fails at the projected type `p.ByteString`. Checking `p.BytesSym` at the type required for `p.TextSym` fails even with only the signature in scope. The [list conversions](core/symbols.md#converting-a-list-for-a-text-or-byte-key) explain why the two successful calls produce different keys.

All thirteen fields now have definitions in the same context. A [further substitution](core/kernel-literals.md#what-the-rational-test-needs-from-gcd) supplies the body of the rational validity test. Its [gcd implementation](core/well-founded-recursion.md#computing-gcd-before-the-prelude-is-available) needs only the earlier natural-number declarations. The check still uses variables for declaration sites.

A [client that takes a rational](core/kernel-literals.md#passing-a-rational-to-a-client) can check its function against the signature alone. After linking, the projected `Rat` type must also agree with the family and brand used to expand a literal such as `0.5`.

#### Which sites supply the prelude brands?

Suppose a provider exchanges the private numbers it uses for the brands of `Nat` and `Int`. A client that follows the new numbering still receives the original types. A client that keeps its old references now asks for the wrong brands. Checking only that the two numbers differ would miss this error.

The [projection check](../examples/PreludeSites.agda) reads the prelude after installing the rational test. For each of `Nat`, `Int`, `Rat`, `Bool`, `Unit`, `Text`, `ByteString` and `CString`, it checks the family head and the full application of the local symbol constructor. The value `unit` uses a constructor of `Unit` with the same brand.

The fixture also checks which sites the payloads share. Both `Text` and `ByteString` use the same `List`. The byte string’s elements use `Fin 256`, while the first field of `CString.More` uses `Fin 255`. Both applications of `Fin` use the same brand. The eight public types, `List`, `Fin` and the [test copy of the C string type](#linking-the-c-string-declaration) account for all eleven parameters declared directly at the abstract site type in this context.

The [resolver fixture](../examples/PreludeOrigins.agda) assigns each of these eleven brands a separate logical unit. Each producer evaluates `key = @{}; key`. The example profile pins the unit and declaration expected for each use. The reader checks one shared numbering against the [pinned producers](checked-interfaces.md#following-a-local-reference-across-imports). For every use, the private slot decodes to the origin assigned to the parameter in the checked term. Two uses share a parameter exactly when their origins agree.

| Change to the fixture | Result |
| --- | --- |
| Give `Unit` and `unit` separate slots for their shared origin | Either slot works for `unit`. |
| Request `Nat` at the slot for `Int`, or `Fin` at the slot for `List` | Reject the claim. |
| Exchange the slots of `Nat` and `Int` and update the table and the reference to `Nat` | The reference still resolves to the original site. |
| Copy the key declaration for `Nat` into another logical unit | Reject the claim even with the same slot and source. |
| Keep the old table after the exchange, or give `Nat` and `Fin` one slot | Reject the whole numbering, even on a request for `unit`. |
| Request a slot with no defining occurrence | The reference remains unresolved. |

[Supplying witnesses for all eleven sites](core/symbols.md#supplying-all-eleven-prelude-sites) preserves the prelude’s type. When each site has a distinct witness, two brand keys convert exactly when their references decode to the same origin. The check at `.std.core.prelude.CString` accepts every C string expansion and rejects the copy’s `End`, even while the sites are abstract.

The prelude still has thirteen fields. The fixture starts with known owners and checks this particular context. A reader must still recover owners from arbitrary declarations or obtain independent evidence for them. Version 1 of the proof package alone cannot establish them.

#### Exchanging two carriers and their symbol constructors

Give the resolver field `.Prelude` the record type defined above. The [source fixture](../examples/prelude-carrier-swap.sigmal) constructs a candidate of that type from the standard prelude. It exchanges the values of `Nat` and `ByteString` and also those of `NatSym` and `BytesSym`.

With only the first exchange, the original `NatSym` has the wrong domain for its field and the record fails to check. With both exchanges, every initializer checks. The candidate’s `NatSym` now takes a byte string and constructs a byte-string key. A provider claiming to supply the standard prelude must still provide the designated carrier at each public key. The paired exchange fails that check even though all thirteen original values are present.

```sigmal
{{#include ../examples/prelude-carrier-swap.sigmal:client}}
```

The ordinary client returns 19 for `bytes`, 17 for `number`, and the small universe for `small`. Its local `Nat` names the byte-string type. The zero inside `$ { 0 }` checks at the natural-number type from the kernel profile. Replacing the zero with `n` fails while checking the level operand, before there is a natural number to normalize. [Checking the profile’s natural numbers](core/kernel.md#checking-nat-before-elaborating-source-numerals)

The [Agda replay fixture](../examples/PreludeReplay.agda) takes the profile declarations as checked inputs. It checks all initializers against the dependent record type, then compares each projected value and its type against the profile reference at that key. Reordering the stored entries preserves all thirteen comparisons. Exchanging the two pairs changes four. A transparent alias passes once conversion has enough reduction steps.

A Sigmal client can ask whether the entire record converts to the standard prelude. Give `.base` the candidate and `.Prelude` the same record type as above.

```sigmal
{{#include ../examples/prelude-same.sigmal}}
```

The constructor proves `Same original original`. Checking it at `Same original (.base)` requires the two records to agree by conversion. The [imported standard prelude](running-compiler.md#importing-the-standard-prelude) passes. The paired exchange fails at `ok` even though the compiler accepts the package at the requested record type.

#### Using a symbol constructor as a type index

A caller can use the symbol returned by `NatSym` as a type index. It can also use the function itself as an index. Here `.candidate` supplies a checked prelude record whose `Nat` and `Sym` fields re-export the profile carriers. Its interface exposes the value of `NatSym` to the caller.

```sigmal
&{ Nat; Sym; } = .std.core.prelude;
Fn = Nat -> Sym;
original = .std.core.NatSym;
selected = .candidate.NatSym;

byKey = \ (n : Nat) (P : Sym -> $ { 0 }) (w : P (original n)) -> P (selected n) = w;
byFunction = \ (P : Fn -> $ { 0 }) (w : P original) -> P selected = w;
&{ byKey = byKey; byFunction = byFunction; }
```

Both definitions check when `selected` is a transparent alias of `original`. Now let the candidate supply `\ (n : Nat) -> Sym = original n`, and suppose the profile exposes `original` as an opaque function in this context. In `byKey`, applying the lambda to the caller’s unknown `n` gives `original n`. The witness already has the required type. In `byFunction`, the caller supplies the family `P`. Conversion must compare the two functions themselves, and the first profile has no function η rule to identify them. The body fails to type-check. [Conversion and proofs](core/type-system.md#conversion-and-proofs)

The [checker fixture](../examples/PreludeReplay.agda) replays both bodies after projecting the candidate’s checked field. A constant function of the right type fails even the `byKey` check at an unknown input. A provider with a proof that two functions return equal keys at every input can offer that proof to clients. The proof does not change kernel conversion.

The result depends on what the checker can unfold. In the [combined fixture](#checking-the-prelude-against-the-defining-families) and the [Rust compiler](core/symbols.md#how-the-rust-compiler-builds-symbols), the original `NatSym` is a checked lambda. In `\ (n : Nat) -> Sym = original n`, applying that lambda to `n` exposes its body under the new binder. The resulting function converts to the original by ordinary reduction. All thirteen exports agree, including the function itself. This check uses no η rule.

#### When two symbol constructors agree pointwise

Suppose a provider first inspects the argument, then passes it unchanged to `NatSym`. Can the caller still return `w` directly?

```sigmal
{{#include ../examples/pointwise-keys.sigmal}}
```

At `Nat.Zero` or `Nat.S k`, the match selects an arm and both functions make the same call. Even an unknown `k` suffices. Each arm of `same` can therefore return a reflexivity proof without unfolding `original`.

Now take a variable `n` and the [numeric key definition](core/symbols.md#checking-the-conversion-from-nat-to-a-numeric-key) `original n = number (lower n)`. The checker sees the constructor `number` immediately. The match in `selected n` waits for the outer constructor of `n`. With `P` a variable, comparing `P (original n)` and `P (selected n)` requires comparing these different normal forms. Returning `w` directly fails. A constant family such as `\ (_ : Sym) -> $ { 0 } = Nat` can discard the key.

The caller in `byProof` [transports the witness](core/type-system.md#conversion-and-proofs) along `same n`. The motive varies the second key `k`. In the `Refl` arm that key is `original n`, so `w` checks. The proof works for every input without identifying the two functions.

The [Agda fixture](../examples/DelayedKey.agda) checks the constructor cases and the failed comparisons in the [simply typed fragment](core/kernel-inductives.md#comparing-open-terms-with-natural-number-recursion). It models the visible tag with successor and the count with `copyNat`. The last section checks the dependent transport in Agda.

The versioned library profile identifies the checked definitions of `TextSym`, `NatSym` and `BytesSym` independently of the candidate prelude. When a resolver supplies `.std.core.prelude`, the checker compares each of those three projected values with its profile-identified definition by conversion, and the checked interface must retain the values for clients. An ordinary record at type `Prelude` has no such guarantee. A function that agrees with `NatSym` only pointwise, such as `selected`, cannot replace its prelude field: `same` lets clients transport a result, but does not make the functions convertible. An environment may lower the same checked functions differently without changing their kernel terms or key contract. [Symbol bootstrap contract](#bootstrapping-key-notation)

### Checking source without an open prelude

The frontend obtains its standard declarations from the selected profile and resolver. Opening a prelude brings names into lexical scope. The following source forms work without that binding.

| Source form | What the frontend needs |
| --- | --- |
| A bare or quoted field key, as in `r.size` | The resolver-rooted `.std.core.TextSym` applied to the decoded name. The three segments of the constructor’s own path use the [bootstrap keys](#bootstrapping-key-notation). |
| A block or unit with no final expression | The checked [`Unit` family and its sole constructor](core/kernel-inductives.md#unit). Their standard names are `.std.core.Unit` and `.std.core.unit`. |
| A function with a decrease-proof clause | The [accessibility family and the checked recursion function](core/well-founded-recursion.md#what-a-caller-can-reduce) at `.std.core.Acc` and `.std.core.wfRec`. |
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

The standard operations `.std.core.NatSym` and `.std.core.BytesSym` are available to callers constructing keys explicitly. An ordinary numeral or byte string yields a value of its own carrier. For example, `r.@{ .std.core.NatSym 2 }` selects the field with the [numeric key](core/symbols.md#other-symbol-constructors) for two. On replay the consumer recovers the declarations on which the elaborated term depends. A producer’s lexical spellings alone cannot identify them. [Proof replay](core/index.md#checking-an-imported-declaration-again)

### ASCII names in the standard library

Every name in the standard `.std` interface uses ASCII. This includes every segment of a resolver path below `.std` and the named fields, constructors, and operations that the standard library exposes as its own vocabulary. Each such name is a text-derived symbol whose scalars are all in U+0000 through U+007F, and it must obey the ordinary rules for its use as a name. A byte-array symbol containing ASCII bytes is still a byte key and cannot serve as an ASCII text name.

For example, `.std.core.TextSym` is a valid standard name. Publishing an operation under `.std.core.⊕` would violate the standard naming rule, although `⊕` is a valid Sigmal identifier. A program may bind that name to a standard operation in its own scope. The restriction is on names supplied by `.std`. Calling `.std.core.TextSym "é"` still yields the Unicode key for U+00E9. Standard library operations can carry or return user-supplied non-ASCII keys as data. Quoting a standard name with escapes applies the same test to the decoded key. The all-ASCII source spelling `` `\u{e9}` `` still denotes a non-ASCII key.
