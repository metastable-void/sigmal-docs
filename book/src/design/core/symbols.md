# Symbols and static keys

`Sym : $ { 0 }` is the type of symbols used in lexical names and as structural keys for fields, constructors, and import path segments. An implementation may choose a symbol representation. For the four specified constructors, construction and key equality follow the same tag and payload rules in every implementation. Symbols require no global registry. The versioned profile must identify this carrier before a library declaration uses a `Sym` as its brand. The prelude re-exports that carrier. The [Rust prototype](#how-the-rust-compiler-builds-symbols) checks the carrier in a context with an abstract site type. The [full profile](index.md#the-primitive-signature-of-the-first-profile) still needs a joint check from the empty context. [Standard type identities](../compile-units.md#identity-of-standard-structs-and-enums)

In `r.@{ e }`, the checker normalizes `e : Sym` and uses the resulting symbol to select a field of `r`. A named projection such as `r.level` uses this same rule with `.std.core.TextSym "level"` as its key expression. A [generic selector](index.md#generic-projection-keys) must justify the requested field in its signature and body. Ordinary dependent functions and fields can refer to bound terms, as in `Vec A n` or `d.A`. Universe levels and injected keys have the additional compile-time normalization requirement described in the [pure core](index.md).

## Text-derived symbol identity

The standard constructor has type `Text -> Sym`. Its result has the text constructor tag and the input’s decoded scalar sequence as its payload. For text values `s` and `t`, `TextSym s` and `TextSym t` are the same compiler key exactly when their decoded Unicode scalar sequences agree element by element. The rule covers field and constructor keys, lexical names, and resolver path segments. All accepted spellings that decode to the same sequence select the same key. Case folding and Unicode normalization would alter this equality and must not be applied.

| Scalars in the first text | Scalars in the second text | Key comparison |
| --- | --- | --- |
| U+0061 | U+0061 | Equal, even from two separately elaborated units. |
| U+00E9 | U+0065 U+0301 | Distinct, although both can display as é. |
| U+0041 | U+0061 | Distinct. |

For `count`, the bare key, the quoted key, and injection of `.std.core.TextSym "count"` all supply the same five scalars. A record type containing two of those spellings as field declarations fails the duplicate-key check. An implementation may intern keys, but a consumer importing a type from another unit must compare the underlying symbol values. A user comparison function can offer different text comparisons without affecting key identity.

In the [reference compiler](../running-compiler.md#reading-the-scalars-of-a-text), a literal and a `Text.Wrap` value can supply the same key. The encoder reads each `Scalar.Make n h` by its number `n`. The constructor checks the witness `h`, but the encoder need not inspect it. A variable standing for an element, its number or the rest of the list can keep a key unresolved. Even a known prefix cannot select a field until the entire sequence is known.

An escape changes how a key is written. For example, a producer's field named `` `\u{e9}` `` is available to a consumer as `r.é`. A field named `` `e\u{301}` `` is a second key. `TextSym ""` also has a quoted spelling, an opening backtick immediately followed by its closing backtick. [Empty name in a wildcard binding](../compile-units.md#bringing-record-fields-into-scope)

## Other symbol constructors

The first profile also admits natural-number symbols, finite byte-array symbols, and local unique symbols. The constructor is part of the key's identity. A numeric, byte, or local key is always distinct from a text-derived key, even if a diagnostic prints them alike.

Each kind can also name a lexical binding through [explicit injection](syntax.md#parsing-a-block-or-compile-unit). Nontext keys have no bare or quoted spelling.

- `.std.core.NatSym` maps a `Nat` to a symbol. Two such symbols are equal exactly when their natural numbers are equal. Leading zeros or a different numeral base do not change the number.
- `.std.core.BytesSym` has type `ByteString -> Sym`. Both the length and every byte in order must agree. A zero byte anywhere in the sequence is significant. This operation accepts an empty byte sequence.
- A local unique symbol compares by the identity of its introduction. A display name, when present, supplies no equality with another local symbol. Generating or importing this identity must respect [pure normalization](index.md#compile-time-normalization).

With the two standard constructors in scope, `NatSym 0x41` and `NatSym 65` yield one key. `BytesSym b"A"` and `BytesSym b"\x41"` yield another. Both are distinct from `TextSym "A"`, and `BytesSym b"\x00A"` differs from all three. Two resolvers receiving the same numeric or byte payload must produce equal keys for the same constructor. No assignment of process-local intern numbers can alter these results.

The expression `r.@{ NatSym 65 }` selects a numeric field directly. A [wildcard binding](../compile-units.md#bringing-record-fields-into-scope) requires keys with identifier spellings. A numeric or byte key has none. An explicit projection or a renamed selector such as `&{ @{ NatSym 65 } = count; } = r;` binds its value to a source name.

### Replaying a closed symbol key

For a closed key, the first profile fixes the constructor and what identifies its payload. An independent checker can interpret the four cases as a sum of ordinary values. The table starts after the interface's storage format has been decoded.

| Form | What the checker recovers |
| --- | --- |
| Text key | A finite sequence of Unicode scalars in order. An empty sequence, NUL, or leading U+FEFF is valid. The rules for a bare source identifier apply only when lexing source. |
| Natural key | One exact `Nat`. The numeral’s source radix and the machine’s word width have no bearing on its identity. |
| Byte key | A finite sequence of octets in order, including any trailing zeros. An element above 255 makes the supplied payload invalid. |
| Local key | The introducing site in the producer’s logical unit and normalized declaration. Resolve an interface-local reference using that interface’s evidence. |

Different constructors give different keys. Within one constructor compare the recovered values. For text and bytes, the [ordinary expansions](kernel-literals.md#replaying-text-and-byte-strings) let the checker compare exact sequences even when the two producers use different storage representations. The three public injections simply attach their constructor to the checked argument in this interpretation. A local key comes from a verified introduction or a reference to one. A private slot number has meaning only through that reference. The resolver still supplies the [bootstrap keys](../compile-units.md#bootstrapping-key-notation) that identify the standard text constructor.

Suppose two checked interfaces use private tables. The left table’s slot 0 designates site A. The right table’s slots 0 and 1 designate B and A respectively. Compare the left key with each right key. The first pair is distinct and the second is equal. If the right interface later supplies slot 2 as another reference to A, it too compares equal. While the checker lacks the evidence for slot 2, it cannot use that reference to establish either equality or distinctness. A reference known to be outside its table is invalid. [Provider failures](../compiler-library.md#when-the-provider-cannot-finish-a-lookup)

The [Agda fixture](../../examples/ClosedSymbols.agda) takes a decision procedure for the identity of already resolved sites. For closed keys it returns either an equality witness or a refutation. It proves that replay succeeds exactly for payloads and references representing the recovered key. Supplying missing evidence preserves every completed comparison when earlier resolutions stay fixed. The fixture checks malformed scalars and oversized octets, and distinguishes an empty text key from an empty byte key. This establishes the comparison law for these four closed forms. Checking a generic projection still requires the appropriate [evidence about its key](index.md#generic-projection-keys).

### A natural number inside a symbol

The standard `Nat` needs a brand of type `Sym`. Must the checker already have `Nat` to describe the numeric case of `Sym`?

In a [model of closed keys](../../examples/SymbolBootstrap.agda), the numeric payload counts successors. The model first forms keys using this count, validated scalar and byte sequences, and resolved sites. It can then use a local key as the brand of the public natural-number family. To interpret `NatSym`, count the successors in that family. For example, two successors of its zero give the numeric key 2. Rebuilding the branded number from the count recovers the original by induction. At an unknown number, the round trip needs that proof. It supplies no new [conversion rule](type-system.md#conversion-and-proofs).

For each of the four cases, converting an input to a key and back preserves the input. Converting a key to its input and back also preserves the key. Text and byte strings enter the model with their sequences already checked. The local case takes the identity of an existing introduction. Recovering the input in this proof gives no source operation for constructing a site from a number.

#### Checking the conversion from `Nat` to a numeric key

Suppose a producer writes `NatSym 2` and a consumer reads a [closed numeric key](#replaying-a-closed-symbol-key) with payload 2. How can they agree when the symbol type has to exist before the public `Nat`?

Use the [private count](#checking-the-first-constructor-names) for the payload. Write `number` for the numeric constructor of the [key family](#checking-a-symbol-family-before-linking) with its three parameters supplied. Here is the conversion in Sigmal, with the private declarations in scope.

```sigmal
lower = \ (n : Nat) -> Count = ^ n {
    Zero => Count.Z;
    S k => Count.S (lower k);
};
NatSym = \ (n : Nat) -> Sym = number (lower n);
NatSym (Nat.S (Nat.S Nat.Zero))
```

The [Agda fixture](../../examples/NumericKeys.agda) checks the two branches using the eliminator derived from the [branded natural-number family](kernel.md#recognizing-an-imported-natural-number-type). The motive returns `Count` for every argument. The successor branch receives both the predecessor `k : Nat` and its recursive result `r : Count`. It returns `Count.S r`. Changing the argument of `Count.S` to `k` fails the domain check.

The fixture first checks the adapter with six inputs in scope. These are `Sym`, the natural-number brand, `Count`, its two constructors and `number`. It then [checks their replacements](../checked-interfaces.md#interpreting-a-producers-dependency-references) in the context with the actual key and count declarations. Both contexts derive their eliminator from the same keyed declaration at the corresponding brand.

The proof uses the two [constructor steps](kernel-inductives.md#computing-one-constructor-step) returned by the checker. At zero the count is `Count.Z`. At a successor the step exposes one recursive call on the predecessor. Induction on the input numeral gives the same term as the independent key encoder, including the count under `number`. In particular, both paths to the key for 2 give `number (Count.S (Count.S Count.Z))`.

Returning `r` unchanged in the successor branch would still give a function of type `Nat -> Sym`. It would send every numeral to the key for zero. To see which check catches the error, replace `(App (var 7) v)` with `v` in `step` in a [scratch copy of the fixture](../implementation-gaps.md#replaying-the-proof-fixtures). The proof of `tally (suc k)` fails.

With an unknown `n : Nat`, the eliminator in `lower n` waits. The outer `number` constructor is already visible. A client can [observe this distinction when checking a type index](../compile-units.md#when-two-symbol-constructors-agree-pointwise).

### Checking the first constructor names

How can a checker read the name `S` before it can check `TextSym "S"`? In a [checked example](../../examples/FirstLabels.agda), the declaration already carries a closed text key with the single scalar U+0053. Its tag and scalar are part of the input, just as the level in [`(U 0)`](kernel.md#checking-nat-before-elaborating-source-numerals) is part of a core term. Neither requires a source lookup.

Starting in the empty context, check these two structural families in order. All four constructor names stand for closed text keys.

```text
Count    : (U 0)    Z : Count       S : Count -> Count
Sequence : (U 0)    E : Sequence    C : Count -> Sequence -> Sequence
```

The first family lets the checker express 83 as 83 applications of `S` to `Z`. Call that term `n`. The second gives `C n E` the type `Sequence`. Reading this sequence back as text must recover the key used for `S`. A sequence containing 0xD800 also has type `Sequence`, but fails the scalar check.

These declarations give the same context with any table of local sites. The checker can read all four text keys before it has such a table. Reordering the constructors preserves `S Z`. Swapping their keys alone changes the family. Repeating a key makes the declaration invalid.

Now suppose another declaration uses a local key for its successor. The fixture tries to resolve the reference before comparing the two families. If the site is unavailable, the comparison stays unfinished. Once the reference resolves, the local key differs from the text key `S` regardless of which site it denotes.

#### Reading a payload under later bindings

Number the slots from zero, starting with the nearest binding. In the context just built they are `C, E, Sequence, S, Z, Count`. After one more binding, slot 1 means `C` and slot 2 means `E`. A reader that still treats slot 1 as the empty sequence would accept the constructor `C` as empty text.

The [reader](../../examples/FirstLabels.agda) works on constructor forms after normalization. It first removes as many bindings as the checker has added since the two declarations. If the term still refers to one of those bindings, the reader cannot recover a closed payload. For example, under `x : Count`, the term `C x E` needs a value for `x`. The proof shows that removing the extra bindings recovers any original term and that putting them back reconstructs every input the reader accepts.

The same sequence can supply text or bytes. Write `C 256 E` for the sequence whose only count is 256. Reading it as text gives U+0100. Reading it as bytes fails because an octet can hold at most 255. For every finite sequence, the proof checks that reading its constructor term gives the same result as validating the counts directly. Conversely, re-encoding an accepted text or byte sequence recovers the entire constructor term, including the positions of its references.

These two families illustrate one possible dependency order. The proof uses the [model above](#a-natural-number-inside-a-symbol) for the public text constructor.

### How the Rust compiler builds symbols

Suppose a unit declares `k = @{};` before it opens the prelude. To type `k`, the compiler needs `Sym`. It checks the following [definitions](../../examples/symbol-profile.sigmal) in a private scope with one input, `Site : $ { 0 }`. The labels are closed text keys.

```sigmal
{{#include ../../examples/symbol-profile.sigmal}}
```

For each introduction the checker adds a fresh parameter `a : Site`. The value of `k` is `Key.L a`. Forwarding `k` through another unit preserves `a`. A second introduction gets a separate parameter `b`, so `Key.L b` cannot select a field named by `k`. The checker has no proof that `a` and `b` differ inside the theory. An empty match on an assumed equality between those two keys therefore fails coverage.

The source checker and the [proof reader](../checked-interfaces.md#referring-to-a-symbol-constructor) share [three functions](../../examples/symbol-adapters.sigmal). The first request for one of these functions loads the sequence types and checks all three definitions. A proof can use them before the checker has loaded `Int`, `Rat` or the prelude record. `NatSym` counts successors, `TextSym` reads the number of each validated scalar and `BytesSym` counts the steps in each `Fin 256`. A literal can take a shortcut to the same constructor term. The [compiler examples](../running-compiler.md#checking-string-and-symbol-values) use these terms as indices.

The private `Codes` type can represent a sequence containing 256. That count is valid in a text key and invalid in a byte key. Only the public adapters and site introductions are available to source programs. The key reader also checks the scalar or octet range before accepting a concrete key. The [Agda experiment](#keeping-invalid-payloads-out-of-keys) puts the bounds in the payload types.

### Checking a symbol family before linking

Suppose a producer knows just one local site, `a`. If it declares a type `Site` with `a` as its only constructor, an exhaustive match proves that every `x : Site` equals `a`. A linker that extends the declaration with a second constructor `b` loses that proof. Applying the old theorem to `b` would equate two distinct constructors.

The [Agda experiment](../../examples/SiteParameters.agda) checks this counterexample and tries a different representation. Starting in the empty context, the checker validates `Count` and `Sequence` as above, then one structural family `Key`. Its three uniform parameters stand for validated text, validated bytes and local sites. Each has type `U 0`. The four constructor labels are closed text keys.

```text
Key t b s : U 0
T t b s : t     -> Key t b s
N t b s : Count -> Key t b s
B t b s : b     -> Key t b s
L t b s : s     -> Key t b s
```

In a client, bind `t`, `b`, `s` and two site values `x y : s`. Both `L t b s x` and `L t b s y` check. Apply an abstract family `D : Key t b s -> U 0` to these keys. Using `x` twice gives the same type. Replacing one occurrence with `y` makes conversion fail.

Let `Z` be the zero of `Count`. The checker accepts `N t b s Z` and rejects `L t b s Z`. Choosing `Count` as the site type would let anyone supply a number as a site. The fixture accepts `L t b Count Z` at `Key t b Count` and rejects it at `Key t b s` with `s` abstract.

Once the checker has [verified the origins](#checking-the-local-references-in-an-interface), it can renumber sites. The fixture proves that a map between site representations preserves every closed key comparison exactly when the map is injective. This applies to the sites themselves. Several private slots can still name one site.

An importer must [recover the original sites](../checked-interfaces.md#following-a-local-reference-across-imports) before it can use these variables. The [first profile](index.md#the-primitive-signature-of-the-first-profile) still needs a joint check of its declarations. Comparing resolved keys in the checker gives a program no new reduction rule for equality on an abstract type.

#### Keeping invalid payloads out of keys

The raw `Sequence` above can store the count 256 even when its reader expects bytes. Could the type of the payload itself rule that out before the checker has the branded `Nat` or `ByteString`?

The [constructor fixture](../../examples/KeyPayloads.agda) checks four more structural families after `Key`. `One` has one nullary constructor. `Double A` has two constructors, each taking an `A`. `Sum A B` takes either an `A` or a `B`. `List A` is the usual empty list or a head and tail. These are private helpers in this experiment. The [public carriers](kernel-literals.md#replaying-text-and-byte-strings) keep their standard brands.

Write `Bits n` here for the type expression obtained by applying `Double` to `One` exactly *n* times. In `Double A` the outer constructor selects the most significant bit. The key `"0"` selects the lower half and `"1"` the upper half. In `Sum A B`, the right branch starts after all the values of the left branch. Constructor keys determine these roles regardless of declaration order.

Use `List (Bits 8)` for the byte payload. For text, take a list of scalars. The scalar type splits at the surrogate gap. Each side is a sum associated to the right, with alternatives in the order shown.

| Scalar range | Alternatives | Number of values |
| --- | --- | ---: |
| U+0000 through U+D7FF | `Bits 15`, `Bits 14`, `Bits 12`, `Bits 11` | 55,296 |
| U+E000 through U+10FFFF | `Bits 13`, `Bits 20` | 1,056,768 |

For example, the first alternative on the upper side covers U+E000 through U+FFFF. The second starts at U+10000. Setting all 20 bits to one gives U+10FFFF. No choice reaches a surrogate.

The [finite sum proof](../../examples/FiniteSums.agda) assigns each constructor tree a number starting at zero. It proves the number is in range and each number in range has exactly one tree. The [scalar proof](../../examples/ScalarRanges.agda) adds the offset 0xE000 on the upper side. Converting between these trees and the existing validated scalar type preserves the value in both directions.

The fixture counts the alternatives in the emitted types and replays selected terms with the site type still abstract. It accepts U+10FFFF and byte `0xFF`. It rejects seven or nine bits for a byte, a raw count in a byte list, and an empty scalar list in a byte key.

#### Comparing the generated text and byte keys

The [typing proof](../../examples/KeyPayloadTyping.agda) starts with the context returned by the declaration checker. For every tree, the chosen constructors produce a term of the corresponding type. The proof extends to lists of any length. Whenever the [text or byte reader](kernel-literals.md#replaying-text-and-byte-strings) succeeds, the generated term has the expected `Key` type and the numbers assigned to its elements reproduce the input sequence in order.

For two keys built this way in that context, **kernel conversion agrees with comparing the tags and decoded sequences**. Empty text and empty bytes have different constructor heads. The text keys for U+00E9 and for U+0065 followed by U+0301 also differ, even if they look alike.

The [conversion proof](../../examples/KeyPayloadConversion.agda) uses the [rule for applications with rigid heads](kernel.md#comparing-applications-of-an-assumed-function). After expanding local definitions, each constructor still has its own binder. Conversion therefore requires the same outer constructor and corresponding arguments that convert. Repeating this reasoning down the list and each tree recovers the same choices. The reader’s round trip then gives the same sequence. Conversely, equal inputs with the same tag produce identical terms, including the type arguments.

This argument covers the encoder’s output in the finite function fragment. An unknown variable of type `Key` supplies no sequence to compare. A different implementation of `TextSym` or `BytesSym` still needs to show that it produces the specified keys.

#### Comparing all four kinds of keys

Suppose [private slots](#when-two-declarations-share-a-numbering) `0` and `1` refer to the same site. If a function takes both as [arguments](#passing-imported-sites-to-a-function), pass it the same variable twice. Giving each slot its own variable would make the two keys fail to convert. Slot `0` in another unit may refer to a different site and need a different variable.

[ResolvedKeyConversion.agda](../../examples/ResolvedKeyConversion.agda) extends the checked context above with any number of variables of the abstract site type. The encoder reuses the text and byte terms, writes each natural as zero followed by successors, and takes each local payload from those variables. All four forms have the same key type. Two generated terms convert exactly when their tags and payloads agree. For local payloads, agreement here means the same variable in this context.

The proof again compares constructor heads and arguments. The heads stay rigid when the context grows. For terms that predate the site variables, substitution can undo the shift in variable numbers. This step uses raw conversion and needs no inhabitant of the site type.

Now replace each variable with its verified origin. This preserves every comparison result if and only if distinct variables have distinct origins. The comparison itself cannot verify the table. Swapping two origins preserves every comparison but can select the wrong field. The [Boolean and unit declarations](kernel-inductives.md#checking-both-families-with-a-definition-of-sym) show what happens if two site variables become one. A constructor that failed at the requested brand can then pass.

For [field names from two records](kernel-records.md#from-field-labels-to-kernel-conversion), the checker can build this context once it has resolved all the names. The proof starts with closed keys. It does not decide whether an open expression justifies a [generic projection](index.md#generic-projection-keys).

#### Witnesses for the site parameters

Suppose a record uses two different local symbols as field names. Can the checker justify its assumptions about the sites while keeping the two fields distinct?

Start with the checked declarations through the [private list type](#keeping-invalid-payloads-out-of-keys). The [Agda proof](../../examples/SiteWitnesses.agda) gives [witnesses](index.md#justifying-an-opaque-declaration) for the abstract type `X : U 0` and any finite list of site variables of type `X`. Use the earlier `Count` for `X` and a count for each site. This works before the declaration of the public `Nat`. The substitution leaves all earlier declarations in place.

For example, suppose two paths lead to site A and a third leads to B. Choose zero for A and one for B. Here `Z` and `S` are the zero and successor constructors of `Count`. The table omits the common type arguments.

| Key | Term after substitution |
| --- | --- |
| A through either path | `L Z` |
| B | `L (S Z)` |
| The numeric key zero | `N Z` |

If A and B both receive zero, each key still has the expected type, but the two field names become duplicates. For **all generated keys**, conversion agrees before and after substitution exactly when distinct site variables receive distinct counts. The constructor distinguishes `L Z` from `N Z` even though their payloads now agree. The text and byte payloads use only earlier declarations.

The proof applies this result to the [field comparison](kernel-records.md#from-field-labels-to-kernel-conversion). Number the verified sites in one shared context. Two field labels agree exactly when the substituted key terms convert. Aliases share one variable. A later comparison may number its variables differently.

The witnesses belong to the proof. Clients still see an abstract site type. In particular, `X` and `Count` are distinct before substitution and identical afterward. Using this interpretation to decide arbitrary type comparisons would let a client pass a count as a site. The proof assumes [verified origins](../checked-interfaces.md#following-a-local-reference-across-imports) and leaves the runtime representation of symbols open.

#### Supplying all eleven prelude sites

The [prelude example](../compile-units.md#which-sites-supply-the-prelude-brands) uses one site for `Unit` and its value `unit`. It uses separate sites for `CString` and a copy with identical constructors. Can one choice of witnesses account for both cases?

[PreludeWitnesses.agda](../../examples/PreludeWitnesses.agda) gives `X` the local definition `Count`. It gives each of the eleven site parameters a different numeral, counting positions from the end of the context. Each definition occupies the parameter’s original position, so later declarations still refer to the same entries. The proof checks the resulting context and shows that the prelude still has its thirteen-field type.

A client reads `CString` from the assembled prelude. The expansion of every decoded C string checks at that projected type. The copy’s `End` checks at its own type and fails at `CString`. These results hold both while the site parameters are abstract and after the proof assigns each a distinct number.

The proof works backwards from the numbered sites. If the client could use the copy’s `End` at both types, both typings would survive the assignment. Uniqueness of typing would then force the two brands to convert. Their distinct numbers rule that out.

Giving every site zero illustrates why the numbering matters. The prelude still checks. In this test context the two keys convert, so the copy’s `End` passes as a `CString` even though the resolver found two different origins.

With the chosen numbering, **two brand keys convert exactly when the resolver decodes their references to the same origin**. The proof covers all twelve uses in the example. If two references have the same origin, they already use the same parameter. For the converse, unfold the definitions. The local symbol constructor still has a fixed head, so its final arguments must represent the same count. That count identifies one parameter and hence one origin.

Clients must still see `X` as abstract. The fixture proves that exposing its definition would make the previously distinct types `X` and `Count` convert. The proof assumes the earlier declarations of the count type and its constructors, along with the prelude’s families and eliminators.

#### Reading a key payload from a record

Suppose `f` takes `x : A` and returns a value of type `B x`. Store `x` in a record with one field of type `A`. The call `f ((&{ payload = x; }).payload)` still checks at `B x`, even when the result type depends on the argument. The projection reduces to `x` in both the call and its result type.

[RecordKeyPayloads.agda](../../examples/RecordKeyPayloads.agda) applies this argument to all four key constructors. Reading an empty scalar list from two differently named fields gives the same text key. Reading an empty byte list from a field of the same name gives a different key. More generally, the [record checker preserves the comparison](kernel-records.md#can-records-change-a-comparison-of-function-terms) of the original keys. The tags and payloads must agree, including the choice of site variable for a local key.

#### Converting a list for a text or byte key

The [public carrier examples](kernel-literals.md#replaying-text-and-byte-strings) store a list of checked scalars in the `scalars` field of `Text` and a list of `Fin 256` in the `octets` field of `ByteString`. The key constructors expect private lists of [scalar or octet trees](#keeping-invalid-payloads-out-of-keys). Even an empty list needs conversion because the two list families have different constructors.

The [list conversion fixture](../../examples/SequenceKeys.agda) starts with the list obtained by projection. Suppose `encode` takes one public element to a private tree. Write `E` and `C` for the empty and nonempty constructors of the private list. The conversion follows two equations.

```text
lower Nil          = E
lower (Cons x xs)  = C (encode x) (lower xs)
```

The checker derives the eliminator for a branded list and checks the `Nil` branch without assuming that the element type has a value. The `Cons` branch applies `encode` to the head and uses the recursive result as the private tail. Passing the public head directly to `C` fails. The fixture then checks the function with the private list constructors and the text or byte tag in place. Pairing the scalar converter with the byte tag fails.

For empty text and empty bytes, the tagged results agree with the independent key reader. For any finite chain of `Cons` ending in `Nil`, the [constructor steps](kernel-inductives.md#computing-one-constructor-step) preserve the order of the elements. For example, the text key for two elements `x` and `y` reduces to `T (C (encode x) (C (encode y) E))`, omitting the uniform parameters of `T`. A variable tail leaves the recursive call waiting. A variable head stays under `encode`.

The list proof takes the public element type and its encoder as parameters. For text the element type is `Scalar`. For bytes it is `Fin 256`.

#### Encoding one scalar

Consider the two adjacent scalar values U+D7FF and U+E000. U+D7FF selects the last alternative in the [lower range](#keeping-invalid-payloads-out-of-keys) and sets all eleven bits to one. U+E000 selects the first alternative in the upper range and sets all thirteen bits to zero. Subtracting the size of the lower range, 0xD800, from 0xE000 would give 2048 and put that second value in the wrong place.

Start with the number in a [checked scalar](kernel-literals.md#replaying-text-and-byte-strings). Below 0xE000, use the lower tree and keep the number. Otherwise use the upper tree and subtract 0xE000. The scalar witness rules out the entire surrogate interval and every number above 0x10FFFF. The private arithmetic helper relies on that check.

Within either tree, each choice covers consecutive numbers. If the left side has `k` values, a number below `k` goes left unchanged. A number at least `k` goes right with `k` subtracted. Both sides of a `Double` use the same function for the remaining digits. A singleton returns its sole constructor.

The [Agda proof](../../examples/ScalarEncoding.agda) starts with any tree the reader can produce. Encoding its number recovers that tree, since the left side has rank below `k` and a right rank of `k + r` takes the right branch with remainder `r`. The reader preserves each scalar’s number, so the two encoders agree on every checked scalar and on every finite list in order. The next example implements the branch decision in Sigmal.

#### Choosing a subtree by structural recursion

At a split with threshold `k`, suppose the left branch has already been written as an expression `x : X` using the original input. The right branch is a function `g : Nat -> X` of the remaining offset. With `X : $ { 0 }`, `x` and `g` in scope, the following function makes the choice.

```sigmal
cut = \ (k : Nat) -> Nat -> X = ^ k {
    Zero => g;
    S i => \ (m : Nat) -> X = ^ m {
        Zero => x;
        S j => cut i j;
    };
};
cut
```

For example, `cut 2 5` reduces to `cut 1 4`, then `cut 0 3`, then `g 3`. At the boundary `cut 2 2` gives `g 0`. Just below it, `cut 2 1` gives `x`. In the last case the left branch still has the original input 1.

The [checked term](../../examples/ScalarBranch.agda) uses the natural-number eliminator twice. The outer match returns a [function](type-system.md#a-recursive-call-with-a-changing-accumulator), so the recursive result for `i` already has type `Nat -> X`. The inner match applies that function to the predecessor `j`. Passing the inner recursive result instead fails because it has type `X`.

For all numerals `k` and `n`, the two constructor steps and ordinary function application reduce `cut k n` to `x` when `n < k` and to `g (n − k)` otherwise. An unknown `k` leaves the outer match waiting. The proof describes the result without prescribing an evaluation order or a cost for computing it.

#### Building the scalar tree

For a two-bit value the split is at 2. Encoding 2 must select the upper half and pass 0 to the one-bit encoder. Passing 2 again would still typecheck. So would swapping the two tags. Either mistake changes the key.

The [generated function](../../examples/ScalarTree.agda) uses one copy of the child encoder `c : Nat -> A` at each `Double A`. Let `low` and `high` be the constructors keyed by `"0"` and `"1"`, each with `A` supplied. Put these bindings in scope before defining `cut`.

```sigmal
X = (Nat -> A) -> Nat -> Double A;
x = \ (f : Nat -> A) (u : Nat) -> Double A = low (f u);
g = \ (m : Nat) (f : Nat -> A) (_u : Nat) -> Double A = high (f m);
```

The call `cut k n c n` first selects a function. Below the threshold it gives `low (c n)`. At or above the threshold it gives `high (c (n − k))`. In a `Sum A B` the right branch uses the separate encoder for `B` on the same offset `n − k`. The root split uses 0xE000 so that U+E000 reaches the upper tree at offset zero.

The [natural-number check](../../examples/ScalarInstall.agda) supplies the same family, brand and eliminator as `NatSym`. The [typing proof](../../examples/ScalarTyping.agda) checks the function and both ends of the calculation. It also checks that exchanging the two `Double` tags preserves the type. The calculation follows the two checked constructor steps through substitution, then reduces inside the selected tag. By induction on the tree layout, the result for every validated scalar is exactly the reader’s term.

The generated function takes a natural number. The caller must supply a [validated scalar number](kernel-literals.md#checking-a-scalar-number). Even an invalid number produces some tree, so the result alone cannot certify the input.

#### From a checked scalar to a key payload

A text key starts with a list of `Scalar` values. Its element encoder first [reads the number](kernel-literals.md#constructing-a-scalar-and-reading-its-number) from each value and then calls the tree builder. Write `Point` for the private tree type and `tree` for the builder.

```sigmal
encode = \ (s : Scalar) -> Point = tree (number s);
```

For `encode (Scalar.Make 0xE000 Holds.Yes)`, the match inside `number` selects the `Make` arm. The arm returns 0xE000. The builder therefore selects the upper tree at offset zero. The type of `Make` requires the witness even though the arm ignores it.

The [Agda fixture](../../examples/ScalarPayload.agda) checks `encode` at `Scalar -> Point`. For each scalar the reader accepts, the proof follows the application to `tree`, uses the [constructor equation](../../examples/ScalarInstance.agda) inside its argument and finishes with the [tree calculation](#building-the-scalar-tree). The result is exactly the reader’s tree for that scalar.

#### Encoding one byte

The byte case needs a function from `Fin 256` to `Bits 8`. The key reader builds a tree from the byte’s numeric value. A Sigmal function can compute the same tree by matching on [the bounded index](../collections.md#indexing-a-vector-with-a-bounded-natural). Write `P` for `Bits 8`, `zeroBits` for eight zero digits and `bump` for an increment that keeps the low eight bits.

```sigmal
digits = \ (n : Nat) (i : Fin n) -> P = ^ i {
    First _k => zeroBits;
    Next k j => bump (digits k j);
};
digits 256
```

The [eliminator check](../../examples/FinEncoding.agda) keeps `P` fixed while the bound changes. In the second branch `j` has type `Fin k`. Its recursive result already has type `P`. Passing `j` directly to `bump` fails. For a chain of constructors the call reduces to one increment per `Next`, even when the bound of the innermost `First` is unknown. When `i` itself is a variable, the match waits.

To check the arithmetic, keep one extra digit during each increment. For example, `01111111` becomes `0 10000000`. Incrementing `11111111` would produce `1 00000000`. Dropping that leading one would change the value.

The [arithmetic proof](../../examples/OctetEncoding.agda) works at any width `w`. It shows that incrementing with the extra digit gives exactly the successor. If the original index has value less than `2^w`, so does every predecessor. Each increment on the way back therefore has a zero carry. At width zero the sole in-range value is zero and its digit sequence is empty.

The [digit functions](../../examples/DigitCases.agda) use the private `Double` family. Incrementing the empty sequence gives a single one. For a nonempty sequence, match on the leading bit and increment the shorter sequence to its right, keeping the carry. If the original leading bit was zero, prepend a zero to that result. If the leading bit was one, replace a carry of zero with `01` and a carry of one with `10`. Leave the remaining bits in place. The [computation proof](../../examples/DigitCalculation.agda) follows the two constructor equations and ordinary function applications, including a match on the result of another match.

The [byte check](../../examples/OctetKeys.agda) supplies the digit functions and the [checked natural-number constructors](kernel.md#recognizing-an-imported-natural-number-type) to the bounded-index computation. For **every** `i : Fin 256`, the resulting tree is exactly the one the key reader builds for `i`. Both trees have the same number, and at a fixed width each number in range has exactly one tree.

This reference computation can take 255 increments for a single byte. An implementation can use a packed byte directly when it preserves the checked result.

#### Encoding a list of bytes

Consider the key for `b"\x00\x00\xff"`. Write `B` for the byte tag. After the list traversal, each head still holds a call to `digits 256`. Computing those calls gives the same term as the [key reader](#comparing-the-generated-text-and-byte-keys).

```text
B (C 00000000 (C 00000000 (C 11111111 E)))
```

The digits here stand for trees. Each zero byte occupies its own list position. Even the empty input keeps the byte tag and gives `B E`.

The [composition proof](../../examples/ByteSequence.agda) covers every finite list built with the public constructors. At each `Cons`, the call left by the list traversal has the same bound and argument as the call in the single-byte proof. Replace that call with the reader’s tree for the head, then apply the induction hypothesis to the tail. The final comparison includes the tag.

The [type check](../../examples/ByteListTyping.agda) starts with the list in the `octets` field of a `ByteString`. The [arguments](../../examples/ByteArguments.agda) supply `Fin 256`, the checked function `digits 256`, the private list operations and the byte tag. The checker substitutes these arguments through the declarations of `List`, `Nil`, `Cons` and the derived eliminator in order. The function in the computation proof then checks at `List (Fin 256) -> Sym`.

The [input proof](../../examples/ByteListInputs.agda) checks each call in the comparison. `First n` gives a position in `Fin (S n)`. At the same bound, `Next n i` also needs a position `i` in `Fin n`. After checking those indices, the proof constructs the list using the same `Nil` and `Cons` as the converter. With the bound set to `256`, both the application and the reader’s result have type `Sym` in the same context.

The type alone would allow a converter that reverses its input. The computation proof requires the reader’s key with the bytes in their original order.

#### Encoding a list of scalars

The text key for `"e\u{301}e"` has three elements. Write `T` for the text tag and `p(n)` for the tree the reader builds for scalar number `n`. The first and last trees agree. The middle tree represents the combining accent.

```text
T (C p(0x65) (C p(0x301) (C p(0x65) E)))
```

Replacing the first two elements with U+00E9 changes the key. Empty text gives `T E`, which still carries the text tag.

The [list checker](../../examples/TextList.agda) installs the [scalar encoder](#from-a-checked-scalar-to-a-key-payload) in the same list traversal used for bytes. The resulting function checks at `List Scalar -> Sym`. The checker also verifies the reader’s output at `Sym`.

The [application proof](../../examples/TextSequence.agda) covers every finite list the literal reader produces. Each head contains a [checked scalar witness](kernel-literals.md#constructing-a-scalar-and-reading-its-number). The proof keeps that conversion in its original scope and shifts the finished scalar past the list brand, family, two constructors and eliminator. It checks both arguments of each `Cons` together. The function checker alone cannot justify the witness conversion.

The computation proof follows each call to the encoder and checks that it produces the reader’s tree at that position. Induction on the tail gives the exact tagged key, including repeated scalars in their original order.

#### Sharing one list declaration

The converters for text and byte keys can use the same `List` declaration. Even an empty list tells the checker which converter can take it. With both converters in scope, this expression returns the keys for empty text and empty bytes.

```sigmal
scalars : List Scalar = List.Nil Scalar;
octets : List (Fin 256) = List.Nil (Fin 256);
&{ text = keyFromScalars scalars; bytes = keyFromOctets octets; }
```

Replacing `octets` with `scalars` in the second call fails. Both arguments use the same `Nil` and the same list brand. The element types differ. The checker would have to convert `Scalar` to `Fin 256` even though neither list contains an element.

The [joint fixture](../../examples/PreludeLists.agda) adds the scalar declarations to the [context shared by numbers and C strings](../compile-units.md#linking-the-c-string-declaration). It checks that both converters refer to the same list site, family, `Nil` and `Cons`. Each uses the eliminator specialized to its own element type. Both return the prelude’s `Sym`. The next two examples check the public wrappers separately before [combining them](#checking-both-string-wrappers-together).

#### From a branded byte string to a key

The public [`ByteString` declaration](kernel-literals.md#replaying-text-and-byte-strings) wraps a record with one field, `octets`. Call the checked list converter `keyFromOctets`. Given `s : ByteString`, the body of `BytesSym` can use an ordinary match.

```sigmal
^ s {
    Wrap payload => keyFromOctets payload.octets;
}
```

The [wrapper check](../../examples/StringKeyWrapper.agda) derives the eliminator for the public `Wrap` constructor. Its result type here is always `Sym`. The branch receives the record, so it must select `octets` before calling the converter. The label table assigns that field slot zero. Selecting a different slot fails. The bare payload alone fails the core type check. When source code supplies a record literal at expected type `ByteString`, the [nominal record expansion](kernel-inductives.md#expansion-of-a-nominal-record) inserts `ByteString.Wrap`.

For `s = b"\x00\xff"`, the match hands the record to the branch. Applying the branch and projecting the field leaves the call to `keyFromOctets` on the two-element list. The zero byte stays first. If the checker knows only that `s : ByteString`, the match waits for a constructor. A wrapper with another brand can hold the same record. Passing it to this function fails the type check.

The reference compiler accepts both literal and constructed byte strings as keys. For example, `BytesSym b"\0"` and `BytesSym (ByteString.Wrap (&{ octets = List.Cons (Fin 256) (Fin.First 255) (List.Nil (Fin 256)); }))` select the same field. A concrete prefix with an unknown tail cannot select a field. An unknown octet also leaves the key unresolved, even inside a function that takes `i : Fin 0`. Applying `Next` 256 times to `i` gives a term of type `Fin 256`, but the checker still has no closed byte to use.

The [`BytesSym` fixture](../../examples/BytesSym.agda) takes the brand from a resolved declaration site. It checks the adapter with the actual list type and converter in scope. For every finite list, the call after projection is the starting term of the [list proof](#encoding-a-list-of-bytes), with its variable references shifted past the wrapper declarations. The proof assumes that the resolver has already established the site’s identity.

#### From branded text to a key

`TextSym` takes a [branded `Text` value](kernel-literals.md#replaying-text-and-byte-strings). Given `s : Text` and the [list converter](#encoding-a-list-of-scalars) named `keyFromScalars`, its body can use the same match as `BytesSym`.

```sigmal
^ s {
    Wrap payload => keyFromScalars payload.scalars;
}
```

The two payload records each have one field. The [label check](../../examples/StringKeyWrapper.agda) resolves `scalars` in the text record and `octets` in the byte record. Looking up either name in the other record fails. Each successful lookup yields slot zero in its own table. Only after lookup can the two functions share the same projection code. The checker still compares the brand and the payload type. Even a different brand with an identical payload type fails the check.

The [shared adapter](../../examples/StringKeyAdapter.agda) checks the match and projection with a variable for the list. The [text instance](../../examples/TextSym.agda) supplies the resolved text brand and the checked conversion from `List Scalar` to `Sym`. The match on `""` passes the empty list to the converter, giving the text key `T E`. The fixture also derives the type of the whole call in the record fragment.

For a literal such as `"e\u{301}"`, the record checker alone cannot establish the witness conversions inside the list. The proof uses the match equation with the same list on both sides. After projection, the remaining call is exactly the one covered by the list proof, shifted past the text brand and wrapper declarations. Its key has two scalars in order, U+0065 and U+0301.

#### Checking both string wrappers together

In separate one-field tables, `scalars` and `octets` can both occupy slot zero. The [joint check](../../examples/PreludeWrappers.agda) uses a single table so that it can compare the payload records directly. It puts `scalars` and `octets` after the thirteen prelude names, at slots 13 and 14. The numbers belong to this table. A different table can assign different numbers.

Both types use the same [wrapper family and constructor](kernel-inductives.md#expansion-of-a-nominal-record). The fixture specializes the checked `Wrap` step to each brand and payload. Reading `octets` in the text branch fails at the projection. To isolate the brand check, keep the entire text record, including the name `scalars`, and give the wrapper the byte string’s brand. That produces a well-formed type, but the original text converter cannot take it.

The [linking proof](../../examples/PreludeStrings.agda) supplies the [two list converters](#sharing-one-list-declaration) and constructs each brand from a distinct site variable. Even after this substitution, a wrapped empty text cannot have the copy’s type. Conversion of the two wrapper types would force conversion of their brand arguments. Reducing an argument or exchanging independent record fields preserves the family head, so neither operation can hide a difference between the two sites.

The same context contains the [C string family](../compile-units.md#linking-the-c-string-declaration). Replacing its brand with either the text brand or the byte string brand changes its type. All three brands use the same local symbol constructor, so the comparison comes down to the sites.

These checks establish which types convert with those site variables in scope. If a loader supplied the same site twice, the brand comparison would no longer distinguish the copy. The [prelude origin check](../compile-units.md#which-sites-supply-the-prelude-brands) follows these three brands and the shared `List` and `Fin` brands back to their producers.

#### Moving site references between comparisons

Suppose one check uses the local keys `(A, B)`, another uses `(B, A)`, and a third uses `(C, B, A, A)`. In the [temporary contexts](kernel-records.md#from-field-labels-to-kernel-conversion) built for those lists, A has variable number 0, then 1, then 2. To reuse a term, look up A by its verified origin. Copying the number 0 into the last context would silently change A to C.

The [renaming proof](../../examples/SiteRenaming.agda) uses the same checked constructor declarations and abstract site type in each context. The destination must contain every origin in the source. To compare terms from two contexts, build a third from the concatenated key lists. Each source variable has a unique destination, and distinct source variables stay distinct. Under a lambda the argument keeps its binding. References to outer sites shift past it.

This renaming preserves typing in the finite function fragment. **Two terms convert after renaming exactly when they converted before.** For the reverse direction, undo the renaming on all the original positions. Extra site variables have no definitions to unfold. The inverse can map them to the position of the abstract site type for the raw conversion proof. That inverse need not preserve typing.

Renaming a generated key gives exactly the term the destination would build from the resolved key. Moving a term through the second context in the example gives the same term as going directly to the third, even if the two paths use different occurrences of A. Both choose the unique variable for A. A separate [renumbering proof](kernel-records.md#renumbering-resolved-fields) covers the labels used for resolved fields, including inside nested records.

These results require consistent origins across reads. A change that makes two formerly distinct sites aliases requires a fresh check. Supplying the same value for two [formal parameters](../checked-interfaces.md#interpreting-a-producers-dependency-references) can also make two previously distinct terms convert.

#### Where a returned local key comes from

Consider a computation that returns one symbol. Collect its site inputs in a list, including its own introductions and sites from imports, arguments and captured values. Keep all other inputs fixed.

Add one possible site to the representation. Suppose that for every injective renaming into this larger set, renaming the inputs and running the computation gives the same key as renaming the original result. The [proof of `Origin.used`](../../examples/SiteParameters.agda) shows that if the result is a local key, its site occurs in the list. In particular, an empty list rules out a local result.

To see why, suppose a result names a missing site `a`. Compare two renamings. One keeps every site in place. The other sends only `a` to the extra site. They give identical inputs but would require different results.

The extra site matters. With just one site `a`, a function that always returns `a` respects every permutation, even on an empty input list. The fixture proves that no extension of this function can satisfy the condition above.

The experiment also supplies a comparison function for each representation. With these as inputs, `Choice.follows` proves the renaming property for a function that returns the first site if the first two agree, and the numeric key zero otherwise.

For an arbitrary computation, this argument assumes that renaming commutes with evaluation. For a [body that selects a site](../../examples/SiteSelection.agda), we can prove it.

Give the body an abstract type `X : $ { 0 }` and any number of variables of type `X`. These are its only free inputs. Check the body at `X` in the finite function fragment, then reduce just far enough to expose its head. Every step of head evaluation is a reduction in that fragment. The [termination proof](finite-normalization.md#accounting-for-each-reduction) gives a finite allowance for the whole check and evaluation. The result is [one of the variables](finite-normalization.md#what-can-a-closed-polymorphic-function-return). The checker knows its position before it sees any site values.

For example, bind `x y : X`, define the identity function locally and apply it to `x`. One step exposes the function. The second returns `x`. The fixture checks this expression as the payload of `L` and proves that looking up the selected position returns the first input even if the two sites coincide. It also rejects a call whose argument has the wrong type even when the function would discard it.

Reading that position after mapping all the inputs gives the same result as mapping the selected site. This holds for **any** map of sites. A body that compares sites, like `Choice` above, can distinguish two inputs that a map merges. Its proof needs injectivity.

The caller must still show that each binder stands for the right verified site. Exchanging the bindings of `x` and `y` preserves the typing and renaming proofs but can change the returned key. The [ordered-pair example](#passing-imported-sites-to-a-function) derives the binding of each variable from the producer’s tree.

## Identity of a local symbol

A [named `key = @{};` definition](syntax.md#declaring-a-local-unique-symbol) or the [anonymous identity of a nominal type expression](syntax.md#nominal-type-expressions) introduces a site `s`. The core value `(localSym s)` refers to that particular site. A local site belongs to its resolved logical unit. Distinct introduction sites in that unit are distinct even when they have the same source spelling in different scopes. Two different logical units containing identical source introduce different local symbols. Loading the same pinned unit through two aliases or storage backends preserves its sites. An interface returning a symbol retains the producer's site reference as a dependency.

Calculate site identity **after desugaring and normalization**. Use the producing logical unit, the owning declaration and its normalized definition, and the introduction within that declaration. A unit result can itself own a site. During desugaring, keep track of which introduction each reference came from. Generating a symbol during reduction would make its identity depend on how often the checker unfolds a definition.

A named declaration can be anchored by its enclosing declaration and binding slot. Anonymous enclosing expressions also contribute their structural slots. For instance, two blocks passed as different arguments to one application can each declare a type named `T`. The argument positions distinguish their owners.

A block with no bindings around an introduction does not change its site. Thus `T = &@{} {};` and `T = { &@{} {} };` introduce the same nominal site in two revisions of the same logical unit. Adding an unused `u = 0;` before that block result also preserves the site when the normalized owner and its dependencies are unchanged. Bindings in a block returned by another block retain their own introduction slots. Flattening those blocks preserves each slot; two shadowed bindings still introduce distinct sites. An application also keeps the sites of its arguments when a returned block or an ascription wraps its partial call: `first { s = @{}; s } 0` and `({ first { s = @{}; s } }) 0` introduce the same `s` site.

A site inside a generic declaration denotes the same symbol value after every substitution of its parameters. Its owner is the unspecialized declaration, even when a caller uses it with different arguments. A record with one field may use a rigid `K : Sym` as its key. An introduction in that field belongs to its unspecialized field site; supplying `K = a` or `K = b` does not create new sites. Two uses of the resulting symbol as labels fail the duplicate-key check. Closed computed keys use their normalized symbol values, so changing an alias or exchanging independent fields does not change their owners.

The single-field rule protects substitution without assuming keys are distinct. A row written with both `@{ K }` and `a` would have duplicate fields if a caller supplied `K = TextSym "a"`. The first profile rejects that row under an open `K`; a caller can still build it after supplying a concrete, distinct key. If an initializer contains `s = @{};`, specializing its sole field label once at `a` and once at `b` still yields the same `s`. A function returning that record remains an ordinary value and can pass through another function or record before specialization. Checked proof replay preserves the symbolic binder and its unspecialized site.

Keep an owner’s introductions as distinct binders during normalization. Substituting one key into two fields leaves two references to the same binder. [Expanding a function with several binders](function-expressions.md#expanding-a-function-with-several-binders) can also use one annotation in both a product and a lambda. Both uses retain the sites of that annotation. Writing two introductions with identical payloads leaves two binders. Replaying the normalized declaration must preserve this correspondence, including when a checker sorts record keys or shares subterms. For sites in distinct record initializers, [exchanging independent fields](#exchanging-fields-that-introduce-nominal-types) preserves their correspondence by key. [Replaying two nominal types with the same payload](../checked-interfaces.md#replaying-two-nominal-types-with-the-same-payload)

A grouped function gives each parameter the site position it has in equivalent nested lambdas. When `C` does not depend on `y`, an introduction in the body of `\ (x : A) (y : B) -> C = e` has the same site as in `\ (x : A) -> B -> C = \ (y : B) -> C = e`. An introduction in the nested form’s separately written outer annotation has its own site.

Bound references also let a site occur in its own declaration without embedding its final identity. References to external opaque declarations retain their checked identities. Changing an unrelated named binding or independent record field leaves the owner’s normalized definition and site intact. Anonymous structural slots count earlier site-bearing siblings; inserting or removing one can move a later site. Site-free anonymous siblings do not advance that ordinal. Diagnostic spans, formatter whitespace, comments, a counter across the unit, and raw source revision hashes contribute nothing to a brand. Build and proof replay still check the actual dependency snapshot. A brand alone supplies no ownership grant.

The reference compiler's [saved-interface cache](../checked-interfaces.md#checking-a-saved-interface-against-source) hashes the checked judgment, resolved dependencies, and evidence. For a pure interface, it can identify direct `s = @{};` sites by producer and path. A site inside a top-level text-named initializer also uses a replay-checked digest of that owner's normalized definition and local-site table. This includes a site under text-keyed fields of a record bound inside a top-level initializer, when at least two named bindings precede the field and every named owner contains only that site. An anonymous struct identity directly in a top-level text-named binding's annotation, or beneath literal text-keyed record fields there, uses its checked type and value as owner evidence. A site inside a simple text-named field of the final anonymous record is pinned by the exported judgment itself; an imported site is pinned by its dependency. Unrelated siblings before or after the owner, and unused bindings inside it, can preserve the interface. Changing the owner's checked definition or slot correspondence invalidates it. A local symbol in an owner key, or a path through an elimination or an intermediate binding without this evidence, uses the full source-token snapshot until the cache can prove its dependencies. Sites without these anchors and units with ownership contracts also use that fallback. Rechecking the source obtains the same brands under the same logical unit and owner declarations even when that check invalidates the cache.

| Operation | Result |
| --- | --- |
| Call a function twice when its body returns the symbol of one local declaration, including through an imported alias | Both calls return the same key. Inlining or specializing the function preserves that site. |
| Import that returned key and use it to project a field in another unit | The projection selects the producer's field, provided the imported key normalizes to that site. |
| Evaluate two local declarations with identical display names | The keys differ. A display name is not part of the comparison. |
| Re-export a key through two intermediate units | Both paths refer to the original site. Neither intermediate unit creates a new key. |

A value carrying a local symbol may escape its defining scope. Direct projection can use that value as its key. A wildcard cannot invent an identifier spelling for it. On replay, resolve references against the identified producer inputs and preserve the normalized site correspondence. Matching display names alone cannot establish it.

### Referring to a site in its own normalized declaration

Suppose a declaration introduces a local symbol, binds it to `x`, and returns a pair containing `x` twice. How can the key include the normalized declaration when that declaration itself mentions the key?

Normalize the body with a bound reference for each introduction. In this example, call the binder `s`. Substituting for `x` gives the template `pair(ref(s), ref(s))`. A completed key can now refer to the logical unit, the owning declaration, this finite template, and the binder `s`. Both elements of the pair carry the same key. If the declaration instead introduces a separate symbol for each element, its template has two distinct binders. The distinction survives even when both symbols have the same display name.

This construction assumes the checker has tracked each reference to its introduction. A producer can store the template once and use private slot numbers for its references. A consumer that renumbers the slots must preserve which binder each slot denotes. Sharing identical subtrees preserves that correspondence only if their bound references agree. References to opaque declarations outside the owner retain their checked identities as usual.

The [Agda fixture](../../examples/LocalSiteReplay.agda) checks this construction for local sites, pairs, variables, and let bindings. It proves that filling the normalized template with completed keys gives the same result as evaluating the original body with those keys. It also checks that changing the normalized body while retaining the unit, owner, and binder can change the key. [Cross-unit replay example](../checked-interfaces.md#replaying-two-nominal-types-with-the-same-payload)

### Checking the local references in an interface

Suppose a checker has the normalized template of one transparent declaration in a pinned producer. The template is `((S, S), (A, B))`. Substitution copied one reference to `S`. The other two leaves refer to independent introductions `A` and `B`. A reader can check an interface’s private numbering against this template even if it has never seen the producer’s slot numbers.

| Encoded value | Slot 0 selects | Slot 1 selects | Slot 2 selects | Result |
| --- | --- | --- | --- | --- |
| `((2, 2), (1, 0))` | B | A | first S | Accept |
| `((2, 2), (0, 1))` | A | B | second S | Accept |
| `((2, 2), (1, 0))` | A | B | second S | Reject. The last pair decodes to `(B, A)`. |

The last row swaps only the decoder. Slots 0 and 1 still select different keys. A test of distinctness alone would pass, yet a [client looking up an imported key](../compile-units.md#looking-up-a-root-field-with-an-imported-local-symbol) would reach the wrong field.

In the [Agda fixture](../../examples/SymbolBootstrap.agda), each slot points to a leaf by a sequence of left and right projections. Either occurrence of `S` yields the same key. Two slots may select that same introduction. A projection that ends at a pair or runs past a leaf is invalid.

The fixture decodes the value from left to right before comparing it with the template. It stops at the first unavailable lookup and ignores unused slots. A later reply can complete the check. If every definitive reply stays fixed, retrying preserves any completed decoding or rejection.

On success, the checker has a proof that the decoded tree equals the producer’s template. The fixture proves that using the same table to read the producer’s completed keys recovers the entire value with its original identities. A copy in a different logical unit still gives different keys.

This check assumes the producer has already identified the binders. It covers one owner with ordered pairs of local references. For independent record fields, [align the owners by field key](#exchanging-fields-that-introduce-nominal-types). The projections are internal to the example. [Version 1 of the proof package](../checked-interfaces.md#importing-another-package) carries no evidence for linking local references.

#### Recovering the meaning of a private slot

Given a complete encoded value and an independently checked template, can the reader tell whether *any* table would work?

For ordered pairs it can. In `((2, 2), (1, 0))`, the reader reaches slot 0 by going right twice. Following that path in `((S, S), (A, B))` gives `B`. Choose one occurrence of each slot this way, then compare the **whole** decoded value with the template.

| Encoded value | Result |
| --- | --- |
| `((2, 2), (0, 1))` | Slot 0 means `A` and slot 1 means `B`. Reusing the table for `((2, 2), (1, 0))` fails. |
| `((2, 2), (0, 0))` | Reject. Slot 0 would have to mean both `A` and `B`. |

Check all parts that share a numbering together. In the second row, checking the last two leaves separately would accept both. Keep the table with the encoded value. As the first row shows, two interfaces for the same producer may use different numbers.

The [Agda proof](../../examples/SymbolBootstrap.agda) shows that the inferred table succeeds whenever any table can reproduce the template. Every successful table gives the same completed key for each slot that occurs. If the interface supplies a table, check it as supplied. Finding another table that works cannot excuse an incorrect entry for an observed slot.

**Which slots may a client use?** Suppose the template is `(S, S)` and the encoded value is `(2, 3)`. Both slots denote the same key. A supplied table can also send slot 0 to the first leaf and still pass, because the value never uses slot 0. The fixture requires a successful comparison before client lookup and returns keys only for observed slots. Slot 0 remains unresolved. Filling in another path for it adds no evidence.

In the [package example](../checked-interfaces.md#reading-a-private-slot-in-the-claim-or-evidence), the checked declarations establish the meanings of three different slots for one site. A lambda can use any of them for its input type. Its annotation cannot establish a new binding.

Both examples assume the checker already knows which positions correspond. Consider a [record with independent fields](#exchanging-fields-that-introduce-nominal-types) keyed by `A` and `B`, both containing `unit`. If the record arrives in an unknown order with keys 0 and 1, either assignment recovers the same record. The values alone cannot tell the reader which key slot 0 denotes. The [record comparison fixture](kernel-records.md#comparing-keys-from-two-checked-interfaces) shows how adding a dependent field can expose the swap.

A re-export still needs the original producer’s identity. Checking the correspondence establishes neither the origin of the template nor the validity of a client’s proof.

#### When two declarations share a numbering

Two units can each give slot 0 to a different local symbol. Suppose a third unit returns both symbols in an ordered pair. If it uses one private table for that pair, it must give the two symbols different slots. Conversely, the same slot can occur twice when both paths re-export the same introduction.

For example, let `A` be the site the profile designates for `Nat`. Let `B` come from an identical declaration in another logical unit. The checker has independently established the origins at both positions. Each origin includes the unit, the owner, its normalized template, and the binder in that template.

| Expected origins | Encoded pair | Slot used as the brand of `Nat` | Result |
| --- | --- | --- | --- |
| `(A, B)` | `(0, 1)` | 0 | Accept |
| `(A, B)` | `(1, 0)` | 1 | Accept after renumbering |
| `(A, B)` | `(1, 0)` | 0 | Reject. The slot refers to `B`. |
| `(A, B)` | `(0, 0)` | 0 | Reject. No single table can account for both positions. |
| `(A, A)` | `(0, 0)` | 0 | Accept the re-export |

The [Agda fixture](../../examples/SiteBindings.agda) checks the whole pair before using a slot in the [natural-number family](kernel.md#recognizing-an-imported-natural-number-type). If a supplied table explains only the first position and the second lookup is still pending, the check stays unfinished. If the table also assigns slot 2 to `A`, the pair `(0, 1)` supplies no evidence for using slot 2. Retrying that same comparison cannot establish its meaning.

For any ordered tree in this model, successful recognition proves that the table accounts for the entire value and that the brand slot occurs in it. Every table that explains the value maps that slot to the designated site. The family must still pass its own checks. Exchanging the keys of zero and successor fails even with the right brand.

Two different slots can also re-export the same introduction. For `(A, A)` encoded as `(0, 1)`, a client may use either slot to name a field. Using both in one declaration gives a [duplicate field key](kernel-records.md#what-a-comparison-proves-about-local-keys).

When [following a local reference across imports](../checked-interfaces.md#following-a-local-reference-across-imports), the checker needs to know which pinned declarations supply the two positions and which references share a table. The comparison must include every defining occurrence in that numbering. Even [identical package bytes](../checked-interfaces.md#when-two-imports-have-identical-bytes) can refer to distinct introductions. Knowing the dependency still leaves the question of [which declaration supplied the key](../checked-interfaces.md#which-declaration-supplied-a-re-exported-key). A [version 1 package](../checked-interfaces.md#importing-another-package) lacks the evidence to establish those facts.

#### Passing imported sites to a function

Suppose the producer returns `(A, B)` and the [function body](#where-a-returned-local-key-comes-from) selects its first argument. How can a reader find the right slot when the producer changes its numbering?

The [Agda fixture](../../examples/SiteArguments.agda) binds one variable per leaf of the independently checked tree, from left to right. Each variable carries the path to its leaf and a proof that the path reaches the expected origin. With `(A, B)`, the first variable always means “go left”. In `(0, 1)` that path reaches slot 0. In `(1, 0)` it reaches slot 1. Both slots must resolve to `A` in their respective tables.

The reader first verifies the entire encoded tree. An unavailable entry for the right leaf keeps the check unfinished even when the function always returns the left argument. Reusing the original table with the second encoding fails when `A` and `B` differ.

The proof uses one fact about [tree projections](../../examples/SymbolBootstrap.agda). After a successful read, following a path in the encoded tree and resolving the slot gives the same answer as following that path in the origin tree. This holds even for a path that misses a leaf. Apply it at the position selected by the checked body. Every successful reading of the same tree then gives the same key as passing the origins directly. The body sees only the abstract type and its arguments.

This example relies on the ordered tree retaining its shape. When record fields can change places, a reader needs to [align fields by key](#exchanging-fields-that-introduce-nominal-types).

#### Checking two parts of one table

Suppose two declarations use one private numbering. A checker has read them separately and matched each against its independently verified origins. Can it reconstruct a single table for both?

| First declaration | Second declaration | Result |
| --- | --- | --- |
| `(0, 1)` means `(A, B)` | `(1, 2)` means `(B, C)` | The two readings agree on slot 1. Slots 0, 1 and 2 stand for `A`, `B` and `C`. |
| `(0, 1)` means `(A, B)` | `(1, 2)` means `(A, C)` | For distinct `A` and `B`, slot 1 has conflicting meanings. Reject the combined numbering even if the client asks only for slot 0. |

The [proof for ordered trees](../../examples/SymbolBootstrap.agda) gives an exact test. For every slot that occurs in **both** parts, the two readings must give the same completed key. This is necessary because any successful table must reproduce each occurrence. It suffices because the reader can take the first occurrence in the combined tree. If it lies in the other part, agreement on that slot gives the required key. The [family test](../../examples/SiteBindings.agda) checks both rows with `A` as the brand of `Nat`.

An unused entry in the first reader’s table has no bearing on what the second declaration establishes about slot 2. This test reconstructs a table from the occurrences. If the producer supplies a common table, check that table against the whole tree. The test also assumes that the declarations share a numbering. Even complete agreement cannot establish that fact.

### Exchanging fields that introduce nominal types

Within a record value, locate an introduction by its enclosing declaration, the field’s resolved public key, and the site within that initializer. In nested records the path includes each enclosing field key, so a site in `left.T` differs from one in `right.T`. Two introductions within a single initializer still have separate sites. Resolve the fields in source order before comparing owners. After exchanging independent fields, a field whose own resolved key, initializer, and dependencies are unchanged keeps its nominal types. This applies even if another field’s key changes. To justify a longer move by adjacent exchanges, check these conditions for each field at each step. [Scope of record initializers](syntax.md#scope-of-record-initializers)

An introduction *inside the expression computing a field key* cannot be identified by the key it creates. Its path uses the label’s ordinal among computed labels in the enclosing record whose expressions contain a written introduction, followed by the introduction’s path within that expression. A helper call that returns an existing symbol adds no introduction. Adding or respelling a label without a written introduction leaves this ordinal unchanged. Inserting an earlier site-bearing label, or moving this one past another such label, can change its site and resulting key. The initializer of a field with an open key still uses its separate structural position among all computed fields. Other fields with unchanged resolved keys keep their owners. If a key must survive field reordering, bind its local symbol in a named declaration before the record and use that binding in the label. Ordinary expressions remain valid in computed labels. Calling one helper twice still uses one introduction site, so two labels that call it for the same symbol are duplicate keys.

The same ordinal rule applies to introductions inside computed binding names and anonymous bindings. A record binding numbers only selectors with an introduction in their key, local name, or annotation. A match numbers only arms whose key expression contains an introduction; each arm body belongs to its resolved constructor key. Computed names and anonymous bindings have separate ordinals in a block. A sibling without an introduction advances none of these ordinals. Respelling an unrelated text binding as `@{ TextSym "name" }` therefore leaves later sites intact. Two computed names with introductions still receive distinct positions for sites inside their key expressions.

Consider two builds of the same logical unit. The first returns this record.

```sigmal
&{
    left = &@{} { value : Nat; };
    right = &@{} { value : Nat; };
    again = left;
}
```

In the second build, put `right` first and spell the label of `left` as `@{ .std.core.TextSym "left" }`. Leave `again` last. Compare the checked types from the two builds. A value of the first build’s `left` type checks at the second build’s `left` and `again` types. Passing it at the second build’s `right` type fails. Forwarding the value through `again` preserves the original introduction.

For a nominal type introduced directly by a field initializer, the owning definition is that initializer at its resolved field path in the enclosing declaration. Compare its normalized body with local site references still bound and with its dependencies resolved. The path distinguishes the two identical initializers above. At a fixed path, a change to the normalized body changes the brand. Computed labels require the usual evidence of key equality before they can be aligned. Each build also keeps its own [input snapshot](../compilation.md#comparing-build-inputs).

Change only `right` to `&@{} { value : Bool; }`. Its site now has a different normalized body. An existing value of the old `left` type still checks at the new `left` and `again` types. Appending a fresh independent field likewise preserves all three original exports. If the declaration instead puts `right` first and defines `left = &@{} { value : right; };`, changing the type introduced by `right` changes the resolved payload of `left` too. Spelling `right` through a transparent alias for that same type preserves the payload. Hashing the entire export record into every site would invalidate the independent client. Using just the field path would miss the changed dependency.

Moving `again` **before** `left` changes the example. If an outer `left` is in scope, `again` now returns that binding. Without one, the name is unbound. Sorting the source fields before resolving them would miss this difference. The [Agda fixture](../../examples/FieldSiteExchange.agda) checks reordering, appending an independent field, changing a sibling, and changing a dependency of a wrapper. It also checks that copying a source to another logical unit gives its own introductions distinct keys while forwarding an imported type preserves its producer’s key.
