# Source tokens, comments, and formatting

Sigmal reads the same source from a byte buffer, a sequence of chunks, or a resolver that supplies decoded text. The token rules determine where a name ends and when punctuation belongs to the grammar. The default formatter preserves those distinctions. [Surface syntax](syntax.md) · [Source literals](source-literals.md)

## Source text and bare names

A source unit is a sequence of Unicode scalar values. The standard byte encoding is UTF-8, independent of the host locale and filesystem. A resolver may also supply decoded scalars. Reject malformed UTF-8 anywhere in the unit, including in a comment or quoted name. Ignore one U+FEFF if it is the first scalar of the unit (UTF-8 bytes `EF BB BF`). Apply this rule once per unit, including when the resolver supplies decoded text. [UTF-8 encoding](https://www.rfc-editor.org/rfc/rfc3629.html#section-4)

Chunk boundaries have no lexical meaning. In `f::[µ]::x`, a split between the bytes `C2 B5` of `µ` or between the two closing colons gives the same two name tokens `f` and `x`. An incomplete multibyte sequence at the end of the unit is an encoding error. So are the bytes `C0 AF` inside the comment.

Between tokens, whitespace is exactly the Unicode 17.0.0 `White_Space` property. For example, U+00A0 (no-break space) and U+2028 (line separator) both separate `f` from `x` in an application. CR, LF, and a CR LF pair are the line endings that terminate a line comment. The pair counts as one line ending even across chunks. U+0085, U+2028, and U+2029 inside a line comment belong to its text. [Unicode 17 whitespace data](https://www.unicode.org/Public/17.0.0/ucd/PropList.txt)

The grammar uses the resulting token stream for grouping and statement boundaries. Whitespace can separate two tokens, and a line ending can terminate a line comment. Indentation and newlines do not open scopes or insert semicolons. For example, the two tokens in `f x` still form one application when `x` starts on the next line.

A second initial U+FEFF, or one encountered between tokens, is a lexical error. A U+FEFF inside a text literal, quoted identifier, or comment is part of its contents. In a C string the raw scalar contributes the UTF-8 bytes `EF BB BF`. A byte string rejects that raw scalar under its ASCII rule. [Literal contents](source-literals.md#literal-contents)

The [standard library uses ASCII names](../compile-units.md#ascii-names-in-the-standard-library). The source language also admits Unicode identifiers.

The first source profile uses the Unicode 17.0.0 identifier properties. A bare alphanumeric name starts with an `XID_Start` scalar or U+005F (underscore). Subsequent scalars must have the `XID_Continue` property. Consume the longest such run and preserve its scalars exactly. The single unquoted `_` still has its contextual uses. The lexer can recognize both a precomposed `é` and `e` followed by U+0301 as names. They denote distinct keys. U+0301 alone cannot begin a bare alphanumeric identifier. [Unicode identifier properties](https://www.unicode.org/reports/tr31/tr31-43.html) · [Versioned property data](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt) · [Symbol identity](symbols.md#text-derived-symbol-identity)

### Checking a source delivered in pieces

Compile the following unit with the standard literal carriers and symbol constructor available. Its result has two fields. `amount` is the exact rational 15/1, and `payload` is a `ByteString` containing one zero byte. [Source fixture](../../examples/chunked-input.sigmal)

```sigmal
{{#include ../../examples/chunked-input.sigmal}}
```

Check the complete UTF-8 input in one buffer, then split it in two at each interior byte boundary. Also try one byte per piece. Each delivery describes the same logical unit and must give the same result.

| Split after | What the following bytes settle |
| --- | --- |
| The `->` prefix of `->>` | The last `>` makes the entire run an ordinary name. |
| The `e+` in `1.5e+1` | The exponent digit completes the decimal literal. |
| The first UTF-8 byte of `é` | The second byte completes the scalar in the binding or reference. |
| The `b` before the opening quote | The adjacent quote makes `b` a byte-string prefix. |
| The first two colons after `an apparent closer ]` | The third colon makes this run too long to close the comment. The later `]::` closes it. |

Source locations use byte offsets in the delivered unit’s UTF-8 image. For example, start a unit with U+FEFF, then `:::µ🦀` and CR LF. The doc comment’s text occupies `[6,12)`, and the next token can start at 14. The [scanner fixture](../../examples/comment-fences.rs) checks both offsets for each two-piece byte split and for a stream of decoded scalars. [Locations reported to an embedding host](../compiler-library.md#locating-a-diagnostic-in-source)

Prepending the UTF-8 BOM `EF BB BF` gives the same result, including with a cut inside the mark. Inserting that byte sequence immediately before the final reference to `é` instead gives a lexical error, even when the provider starts a new piece at the mark. A resolver supplying decoded text can repeat the test at scalar boundaries. The compiler may assemble the whole source before lexing it.

End of input and a failed delivery have different consequences. The bytes `34 32 3A 3A 20 C2` begin the unit `42` followed by a line comment. If these are the complete bytes, the trailing `C2` is malformed UTF-8. If `B5` follows, the comment contains `µ` and the unit returns `42 : Nat`. If the provider fails after `C2`, that prefix could still have been completed. Report the input failure if the complete source cannot be recovered. [Provider failure rules](../compiler-library.md#when-the-provider-cannot-finish-a-lookup)

## Symbolic identifiers

A maximal run of ordinary symbol characters forms a single identifier token. The ordinary symbol alphabet includes `+`, `-`, `!`, `~`, `<`, `>`, `[`, and `]`. For example, `!`, `!!`, and `!~` are three distinct names. Likewise, `<<`, `>>`, and `<>` are each single identifiers. Tokenization is independent of which names are in scope.

Both `<` and `>` can be bound to any value. For example, `> = greater;` binds `>` to `greater`, and `> x y` applies that binding. In `A->B` the lexer reads `->` as one function arrow. Likewise, `True=>1` contains the single match-arm arrow `=>`.

Each square bracket can be bound on its own. `[]` is a third identifier with its own binding. In `[x]`, the lexer emits three identifiers (`[`, `x`, `]`), which the parser reads as ordinary application.

`+` can be bound to any value. This compile unit evaluates to `3`.

```sigmal
+ = 3;
+
```

When `+` is bound to a function, `+ x y` applies it by ordinary prefix application. Symbolic names have no infix precedence. With `! = Not;`, write `! (! x)` to apply `Not` twice. The expression `!! x` looks up `!!` and applies it once. If `!!` has no binding, the name lookup fails. A binding such as `~ = !!;` makes `~` refer to the same value as `!!`.

At the start of a token, `-` immediately followed by a digit forms a one-character identifier. The lexer reads `-1` as `-` followed by `1`, and the parser builds the same application as for `- 1`. The binding in scope determines the operation. For example, with `- = \ (n : Nat) -> Nat = n;`, `-1` evaluates to `1`. An unbound `-` is a name error. With `- = 3;`, the application is a type error. [Binding `-` to negation](../typeclasses.md#negation)

### Classifying a symbolic run

The first profile's ASCII ordinary-symbol characters are shown below. A space in this display separates characters.

```text
! # $ % & ' * + , - / < = > ? @ [ ] ^ | ~
```

Also admit scalars in the Unicode 17.0.0 general categories `Sm`, `Sc`, `Sk`, and `So`. Identifier characters and delimiters retain priority. A scalar in `XID_Continue` remains subject to the alphanumeric rule, and quote, punctuation, comment, and grouping delimiters keep their specified roles. For example, `≤`, `⊕`, and `→` are ordinary identifiers, and `⊕≤` is one ordinary run. The single scalar `→` is distinct from the ASCII function arrow. At the start of an operand, a standalone `&`, `#`, `$`, or `@` followed by a brace introduces its specified brace form. [Unicode general categories](https://www.unicode.org/Public/17.0.0/ucd/extracted/DerivedGeneralCategory.txt)

Three of the 8,617 Unicode 17 symbol characters cannot start or extend a symbolic run. The alphanumeric and quoting rules take priority. [Identifier properties](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt) · [General categories](https://www.unicode.org/Public/17.0.0/ucd/extracted/DerivedGeneralCategory.txt)

| Scalar | Category | Where the token ends |
| --- | --- | --- |
| U+2118 `℘` | `Sm` | `a℘b` is one alphanumeric name. In `+℘b` the symbolic name ends after `+`. |
| U+212E `℮` | `So` | `+℮b` gives `+` and `℮b`. Both `℮` and `℘` can start or continue an alphanumeric name. |
| U+0060 (backtick) | `Sk` | In `` +`->` `` the `+` ends before the opening backtick. The [quoted name](#quoted-identifiers) is a second token. |

An implementation can check its tables by counting the scalars that can occur in a symbolic run. The 21 ASCII characters above and 8,606 non-ASCII characters give 8,627 in total.

U+FE0F (variation selector-16) is an `XID_Continue` character. It can continue a name such as `x`, but it cannot start a token after the symbolic name U+2665 (`♥`). To name the two-scalar sequence U+2665 U+FE0F, quote the whole name.

Scan the maximal run first. `=`, `->`, and `=>` are reserved only when the whole run has exactly that spelling. The ordinary symbol alphabet includes `=` as a constituent of longer names. A token following an alphanumeric identifier starts its own run.

At the start of an operand, the exact unquoted `^` starts a match. In a binding name or key position, it denotes the text key `^`. Thus `^ = f;` binds the name, `r.^` selects a field, and the quoted identifier `` `^` `` refers to the lexical binding as an operand. After a function’s binders, a caret can introduce its [decrease clause](well-founded-recursion.md#surface-shorthand). The name `^^` needs no quotation.

| Input | Tokens |
| --- | --- |
| `x=1` | name `x`, binding `=`, numeral `1` |
| `a>=b` | name `a`, name `>=`, name `b` |
| `A->B` | name `A`, function arrow, name `B` |
| `A->>B` | name `A`, name `->>`, name `B` |
| `x==y` | name `x`, name `==`, name `y` |
| `x!-1` | name `x`, name `!-`, numeral `1` |
| `x=-1` | name `x`, name `=-`, numeral `1` |
| `x= -1` | name `x`, binding `=`, name `-`, numeral `1` |
| `-1` | name `-`, numeral `1` |
| `^^ x` | name `^^`, name `x` |
| `^=>` | one name `^=>` |
| `^: T = v;` | caret, annotation colon, name `T`, binding `=`, name `v`, semicolon |

The ordinary characters also include `%`, `&`, `*`, and `/`. For `&`, the following brace in a record or binding pattern has its existing grammatical role. Thus writing `x=&{ a=1; }` produces the name `=&`. A definition whose initializer is a record needs a token boundary after `=`, as in `x= &{ a=1; }`. The same rule applies to `D = #{ C; };`. Joining the `=` and `#` produces the single name `=#`. That name is available as a constructor key, as in `Op = #{ =#; }; Op.=#`.

Comma has no separator role in Sigmal source. It is an ordinary symbol character: `,`, `,,`, and `+,` are distinct names. The lexer reads `a,b`, `a ,b`, and `(a,b)` as the same names with the group delimiters retained in the last form. If `,` is bound to a function, `(a,b)` can be an application; it is never a pair or a list of arguments. Semicolons separate items in brace groups.

At the start of an operand the parser reserves the exact runs `&@` and `#@` for nominal types. After a dot, either run names a projected field. In `&@ @{} {}`, whitespace separates the record marker from the explicit fresh identity. Joining those runs as `&@@` gives one ordinary identifier. The compact spelling `&@{} {}` ends the marker with a brace, so the lexer can recognize it directly. [Nominal markers in operand and key positions](syntax.md#nominal-markers-in-operand-and-key-positions)

After a dot, the parser expects a key. If the field named `^` holds a function, `r.^ x` applies that function to `x`. In `r.&{`, the tokens after `r` are `.`, `&`, and `{`. The projection takes `&` as its field name. An enclosing match can then take the brace for its arms. [Match headers](matches.md#where-a-match-header-ends)

## Quoted identifiers

A name in backticks expands to `@{ .std.core.TextSym s }`, where `s` is the text value decoded from the quoted name. The expansion passes that value directly to `TextSym`. Read [escapes](source-literals.md#escapes-and-line-endings) once, while scanning the name. For example, `` `...` `` expands to `@{ .std.core.TextSym "..." }`. The qualified constructor comes from the resolver root even when a local binding is named `TextSym`.

The surrounding syntax determines how the symbol is used. In a binding it names the variable, in an expression it refers to the binding in scope, and after `.` it selects a field. Thus `` `count` `` and `count` refer to the same binding. Bare letter names and symbolic names follow separate token rules. Use backticks to combine them in one name, as in `` `ready?` `` or `` `read-byte` ``.

In particular, `` `->` `` is an ordinary identifier that can be bound to any value. This compile unit evaluates to `3`.

```sigmal
`->` = 3;
id = \ (n : Nat) -> Nat = n;
id `->`
```

The first line expands to `@{ .std.core.TextSym "->" } = 3;` and the call to `id @{ .std.core.TextSym "->" }`. The bare `->` in the function definition introduces the result type. The [compiler example](../running-compiler.md#computing-a-local-name) uses a computed name for both a definition and a recursive call.

The following compile unit returns `7`. The field key contains five scalars. The double quote and the two colons are part of its name.

```sigmal
r = &{ `a"::b` = 7; };
r.`a"::b`
```

### Selecting a constructor by its decoded name

This [unit](../../examples/quoted-constructors.sigmal) returns the second constructor. The family name `` `Choice` `` and the bare reference `Choice` denote the same key.

```sigmal
{{#include ../../examples/quoted-constructors.sigmal}}
```

The first key is the single scalar U+00E9. The second key and the projection both decode to U+0065 followed by U+0301. Writing the second key as `` `\u{e9}` `` instead would repeat the first key, so the declaration would fail.

The third key is empty. The last starts with U+0000 and the digit `1`. A double quote, a backslash, a line feed and two colons follow. The colons stay inside the name. The [proof replay](kernel.md#reading-the-proof-from-sigmal-source) checks all four decoded keys and which constructor the unit returns.

## Comments

Outside strings, quoted identifiers, and comments, the lexer reads a run of consecutive colons as a whole. A single `:` retains its grammatical role. A run of two or more starts a comment, even when it touches the preceding token. Each comment counts as whitespace between tokens.

- **Line comment.** Unless the run is immediately followed by `[`, the comment extends up to the next CR, LF, or end of input. Exactly three colons introduce a documentation line. Other runs of two or more introduce ordinary line comments. Both `:::note` and `::: note` are doc comments. In `:: [note]`, the bracket belongs to the ordinary line comment’s text.
- **Block comment.** An immediate `[` opens a block. After exactly two colons, the lexer recognizes `::[[` before `::[`. The double bracket opens a documentation block. Every other block uses a single opening bracket, including `:::[` with its three-colon fence.
- **Closing fence.** An ordinary block ends at the first `]` immediately followed by a full run of exactly the opening number of colons. A documentation block ends at the first `]]` immediately followed by a full run of exactly two colons. Other text is literal, including apparent openers. Blocks can span lines, and reaching the end of input before the closing fence is a syntax error.

This three-colon block contains a two-colon closing fence.

```sigmal
:::[
    A two-colon block ends with ]::.
]:::
```

### A closing fence at a chunk boundary

With `Nat` in scope, suppose a provider delivers the following bytes up to and including the last colon. If it confirms the end of the unit there, the comment is complete and the unit returns the function `id`.

```sigmal
id = \ (x : Nat) -> Nat = x;
id::[note]::
```

If the next bytes are `42`, the two colons close the comment and the unit evaluates to `id 42`. If the next bytes are `:continued]::7`, the first closing run has three colons. The comment text is now `note]:::continued`. The later fence closes it and the unit evaluates to `id 7`. If the provider instead reports a read failure, the compiler still needs a complete source before it can return a checked value. [Provider failure rules](../compiler-library.md#when-the-provider-cannot-finish-a-lookup)

Bracket runs can also cross chunks. In `::[[a]::b]]]::z`, the single `]` after `a` belongs to the doc text. Of the three brackets after `b`, the last two close the comment together with the colons. The text is `a]::b]` and the next name is `z`.

The [Rust fixture](../../examples/comment-fences.rs) starts its comment checks at a colon outside quoted text. It checks the comment kind, the exact text, and the input left for the next token at every two-piece split and with one byte per piece. The [tests for quoted tokens](source-literals.md#looking-up-a-field-whose-name-contains-a-delimiter) exercise the [shared scanner](../../examples/quoted-token.rs) with all four quoted forms, malformed UTF-8, and provider failures. The proof reader uses the [same fence scanner](../../examples/comment-scanner.rs) on its UTF-8 input. From `book/src/examples/`, run `rustc --edition=2021 comment-fences.rs` and execute the resulting binary. Its freestanding Wasm build exports `check_comments` and `check_quotes` and takes no host imports.

### Documentation comments

Documentation tools retain the text and source location of each doc comment. The parser treats it as whitespace, and it has no effect on type checking or evaluation. A doc block can quote the ordinary closing fence `]::` in its text.

```sigmal
::[[
    The read returns the byte at the given offset.
]]::
```

### Which binding a doc comment describes

In a compile unit or block, a doc comment describes the following named definition if only whitespace or other comments separate it from the first token of the binding name. Blank lines count as whitespace. Keep the attached doc comments in source order. For a quoted name the first token is the quoted identifier. For an injected name such as `@{ key }` it is the `@`.

With `Nat` in scope, this unit returns `2`. It contains two bindings named `b`. [Source fixture](../../examples/binding-docs.sigmal)

```sigmal
{{#include ../../examples/binding-docs.sigmal}}
```

The line comment after `a = 1;` and the doc block both describe the outer `b`. The ordinary comment between them contributes no documentation. The line about the local copy describes the inner `b`. A tool can use the first token of each parsed definition to distinguish even two bindings with the same name.

In `a = 1 ::[[ before the semicolon ]]:: ; b = 2;`, the next token after the doc block is `;`. The leading comments for `b` start after that semicolon. A closing brace or the end of a compile unit likewise ends the search for a following binding. Documentation tools still retain each comment’s text and location.

The same rule attaches a doc comment to a keyed entry of a record type, a record literal, or an inductive body. The comment describes the following field or constructor when only whitespace or other comments separate it from the first token of the entry’s key.

```sigmal
Shape = \ (A : $ { 0 }) -> $ { 0 } = #{
    ::[[ No extent. ]]::
    Empty;
    ::: One corner and a size.
    Box (corner : Point) (size : A);
};
```

Here `Empty` and `Box` each receive one comment. Nothing else takes documentation. A doc comment before a match arm, a wildcard `...`, a discard, a default registration, a destructuring binding, or a final expression describes no item. Tools still retain its text and location. To document a compile unit’s result, bind it to a name and return that name.

A documentation tool can record the index of the next token as it scans each comment. After parsing, attach the comment only if that index starts a named definition or keyed entry. In `&{ x = local; } = r;`, the `=` after the closing brace makes `x` a [selector](syntax.md#parsing-a-block-or-compile-unit). In the final expression `&{ x = local; }`, the same token starts a field. In `^ r.& { C => 7; }`, the [projection takes the `&`](matches.md#where-a-match-header-ends), so `C` starts an arm.

A quoted name can contain a comment marker or a brace. The following unit returns the text `"::: hidden"`.

```sigmal
::: A record of examples.
`:::` = &{
    ::: Text containing a comment marker.
    `{` = "::: hidden";
    `;` = b"::: hidden";
    `=` = c"::: hidden";
};
`:::`.`{`
```

The first comment describes the binding named `:::`. The second describes its field named `{`. Each quoted form occupies one token. The brace inside the name opens no scope, and the three strings contribute no comments.

The [documentation fixture](../../examples/doc-attachment.rs) enables the [quoted token scanner](../../examples/quoted-token.rs) in the [shared tokenizer](../../examples/reader-tokens.rs). It handles quoted names, injected keys and bare ASCII identifiers, including symbolic names. The [proof reader](kernel.md#reading-the-proof-from-sigmal-source) uses the same scanner for backtick names. Its expression grammar omits string literals and general name injection.

The fixture checks that moving the first comment onto its own line preserves the attachment to the outer `b`. It also checks the constructors of `Shape`, the quoted keys above, and the byte ranges of attached and unattached comments.

Run the following commands in `book/src/examples/` with `reader-tokens.rs`, `comment-scanner.rs`, `quoted-token.rs`, `binding-docs.sigmal`, and `quoted-keys.sigmal` beside the fixture.

```sh
rustc --edition=2021 --test doc-attachment.rs -o check-docs
./check-docs
```

A formatter may move the first `:::` onto its own line after `a = 1;`. Formatting must preserve the binding each comment describes and the order of comments on that binding. Compare the two lists for `b` before and after formatting. Comparing the unit’s value alone would miss a misplaced comment.

## Default formatter

Changing the spacing of accepted source must preserve its token boundaries and parse. An ordinary name keeps its symbol, a string keeps its carrier and decoded contents, and a numeral keeps the information needed for type inference. These properties can matter even when both the original and the changed text typecheck.

For example, assume `Nat`, `Text`, and `ByteString` are in scope. The final record has no expected type.

```sigmal
! = 17;
+ = \ (n : Nat) -> Nat = n;
+! = 42;
b = \ (_ : Text) -> ByteString = b"Z";
&{separate= + !;joined= +!;call=b "A";bytes=b"A";whole=1;decimal=1e0;}
```

| Fields | Result after formatting |
| --- | --- |
| `separate`, `joined` | `17 : Nat`, `42 : Nat`. The first initializer applies `+` to `!`. The second refers to the name `+!`. |
| `call`, `bytes` | Byte `5A`, byte `41` (hex), each in a one-byte `ByteString`. The space makes `b` the function receiving the text `"A"`. The adjacent `b"` starts a byte literal. |
| `whole`, `decimal` | `1 : Nat`, `1/1 : Rat`. The exponent in `1e0` selects decimal fallback even though its value is integral. |

The formatter can lay out these fields on separate lines. Choose separators by how the surrounding text lexes. The binding `=` needs a separator before an initializer starting with `+`, since `=+` would be one symbolic name. The name `b` and the text literal `"A"` also need a separator when they form a call, although they belong to different token classes.

To check the formatted unit, infer its record type afresh and compare the field values as well as their types. Supplying the original record type as an annotation would hide a change from `1e0` to `1` because an integer spelling is valid at expected type `Rat`. [Symbolic runs](#classifying-a-symbolic-run) · [Literal prefixes](source-literals.md#literal-contents) · [Numeric fallback](lexical-defaults.md#numeric-literal-fallback)

### Formatting comments

Parsers accept compact comment spellings. The default formatter must put a space between code and an adjacent comment on the same line. It must put a space after the opening colons of a nonempty line comment. In a nonempty block comment, it must separate the text from both fences with a space or a line break. The formatter preserves the comment kind and keeps each block delimiter intact. In an ordinary block whose text begins with `[`, the space in `::[ [example] ]::` keeps that bracket in the text. Empty comments need no padding.

| Accepted input | Default formatter output |
| --- | --- |
| `port : Nat = 8080;::fallback port` | `port : Nat = 8080; :: fallback port` |
| `f::[note]::x` | `f ::[ note ]:: x` |
| `:: [already a line comment]` | `:: [already a line comment]` |
| `:::note` | `::: note` |
| `::[[note]]::` | `::[[ note ]]::` |

A formatter must also preserve the end of a colon run. In `x::[c]:: : T`, the run of two colons closes the block, and the next colon annotates `x`. The formatted spelling is `x ::[ c ]:: : T`. In `x::[c]:::T`, the run of three colons leaves the block unclosed at end of input. Similarly, `::[x]::::[y]::` is one block with `]::::[` in its text. A space between the two fences in `::[x]:: ::[y]::` gives two separate blocks.

In a line comment, replacing U+2028 with LF can turn the rest of the comment into code. The formatter must keep that text inside the comment.
