# Running the compiler

The Rust reference compiler can check several compile units together and compile one function or [several fields of a record](#exporting-several-functions-together) for WebAssembly, x86-64 or AArch64. Try this [example](../examples/add-two.sigmal) from the repository root.

```sigmal
{{#include ../examples/add-two.sigmal}}
```

The first line selects two fields from a record supplied by the compiler. The second defines a function that applies its argument twice. The last expression supplies the function to apply, leaving the caller to supply a number.

The compiler also checks [typed phrases](core/syntax.md#typed-phrases). An expression annotation checks the expression and returns its value. A grouped annotation on a constructor field or record selector checks the field's actual type. Run `cargo test -p sigmal --test typed_phrases` to exercise accepted expressions and patterns alongside mismatched annotations.

```sh
cargo build --locked --offline --release -p sigmal --features cli
target/release/sigmalc ir addTwo 1 < book/src/examples/add-two.sigmal
```

Use a recent stable Rust toolchain. This build needs no external crates or LLVM installation. On x86-64 Linux, a dynamically linked CLI uses the toolchain’s static `libgcc_eh.a` for unwinding. The compiler reads the entry unit from standard input. The command requests one exported function named `addTwo` with one `U32` parameter. Its LLVM IR contains two additions. The [closed version](../examples/answer.sigmal) supplies `40` in the source. Compile that unit with `ir answer 0` to see the constant result `42`.

## Editing with the language server

Build the language server separately from the compiler CLI:

```sh
cargo build --locked --offline -p sigmal-lsp
target/debug/sigmal-lsp
```

An editor starts `sigmal-lsp` over standard input and output using LSP. The server checks each open document in memory after `didOpen` and full-text `didChange`, publishes diagnostics with the document version, and clears them on `didClose`.

The same server returns full-document semantic tokens for syntax highlighting. The tokens come from the compiler lexer and cover names, operators, numbers, quoted forms, and comments. Highlighting skips malformed numerals and invalid source characters, then resumes at the next token. An invalid quoted form or unfinished block comment can leave only the prefix highlighted. Document URIs are opaque identifiers; the server never reads files from them. Positions use UTF-16 code units, including across CRLF and lone CR line endings.

An editor can request `textDocument/documentSymbol` to outline explicitly named top-level definitions. The server uses the compiler parser and returns a flat list of symbols with name ranges in the open buffer. Empty or whitespace-only quoted names keep their backticks in the display label. This syntax-only outline omits computed keys and local unique symbols. If an edit makes the unit syntactically incomplete, the outline retains complete top-level definitions before the error and omits the unfinished item. It is empty when no complete leading definition can be parsed or a parser limit is reached. A closed document returns `null`.

On Linux GNU, the build needs a static `libgcc_eh.a` from the target toolchain. The server links that unwinder into its executable so libc is its only shared dependency.

To resolve imports from other open buffers, pass `initializationOptions.unitDocuments` in the LSP `initialize` request. It maps a text import key to an opaque document URI. For example, `{"unitDocuments":{"math":"memory:math"}}` lets `.math` read the open `memory:math` buffer. Several keys may name the same URI and then share one checked unit. Send `workspace/didChangeConfiguration` with `settings.unitDocuments` directly, without an editor-specific section wrapper, to replace the mapping during a session; an empty object clears it, while absent or null settings leave it unchanged. An invalid replacement leaves the old mapping in place and produces `window/showMessage`. The server rechecks open documents after a valid replacement. Each URI must match the `didOpen` URI exactly; the server does not normalize it or read files. An unopened or closed mapped document is missing. The keys `std` and `machine` are reserved, and nontext import keys still need another resolver.

`textDocument/definition` follows a written text root such as `.math` to the start of its mapped URI. It also follows the outer dot or `@` of `.@{ .std.core.TextSym "math" }` when that direct literal names a mapped unit. The editor may open that URI even if its buffer is currently closed; the server does not read it. A written text reference can also lead to its explicit lexical binding in the same buffer, including a parameter, a block binding, an earlier record field or a selected field opened by name. A named inductive's constructor signatures can lead to the family declaration; its header, identity operand and constructor keys still use the earlier scope. A named function's self-reference in an arm of its defining match leads to that function's binding; its header, scrutinee and motive still use the preceding scope. Other initializers use the preceding scope, so a same-spelled reference can lead to an earlier binding. A projection from a directly written record value, a block whose final expression is a record literal, a definition or earlier record field initialized by one, or a direct alias of either leads to its written text field when every field key is text and that name occurs once. An alias keeps the binding it resolved when declared, even if a later scope shadows that name. Navigation works in complete definitions before a later syntax error. When a computed binding or wildcard open could shadow an outer name, the server returns `null` rather than guessing. Projections through other values, other computed roots, missing mappings, and parser limits also return `null`. Nontext names still need semantic navigation.

After an open, change, or close, the server checks all remaining open documents. An error in an imported unit appears at its own buffer's range, with a note at the start of each importer that failed to check. This first implementation rechecks on the protocol thread, so large sets of open documents can delay editing. Run `cargo test --offline -p sigmal-lsp` to check the resolver mapping, protocol transcript, highlighting, lexical and import navigation, document symbols, and byte framing.

### Connecting an editor

Put `sigmal-lsp` on `PATH`, or replace the command below with its absolute path. In [Neovim 0.11 or later](https://neovim.io/doc/user/lsp.html), add this to `init.lua`:

```lua
vim.filetype.add({ extension = { sigmal = 'sigmal' } })
vim.lsp.config('sigmal', { cmd = { 'sigmal-lsp' }, filetypes = { 'sigmal' } })
vim.lsp.enable('sigmal')
```

For a buffer that is not a `.sigmal` file, use `:setfiletype sigmal`. Neovim requests the server's semantic tokens and displays its diagnostics and navigation results. The current token legend distinguishes names, operators, numbers, strings, and comments. It does not color every delimiter or distinguish a constructor from another name.

In Emacs with [Eglot](https://github.com/joaotavora/eglot), add this to `init.el`:

```elisp
(require 'eglot)
(define-derived-mode sigmal-mode prog-mode "Sigmal" "Major mode for Sigmal.")
(add-to-list 'auto-mode-alist '("\\.sigmal\\'" . sigmal-mode))
(add-to-list 'eglot-server-programs '(sigmal-mode "sigmal-lsp"))
(add-hook 'sigmal-mode-hook #'eglot-ensure)
```

Use `M-x sigmal-mode` for a buffer without that extension. Eglot provides diagnostics and navigation through the same server; semantic-token coloring depends on the installed Eglot version. These editor mappings are conveniences for buffers and file names, not requirements on compile-unit storage. To resolve an import from another open buffer, configure [the exact `unitDocuments` URI mapping](#editing-with-the-language-server); the snippets do not guess it from file paths.

## Selecting a local addition function

The [second version](../examples/default-add.sigmal) gives the name `+` to a function that takes a type, an addition dictionary and two operands.

```sigmal
{{#include ../examples/default-add.sigmal}}
```

In `+ _ _ 1 x`, the type of `x` fixes the first argument at `U32`. The second argument now needs an `Add U32`. The registration supplies the record containing `wrapAdd`. Removing the registration leaves the second hole unresolved. You can also pass that record explicitly.

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/default-add.sigmal
```

This version produces the same LLVM IR as the [original](../examples/add-two.sigmal). The exported function takes one word and performs two additions. The compiler has already selected the implementation by the time it emits the function. [Lexical defaults](core/lexical-defaults.md#resolving-argument-holes)

## Checking a handle transfer

The [producer](../examples/handles.sigmal) defines a handle with a number, a function that transfers the handle, and a function that reads its number. Registering each [ownership contract](ownership.md#registering-a-contract) asks the compiler to check the body.

The checker keeps type expressions outside an enclosing function's ownership trace. The [ownership tests](../../../compiler/tests/ownership.rs) publish a local contract from both a function's outer type ascription and a parameter type expression.

```sigmal
{{#include ../examples/handles.sigmal}}
```

The [client](../examples/forward-handle.sigmal) imports all three names. In `forward`, the borrow for `tag h` ends when `tag` returns. The first `pass` moves the grant from `h` to `moved`. The second transfers it to the caller.

```sigmal
{{#include ../examples/forward-handle.sigmal}}
```

```sh
ex=book/src/examples
target/release/sigmalc ir forward 1 --unit "handles=$ex/handles.sigmal" \
    < "$ex/forward-handle.sigmal"
```

The outer function constructs a handle from one word and returns its number. Its LLVM body reduces to `ret i32 %arg0`. Try using the old name in the last call.

```sh
sed 's/pass moved/pass h/' "$ex/forward-handle.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal"
```

The checker reports `use of a moved handle` at `h` in the final call to `pass`. Both programs reduce to the same pure function. The checker records the original uses while resolving names, so it can still tell which binding owns the handle.

Register a named function’s contract in its defining block. The function must be closed. Use `Contract u T f` when its type `T` lives in `$ { u }`. For a single parameter at level zero, `.std.ownership` provides three builders.

| Contract | What the caller can do |
| --- | --- |
| `transfer H f` | Give the handle to `f` and take ownership of its result. |
| `inspect H T f` | Lend the handle for the call and receive a copyable scalar of type `T`. |
| `share H f` | Keep the owner and receive a shared view. A named view keeps the owner borrowed through its block. A view returned from that block carries the loan with it. |

`Use.Copy` also accepts the standard `Sym` carrier. A checked function can pass a symbol to a local lambda more than once. Copying the key does not duplicate a grant for any resource it names. In a checked body, a named `@{}` declaration or `TextSym`, `NatSym`, or `BytesSym` applied to a literal supplies a copyable symbol. `NatSym` also accepts a checked copyable expression such as `Nat.S n`; the checker accounts for uses inside that argument. A block-local alias of an adapter uses the same rule. Other calls still need checked ownership contracts. A nominal record or enum does not become copyable merely because its fields have copyable types. This check does not supply a runtime ABI for unspecialized `Sym` values.

For example, given `lend` registered with `share H lend`, the body `{ t = { v = lend h; tag v }; pass h }` checks. Moving `h` inside the inner block would fail. The checker accepts local bindings, calls to checked functions and their aliases, numeric literals and scalar field reads. It rejects an owner left at scope exit because it cannot yet arrange a close through a checked effect handler. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) requires that execution contract as well as the ownership check.

Only the registered functions in this example receive ownership checks. The outer word adapter uses the raw language. A contract value alone grants no authority. The compiler checks each dependency from source, including when you supply a [saved interface](#checking-an-interface-against-source). A pure proof cannot supply the missing usage information.

### Using one ownership contract at several types

The [generic producer](../examples/generic-handle.sigmal) defines two functions with the same body. `pass` transfers an owner. `lend` returns a shared view. Each block registers one contract so the two defaults have separate scopes.

```sigmal
{{#include ../examples/generic-handle.sigmal}}
```

The first argument is a type `A : $ { 0 }`, so the function type `T` lives in `$ { 1 }`. Both contracts use `Contract 1`. The [static argument](ownership.md#writing-and-publishing-a-usage-contract) occupies position zero. The loan in `held` comes from the handle at position one.

In the [client](../examples/specialize-handle.sigmal), `send = pass H` chooses the type. The transfer happens at `send h`. In `lend _ h` the compiler infers the same `H`, and the temporary loan ends when `tag` returns.

```sigmal
{{#include ../examples/specialize-handle.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '\ (n : .machine.U32) -> .machine.U32 = .handles.tag (.forward (&{ number = n; }))' |
    target/release/sigmalc ir forward 1 --unit "handles=$ex/handles.sigmal" \
        --unit "generic=$ex/generic-handle.sigmal" --unit "forward=$ex/specialize-handle.sigmal"
```

The exported function returns its input word with `ret i32 %arg0`. Change the last call to use the old binding and the checker reports `use of a moved handle` at `h`.

```sh
sed 's/pass _ moved/pass _ h/' "$ex/specialize-handle.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "generic=$ex/generic-handle.sigmal"
```

### Moving a default handle

The [second client](ownership.md#registering-an-owned-handle-as-a-default) registers the handle as the local default for `H`. Both `tag _` and `pass _` select that binding. The first call reads its number. The second moves the handle.

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "forward=$ex/owned-default.sigmal"
```

The generated function returns `42`. In [the client](../examples/owned-default.sigmal), insert `later = tag _;` just after `moved = pass _;`. The checker reports `use of a moved handle` at the new hole. Writing `later = tag moved;` succeeds.

The prototype tracks defaults registered inside the checked function. An inner registration can take the outer handle with `_ (H) = pass _;` because [the initializer sees the outer scope](core/lexical-defaults.md#initializing-a-default-from-an-outer-scope). A function that captures an owned default from outside its body still needs a capture contract.

### Checking a view with two possible sources

The [chooser](../examples/view-chooser.sigmal) borrows two handles and takes a Boolean by copy. The `True` arm returns a view of `a` and the `False` arm returns a view of `b`. The two entries in `either.retains` name the possible sources of the same view, numbered from zero.

```sigmal
{{#include ../examples/view-chooser.sigmal}}
```

The [caller](../examples/keep-handle.sigmal) owns `a` and borrows `b`. It passes `b` for both handles and `Bool.True` for the flag. Both possible sources of `v` lead to `b`, so it can move `a` before reading `v`.

```sigmal
{{#include ../examples/keep-handle.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.keep (&{ number = 42; }) (&{ number = 3; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "choose=$ex/view-chooser.sigmal" --unit "keep=$ex/keep-handle.sigmal"
```

The result is `42`. Change only the second argument to `a`.

```sh
sed 's/\.choose b b/.choose b a/' "$ex/keep-handle.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "choose=$ex/view-chooser.sigmal"
```

The checker rejects `pass a`. With `Bool.True` this implementation returns a view of `b`, but the [published contract](ownership.md#a-shared-view-with-either-of-two-sources) allows either source. Both owners must stay live while `v` is in scope. To move `a` after the read, replace the bindings of `v` and `mark` with `mark = tag (.choose b a Bool.True);` before `moved = pass a;`. The call to `tag` ends the temporary loan.

For a call with several arguments, the prototype checks the function and then each argument from left to right. A move takes effect at that argument. A borrow stays live through all later arguments, even if the result retains no loan.

Each parameter has one entry in `uses`. The prototype accepts copied scalars and symbols, and shared or exclusive borrows. A borrow can cover a whole argument or a [range of bytes in a vector](#borrowing-disjoint-bytes-of-a-vector). With `Use.Move`, a function can return the owner directly or [account for it on each outcome](#recovering-a-handle-after-failure). With `Use.Into`, it returns each owner in a [separate field](#returning-several-owners). Otherwise it can return a copied scalar or symbol, or a view of the declared inputs. The standard [result](#matching-a-saved-result) and [option](#borrowing-through-an-optional-lookup) types allow a separate contract for each outcome. Each source must grant at least the access the result promises. Parameter and result types may depend on earlier `Use.Static` arguments. The prototype requires retained loans to end on release. It checks arguments as the caller supplies them. Callback invocation and pending work remain unsupported.

The contract determines which permissions travel with a value. For example, a handle can have type `U32`. A caller can pass `3` to a `Copy` parameter, but lending a handle requires a live grant even when its number is `3`. Returning the borrowed handle keeps a loan alive. Likewise, a function can transfer a handle of type `U32 -> U32` without permission to call it.

### Matching a saved result

Which handle can the caller borrow exclusively after a lookup? The [producer](../examples/lookup-view.sigmal) lends the entry on success and the search key on failure. Both have type `H`. The flag stands in for a comparison so you can try either path.

```sigmal
{{#include ../examples/lookup-view.sigmal}}
```

The two outcomes in `Publish` specify the sources. `retain 0` gives `Ok` a shared view of the entry. `retain 1` gives `Err` a view of the key. Returning `entry` in the error arm would break the contract.

The [caller](../examples/saved-result.sigmal) saves the result before inspecting it. Moving it to `saved` keeps both handles borrowed. In the `Ok` arm, `hit` borrows `a`, so the [exclusive reader](#borrowing-a-handle-exclusively) can take `b`. In the `Err` arm, `miss` borrows `b` and the reader can take `a`. The reader returns the number of the handle it took exclusively.

```sigmal
{{#include ../examples/saved-result.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '.other (&{ number = 42; }) (&{ number = 7; }) (.std.core.Bool.True)' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "lookup=$ex/lookup-view.sigmal" \
        --unit "other=$ex/saved-result.sigmal"
```

With `True` you get `7`. With `False` you get `42`. Try sampling the entry while `hit` still borrows it.

```sh
sed 's/sample b (tag hit)/sample a (tag hit)/' "$ex/saved-result.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "lookup=$ex/lookup-view.sigmal"
```

The checker reports `exclusive access conflicts with a live shared view`. Matching a result consumes that binding. Another saved result, a partial call or a named view can still hold a loan on the same handle.

For the standard `Result A E`, each outcome can carry a shared or [exclusive view](#returning-an-exclusive-view-on-success) of a whole input, a copied scalar or an [owner](#recovering-a-handle-after-failure). For example, `Result H U32` can lend the entry on success and return an error number on failure. Give the error outcome an empty list of loans. A caller can also [borrow an entire result](#checking-a-handle-transfer) as one opaque value. For `T = Result H U32;`, a contract built with `share T f` lends the whole input of type `T`. It lists that loan under success and leaves the failure list empty. Matching the borrowed value keeps that loan on either path.

### Borrowing through an optional lookup

[A lookup](../examples/optional-view.sigmal) can lend a handle when it finds one and return `None` otherwise. The `found` flag lets you run either path. In the published contract, `hit` gives `Some` a shared view of argument 0. The `miss` outcome is empty because `None` has no payload.

```sigmal
{{#include ../examples/optional-view.sigmal}}
```

[The caller](../examples/read-option.sigmal) saves the answer. While `saved` might contain a view, `sample` cannot take exclusive access to `entry`. The `Some` arm reads the number through `view`. The `None` arm can call `sample entry 0` immediately and returns zero to indicate a miss.

```sigmal
{{#include ../examples/read-option.sigmal}}
```

Pass the number and the flag at runtime.

```sh
ex=book/src/examples
printf '%s\n' '\ (n : .machine.U32) (flag : .std.core.Bool) -> .machine.U32 = .read (&{ number = n; }) flag' |
    target/release/sigmalc ir get 'U32,Bool->U32' --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "lookup=$ex/optional-view.sigmal" \
        --unit "read=$ex/read-option.sigmal"
```

The generated function selects the input number when the flag is true and zero otherwise. To check the borrowing rule, try giving `sample` exclusive access in the `Some` arm.

```sh
sed 's/tag view/sample entry 0/' "$ex/read-option.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "lookup=$ex/optional-view.sigmal"
```

The checker reports `exclusive access conflicts with a live shared view`. A lookup can also return an [exclusive view](#returning-an-exclusive-view-on-success) if it borrows the source exclusively. In either case, a [loan of the whole option](ownership.md#borrowing-through-an-option) has a different lifetime.

### Recovering a handle after failure

Suppose an operation can take a handle only when it is ready. Who owns the handle if the operation fails? In [`tryTake`](../examples/try-take.sigmal), the caller supplies the handle at position zero. On success, `Ok` carries it. On failure, `Err` carries a number and `keeps` lists position zero. The caller can use the original binding again in that arm.

```sigmal
{{#include ../examples/try-take.sigmal}}
```

The [client](../examples/recover-handle.sigmal) moves the result to `saved`. The old `result` binding stays moved. The caller must match `saved` before it knows whether it can use `h` again. Each arm transfers the same grant to the caller of `recover`.

```sigmal
{{#include ../examples/recover-handle.sigmal}}
```

```sh
ex=book/src/examples
for flag in True False; do
    printf '%s\n' ".handles.tag (.recover (&{ number = 42; }) (.std.core.Bool.$flag))" |
        target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
            --unit "tryTake=$ex/try-take.sigmal" --unit "recover=$ex/recover-handle.sigmal"
done
```

Both calls return `42`. Try passing the old binding on success.

```sh
sed 's/pass taken/pass h/' "$ex/recover-handle.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "tryTake=$ex/try-take.sigmal"
```

The checker reports `use of a moved handle`. Only `taken` owns the handle on that path. With [`Option H`](ownership.md#keeping-an-owner-on-one-outcome), use `Some` to transfer the handle and list its position in the `None` outcome to keep it.

### Returning an owner through a nested result

The [producer](../examples/nested-owner-result.sigmal) returns `None` while keeping `h`, or `Some` containing a `Result` that carries `h` in either arm. The two outer outcomes express the ownership transfer; no separate contract is needed for the inner `Result` because both payloads have type `H` and must own the same input.

```sigmal
{{#include ../examples/nested-owner-result.sigmal}}
```

The [client](../examples/forward-nested-owner.sigmal) matches the outer option, then the inner result. On `None`, it passes the original `h`. On `Some`, it passes the payload from `Ok` or `Err`.

```sigmal
{{#include ../examples/forward-nested-owner.sigmal}}
```

Run `cargo test -p sigmal --test ownership a_nested_result_returns_the_owner_on_both_inner_outcomes` from the repository root. The test checks all three paths with a handle numbered `42`. It also rejects using `h` after transfer, leaving `h` behind in one inner branch, and replacing one inner payload type with `Nat`. A copyable inner error that keeps `h` needs a path-specific ownership contract, which this form does not provide.

### Returning several owners

Two handles can have the same type. How can a caller tell which one a function returns in `left`? In [this producer](../examples/pack-handles.sigmal), the first entry in `uses` promises that `a` goes into `left`, and the second sends `b` to `right`. The compiler checks each destination by its [symbol key](ownership.md#returning-an-owner-in-a-field). The initializers happen to run in the opposite order.

```sigmal
{{#include ../examples/pack-handles.sigmal}}
```

The [client](../examples/forward-pair.sigmal) calls `pack`, then moves `p.left` into a local closure. It can still pass `p.right` to another function. Both owners reach the promised fields of the final pair.

```sigmal
{{#include ../examples/forward-pair.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' 'p = .forward (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal" --unit "forward=$ex/forward-pair.sigmal"
```

The result is `42`. Change the last projection to `p.right` to get `7`. Now swap the arguments inside `forward`.

```sh
sed 's/pack a b/pack b a/' "$ex/forward-pair.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal"
```

Both arguments still have type `H`. The checker reports `result does not provide the promised ownership` because `forward` now returns `b` in `left`. With `pack a a` it reports `use of a moved handle` at the second `a`.

The same check applies to `wait = pack a;` followed by `wait b`. The partial call owns `a` while it waits. After the call, the caller can move either field first. Leaving the other behind still requires cleanup, which the prototype cannot arrange yet.

### Recovering a field after failure

The [client](../examples/recover-field.sigmal) passes `p.left` directly to [`tryTake`](#recovering-a-handle-after-failure). It moves `p.right` to `spare` before inspecting the result.

```sigmal
{{#include ../examples/recover-field.sigmal}}
```

On success, `taken` owns the left handle. On failure, `p.left` owns it again. Both arms need `spare` for the right handle. Replacing the failure arm with `Err _ => p;` fails because `p.right` has already moved.

```sh
ex=book/src/examples
for flag in True False; do
    printf '%s\n' "p = .recover (.std.core.Bool.$flag) (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left" |
        target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
            --unit "pairs=$ex/pack-handles.sigmal" --unit "tryTake=$ex/try-take.sigmal" \
            --unit "recover=$ex/recover-field.sigmal"
done
```

Both calls return `42`. To return the original pair on failure, move the right handle only on success. Replace the lines from `spare = p.right;` through the match with this expression.

```sigmal
    ^ result {
        Ok taken => pack taken p.right;
        Err _ => p;
    }
```

### Passing a handle before the last argument

The [producer](../examples/save-handle.sigmal) declares two uses. The first argument transfers a handle. The second supplies a copyable tag. The contract applies even when the body ignores the tag.

```sigmal
{{#include ../examples/save-handle.sigmal}}
```

The [client](../examples/saved-owner.sigmal) reads the tag before it gives the handle to `saved`. The partial application `saved h` owns the handle immediately. The next binding moves the function from `wait` to `next`. Calling `next` transfers the handle to the result.

```sigmal
{{#include ../examples/saved-owner.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "saved=$ex/save-handle.sigmal" --unit "forward=$ex/saved-owner.sigmal"
```

The compiled function returns `42`. Change the final call to use the old name.

```sh
sed 's/next token/wait token/' "$ex/saved-owner.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "saved=$ex/save-handle.sigmal"
```

The checker reports `use of a moved handle` at `wait`. The same rule explains why `(saved h) (tag h)` fails. By the time the checker reaches `tag h`, the [first application](owned-fields.md#passing-an-owned-argument-before-the-last-call) has already moved `h`.

A partial application that holds only shared borrows and copies can run more than once. Binding it to a name keeps its borrows live through the block. For example, with the [chooser](#checking-a-view-with-two-possible-sources) above, `pick = .choose a b;` keeps both handles borrowed. The caller can use `pick Bool.True` and `pick Bool.False`. Any view that leaves the block keeps its own loans.

Suppose another unit exports `other` with the same parameter uses and result grant as `saved`. The caller can write `wait = ^ n { Zero => saved h; S _ => other h; };` for a natural number `n`. Either choice puts the same owner in `wait`. If one arm only borrowed `h`, the caller could no longer rely on that transfer.

The prototype checks one contract across consecutive parameters, including [directly nested lambdas](core/function-expressions.md#expanding-a-function-with-several-binders). A computation between lambdas or a function that returns a new closure needs a separate capture contract. If a block ends while a local function still owns a handle, the prototype rejects the program because it cannot yet arrange cleanup.

### Borrowing a handle exclusively

[This producer](../examples/exclusive-borrow.sigmal) lends an entire handle. Both functions ask for exclusive access. `sample` releases it when the call returns. The result of `lend` keeps it, so the caller must go through that result to use the handle.

```sigmal
{{#include ../examples/exclusive-borrow.sigmal}}
```

In [the client](../examples/reborrow-handle.sigmal), `read = sample view;` lends the handle a second time. Only `read` can use it until that [reborrow](region-borrows.md#reborrowing-a-range) ends. Calling `read` twice in succession works. The inner block returns a number, so neither loan leaves the block. The caller can then pass `h` on.

```sigmal
{{#include ../examples/reborrow-handle.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "forward=$ex/reborrow-handle.sigmal"
```

The result is `42`. Try reading through `view` while `read` holds the loan.

```sh
sed 's/read first/read (tag view)/' "$ex/reborrow-handle.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal"
```

The checker reports `exclusive borrow is suspended` at `view`. It checks the function before the argument. Even without a local name, `sample h (tag h)` would try to read `h` after lending it exclusively.

Assigning an exclusive view to another name transfers access. To keep using the original view later, lend it in a nested block. You can also end an exclusive reborrow early. After `child = lend parent;` and the last use of `child`, writing `_ = child;` consumes that view and restores access through `parent`. A shared reborrow permits reads through the parent but prevents exclusive use. A shared view can never grant exclusive access. If a result might borrow either of two inputs, the checker protects [both possible sources](#checking-a-view-with-two-possible-sources).

### Holding a loan in a record result

A returned record can hold a `Release` loan even when its type differs from the borrowed input. This [producer](../examples/retained-action.sigmal) returns an `Action` with a borrowed `H` field and a copied word. The record is a pure value; running a device operation would require a separate effect handler.

```sigmal
{{#include ../examples/retained-action.sigmal}}
```

The [client](../examples/use-retained-action.sigmal) reads through the record inside a block. The block releases the loan before `pass h` moves the original handle.

```sigmal
{{#include ../examples/use-retained-action.sigmal}}
```

```sh
ex=book/src/examples
target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
    --unit "action=$ex/retained-action.sigmal" \
    < "$ex/use-retained-action.sigmal"
```

The checker requires at least one direct borrowed field; the other fields must be copied values. The result type must differ from the borrowed argument's type, and the record must keep the whole borrowed extent. It rejects a fabricated handle field, a narrowed byte loan in this record shape, a loan from an undeclared source, or a move of `h` while the record is live. It does not yet keep a loan after the result is released for an operation that is still pending.

### Borrowing disjoint bytes of a vector

An eight-byte packet starts with a two-byte header. The [reader](../examples/read-borrowed-byte.sigmal) keeps both the header and the body on exclusive loan while it reads the first byte of the body.

```sigmal
{{#include ../examples/read-borrowed-byte.sigmal}}
```

Both views have type `Vec U8 8`. The index still counts from the start of the packet. The two `Fin.Next` constructors select index 2, which lies in the body’s interval `[2,8)`. Changing `body` to `header` in the call to `lookup` fails. The type establishes that index 2 exists, and the [borrow check](region-borrows.md#deciding-whether-two-ranges-share-a-byte) determines which view can read it.

Once the reader releases both exclusive views, it can read through `xs` again. For example, `lookup _ _ xs (Fin.First 7)` reads the first byte. The checker infers `U8` and `8` from the vector. Within a checked ownership body, pass all four arguments to the standard `lookup` in one call.

The [producer](../examples/borrow-bytes.sigmal) returns the vector unchanged. In its contract, `Extent.Bytes 1 2` names the parameters that supply the start and count. Parameter 0 supplies the vector. The returned view keeps exactly the requested range until release.

```sigmal
{{#include ../examples/borrow-bytes.sigmal}}
```

[Put a runtime byte at index 2](../examples/packet-byte.sigmal) and compile the reader.

```sigmal
{{#include ../examples/packet-byte.sigmal}}
```

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "read=$ex/read-borrowed-byte.sigmal" < "$ex/packet-byte.sigmal"
```

The IR returns the input byte directly with `ret i8 %arg0`. Extend the header by one byte.

```sh
sed 's/lend xs 0 2/lend xs 0 3/' "$ex/read-borrowed-byte.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal"
```

Both loans now include byte 2. The checker reports `access conflicts with a live byte borrow` at the second call. A zero-length loan at offset 8 would be valid. Moving the packet while that empty loan is live still fails.

The reader ends each exclusive loan by discarding its view. A named shared view lasts through its block because discarding a copy leaves the original usable. To end a shared loan earlier, put the binding and its last use in a nested block.

### Reborrowing bytes through a view

Suppose a decoder has exclusive access to bytes `[1,8)` of a packet. It lends the tag at index 1 and the tail at indices 3 through 7 to separate consumers. Can the decoder still read the marker at index 2?

```sigmal
{{#include ../examples/reborrow-bytes.sigmal}}
```

Yes. The two child views leave byte 2 free. The decoder can read that byte through `body`. Reading through `xs` would conflict with the exclusive loan to `body`. Every offset counts from the start of the original vector, so `lend body 3 5` starts at packet byte 3.

Compile the reader with the same [eight-byte input](../examples/packet-byte.sigmal).

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "read=$ex/reborrow-bytes.sigmal" < "$ex/packet-byte.sigmal"
```

The generated function returns the input byte with `ret i8 %arg0`. Now lend the marker to the tail consumer too.

```sh
sed 's/lend body 3 5/lend body 2 6/' "$ex/reborrow-bytes.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal"
```

The checker reports `access conflicts with a live byte borrow` at the read. End the exclusive loan with `_ = tail;` before the read to regain access. A shared child would permit the read, but it could lend only shared access.

A [child view](region-borrows.md#reborrowing-a-range) needs a live parent even when it covers zero bytes. For example, `lend body 8 0` fits, but the caller cannot move or release `body` while that child lives. A block can return a child of an outer binding. It cannot return a child of a parent local to that block.

An exclusive inline view can transfer one range to a child: `w = lend (lend xs 0 4) 2 1;`. The inner view has no surviving name. While `w` holds byte 2, the caller can lend byte 3 through `xs`, but another loan of byte 2 conflicts. Writing `lend { v } 2 1` moves the named view `v`; writing `lend v 2 1` leaves `v` as the child's parent. A local parent cannot escape through `lend ({ v = lend xs 0 4; lend v 0 4 }) 2 1`.

A wrapper can forward a symbolic range through an inline view with `.windows.lend (.windows.lend xs i n) i n` when `i` and `n` are the original copied selector bindings. Changing either selector fails the exact-range check. The returned view still borrows `xs`. A shared view can lend only shared access; an exclusive view can transfer its grant.

A record can carry a child view when it moves. If a closure reads through `p`, it needs `p` to stay live. Wrapping the name in a block such as `{ p }` or selecting it with a match keeps that dependency.

A closure can also lend a child through a [saved result](#saving-a-result-that-holds-a-byte-view). Match the result to use the returned view. If the closure needs exclusive access, finish using the view and release it before calling the closure again.

### Moving a byte view out of a record

A packet decoder can store the tag and tail in separate fields. The tag occupies bytes 1 and 2. The tail starts at byte 3.

```sigmal
{{#include ../examples/record-byte-views.sigmal}}
```

Moving `parts.tag` transfers its loan to `tag`. The move leaves `parts.tail` available and prevents a second use of `parts.tag` or a move of the entire record. Once `_ = tag;` releases the tag, the decoder can borrow byte 2 again through `body`.

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "read=$ex/record-byte-views.sigmal" < "$ex/packet-byte.sigmal"
```

The generated function returns its input byte. Extend the marker to cover byte 3 as well.

```sh
sed 's/lend body 2 1/lend body 2 2/' "$ex/record-byte-views.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal"
```

The checker reports `access conflicts with a live byte borrow` because `parts.tail` still holds byte 3. Removing the release of `tag` makes even the one-byte request fail.

A match can release `parts.tag` in one arm and leave it untouched in another. After the match, the caller can still use `parts.tail`. It loses access through `parts.tag` on both paths. If an arm returned the tag view, the result keeps those bytes borrowed.

Before moving any field, an arm can discard `parts` as a whole. Because `parts` holds an exclusive view, the move makes every field unavailable after the match. This works for records of concrete byte views and copied scalars. If all the views are shared, `_ = parts;` discards a copy. The original binding stays usable and keeps its loans until the block ends.

If an arm returns the record inside `Option.Some`, match the option to recover its fields or end the loans. An [owner with a cleanup obligation](owned-fields.md#moving-one-field-of-a-record) still needs a destination on each path.

The same rules apply to [nested and nominal records](owned-fields.md#moving-one-field-of-a-record). A closure or a saved result inside a record can still keep the whole vector borrowed.

The checker can save a shared byte view selected from different record fields or input buffers. It retains each possible window with its own parent fields. A lookup through the saved view must fit every possible window; an exclusive borrow outside those windows can proceed. A caller can reborrow one concrete range from a named or inline shared choice when it fits every alternative, including through a function that returns a narrower view. The inline expression contributes no parent holder; its child keeps each source and the parents attached to each alternative. A single inline shared view works the same way when its range is concrete. An inline exclusive view transfers one definite range. Either access mode can forward its exact symbolic formal range; narrowing a different symbolic range needs separate support. The [byte-borrow tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/byte_borrows.rs) check both sources, the bounds of each alternative, and the parent lifetimes. A choice stored inside an enum protects whole possible sources until a match exposes its payload. Contracts with separate offsets for the alternatives still need their own evidence.

### Borrowing directly from a field

Suppose the decoder wants to lend the tail to another consumer and read the marker itself. It can lend through `parts.body` and keep the field in place.

```sigmal
{{#include ../examples/borrow-field.sigmal}}
```

The body starts at byte 2 of the packet. The tail covers bytes 3 through 7, so the decoder can still read byte 2 through `parts.body`. It can also release `parts.tag` independently.

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "read=$ex/borrow-field.sigmal" < "$ex/packet-byte.sigmal"
```

This reader returns the input byte. Try discarding the whole record while `tail` is live.

```sh
sed 's/_ = parts.tag;/_ = parts;/' "$ex/borrow-field.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal"
```

The checker reports `releasing the parent conflicts with a live byte borrow`. Moving `parts.body` or any record containing that field would invalidate the parent. Even a zero-length child needs the parent to stay live. Release the exclusive child with `_ = tail;` before moving the field.

The checker follows a [nominal record’s `Wrap` binding](#destructuring-an-owned-pair) back to the same field. If two fields contain copies of a shared view, a child borrows through the field the caller selected. Keeping the other copy cannot extend that field’s lifetime.

When a match result is discarded with `_`, each arm releases its returned byte view before the branch states join. The same rule works through a block or nested match. This lets the arms return children of different fields, such as `r.a` and `r.b`. A named shared result keeps each possible loan and its parent through its scope. A named result with incompatible exclusive loans still fails the join.

### Returning a smaller byte range

Suppose a parser needs exclusive access to the first four bytes of a packet. Once it returns, its caller needs a shared view of just one marker byte. The [`keep` function](../examples/keep-bytes.sigmal) demonstrates the handoff. It returns the original vector. Its contract changes which bytes the caller may use through the result.

```sigmal
{{#include ../examples/keep-bytes.sigmal}}
```

In [the reader](../examples/read-marker.sigmal), `.keep xs 0 4 2 1` borrows four bytes at offset 0 and keeps one byte at offset 2. `Extent.Bytes 1 2` selects the start and count for the call. The `narrowed` field uses `Extent.Bytes 3 4` to select the start and count for the result. Both offsets count from the start of `xs`.

| When | Access |
| --- | --- |
| While checking the remaining arguments | The call holds `[0,4)` exclusively. Borrowing the header here would conflict. |
| After the call returns | The marker keeps `[2,3)` shared. The reader can borrow `[0,2)` and `[3,8)` exclusively. |
| After the reader returns the byte | The local views have ended. The caller can use the whole packet again. |

```sigmal
{{#include ../examples/read-marker.sigmal}}
```

Compile the same [packet input](../examples/packet-byte.sigmal) with this reader.

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "keep=$ex/keep-bytes.sigmal" \
    --unit "read=$ex/read-marker.sigmal" < "$ex/packet-byte.sigmal"
```

The function still returns `ret i8 %arg0`. Now try keeping byte 4. It exists in the packet, but the original loan ends just before it.

```sh
sed 's/keep xs 0 4 2 1/keep xs 0 4 4 1/' "$ex/read-marker.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal" \
        --unit "keep=$ex/keep-bytes.sigmal"
```

The checker reports `result retains bytes the call did not borrow`. An [empty view](region-borrows.md#reborrowing-a-range) at offset 4 would fit, but the reader’s `lookup` would then fail because the view contains no bytes. At offset 5 even an empty view fails the containment check.

### Saving a result that holds a byte view

A parser borrows four bytes. On success it returns a view of the marker at index 2. On failure it returns a view of the header byte at index 0. The two views have the same type, `Vec U8 8`. The [contract](ownership.md#a-saved-result-in-a-consuming-match) tells the caller which byte each outcome holds.

```sigmal
{{#include ../examples/inspect-bytes.sigmal}}
```

In `.inspect xs 0 4 2 1 Bool.True`, parameter 3 supplies the marker offset, parameter 1 supplies the header offset and parameter 4 supplies the length of either view. The checker validates both ranges even when it can compute the flag.

```sigmal
{{#include ../examples/read-inspected-byte.sigmal}}
```

Moving `result` to `saved` keeps both possible loans alive. Byte 1 lies between them, so the caller can borrow it immediately. In the `Ok` arm, the caller can also borrow byte 0. In the `Err` arm it can borrow byte 2. A standard `Option` works the same way with a view in `Some` and no loan in `None`.

```sh
ex=book/src/examples
target/release/sigmalc ir payload 'U8->U8' \
    --unit "windows=$ex/borrow-bytes.sigmal" \
    --unit "inspect=$ex/inspect-bytes.sigmal" \
    --unit "read=$ex/read-inspected-byte.sigmal" < "$ex/packet-byte.sigmal"
```

The [packet](../examples/packet-byte.sigmal) carries the input byte at index 2. The generated function returns that byte. With `Bool.False` it returns the header byte, 97. Try borrowing the header before the match.

```sh
sed 's/gap = lend xs 1 1/gap = lend xs 0 1/' "$ex/read-inspected-byte.sigmal" |
    target/release/sigmalc check --unit "windows=$ex/borrow-bytes.sigmal" \
        --unit "inspect=$ex/inspect-bytes.sigmal"
```

The checker reports `access conflicts with a live byte borrow`. A caller that puts the result inside another record or captures it in a closure may have to wait longer. The prototype conservatively protects the whole source while the enclosing value holds the loan.

### Returning an exclusive view on success

[This producer](../examples/try-lend.sigmal) borrows a handle exclusively. On success, `Ok` takes the view. On failure, `Err` holds only an error number. The producer can pass `h` directly because it has no further use for that view.

```sigmal
{{#include ../examples/try-lend.sigmal}}
```

[The caller](../examples/use-loan.sigmal) lends `parent` to `tryLend`. Moving the result to `saved` keeps `parent` suspended. In the `Ok` arm, only `child` can use the handle. In the `Err` arm, the caller can already use `parent` again. Both arms return a number, so the final call to `sample parent n` checks on either path.

```sigmal
{{#include ../examples/use-loan.sigmal}}
```

Run both paths to see `42` on success and `7` on failure.

```sh
ex=book/src/examples
for flag in True False; do
    printf '%s\n' ".run (&{ number = 42; }) (.std.core.Bool.$flag)" |
        target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
            --unit "access=$ex/exclusive-borrow.sigmal" --unit "tryLend=$ex/try-lend.sigmal" \
            --unit "run=$ex/use-loan.sigmal"
done
```

Try using the parent while the child still holds the loan.

```sh
sed 's/sample child 0/sample parent 0/' "$ex/use-loan.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "access=$ex/exclusive-borrow.sigmal" --unit "tryLend=$ex/try-lend.sigmal"
```

The checker reports `exclusive borrow is suspended`. The [consuming match](ownership.md#a-saved-result-in-a-consuming-match) rules explain which loans survive in each arm.

### Capturing a handle in a local lambda

In [this unit](../examples/local-captures.sigmal), `read` calls `tag`, which borrows its input. The caller can use `read` twice. The inner block returns only a number, so the borrow ends there.

```sigmal
{{#include ../examples/local-captures.sigmal}}
```

The body of `take` passes `h` to a function that takes ownership. Defining `take` therefore moves `h` into the closure. Calling `take token` transfers the handle to the result. This gives the same ownership behavior as [supplying the first argument to `saved`](#passing-a-handle-before-the-last-argument).

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "forward=$ex/local-captures.sigmal"
```

The function returns `42`. Try reading the tag after defining `take`.

```sh
sed 's/take token/take (tag h)/' "$ex/local-captures.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal"
```

The checker reports `use of a moved handle` at `h`. For a different error, move the definition of `read` just above `token = {`. Its loan now lasts for the whole body of `forward`. The checker rejects `pass h` when `take` tries to capture `h`.

The checker follows [resolved names](ownership.md#one-typing-judgment-with-usage-information) through defaults, nested lambdas and match arms. A name used only in a type needs no runtime capture. A closure that returns a borrowed view keeps the source borrowed while the closure can run. If the view outlives the closure, the view keeps its own loan.

For now, local lambdas in a checked body take copyable scalar arguments, including `Unit`, or `Sym` arguments. They can return a copyable value, a shared or exclusive view, a captured owner or a record of captured owners. The checker counts captures even in an arm that eliminates an impossible case. It still needs a result on at least one path to describe what a call returns. Exporting a newly created closure still needs a contract for its environment and calls.

### Capturing a record field

The [next unit](../examples/capture-field.sigmal) saves a copy of the tag in `p.mark` before moving the handle into `p.handle`. Defining `take` [moves just the handle](owned-fields.md#capturing-one-owned-field-in-a-closure). The caller can still read `p.mark` to supply the argument.

```sigmal
{{#include ../examples/capture-field.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "forward=$ex/capture-field.sigmal"
```

The result is `42`. Try reading the tag from the original field after the move.

```sh
sed 's/take p.mark/take (tag p.handle)/' "$ex/capture-field.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal"
```

The checker reports `use of a moved handle` at `p.handle`. Using `p` as a whole also fails. To give the field a local name, write `&{ handle = owner; } = p;` before defining `take`, then use `pass owner` in its body. The binding itself moves the handle. A [bare discard](owned-fields.md#selecting-a-field-without-naming-it) such as `&{ handle = _; } = p;` leaves it in place.

The prototype tracks the fields of local record literals, including nested and branded records. A record can hold independent owners alongside copies and views of other handles. A parameter passed as a single owner still needs a checked split before its fields can move independently.

### Destructuring an owned pair

The [producer](../examples/pack-handles.sigmal) gives each field of `Pair` an independent owner. In [this client](../examples/unpack-handles.sigmal), `Wrap row = p;` gives the payload a name. Both `row.left` and `p.left` refer to the same handle. Moving it through `row.left` leaves `p.right` available.

```sigmal
{{#include ../examples/unpack-handles.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' 'p = .forward (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal" --unit "forward=$ex/unpack-handles.sigmal"
```

The result is `42`. Reading the other field gives `7`. Try filling both fields with the first handle.

```sh
sed 's/p\.right/p.left/' "$ex/unpack-handles.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal"
```

The checker reports `use of a moved handle` at `p.left`. The first move happened in `pass row.left`. The public constructor `Pair.Wrap` carries the permissions of the record it receives. Wrapping the record cannot restore a spent handle. The compiler recognizes the [same wrapper written out by hand](core/kernel-inductives.md#the-same-wrapper-from-another-compile-unit). An unrelated constructor named `Wrap` follows the [ordinary enum rules](#moving-handles-through-an-enum).

A [constructor binding](core/syntax.md#destructuring-bindings) uses the same check as a single match arm. For example, `first = ^ p { Wrap row => pass row.left; };` also leaves `p.right` available. If you write `Wrap row = pack a b;` instead, the temporary pair owns both handles. You must transfer both before the block ends. The compiler cannot yet arrange [cleanup](owned-fields.md#cleanup-after-destructuring) for a leftover handle.

The distinction also matters for `Wrap row = { p };`. The block returns the owned pair by value. You can transfer both fields through `row`, but `p` has already moved. Parentheses alone preserve the original place.

### Moving handles through an enum

The [router](../examples/route-handles.sigmal) must return `a` on the left and `b` on the right. Both have type `H`. The constructor tells the consumer which position holds each owner.

```sigmal
{{#include ../examples/route-handles.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' 'p = .forward (.std.core.Bool.True) (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal" --unit "forward=$ex/route-handles.sigmal"
```

Both `True` and `False` give `42`. Constructing `route` moves both handles. Binding `saved` moves the entire value. The match consumes it once and gives the two bindings in each arm their original owners.

Try this change to the second match.

```sh
sed 's/Reversed y x => pack x y/Reversed y x => pack y x/' "$ex/route-handles.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal" \
        --unit "pairs=$ex/pack-handles.sigmal"
```

The checker reports `match arms return incompatible grants`. The `Reversed` arm now puts `b` on the left. Changing the first match to build `Direct b a` on one path and `Direct a b` on the other also fails. With the same constructor on both paths, the consumer cannot tell which handle comes first.

The prototype tracks locally built variants, including nested records and enums. You can supply type arguments first, as in `put = Box.Put H;`. Pass all stored fields together. A field can hold a shared or exclusive view. The checker keeps each loan live while checking later fields. It cannot yet transfer owners out of an opaque enum parameter or arrange [cleanup](owned-fields.md#cleanup-after-destructuring) for a leftover owner.

One restriction can affect even a constant expression. Replace the first match with `route = Route.Direct a b;` and keep the second match. The checker still visits the `Reversed` arm. It reports `no tracked payload for this constructor` because it has no source for those bindings. Only [checked coverage evidence](ownership.md#which-constructor-arms-can-reach-a-later-move) can rule out an arm.

### Transferring a handle through a match

The [list walker](../examples/recursive-transfer.sigmal) borrows a list and owns a handle. Each arm must return that handle. The empty case returns it directly. In the other arm, `tail` borrows from the list and `pass h` transfers the handle to the recursive call.

```sigmal
{{#include ../examples/recursive-transfer.sigmal}}
```

```sh
ex=book/src/examples
printf '%s\n' '&{ List; Nat; } = .std.core;' \
    'xs = List.Cons Nat 1 (List.Nil Nat);' \
    '.handles.tag (.walk xs (&{ number = 42; }))' |
    target/release/sigmalc ir answer 0 --unit "handles=$ex/handles.sigmal" \
        --unit "walk=$ex/recursive-transfer.sigmal"
```

The function returns `42`. Try using the original handle again after the recursive call.

```sh
sed 's/keep tail (pass h)/{ m = keep tail h; pass h }/' "$ex/recursive-transfer.sigmal" |
    target/release/sigmalc check --unit "handles=$ex/handles.sigmal"
```

The checker reports `use of a moved handle` at the last `h`. Writing `pass m` there works. The [recursion check](core/type-system.md#a-recursive-call-in-a-match-arm) establishes that `tail` is a child of `xs`. The ownership check applies the declared contract to the original arguments of the recursive call, including the transfer of `h`.

The prototype reads the scrutinee once. The standard `Nat`, `Bool` and `Unit` constructors work in checked bodies. For example, `0` and `Nat.Zero` each supply a copyable number. `Nat.S` takes a copied predecessor. A borrowed handle represented by a `Nat` cannot serve as that copy. A block with no final expression yields `unit` after the checker accounts for its bindings.

When the caller holds an opaque handle, a pattern can copy scalar fields. Naming a nonscalar field keeps the handle borrowed throughout the arm. For example, `Wrap row = h;` borrows the handle for the rest of the block. To end that loan sooner, write `n = { Wrap row = h; row.number };`. A nested read such as `row.inner.number` borrows from the original owner until it copies the number. In `^ h { Wrap _ => pass h; }` the pattern binds nothing, so the arm can move `h` if no earlier loan is live. Matching an owned temporary such as `^ (pass h) { Wrap row => row.number; }` would need to account for the remaining owner. Bind the handle first so you can return it after the read.

Every written arm must check, even when the scrutinee is constant. An omitted constructor needs a [coverage proof](ownership.md#which-constructor-arms-can-reach-a-later-move). A checked empty match has no returning path. Every returning path must account for the same owners. A [fallible transfer](#recovering-a-handle-after-failure) can put the owner in a payload on one path and keep it with the caller on the other. Suppose one arm takes `p.inner.handle` directly and another moves `p.inner` into `q` and takes `q.handle`. Both arms leave `p.mark` available. A read of `p.inner.mark` after the match fails because the second arm moved all of `p.inner`. A view keeps the union of its possible sources. An exclusive view prevents access through any of those sources. If one arm returns `&{ v = a; }` and another returns `&{ v = b; }` for borrowed handles `a` and `b`, the caller must keep both sources live while it uses `v`. [Branch rules](ownership.md#branches-loops-and-closures)

## Computing a local name

The [next example](../examples/injected-name.sigmal) defines `advance` by computing its name. The binding `step` holds a symbol. Writing `@{ step }` puts that symbol in a name position.

```sigmal
{{#include ../examples/injected-name.sigmal}}
```

The checker resolves both occurrences of `@{ step }` to the text key `advance`. The last line calls the same function by its bare name. Writing `` `advance` `` there works too. An additional definition named `advance` in this scope would repeat the binding.

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/injected-name.sigmal
```

The two successor steps unfold during checking. The resulting LLVM IR has the same two additions as the [first example](../examples/add-two.sigmal). Change `prev` to `n` in the recursive call and the checker rejects it. The call must use a [structurally smaller argument](#recursing-through-fields-and-functions) whichever spelling names the function.

The prototype also accepts an explicit lexical name for each [nontext symbol kind](core/symbols.md#other-symbol-constructors). For example, the following block returns 42. The symbol with a numeric payload and the one with a one-byte payload name separate bindings.

```sigmal
&{ NatSym; BytesSym; } = .std.core.prelude;
@{ NatSym 65 } = 42;
@{ BytesSym b"A" } = 7;
@{ NatSym 0x41 }
```

Explicit nontext names belong to the first profile. A [wildcard opening](compile-units.md#bringing-record-fields-into-scope) still requires every field key to have a text spelling. To select a field with another kind of key, give it a local name, as in `&{ @{ NatSym 65 } = count; } = row;`.

The resolver also distinguishes a shadowed local symbol in a returned block. In `a = @{}; x = .@{ a }; { a = @{}; .@{ a } }`, the two lookups have different local site paths. Adding an unrelated named binding before `a` leaves both paths unchanged. The Rust resolver test checks these paths through the in-memory callback.

## Checking two spellings of the same function

The [grouped parameter example](../examples/grouped-lambda.sigmal) writes `first` with two parameters. `curried` takes one parameter and returns a function that takes the second. The proof compares the functions themselves.

```sigmal
{{#include ../examples/grouped-lambda.sigmal}}
```

```sh
target/release/sigmalc ir answer 0 < book/src/examples/grouped-lambda.sigmal
```

The compiler checks the proof and emits a function that returns 42. Change the inner body of `curried` to `y` and the proof fails. Giving just the inner lambda a different result type also fails, even if the outer annotation still matches the original.

The parser keeps the parameters after one backslash together. The checker reads their types from left to right, so later parameters can depend on earlier ones. It then [builds nested products and lambdas](core/function-expressions.md#expanding-a-function-with-several-binders). A local symbol in the body gets the same site path as in equivalent separately written lambdas. A group can fill all 64 slots in a [scalar export](#passing-a-floating-point-value-across-a-call). Separately written lambdas still count toward the nesting limits.

The [recursion tests](../../../compiler/tests/recursion.rs) also check a named `count` written with separate lambdas for `k` and `n`, including a typed phrase around the inner lambda or match. The inner match sees the same defining name and direct-child answer as the grouped spelling. The checker rejects a call on `n` rather than its predecessor and an annotation that disagrees with the enclosed phrase. Ownership checking and go-to-definition follow the same nested chain. A recursive name cannot inherit an outer binding's ownership contract. The checked recursive transfer also publishes its contract when a typed phrase encloses the whole function.

The [inductive tests](../../../compiler/tests/inductives.rs) check a two-parameter family written with grouped and separately nested lambdas. Its constructor signatures use the family name in either form. A structural copy with grouped binders accepts a value constructed by the nested form, and two nominal copies with one explicit key agree. A curried indexed family keeps its uniform parameter distinct from its index. A wrong outer result annotation or inner ascription is rejected. Source navigation follows a family self-reference through an ascribed inner lambda.

The checker reads the domains in `A -> B -> C` from left to right, then computes their universe bounds from right to left. In `f x y` it checks `f` first and visits the arguments in order. Both loops use one checker frame for the sequence. One test calls a function with 48 value arguments twice. The first call supplies the element type and the second leaves `_` for inference.

In `f (g x)`, checking `g x` still takes another frame. The source checker limits nesting to 32 frames, including lookups that continue in another unit. The parser separately limits the depth of the syntax tree to 64. Each arrow and application still adds a node to that tree.

## Checking an identity proof

The [identity example](../examples/closed-identity.sigmal) defines its own natural numbers, equality family and proof.

```sigmal
{{#include ../examples/closed-identity.sigmal}}
```

```sh
target/release/sigmalc check < book/src/examples/closed-identity.sigmal
```

The checker infers that `A` and `x` are parameters of `Same`. The third argument is an index because `Refl` fixes it to `x`. The application of `identity` reduces to `Unary.Zero`, so the two endpoints agree. Change just the final `Unary.Zero` in the type of `proof` to `(Unary.Next Unary.Zero)` and the checker rejects the witness. [Derivation in the kernel](core/kernel.md#replaying-a-closed-identity-proof)

In the [dependent match on Unit](../examples/unit-elimination.sigmal), the result type varies with the value being matched. The annotation `^ u : P` tells the checker to expect `P {}` in the sole branch and `P u` for the match as a whole. Try that file with the same `check` command.

A constructor that stores a small type needs room for the type itself. For example, `Box : $ { 1 } = #{ Keep (A : $ { 0 }); };` checks. Change the annotation on `Box` to `$ { 0 }` and the field no longer fits. For a family with no parameters or indices, the compiler uses level zero when no expected universe is available. [Field levels](core/kernel-inductives.md#checking-a-directly-recursive-declaration)

## Exporting a proof from source

Run `prove` on a Sigmal compile unit to write a [proof package](checked-interfaces.md#a-portable-proof-package) to standard output. This example sends it straight to a second compiler process. Only the producer reads the proof source. The consumer supplies its own [claim](../examples/identity-claim.sigmal).

```sh
target/release/sigmalc prove < book/src/examples/closed-identity.sigmal |
    target/release/sigmalc replay book/src/examples/identity-claim.sigmal
```

The producer checks the entire source, including unused definitions. It exports the result and its type after reduction. In this example the call to `identity` has reduced to `Unary.Zero`. The 158 bytes contain the declarations of `Same` and `Unary`, the claim and the reflexivity witness. The [195-byte fixture](#replaying-a-proof-from-bytes) keeps the definition of `identity` and its application. Both proofs establish the same claim. Each has its own digest.

In Rust, `into_proof_package` consumes the checked unit. Here `source` and `request` are the two source buffers from the example.

```rust,ignore
let bytes = compiler.check(source)?.into_proof_package()?;
let proof = sigmal::Compiler::new().replay(&bytes, request)?;
```

In C, use `SIGMAL_PROVE` with `sigmal_compile` or a [build request](#keeping-or-borrowing-an-artifact). Supply dependencies through the unit table or a [resolver](#reading-source-on-demand). The proof carries the declarations it uses, so the consumer can replay it without consulting that resolver. Neither operation needs an LLVM backend.

The writer reconstructs erased annotations, then replays its output and compares both the type and the value with the checked result. It uses the remaining steps and nodes from the check. The package must fit in `limits.source_bytes`. If any of these checks fail, the library returns a diagnostic and no bytes.

The writer supports dependent functions and records, closed structural families and recursors. A [plain match](#checking-predecessor-without-a-recursive-call) can inspect a recursive field without making a recursive call.

The writer exports a universe whose level the checker inferred as a bound or maximum. For example, [the generic `twice` claim](../examples/twice-claim.sigmal) now passes `prove` and produces a [version 6 package](checked-interfaces.md#replaying-an-inferred-universe-level). The reader checks the bound's domain and finite body before reconstructing the level.

The [identity example](#checking-an-identity-proof) defines `Unary` structurally and produces a version 1 package. The writer uses [experimental version 2](checked-interfaces.md#referring-to-a-standard-family) when a proof refers to one of the standard families by its profile slot. Try the [induction proof](#checking-a-proof-by-induction) to see why the identity of the type matters. [Experimental version 3](#importing-a-function-that-adds-two) can carry [symbol constructors](#importing-the-standard-prelude), scalar conversions and word operations even when the client supplies the operands. [Experimental version 4](#importing-a-packet-reader) carries nominal records whose universe depends on an enclosing parameter. [Version 5](checked-interfaces.md#inferring-a-match-level-in-a-package) covers matches at symbolic and wider motive levels; [version 6](checked-interfaces.md#replaying-an-inferred-universe-level) carries inferred universes themselves. A source-written match motive must have a finite level, except for a nominal record wrapper. A match whose motive is omitted may infer a wider level, which remains valid when its version 5 package is replayed.

### Checking predecessor without a recursive call

The [predecessor example](../examples/predecessor-proof.sigmal) uses a structural number type `N`. The two constructors of `Step` state exactly which output belongs to each input. At zero the output must be zero. At `Next k` it must be `k`.

```sigmal
{{#include ../examples/predecessor-proof.sigmal}}
```

In the `Next` arm of `correct`, the type checker reduces `pred (N.Next k)` to `k`. That makes `Step.Back k` a proof of the required type. The [consumer](../examples/predecessor-claim.sigmal) writes the expected computation directly in its claim.

```sigmal
{{#include ../examples/predecessor-claim.sigmal}}
```

```sh
target/release/sigmalc prove < book/src/examples/predecessor-proof.sigmal |
    target/release/sigmalc replay book/src/examples/predecessor-claim.sigmal
```

Change `Next k => k` in the claim to `Next k => N.Zero`. The claim still describes a function type, but the 420-byte proof fails to establish it.

Both `pred` and `correct` inspect just the outer constructor. The source checker can select a branch without visiting the predecessor chain. The [proof format](checked-interfaces.md#a-portable-proof-package) uses the same eliminator for a plain match and a recursive function. Its `Next` branch takes `k` and then the recursive answer. The writer restores the unused binder in both matches. In `pred` the branch returns variable 1, the child. Variable 0 would select the recursive answer instead.

### Exporting a local family

Here `make` defines a list inside a block. The constructor `More` takes its element type `A` from the enclosing function. The [producer](../examples/captured-list.sigmal) returns a recursive function that copies such a list.

```sigmal
{{#include ../examples/captured-list.sigmal}}
```

The compiler [turns the captured type into a parameter](checked-interfaces.md#returning-a-locally-defined-type). It passes `A` to the family in both the result of `More` and the type of `rest`. The [consumer](../examples/captured-list-claim.sigmal) can therefore write the family directly, without knowing the producer’s name for it.

```sigmal
{{#include ../examples/captured-list-claim.sigmal}}
```

```sh
examples=book/src/examples
target/release/sigmalc prove < "$examples/captured-list.sigmal" |
    target/release/sigmalc replay "$examples/captured-list-claim.sigmal"
```

The prototype emits the same 231 bytes as it does for `copy` written with the consumer’s `List`. Replay checks that `copy` takes and returns a list of the same element type. [Preserving every element](#proving-that-the-copy-preserves-every-element) requires a stronger claim.

A [second consumer](../examples/captured-list-client.sigmal) imports the source under the key `copy`. It builds a list of two ones, copies it and adds its elements to the caller’s word.

```sigmal
{{#include ../examples/captured-list-client.sigmal}}
```

```sh
examples=book/src/examples
target/release/sigmalc ir addTwo 1 --unit "copy=$examples/captured-list.sigmal" \
    < "$examples/captured-list-client.sigmal"
```

The compiler evaluates the list operations during checking. The resulting LLVM IR matches [the direct addition example](../examples/add-two.sigmal).

### Proving that the copy preserves every element

A function that keeps only the first element also has type `List A -> List A`. To distinguish it from `copy`, the [stronger claim](../examples/captured-list-law-claim.sigmal) asks for equality with the input on every list.

```sigmal
{{#include ../examples/captured-list-law-claim.sigmal}}
```

The [proof](../examples/captured-list-law.sigmal) proceeds by induction. Copying `Empty` reduces to `Empty`. In the `More` arm, the induction hypothesis says that copying `rest` preserves it. Applying `List.More A x` to both sides proves the claim for the whole list.

```sh
examples=book/src/examples
copy="$examples/captured-list.sigmal"
target/release/sigmalc prove --unit "copy=$copy" < "$examples/captured-list-law.sigmal" |
    target/release/sigmalc replay "$examples/captured-list-law-claim.sigmal" --unit "copy=$copy"
```

The second process uses its own binding for `.copy` to state the claim. Try replacing `(copy A rest)` with `((make A).Empty)` in that binding alone. The implementation still passes the type check, but the original proof no longer establishes the requested claim.

## Replaying a proof from bytes

A caller can ask for a proof of a specific type without knowing how the producer proved it. For example, the [request](../examples/identity-claim.sigmal) says that zero equals zero. It never mentions `identity`.

```sigmal
{{#include ../examples/identity-claim.sigmal}}
```

Pass the request as a Sigmal compile unit and the [195-byte package](../examples/closed-identity.cbor) on standard input.

```sh
target/release/sigmalc replay book/src/examples/identity-claim.sigmal \
    < book/src/examples/closed-identity.cbor
```

Success produces no output. The checker validates the [package encoding and scopes](checked-interfaces.md#a-portable-proof-package), checks each family and definition, then checks the evidence against the package’s own claim. Finally it compares that claim with the requested type. Here `identity Unary Unary.Zero` reduces to `Unary.Zero`. Change the last endpoint in the request to `(Unary.Next Unary.Zero)` and the same package fails the final comparison.

In Rust, `compiler.replay(package, expected_type)` takes two byte slices and returns the checked evidence. In C, `sigmal_replay(package, expected_type, units, count, receiver, ctx)` reports the verdict through the same callback as `sigmal_compile`. The caller’s unit table and the CLI’s `--unit` options resolve references in the request. The package uses its own declaration positions and profile.

The prototype replays version 1 proofs and experimental versions 2 through 9 under the `first` profile. It checks transparent definitions, dependent functions and records, structural families, recursors and finite universe expressions. It checks all branches, even when the scrutinee is a known constructor. It validates compact payloads before typing. It can expand literals of type `Nat`, `Int`, `Rat`, `Text`, `ByteString`, `CString` and [all ten machine scalar types](checked-interfaces.md#reading-words-and-floating-point-bits). The writer can also export a function that returns `s.scalars` for an unknown `s : Text`. Its signature uses the standard `List` and `Scalar` families. The [encoder example](#checking-an-encoder-for-every-c-string) uses `List (Fin 256)` in a dependent record. Closed replay still lacks support for opaque definitions and the origins of local symbols. A resource limit leaves the verdict open. Neither case yields evidence.

### Checking an interface against source

The [producer](../examples/nominal-sites.sigmal) returns two pairs of types. In `shared`, both fields refer to one anonymous type. In `separate`, each field introduces a type with the same payload. Save the producer’s interface, then use it to check a client in a second process.

```sh
sites=book/src/examples/nominal-sites.sigmal
target/release/sigmalc interface < "$sites" > sites.cbor
printf '%s\n' 'x : .p.shared.first = &{ value = 42; }; y : .p.shared.second = x; y.value' |
    target/release/sigmalc prove --unit "p=$sites" --interface p=sites.cbor > result.cbor
printf '42' | target/release/sigmalc prove | cmp - result.cbor
```

The client constructs `x` at the first type and reads it at the second. Replace both occurrences of `shared` with `separate` and the assignment to `y` fails. Two copies of the source under different unit IDs also introduce distinct types, even if their saved bytes match.

`--interface` checks the supplied source and its dependencies, replays the judgment with the [sites from this check](checked-interfaces.md#checking-a-saved-interface-against-source), and compares the bytes. Version 6 hashes the checked judgment, resolved dependencies, and either verified site owners or the exact source-token snapshot. A pure interface can survive edits after a named site's owner when the dependency and evidence events stay unchanged. It can also preserve a site through three or more nested text-named value bindings when each checked binding exports only that site; a changed captured value retained in a binding's checked type or value invalidates the interface. A nominal struct or enum identity at the end of a nested named binding can use the replayed outer owner, including when that owner contains other nominal sites. An annotation of a top-level text-named binding can preserve an anonymous struct identity directly or under literal text-keyed record fields across unrelated sibling edits; a changed checked type or initializer invalidates it. Direct `s = @{};` sites can survive edits before their declarations. Unsupported site owners and units with ownership contracts retain the exact-token check. Swapping two private site owners or redirecting an import to an identical copy requires a new saved interface. To check the interface without using its result, write `_ = .p; 0`. Use the same compiler build for both steps, since changes to the writer can change the bytes. To import a closed proof with only its expected type, use [`--evidence`](#importing-a-checked-function).

The writer orders independent public record fields by their resolved keys while keeping dependent fields after the fields they need. Thus exchanging two independent text-keyed fields that each introduce an anonymous nominal type preserves their judgment and keeps each type with its field. Its saved interface also survives the exchange when no other site requires the exact-token fallback. A record with a local-symbol field key still uses declaration order. Comparing changed site declarations across revisions remains open.

In Rust, call `into_interface()` on the checked producer and pass the saved bytes to `compiler.add_interface(id, bytes)` in the next request. In C, use `SIGMAL_INTERFACE` to save the bytes. Pass them in the second `sigmal_evidence` table of `sigmal_build_with_interfaces_into`. The first table still supplies closed proofs. Each resolved ID can appear only once across both tables. The [same byte limits and alias rules](#supplying-the-package-from-memory) apply to both.

### Supplying a proof import

The [136-byte client](../examples/identity-client.cbor) contains the claim and evidence. It imports `Unary`, `Same` and `identity` from a [132-byte library](../examples/identity-library.cbor). The client names the library by the [SHA-256 digest of its bytes](checked-interfaces.md#checking-an-import-digest). Give the CLI a path for that digest.

```sh
examples=book/src/examples
digest=1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
target/release/sigmalc replay "$examples/identity-claim.sigmal" \
    --package "$digest=$examples/identity-library.cbor" \
    < "$examples/identity-client.cbor"
```

Try replacing `identity-library.cbor` with `closed-identity.cbor` in the option. Both packages define the same function, but their final judgments differ. The checker detects the digest mismatch before interpreting the supplied bytes. Omitting the option leaves the import missing.

A Rust host can supply the same bytes directly. Here `client`, `request` and `library` are byte slices. A store with several packages can look up the requested digest in its own index.

```rust,ignore
let proof = compiler.replay_with(client, request, |_digest, offer| {
    for chunk in library.chunks(64) {
        offer(chunk)?;
    }
    Ok(())
})?;
```

The C entry point `sigmal_replay_with` takes a package reader and its context. In both interfaces the reader receives 32 raw digest bytes and can reuse a chunk as soon as the offer returns. It must propagate the first refused offer. For each root package, the checker requests each digest once in [depth-first order](checked-interfaces.md#importing-another-package), retaining every position in the import lists. `source_bytes` limits each package. `resolver_bytes` limits the total imported bytes. Reading and checking the packages also costs steps.

The checker verifies the scope of every claim and witness. It checks the types and bodies of all definitions, including unused ones. Only the [root’s final claim and evidence](checked-interfaces.md#which-claims-did-replay-check) go through type checking. To use a library theorem in another proof, export the theorem as a definition.

### Resolving the claim and its proof

A caller can keep the requested type in a source store and its evidence in a separate package store. In Rust, call `compiler.replay_resolved(package, expected_type, entry_id, resolve, imports)` with an empty unit table. The entry ID names the claim’s source unit. Pass `None` for an anonymous claim. In C, pass a `sigmal_resolver` and a package reader to `sigmal_replay_resolved`. Each callback has its own context.

The checker first reads the claim’s dependencies through the [source resolver](#reading-source-on-demand). A dependency can itself [require a proof import](#using-a-proof-that-imports-a-library). If the claim then refers back to its own entry ID, the checker reports the cycle. It asks for the final proof’s imports only after the whole claim checks as a type. The evidence can refer only to declarations available in the proof package and its imports under the selected profile.

Both readers draw from the same `resolver_bytes` limit. For example, if `.claim` selects the three-byte ID `row`, the source occupies 157 bytes and the proof imports a 132-byte library, the readers need 292 bytes. A budget of 291 stops replay. The root package and claim arrive as arguments and each has its own `source_bytes` limit. [Try the two readers in QEMU](#checking-a-proof-across-boots)

## Importing a checked function

A library can supply a value without shipping its source. The producer checks [`twice`](../examples/twice.sigmal), a function that applies its argument twice at any finite universe level.

```sigmal
{{#include ../examples/twice.sigmal}}
```

The consumer supplies [the type it expects](../examples/twice-claim.sigmal).

```sigmal
{{#include ../examples/twice-claim.sigmal}}
```

The [client](../examples/twice-client.sigmal) specializes the function to 32-bit words. The addition operation comes from the client, so the package can carry the generic function without encoding a machine operation.

```sigmal
{{#include ../examples/twice-client.sigmal}}
```

```sh
src=book/src/examples
cli=target/release/sigmalc
"$cli" prove < "$src/twice.sigmal" > twice.cbor
"$cli" ir addTwo 1 --unit "twice=$src/twice-claim.sigmal" --evidence twice=twice.cbor \
    < "$src/twice-client.sigmal" > imported.ll
"$cli" ir addTwo 1 < "$src/add-two.sigmal" > direct.ll
cmp imported.ll direct.ll
```

With `--evidence`, the corresponding `--unit` supplies a type. The checker resolves its dependencies, checks the package in the same kernel and compares its claim with the requested type. Only then can the client use the value. A package with a different type fails even if the client discards the result. The diagnostic for a bad claim points into `twice`. For a bad package the range in `twice (evidence)` covers the package bytes.

Replace `f (f x)` in the producer with `f x` and rebuild the package. It still has the requested type. The same client now returns `41` for input `40`. Pin the package bytes to reproduce a build. To require a particular behavior from any provider, ask for a value and a proof of that behavior in the interface.

### Importing a package at its own claim

When the consumer accepts the type checked inside the package, it can import that package without a producer source unit or a separate claim file. The earlier `twice.cbor` works directly:

```sh
src=book/src/examples
cli=target/release/sigmalc
"$cli" prove < "$src/twice.sigmal" > twice.cbor
"$cli" ir addTwo 1 --portable twice=twice.cbor \
    < "$src/twice-client.sigmal" > portable.ll
"$cli" ir addTwo 1 < "$src/add-two.sigmal" > direct.ll
cmp portable.ll direct.ll
```

With the LLVM and LLD backends built in, the same `--portable` import works with `wasm32-object`, `x86_64-object`, `wasm32`, and `x86_64` in place of `ir`. For this example, each object and linked artifact matches the direct source build byte for byte.

The reader checks the package's claim as a type and its value at that type. A client can still require another type with an annotation; a mismatch fails. Use `--package` for any digest imports in the portable package. In Rust, register it with `Compiler::add_portable_package(id, bytes)`. In C, set `sigmal_evidence.kind` to `SIGMAL_EVIDENCE_PORTABLE`. Ordinary `--evidence` and `SIGMAL_EVIDENCE_CLAIM` continue to check against a separately supplied source claim.

The explicit portable ID is reserved for that request. It wins over a resolver's source mapping, including an alias or nontext key that selects the same ID; the resolver does not read source for it. The built-in `.std` and `.machine` roots still win over those text keys. In resolver mode, another key can select a portable package whose ID is `std` or `machine`. Unit-table mode rejects such packages because no key could reach them. A host cache must include the registered portable IDs and their package bytes in its request key.

The freestanding guest accepts the same `--portable twice=twice.cbor` option through `compiler/run-guest.sh`. Its next boot reads only the package and the client source.

Version 8 packages can carry a table of sites introduced by their own unit. The reader binds each site to the logical ID selected for the package, so [two nominal record types](../examples/portable-local-brands.sigmal) stay distinct when a [client](../examples/portable-local-brand-client.sigmal) imports them without producer source. The table asserts each path; replay checks the package's types and values but cannot prove that the path came from particular source text. The host pins the selected package bytes as part of its build input.

Version 9 lets a package forward a site from another registered portable package. Export `.ids.UserId` as a second package, then register both packages under their original IDs in the consumer. Replay checks the producer's exact bytes and site path before it accepts the forwarded type. The reader rejects an absent, source-backed, or changed producer. The paths reveal nominal identities and do not enforce access control. Versions 8 and 9 cannot import local sites through the ordinary digest import list. Neither package grants a checked ownership contract, so a safe caller cannot treat an imported function as transferring or lending an owner without a contract checked from source. A [saved interface](#checking-an-interface-against-source) still needs its producer source.

```sh
target/release/sigmalc prove < book/src/examples/portable-local-brands.sigmal > ids.cbor
target/release/sigmalc check --portable ids=ids.cbor \
    < book/src/examples/portable-local-brand-client.sigmal
```

The C embedding test exports this fixture with `SIGMAL_PROVE`, loads the same bytes under two portable IDs, and checks that a value made under one ID cannot pass to a function expecting the other's nominal type.

#### Reusing a public nominal identity

An explicit symbol value can deliberately give two packages the same nominal identity. This source exports a type with the public `TextSym "Cell"` brand:

```sigmal
{{#include ../examples/portable-brand.sigmal}}
```

Compile it twice, changing only `note` from `1` to `2` in the second package. A client can pass a value of `.left.Type` where `.right.Type` is expected. Changing `"Cell"` or the payload field type in the second package makes that check fail. Anyone can use the same public symbol; use a local `@{}` site when independently introduced types must stay distinct, and supply source when an import needs to verify that private site.

### Publishing a definition by digest

Use `prove-library` when several clients should refer to the same implementation. It exports the checked result as the [last definition](checked-interfaces.md#importing-another-package), which is definition zero when no helper definitions are needed. A client with only those bytes and an independently chosen claim can run `proof-reference`. This writes a proof that names the exported definition by the library’s digest.

```sh
src=book/src/examples
cli=target/release/sigmalc
"$cli" prove-library < "$src/twice.sigmal" > twice.lib.cbor
"$cli" proof-reference "$src/twice-claim.sigmal" < twice.lib.cbor > twice.ref.cbor
digest=2dab2175bff1a4bac440acd006391760a839366394d82ef52455e474f54f87b5
"$cli" ir addTwo 1 --unit "twice=$src/twice-claim.sigmal" \
    --evidence twice=twice.ref.cbor --package "$digest=twice.lib.cbor" \
    < "$src/twice-client.sigmal"
```

For this example the library occupies 141 bytes and the reference 93. The reference carries the claim and the SHA-256 digest of the library. The consumer retrieves the library and checks its definition on each request. Change the implementation to apply `f` once, rebuild only the library and repeat the last command. The digest check fails even though the new implementation has the right type. If the requested claim is not a type, `proof-reference` names its source path. Library package errors use `<proof>` and the range of bytes delivered to the compiler.

In Rust, check the implementation and the claim separately.

```rust,ignore
let library = compiler.check(producer)?.into_proof_library()?;
let reference = compiler.check(claim)?.into_proof_reference(&library)?;
let proof = compiler.replay_with(&reference, claim, |_, offer| offer(&library))?;
```

In C, use `SIGMAL_PROVE_LIBRARY` to produce the library. Pass it to `sigmal_proof_reference` with the same arguments as `sigmal_replay`. The C entry point resolves names in the claim through the supplied unit table. On success, the receiver gets the reference bytes.

The compiler replays the reference before returning it. Each package must fit in `source_bytes`. Loading the library during replay uses the `resolver_bytes` left after checking the claim. This operation forwards one complete definition. Running `prove` on a program that uses it still exports the reduced result as a closed proof.

### Importing a conversion

The producer can publish `lowByte` before it knows the input word. Give the consumer its signature and the checked library. It needs no copy of the producer’s source.

```sh
cli=target/release/sigmalc
printf '.machine.U32 -> .machine.U8' > byte-type.sigmal
printf '.machine.lowByte' | "$cli" prove-library > byte.cbor
printf '%s' '\ (x : .machine.U32) -> .machine.U32 = .machine.widen (.byte x)' |
    "$cli" ir extract 1 --unit byte=byte-type.sigmal --evidence byte=byte.cbor
```

The IR truncates the input to eight bits and extends it back to 32 bits with zeros. For example, `extract(298)` returns 42. Change the result type in `byte-type.sigmal` to `.machine.I8` and the compiler rejects the library before it emits IR.

This example uses [experimental version 3](checked-interfaces.md#referring-to-a-scalar-conversion). The [QEMU test](#booting-an-executable-built-by-the-guest) runs the producer and consumer in separate boots.

### Importing a function that adds two

The [producer](../examples/add-two.sigmal) applies `wrapAdd 1` twice. It can publish the whole function while the input is still unknown.

```sh
cli=target/release/sigmalc
printf '.machine.U32 -> .machine.U32' > word-type.sigmal
"$cli" prove-library < book/src/examples/add-two.sigmal > add.cbor
printf '.add' | "$cli" ir addTwo 1 --unit add=word-type.sigmal --evidence add=add.cbor
```

The 109-byte library uses [two applications of the same profile function](checked-interfaces.md#referring-to-a-word-operation). The consumer emits the same IR as a compiler given the source directly. Changing the result type to `.machine.I32` makes replay fail even though both types use 32 bits. The [comparison](../examples/compare-words.sigmal), [rotation](../examples/word-shifts.sigmal) and [saturating addition](../examples/saturating-add8.sigmal) examples can also cross this boundary.

### Supplying the package from memory

```rust,ignore
let package = sigmal::Compiler::new().check(producer)?.into_proof_package()?;
let mut compiler = sigmal::Compiler::new();
compiler.add_unit("twice", claim)?;
compiler.add_evidence("twice", package)?;
let function = compiler.check(client)?;
let ir = sigmal::Export::new("addTwo", 1).llvm_ir(&function)?;
```

Pass a `Vec<u8>` to transfer the buffer to `add_evidence` or a slice to copy it. The compiler checks the size at registration and parses the package only when a client uses that unit.

With a [resolver](#reading-source-on-demand), leave the unit table empty, call `add_evidence` with the **resolved unit ID** and supply the claim on `Lookup::Read`. The ID must occupy 1 to 4,096 UTF-8 bytes. Two keys selecting that ID share one replay per request. Pin the key-to-ID mapping together with the claim source and package. A different ID selects a different unit, even if both sources have the same text. The compiler rejects a duplicate package for an ID or a package for the entry itself. With a unit table, every `add_evidence` package needs a matching source row.

In C, pass an array of `sigmal_evidence` entries to `sigmal_build_with_evidence_into`. Each entry pairs a `unit_id` with `package` bytes and a kind. `SIGMAL_EVIDENCE_CLAIM` requires a claim source from the request’s unit table or resolver; `SIGMAL_EVIDENCE_PORTABLE` uses the checked claim in the package. Keep the entries and their buffers live until the call returns. This C entry point accepts the basic request, including a word export or a byte fold. It has no parameters for custom scalar signatures, operation bindings or multiple exports. The [delivery rules](#keeping-or-borrowing-an-artifact) are the same as for `sigmal_build_into`.

Each package must fit in `source_bytes`. The compiler charges its length to `resolver_bytes` on first use. Replay shares the request’s step and node limits. Budget memory for all registered packages, including unused ones. The [checker limits](#what-the-prototype-accepts) do not bound total heap use.

### Using a proof that imports a library

A source client can match the [identity proof](#supplying-a-proof-import) even when its definitions live in a separate package. Here the only constructor is `Refl`. The [client](../examples/imported-identity.sigmal) returns a function that adds two.

```sigmal
{{#include ../examples/imported-identity.sigmal}}
```

```sh
src=book/src/examples
digest=1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
target/release/sigmalc ir addTwo 1 \
    --unit "theorem=$src/identity-claim.sigmal" \
    --evidence "theorem=$src/identity-client.cbor" \
    --package "$digest=$src/identity-library.cbor" \
    < "$src/imported-identity.sigmal"
```

The source name `.theorem` selects a unit. Its evidence names the library by digest. The checker verifies the library’s bytes, checks the definitions and uses them to check the proof against the requested type. The CLI accepts `--package` with `--evidence` or `replay`. It opens each file when the checker requests that digest. Dropping `--package` leaves the import missing. Substituting another package under that digest fails before code generation. A source binding with the digest as its name cannot supply the library.

To re-export the theorem, use `prove` in place of `ir addTwo 1` and supply `.theorem` on standard input. Keep the three input options. The resulting 158-byte package replays against `identity-claim.sigmal` on its own. The writer reduces the call to `identity` before export.

In Rust, use `compiler.check_with_packages(source, imports)` with a unit table or `compiler.check_resolved(source, entry_id, resolve, imports)` with a source resolver. In C, `sigmal_build_with_packages_into` takes the same arguments as `sigmal_build_with_evidence_into` with a [package reader](#supplying-a-proof-import) and its context immediately before `delivery`. The source and package callbacks can alternate. Each returns before the compiler calls the next one. A missing import gives `InputMissing` (`SIGMAL_INPUT_MISSING` in C). A partial read or a digest mismatch gives `ProviderFailed` (`SIGMAL_PROVIDER_FAILED`).

Each unit’s evidence starts a separate traversal. Within one traversal, two paths to the same digest share a single read. Two different units can request the same digest twice. The reader must supply the same bytes each time. Each read counts against `resolver_bytes`. For example, using two distinct units with the same 136-byte evidence and 132-byte library costs 536 bytes in addition to any source lookups. Two aliases of one unit cost 268 bytes. The compiler drops the temporary copies it read by digest. The registered evidence and the terms checked so far still occupy memory.

## Converting copies of standard types

The compiler checks [the natural numbers](../examples/nat-profile.sigmal) and [the Boolean and unit types](../examples/bool-unit-profile.sigmal) from embedded Sigmal source. If you supply the same sources as two new units, each `#@{}` introduces a fresh brand. The [client](../examples/base-profile-client.sigmal) converts one value of each type by matching on its constructors.

```sigmal
{{#include ../examples/base-profile-client.sigmal}}
```

```sh
target/release/sigmalc ir answer 0 \
    --unit numbers=book/src/examples/nat-profile.sigmal \
    --unit flags=book/src/examples/bool-unit-profile.sigmal \
    < book/src/examples/base-profile-client.sigmal
```

The result is `ret i32 42`. Try changing the last expression to `$ { .numbers.one }` and running `check` with the same two units. That value has the copy’s type. The level operand requires the standard `Nat`. With `$ { count (.numbers.one) }` the unit checks and returns the universe at level 1.

## Checking a proof by induction

The [addition example](../examples/zero-left.sigmal) proves that adding zero on the left leaves any natural number unchanged. Run `target/release/sigmalc check < book/src/examples/zero-left.sigmal`.

```sigmal
{{#include ../examples/zero-left.sigmal}}
```

`add` recurses on its second argument. At zero, both sides of the claim reduce to `0`, so reflexivity suffices. For a successor, the checker needs a proof that `Nat.S (add 0 k)` equals `Nat.S k`. The recursive call `zeroLeft k` proves the equality for the predecessor. The helper `congS` applies the successor constructor to both sides.

A separate [claim](../examples/zero-left-claim.sigmal) defines the same addition and asks for a proof at every `n`. It contains no induction step. Run the two processes together to check the 656-byte proof.

```sh
target/release/sigmalc prove < book/src/examples/zero-left.sigmal |
    target/release/sigmalc replay book/src/examples/zero-left-claim.sigmal
```

The consumer gets `Nat` from its own [checked profile](checked-interfaces.md#referring-to-a-standard-family). In a copy of the claim, replace `.std.core.Nat` with `#{ Zero; S (n : Nat); }` and `add 0` with `add Nat.Zero`. The new claim is well typed. Replay rejects the original proof because the claim now concerns a different type.

Try replacing the last arm’s body with `Eq.Refl (Nat.S k)`. Reduction stops at `add 0 k` because `k` is unknown. The checker rejects that proof.

With the original step, change `^ n : Law` to `^ n`. The checker infers the same claim from the return type `Law n` of `zeroLeft`. The step still has to prove `Law (Nat.S k)` using `Law k`. The match in `congS` needs its explicit motive because `congS` makes no recursive call.

A typo can stop the checker before it reaches the first recursive call. If checking with a fixed result and checking with an inferred motive fail at different places in the same unit, the diagnostic can show both byte ranges. Writing the motive explicitly selects the second interpretation. If the second check needs a [resolver lookup](#reading-source-on-demand) that fails, the compiler reports that failure at the key. A dependency cycle retains its chain of unit IDs. If the lookup succeeds but the dependency contains an error, the diagnostic points into that unit.

### Folding at a closed index

The [fixed-index example](../examples/fixed-index-fold.sigmal) counts two `Node` constructors and returns `2`.

```sigmal
{{#include ../examples/fixed-index-fold.sigmal}}
```

`depth` takes `T B.True`, so `Leaf` at `B.False` cannot occur. The checker builds a motive that takes evidence equating the requested index with each constructor's index. It applies the `Node` child's recursive answer to reflexivity and generates the missing `Leaf` arm by eliminating the impossible equality. The result is the ordinary checked recursor applied to reflexivity. It returns the `U32` value `2` for the two `Node` values above. The IR emitter reduces this closed call to `ret i32 2`.

The generated arm still binds a constructor's recursive hypotheses before eliminating the equality. The replay tests also omit constructors with direct and function-valued recursive fields at `B.False`. Replacing `depth t` with `depth x` fails the structural recursion check; a child at `B.False` cannot be passed to `depth`. A complete match with an explicit `Leaf` arm still checks.

A closed index is a value, even if it shares an internal representation with a numeral or a type elsewhere in the program. The checker does not rewrite those other occurrences while building a recursive arm. A fold at the natural-number index `0` checks, and an open proof indexed by an alias of `B.True` replays at its declared type.

When an arm refers to the original subject or a variable index, the checker verifies that the constructor's replacement has the same type. An arm that would change `x : T B.True` into a constructor of `T B.False` is rejected before a proof is exported. An arm that ignores `x` can still cover an impossible constructor.

A written motive can state a result that depends on the matched value at a closed index. Here `M b x` asks for evidence of `Good b x`. The recursive answer in the `Node` arm proves the claim for `t`; `Good.Up` then proves it for `T.Node t`. The `Leaf` arm is impossible at `B.True`, and the open `good` function replays as a checked proof.

```sigmal
{{#include ../examples/closed-index-induction.sigmal}}
```

A written motive also works with trailing accumulators when it captures neither the original subject nor variable indices. If their types are independent of those indices, the motive may refer to trailing accumulator values or types: the lifted product rebinds those names for each recursive answer. The checker confirms that the motive at the original subject gives the declared result, then applies it at each constructor's indices and subject. An omitted impossible arm still needs the checked index equality. The product must have a finite universe, even when an accumulator is itself a type.

The [accumulator example](../examples/closed-index-accumulator-motive.sigmal) returns `7`. Its open `sum` function replays at `T True -> Nat -> Nat` in a fresh checker. A second check makes the motive select `Nat` at `True` and `Bool` at `False`; the omitted `Leaf` arm is still justified. The [proof example](../examples/closed-index-accumulator-proof.sigmal) advances the accumulator in a recursive call, so each answer must use that call's value. Both open and closed proofs replay in a fresh checker. Tests also replay a motive that names a trailing type parameter. At a closed index, motives that capture the original subject or a variable index, and accumulator types that depend on the subject, still need a more general lift. A nonrecursive match keeps its written motive even when closing its trailing parameters would have an inferred infinite level.

An accumulator type may depend on a variable index when the written motive does not use a trailing binder whose type changes, and each index used by the accumulator retains its type at generic family indices. In the [indexed accumulator example](../examples/closed-index-indexed-accumulator.sigmal), the recursive call passes a child of type `T True m` as the new accumulator; its domain is reindexed from `n` to `m`. Both the omitted and supplied `FalseDone` arms replay. Tests also reindex two variable indices together when the second index's type depends on the first, and allow an unrelated index to change type. An index used by the accumulator whose type changes with a fixed index still needs transport.

With no fixed index, an accumulator domain may depend on the matched subject. In the [subject-dependent accumulator example](../examples/variable-index-dependent-accumulator.sigmal), `a` proves `Eq (T n) x x`. The recursive answer at `t : T k` expects `Eq (T k) t t`, so the `Step` arm supplies reflexivity at the child. The compiler checks the open function and its type in a fresh proof checker. A proof at the parent index cannot be passed to that recursive answer.

```sigmal
{{#include ../examples/variable-index-dependent-accumulator.sigmal}}
```

```sigmal
{{#include ../examples/closed-index-accumulator-motive.sigmal}}
```

A constructor can also use a field as its result index and in the type of a recursive child. In the [refined fold](../examples/refined-recursive-fold.sigmal), matching `Tag b t` at `T B.True` fixes `b` to `B.True`. The checker transports both `t` and its recursive answer through that equality, so the call `depth t` checks. The closed example returns `1` and reduces to `ret i32 1`; the open function replays as a checked proof. A written constant motive checks the same fold, with an omitted or supplied `Leaf` arm, and its open function replays in a fresh checker. A test also replays field refinement with a motive whose result depends on the matched value.

```sigmal
{{#include ../examples/refined-recursive-fold.sigmal}}
```

The [written accumulator fold](../examples/refined-written-accumulator.sigmal) advances a `Nat` seed through two `Tag` values and returns `2`. The checker refines the constructor field before checking each recursive call and packs the equality outside the accumulator function. The open function replays in a fresh checker with `Leaf` omitted or supplied. Its step equation at a neutral child and seed also replays; a child at the wrong index is still rejected.

```sigmal
{{#include ../examples/refined-written-accumulator.sigmal}}
```

If the fold's result depends on a varying index, each refined arm uses the result type at its constructor's index. The checker and proof replay agree on an open `copy` function returning `T B.True n` even when `Step` stores both the fixed Boolean and the changing length. The caller may supply every constructor arm or omit one ruled out by the fixed index. A `Tag` constructor can use its only field for both indices; the result still needs transport through the field's equality, although no later field remains.

A fixed index can coexist with a varying one. In the [mixed-index fold](../examples/mixed-index-fold.sigmal), `depth` fixes the Boolean index to `True` and varies the natural-number index. The `Grow` child has index `S m` although its parent has index `m`; recursion is valid because it selects that child. The `Cross` child has Boolean index `False`, so a recursive call to `depth` on it fails. The match omits `FalseDone` because its Boolean index is `False`. Coverage compares the fixed Boolean index without fixing the natural-number index at recursive children. The open function replays as a checked proof.

The same source defines `sum` with an accumulator after the matched value. The recursor returns a function of that accumulator. Each recursive answer accepts the new value, while the result type remains independent of the changing index.

`copy` returns `T True n`, so the result type changes with the natural-number index. Its inferred motive uses each constructor's index for its branch and each child's index for its recursive answer. The open function replays as a checked proof.

An accumulator after the matched value may also have a type indexed by `n`, provided that type remains well formed at every family index used by the motive.

```sigmal
{{#include ../examples/mixed-index-fold.sigmal}}
```

## Inferring one type for a match

A sensor reports a word. Zero means the reading is missing. For any other word, take the low byte. The [reader](../examples/inferred-reading.sigmal) uses 42 for a missing reading.

```sigmal
{{#include ../examples/inferred-reading.sigmal}}
```

Which type does `keep _ 42` use? The `Sample` arm gives `keep` an `x : U8`. Both arms must return the same type, so the two calls become `keep U8 42` and `keep U8 x`. The checker settles the type of `value` before it reaches `widen value`. Only the `Sample` arm can use the name `x`.

```sh
target/release/sigmalc ir readSample 1 < book/src/examples/inferred-reading.sigmal
```

The generated function returns 42 for input 0, 0 for 256 and 255 for 511. The [QEMU test](#booting-a-rust-kernel-in-qemu) compiles the example in the guest and spells out both type arguments and the type of `value` on the host. The two versions produce identical Wasm and ELF bytes.

Try changing `42` to `256`. The checker reports an out-of-range byte, even when the caller only uses `Sample`. Changing the first arm to `Missing => { n = 42; keep _ n };` also fails. That [local definition](core/lexical-defaults.md#inference-at-a-local-definition) has already given `n` type `Nat`.

When both arms return numerals, [numeric fallback](core/lexical-defaults.md#numeric-literal-fallback) applies to the group. For example, `^ b { True => 1; False => 0.5; }` has type `Rat` in the absence of an expected type. Replacing `0.5` with `2` gives `Nat`. A type default applies only at an explicit hole. When several holes can supply a default for a shared type, the checker consults the first eligible hole in source order.

A typed arm can also tell the checker which nominal record a sibling literal must construct. When every arm returns a bare record literal, each literal [infers its own concrete fields](core/syntax.md#inferring-a-record-values-type). Annotate the binding that holds the match result if the records need a shared field type.

### A match inside another arm

The [two-mode reader](../examples/nested-reading.sigmal) lets the caller choose the value for a missing reading. Mode zero selects 42. Any other mode selects zero. When a reading is present, both modes return its low byte.

```sigmal
{{#include ../examples/nested-reading.sigmal}}
```

The inner match contains only numerals and a call to `keep`. Its result has to agree with `keep _ (lowByte word)` in the other arm of the outer match. That call fixes the type of both numerals as `U8`. Try changing 42 to 256. The checker rejects it even if the caller always supplies a nonzero word.

After [building the small kernel](#booting-the-compiler-without-a-c-runtime), compile this reader inside QEMU.

```sh
sh compiler/run-guest.sh ir readMode 2 < book/src/examples/nested-reading.sigmal
```

Look for two `select` instructions with `i8` operands, followed by a single extension to `i32`. The [guest with LLVM and LLD](#booting-a-rust-kernel-in-qemu) also compiles the reader. Its test compares the Wasm and ELF output with a host build that gives `value` and both calls to `keep` an explicit byte type.

## Checking a choice after an index changes

The [choice example](../examples/refined-defaults.sigmal) takes vectors `xs` and `ys` of lengths `n` and `m` and a proof that the lengths agree. Before the match, a default for length `n` selects `xs`. Inside the `Refl` arm, both registered vectors have the required length. A local registration selects `ys` there. Remove that registration and the checker reports the ambiguity at the second hole.

The [explicit version](../examples/refined-defaults-explicit.sigmal) shows how to use `ys` at length `n`. The match returns a function. In the `Refl` arm it accepts a vector of length `n`. At the call site it accepts one of length `m`, so the caller can pass `ys`.

```sigmal
{{#include ../examples/refined-defaults-explicit.sigmal}}
```

The [proof](../examples/refined-defaults-proof.sigmal) compares the two functions before either receives any arguments. Reflexivity checks because both elaborate to the same term.

```sigmal
{{#include ../examples/refined-defaults-proof.sigmal}}
```

```sh
target/release/sigmalc check \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit id=book/src/examples/level-identity.sigmal \
    --unit context=book/src/examples/refined-defaults-context.sigmal \
    --unit choose=book/src/examples/refined-defaults.sigmal \
    --unit expanded=book/src/examples/refined-defaults-explicit.sigmal \
    < book/src/examples/refined-defaults-proof.sigmal
```

Change `current = v;` to `current = xs;` in the explicit version. Both functions still have type `Choose`, but the proof fails.

The compiler can infer this [motive](core/lexical-defaults.md#keeping-a-choice-made-before-refinement) for a nonrecursive match when the expected type gives all arms a common result. The result must be independent of the changing indices and the locals the match carries. The next example shows how the same rule works with two indices.

### Carrying two vectors through a match

The [two-vector reader](../examples/adjacent-lengths.sigmal) takes vectors of lengths `a` and `b`. A value of `Lengths a b` proves that both vectors are nonempty and the second is one element longer. The reader adds their first words.

```sigmal
{{#include ../examples/adjacent-lengths.sigmal}}
```

The [motive](core/type-system.md#checking-a-match-result) `P` describes what the match returns at any two lengths `i` and `j`. At `Adjacent n` the lengths are `S n` and `S (S n)`, exactly the lengths that `addHeads n` accepts. Outside the match, `receive` takes vectors of the original lengths `a` and `b`. Swapping the arguments would pass a vector of length `b` where `a` is required. Those lengths differ by one.

In `read`, the compiler infers `P` from the uses of `xs` and `ys` in the arm. It adds the vectors as arguments in binding order and applies the result of the match to the original vectors. `proof` compares `read` with `expanded` before either function receives any inputs. Try replacing `addHeads n` in `expanded` with `\ (_ : Vec U32 (S n)) (_ : Vec U32 (S (S n))) -> U32 = 42`. This gives the same answer on the sample input, but the proof fails.

For this inference, each index of the subject must be a distinct variable. A local can use any of those variables as indices of its own family, even in another order. For example, a match on `Lengths a b` can carry a matrix with `b` rows and `a` columns. The family and its parameters must stay fixed. Write the motive explicitly when the result depends on a changing index.

```sh
target/release/sigmalc ir answer 0 < book/src/examples/adjacent-lengths.sigmal
```

The first vector contains just `17`. The second starts with `25`. The generated function returns `42`.

### Carrying a vector with a computed length

Suppose `xs` has length `f m`. If `p` proves that `n` and `m` are equal, you can return `xs` where the caller expects a vector of length `f n`. The [function](../examples/computed-length.sigmal) works before the caller chooses `f`.

```sigmal
{{#include ../examples/computed-length.sigmal}}
```

The compiler gives the match a function type at each index `i`. The function takes a vector of length `f i` and returns one of length `f n`. At `Refl`, both lengths are `f n`, so the identity function suffices. The compiler then passes `xs` to the result of the match. Here is the same body with the motive written out.

```sigmal
{
    P = \ (i : Size) (_ : Eq Size n i) -> $ { 0 } = Vec A (f i) -> Vec A (f n);
    receive = ^ p : P { Refl => \ (v : Vec A (f n)) -> Vec A (f n) = v; };
    receive xs
}
```

Both versions produce identical proof bytes. The [request](../examples/computed-length-claim.sigmal) gives the function type to a separate checker. The example defines `Size` and `Vec` locally so that the proof includes their complete structural declarations.

```sh
target/release/sigmalc prove < book/src/examples/computed-length.sigmal |
    target/release/sigmalc replay book/src/examples/computed-length-claim.sigmal
```

Try changing just the requested result from `Vec A (f n)` to `Vec A (f m)`. The checker rejects the new claim. The two types agree in the `Refl` arm, but the caller still has distinct parameters `n` and `m`.

### When the second length depends on the first vector

A packet header can tell you how many words follow it. In the [next function](../examples/dependent-lengths.sigmal), `width m xs` reads the header `xs` of length `m` and gives the length of the payload `ys`. The caller supplies `width` and a proof that the expected header length `n` equals `m`.

```sigmal
{{#include ../examples/dependent-lengths.sigmal}}
```

Changing `m` to `i` in `width m xs` alone would leave `xs` at its old length. The match takes both vectors as arguments. It first accepts a header `v` of length `i`, then a payload of length `width i v`. Here is the expanded body.

```sigmal
{
    Pair = &{ first : Vec A n; second : Vec A (width n first); };
    P = \ (i : Size) (_ : Eq Size n i) -> $ { 0 } =
        \ (v : Vec A i) -> Vec A (width i v) -> Pair;
    receive = ^ p : P {
        Refl => \ (v : Vec A n) (w : Vec A (width n v)) -> Pair =
            &{ first = v; second = w; };
    };
    receive xs ys
}
```

The compiler keeps the arguments in binding order. It includes the header even when `width` ignores it at a particular constructor, because the motive must work at every `i`. A [lexical default](core/lexical-defaults.md#keeping-a-choice-made-before-refinement) for the payload uses the same header as the arm. Reversing the two field initializers also gives the same proof bytes.

Check the exported function against the [requested type](../examples/dependent-lengths-claim.sigmal).

```sh
target/release/sigmalc prove < book/src/examples/dependent-lengths.sigmal |
    target/release/sigmalc replay book/src/examples/dependent-lengths-claim.sigmal
```

Change `width n first` to `width m xs` in the request. The checker rejects that claim because it loses the link between the two returned fields.

The [client](../examples/dependent-lengths-client.sigmal) supplies `width`. Its one-word header contains a tag. Tags below `2` request one payload word and other tags request two. The example uses tag `2` and adds the two payload words supplied at runtime.

```sh
target/release/sigmalc ir sum 2 \
    --unit carry=book/src/examples/dependent-lengths.sigmal \
    < book/src/examples/dependent-lengths-client.sigmal
```

The generated function contains just the same addition as `.machine.wrapAdd`. Change `zero 2 nil` to `zero 1 nil` in the header. The compiler now rejects `payload` at the call to `.carry`, since the header requests one word and the client supplies two.

### Carrying a record through a match

The [packet example](../examples/repack.sigmal) takes a record whose header has type `F m`. The type of its payload, `G m packet.header`, depends on the index and the header. A proof that `n` equals `m` lets the function return both fields at index `n`.

```sigmal
{{#include ../examples/repack.sigmal}}
```

The compiler infers a motive that takes the whole record as one argument. In this expansion, the `Refl` arm receives `r : Packet n`. Once it selects `r.header` for `first`, the second field must have type `G n r.header`. The field `r.payload` fits. A payload from another packet may depend on a different header.

```sigmal
{
    Pair = &{ first : F n; second : G n first; };
    Packet = \ (i : I) -> $ { 0 } = &{ header : F i; payload : G i header; };
    P = \ (i : I) (_ : Eq I n i) -> $ { 0 } = Packet i -> Pair;
    read = ^ p : P {
        Refl => \ (r : Packet n) -> Pair = &{ first = r.header; second = r.payload; };
    };
    read packet
}
```

Both forms produce the same proof bytes. Run the following command to check them against the [function type](../examples/repack-claim.sigmal).

```sh
target/release/sigmalc prove < book/src/examples/repack.sigmal |
    target/release/sigmalc replay book/src/examples/repack-claim.sigmal
```

Suppose the header has a fixed type `A` at every index. The checker tries `packet.header` first because it already has the right type. But the arm has no proof that `packet.header` equals `r.header`, so `r.payload` may fail to check. In that case the checker tries taking both fields from `r`. It can follow aliases and accept either field order. This second pass applies only to selections from one record with literal field names. It skips calls and computed keys.

For a [nominal record](#checking-nominal-structs-and-enums), the checker follows the usual projection through `Wrap`. A match that replaces a field or returns another record cannot stand in for that projection. A local brand can appear in an [interface checked against its producer](#checking-an-interface-against-source).

For an explicitly typed parameter, the compiler uses the universe it checked at the binder. For example, `F m`, `F m -> F m` and a record containing both can travel through the match when `F : I -> $ { u }` and `u` stays fixed. For `F : \ (i : Nat) -> $ { i }`, the type `F i` changes universe with `i`, so the compiler cannot infer this step. The motive must have one universe for all indices.

## Checking lengths and universe levels

The [vector family](../examples/vector-family.sigmal) stores the length of the tail in each `Cons` constructor. Its result index is the successor of that length. Try the family with a separate client.

```sh
target/release/sigmalc check --unit vector=book/src/examples/vector-family.sigmal <<'EOF'
Nat = .std.core.Nat;
Vec = .vector;
xs : Vec Nat 1 = Vec.Cons Nat 0 42 (Vec.Nil Nat);
^ xs { Cons _ x _ => x; }
EOF
```

The result index `Nat.S 0` converts to `1`. Changing the annotation to `Vec Nat 2` fails. The match returns `42`. The length rules out `Nil`, so only `Cons` needs an arm. A match on a vector of unknown length still needs both arms. The compiler tests also supply `Nat` and `Vec` to the [record rebuilding proofs](../examples/record-rebuild.sigmal).

The [vector map](../examples/vector-map.sigmal) changes the element type from `A` to `B` and preserves the length.

```sigmal
{{#include ../examples/vector-map.sigmal}}
```

The checker abstracts `n` and `xs` in the result type `Vec B n`. This gives the same motive as writing `^ xs : (\ (k : Nat) (_ : Vec A k) -> $ { 0 } = Vec B k)`. In the `Cons` arm, the tail has length `k`. The call `map _ _ f _ tail` returns a `Vec B k`, and the constructor adds one element.

```sh
target/release/sigmalc check --unit vector=book/src/examples/vector-family.sigmal \
    < book/src/examples/vector-map.sigmal
```

The [map and fold example](../examples/map-add-two.sigmal) maps two natural numbers to two machine words, each equal to one. Folding them into a caller’s starting value adds two. Supply all three dependencies to see the generated LLVM IR.

```sh
target/release/sigmalc ir addTwo 1 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit left=book/src/examples/fold-left.sigmal \
    --unit map=book/src/examples/vector-map.sigmal \
    < book/src/examples/map-add-two.sigmal
```

Both the length and the constructors disappear during checking. Only the two additions remain. The [QEMU test](#booting-a-rust-kernel-in-qemu) compiles this example inside a Rust kernel and calls the resulting x86-64 function.

The [list of types](../examples/level-telescope.sigmal) uses the same successor in two places. The length increases by one with each element, and a list storing types in `$ { u }` lives in `$ { Nat.S u }`. Run `target/release/sigmalc prove < book/src/examples/level-telescope.sigmal` to export its checked result. The [version 5 package](checked-interfaces.md#inferring-a-match-level-in-a-package) lets replay infer the match level from the motive. Lowering the family’s result level to `u` fails the [storage check](core/kernel-inductives.md#a-result-level-computed-from-uniform-parameters) before any call supplies `u`.

The [row family](../examples/level-rows.sigmal) stores a function that returns `P k` for each natural number `k`. Its uniform parameter `u` sets the level of `P` and the family. The client chooses `P 0 = Nat` and `P (Nat.S k) = Bool`, then reads both cases from one row. Another client uses the same family at `u = 1` to select `Nat` as a type in `$ { 0 }`. The final expression reduces to `42`. A family level fixed at zero cannot store the function for arbitrary `u`; passing `0` where the fallback needs `P 1 = Bool` also fails. Run `target/release/sigmalc check < book/src/examples/level-rows.sigmal` to check the source.

The standard accessibility family uses the maximum of two parameter levels. The [inductive test](../../../compiler/tests/inductives.rs) also gives a family a finite maximum inferred from a match arm. It rejects a stored field above that level and a general family whose result level retains an inferred bound, here one that reaches ω.

### Exchanging fields in a branded record

In this [grid](../examples/grid-level.sigmal), the type of each cell lives at a universe level computed from its row and column. The function `forward` binds the level function itself, so its product type keeps a [symbolic bound over that function](core/universes.md#bounds-over-other-domains). Its dependent level stays at most ω. The function returns its input. The result type lists `column` first, but both types ask for `level row column`.

```sigmal
{{#include ../examples/grid-level.sigmal}}
```

The checker must compare the two types before it knows which function the caller will pass as `level`. It compares the fields by key and checks that the two wrappers have the same brand and universe. The universe includes a [bound over both coordinates](core/kernel-records.md#comparing-joint-bounds). Each coordinate on one side must have a distinct partner of the same type on the other side. The checker can pair the two rows and the two columns without trying any coordinate values.

Now change just the result type to use `level column row`. The universe bound still agrees, since both coordinates range over all natural numbers. The type of `Cell` can differ at a particular coordinate. With `byRow` at row 0 and column 1, the input accepts `U32` at level 0. The changed result would require a type at level 1. The checker rejects the body `p`.

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/grid-level.sigmal
```

The original program leaves one addition in the IR. The [small QEMU kernel](#booting-the-compiler-without-a-c-runtime) compares it with the IR for a partially applied addition. The [kernel with LLVM and LLD](#booting-a-rust-kernel-in-qemu) also builds a standalone executable that [returns 42 on a fresh boot](#booting-an-executable-built-by-the-guest).

### When a level stops using a position

The [packet example](../examples/selector-level.sigmal) carries a length, a position in that length, a type and an item. The producer `forward` accepts any level function of the length and position. The client chooses `byLength`, which ignores the position.

```sigmal
{{#include ../examples/selector-level.sigmal}}
```

After specialization, `Cell` needs only `n`, so the client can declare `Cell` before `i`. The [bound on its level](core/kernel-records.md#declaring-the-length-and-position-directly) still includes length zero. The compiler keeps the bound symbolic. For this particular packet, `g 1` reduces to 0, so `Cell = Nat` works and `q.item` is 42.

```sh
target/release/sigmalc check < book/src/examples/selector-level.sigmal
```

Change the client’s declaration to `Cell : $ { 0 };`. The packet initializer still checks, but passing it to `forward` fails. The two record types would have to agree for a variable length. The checker cannot replace `g n` with zero by observing that every actual position has a positive length.

The test exports both the nominal and structural versions of `forward` as proof packages. The client returns 42 after replay in each case.

### Importing a packet reader

The [producer](../examples/packet-read.sigmal) reads the item at the type stored in the same packet. It leaves the level function `f` to its caller.

```sigmal
{{#include ../examples/packet-read.sigmal}}
```

The [client](../examples/packet-client.sigmal) chooses level zero for every position and stores a machine word. The caller can declare its own `Packet` using the same brand and the specialized field types.

```sigmal
{{#include ../examples/packet-client.sigmal}}
```

Export the reader, then give the client only the [requested type](../examples/packet-read-claim.sigmal) and the package. The file names here belong to the CLI. The library accepts the same inputs as buffers.

```sh
cli=target/release/sigmalc
examples=book/src/examples
"$cli" prove-library < "$examples/packet-read.sigmal" > read.cbor
"$cli" ir addTwo 1 --unit "read=$examples/packet-read-claim.sigmal" \
    --evidence read=read.cbor < "$examples/packet-client.sigmal"
```

The IR adds 2 to the argument. The [small QEMU kernel](#booting-the-compiler-without-a-c-runtime) produces the package on one boot and compiles the client on another. Its output matches the [grid example](#exchanging-fields-in-a-branded-record) byte for byte. Changing `Packet` to `Other` in the request fails before the client can use the reader.

[Experimental package version 4](checked-interfaces.md#reconstructing-a-nominal-record) lets the consumer reconstruct the wrapper under the binder for `f`. The compiler can also export `Wrap` as a function, construct a packet, or match one at an inferred level. A fresh [local brand](checked-interfaces.md#a-local-key-behind-a-re-export) still needs evidence of its defining site.

### Checking a shared function type

Start with `Nat`. Replace the current type `T` with `T -> T` at each step. After two steps the type is `(Nat -> Nat) -> (Nat -> Nat)`. Writing it out would double the number of occurrences of `Nat` at every step.

```sigmal
{{#include ../examples/shared-arrows.sigmal}}
```

```sh
target/release/sigmalc check < book/src/examples/shared-arrows.sigmal
```

Here `Deep` builds 4,096 layers before the caller supplies `Nat`. The result annotation on `same` builds them with `Nat` already in place. To accept the body `x`, the checker must establish that the two types agree. Changing the result to `Layer Nat 4095` or `Layer (.std.core.Bool) 4096` makes the check fail.

The checker can keep one copy of `T` for the input and result of `T -> T`. During substitution it reuses the rewritten input. During comparison it remembers which pairs of types it has already visited. For a dependent type such as `\ (n : Nat) -> Vec Nat n`, the parameter binds `n` only in the result. The checker can compare that result with `Vec Nat m` under a parameter named `m` by giving both parameters the same fresh name.

The [tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/recursion.rs) also build `\ (x : T) -> G T x` repeatedly. The checker can reuse `T` in the result because binding `x` leaves `T` unchanged. It must still track which `x` the result uses.

Another test builds a chain of 4,096 arrows of the form `Nat -> T`. Each term records which variables occur free in it. The checker can tell that the unused parameter is absent from `T` without scanning the rest of the chain. It reuses a parameter’s slot unless it would shadow a substitution or capture a variable in a replacement.

### Comparing shared records by key

Each node in this tree stores the same subtree under `left` and `right`. The two builders write the fields in opposite orders. Both trees have 4,096 levels, and every leaf is `7`.

```sigmal
{{#include ../examples/shared-records.sigmal}}
```

```sh
target/release/sigmalc check < book/src/examples/shared-records.sigmal
```

First the checker substitutes `Nat` for `A` in `Deep`. Both fields use the same type, so it reuses the result of the first substitution. Then it checks that `y` has type `T` by pairing fields with the same key. The proof `Eq.Refl T x` checks because the two values also agree at every key. Change just one builder’s leaf to `6` and the types still agree, but the proof fails.

The checker remembers each pair of types or values it has compared. At one level it compares the two left children. The right children lead to the same pair, so it can skip a second traversal. This lets it check the proof without visiting all 2<sup>4096</sup> leaf positions.

For a [dependent record](core/kernel-records.md#comparing-declarations-through-a-fresh-receiver), the checker tracks which earlier fields a type uses. If `x : P i` follows `i : Nat` and `j : Nat`, exchanging `i` and `j` keeps the reference to `i`. Changing `x` to `P j` fails when `P` is an unknown function. Both declarations use the same fresh receiver for the comparison. A nested pair gets its own receiver, so an inner `i` stays distinct from an outer `i`.

The distinction also matters when both children have type `P i -> T`. Opening the field replaces `i` in `P i` with a projection. If `T` is a whole tree that uses only `P`, the checker leaves it intact. Rebuilding that tree separately for each child would double the work at each level.

## Converting between lists and vectors

Suppose a caller supplies a list and a function expects exactly two words. The [list library](collections.md#converting-a-list-to-a-vector) returns a vector indexed by the length of the input. Here the checker can see both elements, so the annotation `Vec U32 2` checks. Removing either element makes it fail.

```sigmal
{{#include ../examples/list-add-two.sigmal}}
```

The last line converts the pair back to a list and adds both words to the seed. Run the [proofs](../examples/list-proof.sigmal) and compare the generated code with the direct addition example.

```sh
cli=target/release/sigmalc
"$cli" prove < book/src/examples/list-proof.sigmal |
    "$cli" replay book/src/examples/list-claim.sigmal
"$cli" ir addTwo 1 < book/src/examples/list-add-two.sigmal
"$cli" ir addTwo 1 < book/src/examples/add-two.sigmal
```

The [claim](../examples/list-claim.sigmal) asks for both round trips and the same left fold in both representations. For the return trip to a vector, it compares two records. Each record pairs a length with a vector of that length. The reader checks the length and the elements together. Changing `(step b x)` to `b` in the claim leaves it well typed, but replay rejects it.

Both functions contain the same two additions. The compiler knows the shape of this particular list before it generates code. The example makes no assumption about how a runtime stores an arbitrary list.

For a vector `v` already in scope, write `list.fromVec Nat _ v` to infer its length from its type. The test in `compiler/tests/lists.rs` converts a list of 4,096 natural numbers to a vector and back this way. Recomputing the length from the original list spends extra checking steps.

## Reading the scalars of a text

A text containing `😀` has one element in `scalars`. Matching on that element gives `0x1F600` and a proof that the number is a [Unicode scalar](core/kernel-literals.md#checking-a-scalar-number). The prototype exposes `Scalar`, `Holds` and `validScalar` through `.std.core`. The thirteen prelude names stay the same.

```sigmal
&{ Scalar; Holds; Text; List; TextSym; } = .std.core;
ch = Scalar.Make 0x1F600 Holds.Yes;
name : Text = &{ scalars = List.Cons Scalar ch (List.Nil Scalar); };
row = &{ `😀` = 42; };
row.@{ TextSym name }
```

This returns 42. Try replacing `0x1F600` with `0xD800`. The number now denotes a surrogate, so the error falls on `Holds.Yes`. At an unknown `n : Nat`, pass an argument of type `Holds (validScalar n)` to the constructor.

The [proof unit](../examples/text-proof.sigmal) packs a list and recovers its elements by projection. It checks that a literal containing NUL followed by U+10FFFF agrees with the explicit constructors in both directions. It also distinguishes U+10FFFF from U+10FFFE when [checking a binding](#proving-a-lower-bound-from-an-open-expression).

```sh
cli=target/release/sigmalc
"$cli" check < book/src/examples/text-proof.sigmal
"$cli" ir chooseByte 1 < book/src/examples/text-choice.sigmal
```

The second command compiles this function.

```sigmal
{{#include ../examples/text-choice.sigmal}}
```

Each branch chooses a single scalar. A NUL has number zero, so it selects 42. U+10FFFF selects 255. An empty text would select 0. The generated function needs only a comparison and a choice between 255 and 42, just like the [byte string version](#reading-a-byte-string-as-a-vector).

## Reading a byte string as a vector

The [packet reader](../examples/byte-packet.sigmal) selects the second byte of `b"\0\x2a\xff"`. It returns 42. The [conversion proof](../examples/byte-string-proof.sigmal) checks what happens when the caller prepends an octet to a string of unknown length.

```sh
cli=target/release/sigmalc
"$cli" prove < book/src/examples/byte-string-proof.sigmal |
    "$cli" replay book/src/examples/byte-string-claim.sigmal
"$cli" ir answer 0 < book/src/examples/byte-packet.sigmal
"$cli" ir chooseByte 1 < book/src/examples/byte-choice.sigmal
```

The [claim](../examples/byte-string-claim.sigmal) checks the empty string, a single zero byte and an arbitrary first octet `x : Fin 256`. It uses `.std.low.bits.toU8` to specify the first element of the vector. Replacing that element with `0` fails replay. The [QEMU tests](#booting-a-rust-kernel-in-qemu) boot a fresh guest for each claim, including the [list conversions](#converting-between-lists-and-vectors).

The last command compiles a function that chooses its input string at runtime. A zero flag selects three bytes. A nonzero flag selects the empty string.

```sigmal
{{#include ../examples/byte-choice.sigmal}}
```

The vector length is `bytes.length s` on both paths. The checker uses this expression for the `_` in `list.fromVec`. Writing `3` there would fail on the empty path. The generated function compares the flag with zero and selects 255 or 42. It needs no memory access because the compiler knows both strings.

The compiler can evaluate the two [standard functions](collections.md#converting-a-byte-string-to-a-vector) directly on a compact literal. It recognizes the checked functions by identity. A user function with the same name keeps its own behavior. The tests in `compiler/tests/byte_strings.rs` rewrap the octets to force ordinary reduction and compare both results with independently built vectors for all 256 byte values. The compiler uses the literal’s length as the vector index, so checking the result type takes no second pass over the octets. A separate test converts 4,096 bytes and reads positions 0, 1 and 4,095 in separate requests, each with a budget of 32,768 terms.

The [16 MiB guest](#booting-the-compiler-without-a-c-runtime) reads both ends of a 4 KiB packet. The first byte is 17 and the last is 25. It selects the first with `Fin.First 4095` and gets the last position from `checkIndex 4096 4095`. The resulting IR returns 42. Requesting position 4,096 instead takes the error branch, which selects the first byte again and gives 34. The trailer contains the bytes 1, 2, 4 and 25. Reading all four in one request gives 32. The guest produces identical IR when it saves the reader, wraps it in a lambda or imports `lookup` from a proof package produced on an earlier boot. After running `sh compiler/check-minimal.sh`, try the generated inputs.

```sh
image=target/minimal/x86_64-unknown-none/release/sigmal-kernel
sh compiler/run-guest.sh ir answer 0 < "$image.packet"
sh compiler/run-guest.sh ir answer 0 < "$image.trailer"
sh compiler/run-guest.sh ir answer 0 < "$image.reader"
```

## Reading a terminated C string

The [C string example](../examples/c-string.sigmal) takes a `ByteString` that may contain several zero bytes. The caller chooses how much of it to accept.

| Input | `scan` returns | `replay` returns |
| --- | --- | --- |
| `b""` or `b"A"` | `None` | `None` |
| `b"\0"` | `c""` and `b""` | `Some c""` |
| `b"\xff\0"` | `c"\xff"` and `b""` | `Some c"\xff"` |
| `b"A\0B\0"` | `c"A"` and `b"B\0"` | `None` |

Both functions use the [standard `CString` constructors](core/kernel-literals.md#the-terminator-in-a-c-string). A zero byte ends the current string. For a nonzero byte `Fin.Next 255 i`, the decoder prepends `CString.More i` to the string it finds in the tail. The index `i : Fin 255` represents the byte minus one.

```sigmal
{{#include ../examples/c-string.sigmal:11:18}}
```

The [proof unit](../examples/c-string-proof.sigmal) imports these definitions under the key `wire`. Its `roundTrip` proof works for any string and any suffix. The `End` case leaves the suffix intact. In the `More` case, `cong` applies the same `prepend` function to both sides of the induction hypothesis. With an empty suffix, `exact` shows that `replay (encode s)` gives `Some s`.

```sigmal
{{#include ../examples/c-string-proof.sigmal:13:22}}
```

The converse starts with arbitrary bytes. If `scan` returns a string and a suffix, the proof `reconstruct` shows that encoding the string and appending the suffix recovers every input byte. For `b"A\0B\0"`, dropping the suffix would lose `B` and the second zero. The test in `compiler/tests/c_strings.rs` makes that change to the statement and checks that the proof fails. The [step for one byte](core/indexed-elimination.md#proving-a-property-of-one-byte) separates the terminator from the 255 nonzero possibilities. A failed scan makes no claim about the input.

```sh
cli=target/release/sigmalc
wire=book/src/examples/c-string.sigmal
"$cli" check --unit "wire=$wire" < book/src/examples/c-string-proof.sigmal
"$cli" ir chooseByte 1 --unit "wire=$wire" < book/src/examples/c-string-choice.sigmal
```

The [second caller](../examples/c-string-choice.sigmal) chooses between two inputs at runtime. A zero flag selects `b"\xff\0"`. The caller decodes the string, encodes it again and returns its first byte, 255. Any other flag selects `b"A\0B\0"`. The extra bytes make `replay` fail, so the caller returns 42. The two inputs are known, and the compiler emits the same comparison and selection as the [byte vector example](#reading-a-byte-string-as-a-vector).

The name `wire` belongs to this example. The prelude supplies the type and its constructors. For a buffer whose contents arrive at runtime, see [checking the terminator in a borrowed slice](#checking-the-terminator-in-a-borrowed-slice).

### Checking an encoded label

The [producer](../examples/label-proof.sigmal) puts three values in a record. Its name is the single scalar `é`. Its C string starts with the UTF-8 encoding of that scalar and ends with a raw `FF` byte followed by the terminator. The third field contains the bytes computed by the [encoder](../examples/c-string.sigmal).

```sigmal
{{#include ../examples/label-proof.sigmal}}
```

The [consumer](../examples/label-claim.sigmal) spells out the expected bytes, including the trailing zero. It needs only the standard prelude and its own equation. Run the following commands with the [small kernel](#booting-the-compiler-without-a-c-runtime).

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove --unit "wire=$ex/c-string.sigmal" < "$ex/label-proof.sigmal" |
    sh compiler/run-guest.sh replay "$ex/label-claim.sigmal"
```

The package contains the reduced result. It establishes the equation for this input. The [general round trip](#reading-a-terminated-c-string) is a separate proof. Remove `\0` from the byte string in the claim and the record no longer matches. Replacing `é` with `e\u{301}` also fails because the two scalar sequences differ.

### Checking an encoder for every C string

A consumer can ask for the encoder itself and a proof about all inputs. The [claim](../examples/encoder-claim.sigmal) specifies the bytes independently of the implementation.

```sigmal
{{#include ../examples/encoder-claim.sigmal}}
```

`Fin 255` has room for each nonzero byte. `Fin.Next 255 i` converts position `i` to byte `i + 1`, leaving zero for the terminator. The `End` arm emits that zero even for the empty string. The `More` arm puts the converted byte before the encoding of the tail.

The [producer](../examples/encoder-proof.sigmal) imports the [encoder](../examples/c-string.sigmal) and proves the equation by induction on the string. In the `More` arm, `prepend` takes the induction hypothesis and adds the same byte to both lists. The proof travels with the function in a record. Its second field refers to the first, so the reader checks the function it actually received.

```sh
ex=book/src/examples
claim=$ex/encoder-claim.sigmal
sh compiler/run-guest.sh prove --unit "wire=$ex/c-string.sigmal" --unit "contract=$claim" \
    < "$ex/encoder-proof.sigmal" > encoder.cbor
sh compiler/run-guest.sh replay "$claim" < encoder.cbor
```

The second boot needs only the package and the claim. To test the base case, change the claim’s `End` arm to `End => List.Nil Octet;` and repeat just the last command. Replay rejects the changed equation. Changing the `More` arm to emit zero for every byte also fails.

## Looking up a vector element

The prototype supplies `Vec`, `Fin`, `Result`, `BoundsError`, `lookup` and `checkIndex` alongside `List`, `Option` and `list` in `.std.core`. Select the names you need explicitly. Opening [the prelude](compile-units.md#which-names-a-prelude-version-exports) still introduces exactly thirteen names.

The compiler checks [`Fin`, `List` and the three string types](../examples/sequence-types.sigmal) with the standard `Nat`, `Bool` and the [distance function](#proving-a-lower-bound-from-an-open-expression) in scope. It passes `Fin` to the [vector definitions](../examples/vector-lookup.sigmal), then passes `List` and that same `Vec` to the [list operations](../examples/list.sigmal). Every compile unit in a request shares these nominal types. One producer can return a `Fin 2` and a second a `Vec Nat 2`. A third can use them together. Copying the declarations into a user unit creates fresh identities. The [structural vector example](../examples/vector-family.sigmal) also has a different type.

A position of type [`Fin n`](collections.md#indexing-a-vector-with-a-bounded-natural) selects an element of a vector of length `n`. When the vector is empty, the [lookup function](../examples/vector-lookup.sigmal) receives `i : Fin 0`. Both position constructors require a positive bound, so `^ i {}` covers every possibility.

For a nonempty vector, `First` selects the head. In the `Next _ prev` arm, the constructor’s bound matches the vector length `S k`. The [checker](core/indexed-elimination.md#transporting-the-remaining-fields-together) lets the recursive call use `prev : Fin k` with the tail. The [two equations](../examples/vector-lookup-proof.sigmal) hold by reflexivity even when the head and tail are unknown. The same unit proves that a standalone `Cons` binding and its one-arm match return the same tail for any nonempty vector.

The compiler checks both equations before it accelerates the standard `lookup`. For each `Next` it skips one `Cons`. At `First` it returns the head. For a [compact position](#replaying-a-257-bit-position), it reads the offset directly. The [packet example](#reading-a-byte-string-as-a-vector) still builds the full vector and visits the prefix for each lookup.

You can bind `read = lookup U8 _ xs;` before you know the position. When the vector is closed and starts with `Cons`, the compiler can wait for `read i` without building a function for every tail. A lambda such as `\ (i : Fin 4096) -> U8 = lookup U8 _ xs i` works too. You can also pass the whole vector as a parameter. For example, `get = \ (v : Vec U8 4096) -> Fin 4096 -> U8 = lookup U8 _ v;` lets you write `read = get xs;`.

A packet can combine a header supplied by the caller with a fixed payload. The checker processes the header and saves the reader for the payload. In the opposite direction, a known prefix can lead into a tail supplied by the caller. The checker skips one element per known `Next`. If it reaches the caller’s tail first, it saves the remaining position for that tail.

The test in `compiler/tests/byte_strings.rs` prepends 4,095 bytes to a two-byte parameter and selects the second byte of that parameter. In the 16 MiB guest, `lookup U8 4097 (grow ys 4095) (raise j 4096)` fits the 8 MiB heap. Inferring the length with `_` in that call exhausts the heap. The [128 MiB guest](#booting-with-musl) compiles the same call with `_` for x86-64 and Wasm. To keep the inferred length in the smaller guest, bind the two inputs first.

```sigmal
xs = grow ys 4095;
pos = raise j 4096;
lookup U8 _ xs pos
```

When an imported unit returns the lookup function itself, the checker first verifies the entire proof package. It reuses the standard operation only if both the type and the function body match by conversion. A function with the same signature that always returns the first element keeps its own behavior.

Proof export uses the ordinary match on positions. A saved reader and a lambda that calls it produce identical proof bytes for a two-element vector. A test also compares a seven-element reader with a separately written recursive definition. The writer counts the work of unfolding a saved call without adding a level to the proof. Exporting a reader that captures the entire 4 KiB packet still exceeds the default normalization depth. For that example, export `lookup` itself and supply the packet in the client.

```sh
target/release/sigmalc check < book/src/examples/vector-lookup-proof.sigmal
```

This caller chooses a position at runtime. A zero flag selects `x`. Any other flag selects `y`.

```sigmal
{{#include ../examples/vector-lookup-word.sigmal}}
```

```sh
target/release/sigmalc ir lookupWord 3 < book/src/examples/vector-lookup-word.sigmal
```

The generated function compares the flag with zero and selects one word. The vector, position constructors and equality proofs all disappear. The Wasm and x86-64 tests call the function with flags `0`, `1` and `4294967295`.

The [record version](../examples/repack-lookup.sigmal) passes the vector and the position through the [generic record function](#carrying-a-record-through-a-match). Its header is a vector of length `n` and its payload is a `Fin n`. Replace `payload = i;` with `payload = Fin.First 2;` to see the checker reject a position at bound three for a vector of length two.

```sh
target/release/sigmalc ir lookupWord 3 --unit repack=book/src/examples/repack.sigmal \
    < book/src/examples/repack-lookup.sigmal
```

### Inferring a length chosen at runtime

The same word selection can start with a list. A zero flag builds a one-element list. Any other flag builds an empty list. The caller converts it to a vector and back, then asks for the first element or supplies a fallback.

```sigmal
{{#include ../examples/list-choice.sigmal}}
```

The checker knows `v : Vec U32 (list.length U32 xs)` before it knows the flag. It can therefore use `list.length U32 xs` for the `_` in `list.fromVec`. The [inference rule](core/type-system.md#inferring-dependent-arguments) keeps the length expression intact. Writing `1` in place of `_` fails because the input might be empty.

```sh
target/release/sigmalc ir lookupWord 3 < book/src/examples/list-choice.sigmal
```

The generated code still has one comparison and one selection. The [QEMU test](#booting-a-rust-kernel-in-qemu) checks that list selection, direct vector lookup and the record version produce identical linked bytes for each enabled target.

### Checking a position before lookup

Use `checkIndex n requested` when the caller has a `Nat` and the vector has length `n`. On success, `Ok` carries a `Fin n` that you can pass to `lookup`. On failure, the result is `Err BoundsError.OutOfBounds`. You can inspect the error or supply a fallback.

The [proof unit](../examples/vector-lookup-proof.sigmal) above checks three equations for arbitrary natural numbers. An empty vector has no valid position. Zero selects the first element of any nonempty vector. For a positive request at a positive bound, check the predecessor at the smaller bound. Apply `Fin.Next` to a successful position and propagate an error unchanged.

Two induction proofs use those equations. For every `i : Fin n`, `inBounds` proves that checking its numeric position `rank n i` returns `Ok i`. For every natural number `extra`, `outOfRange` proves that checking `extra + n` at bound `n` gives the bounds error. Taking `extra = 0` covers the first invalid position.

To replay both proofs for arbitrary bounds, give the [producer](../examples/index-laws-proof.sigmal) the unit that defines the proofs. On the next boot, supply only the package and the [claim](../examples/index-laws-claim.sigmal).

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove --unit "laws=$ex/vector-lookup-proof.sigmal" \
    < "$ex/index-laws-proof.sigmal" > index-laws.cbor
sh compiler/run-guest.sh replay "$ex/index-laws-claim.sigmal" < index-laws.cbor
```

The claim defines `rank` and addition independently. Replace `(rank n i)` with `0` in the claim and repeat the second command. Replay rejects the new claim because checking zero can recover only the first position. Replacing `(add extra n)` with `extra` also fails. For example, `extra = 0` is in range when `n = 1`.

You can check a particular result by asking the compiler to accept a proof by reflexivity. This example recovers the last position in a vector of length 2,048. It needs only the bound, so you can run it without constructing a vector.

```sh
target/release/sigmalc check --unit laws=book/src/examples/vector-lookup-proof.sigmal <<'SIGMAL'
&{ Nat; checkIndex; } = .std.core;
Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
position = ^ checkIndex 2048 2047 {
    Ok i => .laws.rank 2048 i;
    Err _ => 0;
};
proof : Eq position 2047 = Eq.Refl 2047;
proof
SIGMAL
```

The command succeeds silently. Change the request to `2046` and the proof fails because the position differs. Request `2048` and the proof fails because the error arm returns zero.

Before using a shortcut, the compiler checks the three equations against the standard definition with arbitrary arguments. For two closed naturals it can then compare the digits and return either `Ok` with a [compact position](#replaying-a-257-bit-position) or `Err BoundsError.OutOfBounds`. A separate definition with the same name still uses ordinary recursion. A limit diagnostic leaves the check unfinished. Only a completed `Err` reports an invalid position.

You can also [export `checkIndex 65536`](#exporting-a-page-checker) before the caller supplies the offset. The proof carries the function and its bound. A caller that supplies both arguments up front gets a package containing the result.

The [word adapter](../examples/vector-read-word.sigmal) takes an unsigned index, two table entries and a fallback. It preserves 0 and 1 and sends every other index to the first invalid position, 2. This works because the table has exactly two elements and the error carries no index. For `readWordAt 1 17 42 99` the result is 42. Both `readWordAt 2 17 42 99` and `readWordAt 4294967295 17 42 99` return 99.

```sigmal
{{#include ../examples/vector-read-word.sigmal}}
```

```sh
src=book/src/examples/vector-read-word.sigmal
target/release/sigmalc ir readWordAt 4 < "$src"
target/release/sigmalc wasm32 readWordAt 4 < "$src" > table.wasm
target/release/sigmalc x86_64 readWordAt 4 < "$src" > libtable.so
```

The IR has two comparisons and two selections. All four parameters and the result are words. The compiler can eliminate the constructors because it knows the vector length and all three possible natural numbers. This example needs no runtime representation of an arbitrary `Nat` or vector.

### Exporting a page checker

A 64 KiB page has 65,536 byte positions. A producer can fix that bound while the caller still has to choose an offset. In this [record](../examples/page-index-proof.sigmal), `at` takes the offset and `agrees` proves that `at` gives the same answer as `checkIndex 65536` for every input.

```sigmal
{{#include ../examples/page-index-proof.sigmal}}
```

The [consumer](../examples/page-index-claim.sigmal) describes the answer one step at a time. Zero selects the first byte. For `Nat.S j`, check `j` against the remaining 65,535 positions. Advance a successful position by one and pass a bounds error through unchanged.

```sigmal
{{#include ../examples/page-index-claim.sigmal}}
```

After [building the small kernel](#booting-the-compiler-without-a-c-runtime), run the producer and consumer in separate boots.

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove < "$ex/page-index-proof.sigmal" > page-index.cbor
sh compiler/run-guest.sh replay "$ex/page-index-claim.sigmal" < page-index.cbor
```

Try replacing `Fin.Next 65535 p` with `Fin.First 65535` in the claim. Both expressions have type `Fin 65536`, but the replacement would send offset 1 back to position zero. Replay rejects the changed equation.

The [package](checked-interfaces.md#referring-to-a-standard-family) uses an ordinary function application. The reader checks the complete recursive definition. To compare it with `expected`, the checker opens the successor arm once and keeps the smaller check until it needs the next step. The proof fits within the default limits without constructing a branch for each byte.

If a caller adds 24 to an unknown offset `i`, the checker can strip all 24 successors at once. It checks `i` against 65,512 and applies the [successor equation](#checking-a-position-before-lookup) 24 times in a loop. With a bound of 24, it can return a bounds error immediately, since even the smallest possible request is 24.

### Checking the last element and the end of a range

A range of length 2¹²⁸ + 1 has a final element at position 2¹²⁸. The length itself is a valid split point. Using it as an element index must fail.

The [producer](../examples/index-range-proof.sigmal) supplies the length once and uses the resulting function for both requests. It exports evidence for each result.

```sigmal
{{#include ../examples/index-range-proof.sigmal}}
```

The [consumer](../examples/index-range-claim.sigmal) constructs the last position independently. It applies `Fin.Next` once to the final position in the shorter range, then asks for `Ok` with that position and `Err` with the standard bounds error.

```sigmal
{{#include ../examples/index-range-claim.sigmal}}
```

Run the two units in [separate guests](#checking-a-proof-across-boots).

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove < "$ex/index-range-proof.sigmal" > range.cbor
sh compiler/run-guest.sh replay "$ex/index-range-claim.sigmal" < range.cbor
```

Changing `outside : Eq miss miss` to `outside : Eq hit hit` leaves the claim well typed. Replay rejects it because the second request returned an error. The [package](checked-interfaces.md#referring-to-a-standard-family) names the standard `Result` and `BoundsError` families. The consumer needs neither a vector of this length nor the producer’s implementation of `checkIndex`.

## Checking several indices together

The [`Reading2` family](core/indexed-elimination.md#when-a-constructor-repeats-an-index) has a constructor `Same k` with indices `k, k`. In this reader one index is zero and the other is positive. No `k` can satisfy both constraints, so the single `Stored` arm covers every input.

```sigmal
{{#include ../examples/repeated-index.sigmal:4:10}}
```

```sh
target/release/sigmalc check --unit repeated=book/src/examples/repeated-index.sigmal <<'EOF'
.repeated.read 4 (.repeated.Reading2.Stored 0 5 42)
EOF
```

The result is `42`. Changing the reader’s argument type to `Reading2 0 0` makes `Same 0` possible. The checker then asks for the missing arm.

The second reader accepts any starting position `n`. A `Same` value would require `n` to equal its own successor. The compiler [proves this impossible by induction](core/indexed-elimination.md#when-a-number-would-equal-its-own-successor), so the binding can select `Stored` alone.

```sigmal
{{#include ../examples/repeated-index.sigmal:11:14}}
```

```sh
target/release/sigmalc check --unit repeated=book/src/examples/repeated-index.sigmal <<'EOF'
.repeated.readNext 41 (.repeated.Reading2.Stored 41 42 42)
EOF
```

This also returns `42`. Give the reader a second parameter `m : Nat` and change the argument to `Reading2 n (S m)`. Now `n = 1` and `m = 0` admit `Same 1`. The binding fails because either constructor could occur. The [field example](core/indexed-elimination.md#when-a-constructor-carries-the-equality-as-a-field) shows how to handle an impossible equality inside a constructor.

In [`Entry`](core/type-system.md#when-one-index-determines-the-type-of-the-next), the first index determines the type of the second. At `Bool.True` the second index is a natural number. A successor rules out `Zero`, leaving only `More`. The [two proofs](../examples/indexed-entry-proof.sigmal) check that matching on `Entry.More n xs` recovers `xs` and `n` for any vector.

```sh
target/release/sigmalc check \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit entries=book/src/examples/indexed-entry.sigmal \
    < book/src/examples/indexed-entry-proof.sigmal
```

### Checking a tree edit

The [tree edit](../examples/tree-change.sigmal) uses the original tree and the result tree as indices. `Same` can only describe an unchanged tree. `grow` adds two forks above the original. That lets `cost` bind `Edited` directly.

```sigmal
{{#include ../examples/tree-change.sigmal}}
```

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/tree-change.sigmal
```

The checker [proves that the original tree cannot equal the larger tree](core/indexed-elimination.md#when-a-tree-would-contain-itself). The proof and both trees disappear from the generated code. Only the two increments remain. Replacing `fork (fork leaf t) leaf` with `fork (fork leaf leaf) leaf` breaks the proof. The new result is constant, so the input can be that very tree. The checker then requires a `Same` arm.

### Proving a lower bound from an open expression

For any starting offset `n`, advancing 256 bytes ends beyond byte 255. The compiler can use this fact to check a binding even while `n` is unknown.

```sigmal
{{#include ../examples/page-end.sigmal}}
```

`end n` reduces to 256 successors of `n`. The proof `halves` checks that two advances of 128 give the same expression. In `read`, the constructor `Same` would require `255` and `end n` to agree. Applying the predecessor 255 times leaves zero on one side and `S n` on the other. Changing the first index to 256 makes `Same` possible at `n = 0`.

The second binding, in `last`, compares 4,096 with 4,097. The checker applies the same function to both projections. Here `distance 4097 n` counts how many steps remain from `n` to 4,097, stopping at zero. It gives one for the first position and zero for the second. At `Same k` both observations give `distance 4097 k`. The [transport proof](core/indexed-elimination.md#when-a-constructor-repeats-an-index) therefore rules out that constructor. The compiler can subtract the two closed numbers directly, even when they exceed 128 bits. An open starting position still needs the predecessor argument above.

```sh
target/release/sigmalc check --unit repeated=book/src/examples/repeated-index.sigmal \
    < book/src/examples/page-end.sigmal
```

The same successor comparison applies to [storage bounds](core/universes.md#checking-a-finite-storage-bound). A field whose type is `$ { advance n 255 }` needs level `end n`, so it fits in a family declared at `$ { end n }`. Storing `$ { end n }` itself would require one more level.

## A stack whose type records each element

A byte and a word have different widths. A program that pops a byte needs to know what comes next. Here the index is a value of the program’s own `Shape` type. The empty shape describes an empty stack. Each `Byte` or `Word` adds one element at the top.

```sigmal
{{#include ../examples/typed-stack.sigmal}}
```

In `popByte`, the input has type `Stack (Shape.Byte s)`. Neither `Nil` nor `PushWord` can build that stack. A `PushByte` with tail shape `t` produces `Stack (Shape.Byte t)`, so the checker can identify `t` with `s` and return `rest` at type `Stack s`. The same reasoning justifies the single arm of `topByte`.

[Three equations](../examples/typed-stack-proof.sigmal) check these operations on arbitrary inputs. The first proves that pushing a byte and then popping it gives back the original stack, including its contents.

```sigmal
{{#include ../examples/stack-add-two.sigmal}}
```

Here `push` puts the byte `1` above a word. The two calls to `add` leave just two wrapping additions in the generated code. Run these commands to check the equations and inspect the LLVM IR.

```sh
set -- --unit stack=book/src/examples/typed-stack.sigmal
target/release/sigmalc check "$@" < book/src/examples/typed-stack-proof.sigmal
target/release/sigmalc ir addTwo 1 "$@" < book/src/examples/stack-add-two.sigmal
```

## From a proof to a machine operation

The [unpacking example](../examples/checked-unpack.sigmal) proves that a round trip through a box preserves the caller’s word.

```sigmal
{{#include ../examples/checked-unpack.sigmal}}
```

Run `target/release/sigmalc ir addTwo 1 < book/src/examples/checked-unpack.sigmal`. The checker can reduce `unpack` because it knows the constructor even though `x` is still unknown. That leaves `y` equal to `x`. The proof checks and the match on `Refl` reduces to its only arm. The resulting IR is the same as for a function that adds two directly. This example needs no general rule for [erasing proofs](argument-erasure.md).

## Computing a bound before code generation

The [counted addition example](../examples/counted-add.sigmal) uses the greatest common divisor of 6 and 4 to decide how many times to increment a word.

```sigmal
{{#include ../examples/counted-add.sigmal}}
```

```sh
target/release/sigmalc ir addTwo 1 \
    --unit naturals=book/src/examples/naturals.sigmal \
    --unit gcd=book/src/examples/bounded-euclid.sigmal \
    < book/src/examples/counted-add.sigmal
```

The [natural number unit](../examples/naturals.sigmal) supplies the standard `Nat` to both the entry unit and [Euclid’s algorithm](core/well-founded-recursion.md#computing-gcd-before-the-prelude-is-available). The compiler computes `.gcd 6 4` as `2`. The `S k` arm uses the function computed for the predecessor `k`. After two steps the compiler has the same two additions as in the opening example. Only the word `x` remains unknown.

Try replacing `add k x` with `add n x`. The latter calls `add` on the original input. The checker rejects the call even if the surrounding code discards its answer. In the arms of a named function’s defining match, the name refers to that function. An unsupported recursive call produces a diagnostic even when an outer function has the same name. [Structural recursion](core/type-system.md#a-recursive-call-in-a-match-arm)

## Combining hashes of fixed-size blocks

Suppose a program has already hashed a prefix and the next 256 bytes separately. It can compute the hash of the combined input from those two words, without reading the bytes again.

Start at zero. For each byte `b`, replace the current hash `h` with `257 * h + b`, wrapping at 32 bits. After one byte the prefix contributes `257 * left`. Each additional byte multiplies that contribution by 257 again. If `right` is the hash of the last 256 bytes starting at zero, the combined hash is `left * 257^256 + right` modulo 2³². The caller must supply a right block of the agreed length. Its hash alone cannot establish that length.

```sigmal
{{#include ../examples/join-block.sigmal}}
```

The example computes the multiplier two ways. `factor` recurses on the length. `product` builds a vector containing that many copies of 257 and folds it with multiplication. The induction proof `same` shows that the two multipliers agree for every length. At the chosen width, `check` also makes the checker compute both sides directly. This proof concerns the multiplier. The [test caller](../examples/check-word.rs) checks the whole calculation against a byte-by-byte scan on x86-64 and Wasm.

```sh
target/release/sigmalc ir joinBlock 2 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit right=book/src/examples/fold-right.sigmal \
    < book/src/examples/join-block.sigmal
```

The caller passes only the two hashes. The length, vector and equality proof have all reduced before LLVM sees the function.

```llvm
define i32 @joinBlock(i32 %arg0, i32 %arg1) {
entry:
  %v0 = mul i32 %arg0, 2139160577
  %v1 = add i32 %v0, %arg1
  ret i32 %v1
}
```

The checker uses an explicit stack for [structural recursion](core/kernel-inductives.md#generating-the-branch-hypotheses). In a vector of length 256, it saves each `Cons` arm’s fields until it reaches `Nil`. It then applies the arms from the end of the vector back to the start. Each arm receives its fields followed by the answers for its children in declaration order. If the tail is still unknown, the recursive match waits at the tail’s own index. The checker charges steps and arena nodes as it goes. Evaluating `same` at a concrete length repeats both computations for each shorter prefix. That is why `check` uses reflexivity at the chosen length.

## Using a decrease proof

The [accessibility example](../examples/accessibility-clause.sigmal) defines `seven` with a clause `^ (down = proof x)`. The checker expands the clause to a call to [`.std.core.wfRec`](core/well-founded-recursion.md#surface-shorthand). A concrete certificate lets the example return `7`. When the proof is a variable, the recursor waits for its constructor even though `seven` ignores the callback.

The [pair counter](../examples/decrease-two.sigmal) uses the callback. It counts groups of up to two items and adds the count to a caller’s word.

The [runtime counter program](../examples/program-decrease.sigmal) uses the same checked decrease clause on the length of a caller's byte list. It returns one byte containing the number of groups of up to two bytes. Native and Wasm callers check input lengths from zero through nine; the static Linux adapter checks five bytes. Changing the recursive call from the proved predecessor to the current index fails source checking.

```sh
target/release/sigmalc check < book/src/examples/accessibility-clause.sigmal
target/release/sigmalc check < book/src/examples/decrease-equivalence.sigmal
target/release/sigmalc check < book/src/examples/proved-euclid.sigmal
target/release/sigmalc ir countPairs 1 < book/src/examples/decrease-two.sigmal
```

The [Euclidean algorithm](core/well-founded-recursion.md#euclids-algorithm) proves that each remainder is smaller than the current divisor. The last lines check `gcd 21 15 = 3` by reflexivity. Try changing the two occurrences of `3` on the proof line to `6`. The checker rejects the equality.

Starting at `4`, the counter visits `2` and then `0`. The resulting function adds one twice. Change the last line to `count 5` for three additions. The [short-write example](effects.md#sending-the-remaining-bytes-after-a-short-write) uses the same rule when the next input is the suffix of a list.

## Checking signed integers and exact fractions

The [prelude client](compile-units.md#checking-the-first-prelude-from-a-client) checks the types of all thirteen fields. The [rational client](core/kernel-literals.md#passing-a-rational-to-a-client) passes `0.5` through an identity function at type `Rat`.

```sh
target/release/sigmalc check < book/src/examples/core-prelude.sigmal
target/release/sigmalc check < book/src/examples/rational-client.sigmal
```

Without an expected type, `1` gives a natural number and `1.0` gives a rational number. At type `Int`, both spellings give `Int.Nonnegative 1`. The constructor `Int.NegativeStep 0` represents −1. The spelling `-1` still needs a binding for `-`. [Signed constructors](core/kernel-literals.md#the-two-signed-integer-constructors)

The compiler reduces `0.016` to 2/125 and checks the [rational constructor](core/kernel-literals.md#checking-the-rational-constructor) with a proof that the denominator is positive and the pair is in lowest terms. This [example](../examples/rational-add.sigmal) uses the magnitude of the signed numerator to count additions.

```sigmal
{{#include ../examples/rational-add.sigmal}}
```

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/rational-add.sigmal
```

The resulting function contains two word additions. Try changing `0.016` to `0.008`. The reduced fraction becomes 1/125, so the function adds one.

The prototype exposes the same [checked Euclidean algorithm](#computing-a-bound-before-code-generation) as `.std.core.gcd : Nat -> Nat -> Nat`. Its name stays outside the thirteen-field prelude. On two closed naturals the compiler can compute this function [directly on the digits](implementation-gaps.md#k1-a-checkable-core). An alias keeps this behavior. A separately supplied `.gcd` runs its own definition.

### Using a natural larger than a machine word

The [wide natural example](../examples/wide-naturals.sigmal) computes 2¹²⁸ by taking the successor of 2¹²⁸ − 1. It uses that value as a universe level and as a field key.

```sigmal
{{#include ../examples/wide-naturals.sigmal}}
```

```sh
target/release/sigmalc ir answer 0 < book/src/examples/wide-naturals.sigmal
```

The outer projection spells 2¹²⁸ in decimal. The inner one uses the denominator of 5 × 10⁻⁴⁰ in lowest terms, which is 2 × 10³⁹. Both keys resolve during checking. The exported function returns the single word `42`. Changing `5e-40` to `5e-41` leaves the inner projection looking for a field that no longer exists.

The checker stores small naturals inline and shares the bytes of larger values. It charges work on large numbers against the checking step budget. A single match can inspect the predecessor of 2¹²⁸. A structural recursion that visits every predecessor exceeds the default budget. The same representation holds the payload of either `Int` constructor and the components of a reduced `Rat`. Machine integers keep their declared range. For example, `n : .machine.U32 = 1e39;` fails the range check.

For a closed natural, Rust’s `Checked::nat_le_bytes()` returns its shortest unsigned little-endian encoding. Zero gives `Some(vec![])`. A result of another type gives `None`. The convenience method `as_nat()` returns `Some(n)` only for naturals that fit in a `u128`.

C callers can request the same bytes with `SIGMAL_NAT_BYTES` through `sigmal_compile`, `sigmal_build`, or `sigmal_build_into`. The request checks the compile unit's final expression, even when the unit binds names before it. It ignores the export name, arity, and target, and needs no LLVM backend. The success callback runs once even for zero, whose output is a null pointer with length zero; an owned artifact has the same empty view. A checked result that is not a closed `Nat` returns `SIGMAL_REJECTED` with a diagnostic. Ordinary source errors retain their usual diagnostics. The separate [buffered export](#passing-an-arbitrary-runtime-nat) also uses this byte encoding for a runtime argument and result.

### Checking a wide offset by recursion

Suppose the first entry of a table starts at byte *b* and each entry occupies three bytes. Entry *n*, counting from zero, starts at *b + 3n*. The [claim](../examples/wide-offset-claim.sigmal) asks for a function and a proof of one calculation. With *b* = 2¹²⁸ − 1 and *n* = 2¹²⁸ + 1, the offset is 2¹³⁰ + 2. These are mathematical offsets. Using one as a machine address would require a separate range check.

```sigmal
{{#include ../examples/wide-offset-claim.sigmal}}
```

The [producer](../examples/wide-offset-proof.sigmal) defines the calculation by structural recursion. Its proof by reflexivity gives the expected offset in decimal.

```sigmal
{{#include ../examples/wide-offset-proof.sigmal}}
```

```sh
cli=target/release/sigmalc
ex=book/src/examples
"$cli" prove --unit "claim=$ex/wide-offset-claim.sigmal" \
    < "$ex/wide-offset-proof.sigmal" > offset.cbor
"$cli" replay "$ex/wide-offset-claim.sigmal" < offset.cbor
```

The package contains the function. The reader checks its two arms and applies it to the numbers in the claim. Removing one successor from the packaged step leaves a well-typed function, but its result no longer matches the proof. Replacing the recursive answer with the predecessor also fails.

The evaluator recognizes a fixed increment in the checked term. For arithmetic on the digits, both the subject and the zero arm must be standard `Nat` numerals. After the two binders for the predecessor and the recursive answer, the step must apply a positive number *d* of standard successors directly to that answer. At zero the result is *b*. If the answer at *k* is *b + dk*, the next step gives *b + dk + d*. The checker can therefore compute *b + dn* on the stored digits and charge for those digits. This covers ordinary addition at *d* = 1 and doubling at *b* = 0 and *d* = 2.

The name of the function plays no role. With an unknown subject, the recursor still waits for a constructor. For example, the [proof of left identity](#checking-a-proof-by-induction) still needs induction. An [accumulator passed to the recursive call](#binding-constructor-fields-together) takes a different sequence of steps and can exhaust the budget.

### Advancing one page from any starting offset

Take a page of 4,096 bytes. Starting at any natural number `start`, advancing by a page gives the same offset as advancing twice by half a page. The [proof](../examples/page-advance-proof.sigmal) leaves `start` as a parameter.

```sigmal
{{#include ../examples/page-advance-proof.sigmal}}
```

Each side reduces to 4,096 applications of `Nat.S` to the same variable. That lets `Eq.Refl` establish the equality without induction on `start`. The evaluator builds those successors directly. A later match can inspect each one. The step ignores the predecessor of the count, so the evaluator can skip allocating those predecessors. The number of successors must still fit the step and term budgets.

The [consumer](../examples/page-advance-claim.sigmal) supplies the equation without the proof. To check it across two fresh [QEMU boots](#checking-a-proof-across-boots), run the following commands after building the small kernel.

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove < "$ex/page-advance-proof.sigmal" |
    sh compiler/run-guest.sh replay "$ex/page-advance-claim.sigmal"
```

The 280-byte package uses [ordinary recursion on a count](checked-interfaces.md#a-numeral-in-a-package) to encode the successors. The reader checks the arms and reconstructs the result at the original variable. Change `4096` to `4095` in a copy of the claim and replay fails. The equation concerns mathematical offsets. It makes no assumption about a target’s page size or mapped addresses.

## Rounding a literal to a floating-point format

Give a numeral an expected type to choose its format. For example, `x : .machine.Float64 = 0.1;` rounds one tenth to binary64. Written alone, `0.1` still gives the exact rational 1/10. The prototype supplies `Float32` and `Float64` in `.machine`. Neither name comes from `.std.core.prelude`.

The [example](../examples/float-literals.sigmal) checks two decimal spellings that differ only in the last digit. The first is exactly halfway between 1 and the next binary32 value. The second rounds up. Rounding to binary64 first would lose the difference.

```sigmal
{{#include ../examples/float-literals.sigmal}}
```

```sh
target/release/sigmalc ir absBits 1 < book/src/examples/float-literals.sigmal
```

The proofs disappear during checking. The exported function takes and returns a `U32`. Its body clears the sign bit with one integer `and`. For instance, `0xff80_1234` becomes `0x7f80_1234`, preserving the NaN payload. The prototype’s `toBits` and `fromBits` expose the two views of a binary32 value. The checker compares the [format and every bit](core/kernel-literals.md#floating-point-conversion), so positive and negative zero remain distinct.

Rust callers can read a closed result with `Checked::as_f32_bits()` or `Checked::as_f64_bits()`. Each returns `None` for a different type. At binary64, `3e-324` gives `Some(1)`, the smallest positive subnormal, and `1e-324` gives `Some(0)`. A literal that rounds to infinity, such as `1e309`, fails at its source span. The [rounding tests](core/decimal-rounding.md#rounding-at-the-limits-of-a-format) cover both formats.

### Adding binary32 values in Sigmal

The [binary32 dictionary](../examples/binary32-add.sigmal) adds 1 and 2⁻²⁴ to get `1`, even if the caller has set the processor to round upward. The exact sum lies halfway between `1` and its successor. The [dictionary rounds ties to even](core/numbers.md#a-pure-addition-dictionary-for-binary32), and `1` has the even significand. It computes the result with integer operations, leaving the caller’s floating-point settings and flags intact.

The unit returns a value of [`Add 0 Float32`](../examples/add-dictionary.sigmal). A caller can bind `+ = .binary32.add;` or register the value as a [local default](#selecting-a-local-addition-function). Here `Add` and `binary32` are resolver keys supplied by the caller. The [entry function](../examples/binary32-add-bits.sigmal) takes and returns words so that the caller can inspect every bit, including the sign of zero and the NaN payload.

```sigmal
{{#include ../examples/binary32-add-bits.sigmal}}
```

```sh
examples=book/src/examples
target/release/sigmalc ir add_binary32 2 \
    --unit Add="$examples/add-dictionary.sigmal" \
    --unit binary32="$examples/binary32-add.sigmal" \
    < "$examples/binary32-add-bits.sigmal"
```

The checker reduces six closed calls to verify the [table of results](core/numbers.md#a-pure-addition-dictionary-for-binary32). Only the two word arguments remain in the generated function. No kernel rule for addition is needed.

For finite inputs, the function orders the operands by magnitude. It reserves three low bits, shifts the smaller significand into alignment and sets the low bit if the shift discards any ones. This sticky bit distinguishes a midpoint from a value just beyond it.

The function adds the magnitudes when the signs agree and subtracts them when they differ. A carry needs one more right shift, again preserving a sticky bit. Subtraction may need a left shift. If alignment lost any bits, the exponents differed by at least four, so the smaller magnitude was less than one eighth of the larger. At most one left shift is then needed. When cancellation requires a longer shift, the alignment was exact.

After normalization the three low bits encode a midpoint as `100`. Adding `3` before dropping them rounds down at that midpoint. Adding `4` rounds up. The function uses `3` plus the low bit of the retained significand, so a tie always leaves an even result. At the smallest normal exponent it stops shifting left, which lets a subnormal result keep its exact magnitude.

The [Rust reference](../examples/check-binary32-add.rs) aligns signed significands in a wider integer when both can affect the rounded result. The [kernel](#booting-a-rust-kernel-in-qemu) runs it against the native function. The host checks both linked images with the same reference, including every pair of exponent fields and all four sign combinations. For each exponent pair the test samples the significands. It also checks specific boundary cases in both argument orders. The [handwritten LLVM example](llvm-lowering.md#adding-binary32-with-a-specified-nan-result) shows which assumptions an implementation using `fadd` would need.

### Multiplying complex binary32 values

Multiply `(1 + 2⁻²³) + i` by `(1 − 2⁻²³) + i`. The exact product of the two real inputs is 1 − 2⁻⁴⁶. It rounds to 1 before the subtraction, so the real result is positive zero. Fusing that subtraction with the first multiplication would give −2⁻⁴⁶. The imaginary result is 2.

The [source unit](../examples/complex-float32.sigmal) passes [software addition](#adding-binary32-values-in-sigmal), subtraction and [software multiplication](core/numbers.md#multiplying-binary32-values-in-sigmal) to the same [generic function](#compiling-a-complex-product) used for integers. Subtraction flips the second sign bit and calls the addition dictionary. The two exports accept binary32 bit patterns. `product_bits` returns the real bits in the low word and the imaginary bits in the high word.

```sigmal
{{#include ../examples/complex-float32.sigmal}}
```

Run these commands together after [building the small kernel](#booting-the-compiler-without-a-c-runtime). The first boot checks the [rounding proofs](../examples/binary32-product-proof.sigmal). The second emits LLVM IR for both exports. All the arithmetic uses integer instructions.

```sh
ex=book/src/examples
set -- --unit "Add=$ex/add-dictionary.sigmal" --unit "complexArithmetic=$ex/complex-arithmetic.sigmal" \
    --unit "binary32=$ex/binary32-add.sigmal" --unit "times=$ex/binary32-multiply.sigmal"
src=$ex/complex-float32.sigmal
sh compiler/run-guest.sh check "$@" --unit "products=$src" < "$ex/binary32-product-proof.sigmal"
set -- --export mul_binary32=2 --export 'product_bits=U32,U32,U32,U32->U64' "$@"
sh compiler/run-guest.sh ir "$@" < "$src" > products.ll
```

With the [LLVM and LLD kernel](#booting-a-rust-kernel-in-qemu), keep the same arguments and compile to Wasm. The packed answer is `0x4000000000000000`, or `4611686018427387904` in decimal.

```sh
sh compiler/run-guest.sh wasm32 "$@" < "$src" > products.wasm
wasm-interp products.wasm -r product_bits -a i32:0x3f800001 -a i32:0x3f800000 \
    -a i32:0x3f7ffffe -a i32:0x3f800000
```

The [Rust caller](../examples/check-binary32-products.rs) checks the x86-64 and Wasm results against separate `f32` operations. It samples both significands at every pair of exponent fields and tries all four sign combinations. It also checks midpoints near zero, overflow, infinities, NaNs and 4,096 sampled complex inputs. Both backends must give the same result bits as the caller after applying the example’s NaN policy. The native test also multiplies every positive subnormal by six factors, including ½, the next representable number above ½ and both neighbors of 1.

A caller that already has two `Float32` arguments can use the [multiplier](../examples/binary32-multiply.sigmal) directly. It needs no extra compile units. This call returns −10.5.

```sh
sh compiler/run-guest.sh wasm32 multiply 'Float32,Float32->Float32' \
    < book/src/examples/binary32-multiply.sigmal > multiply.wasm
wasm-interp multiply.wasm -r multiply -a f32:1.5 -a f32:-7
```

### Passing a floating-point value across a call

Suppose a caller has an optional sensor reading encoded as a 64-bit word. When the reading is present, [`sampleOr`](../examples/sample-or.sigmal) interprets all 64 bits as a binary64 value. When the flag is zero, it returns the caller’s fallback unchanged. This keeps negative zero and individual NaN payloads intact on either path.

```sigmal
{{#include ../examples/sample-or.sigmal}}
```

The C declaration is `double sampleOr(uint32_t present, uint64_t bits, double fallback)`. Give the compiler the corresponding signature in place of the usual argument count. Quote it so the shell passes the arrow through.

```sh
target/release/sigmalc ir sampleOr 'U32,U64,Float64->Float64' \
    < book/src/examples/sample-or.sigmal
```

The compiler checks all three parameters and the result against the source. Changing the second parameter in the command to `Float64` fails even though the width stays the same. With the [LLVM build](#building-the-embedded-backends), use the same signature for `x86_64`, `wasm32`, `x86_64-object` or `wasm32-object`. For example, try the fallback on Wasm.

```sh
target/release/sigmalc wasm32 sampleOr 'U32,U64,Float64->Float64' \
    < book/src/examples/sample-or.sigmal > sample.wasm
wasm-interp sample.wasm -r sampleOr -a i32:0 -a i64:1 -a f64:0.25
```

The result is 0.25. Change the first argument to `i32:1` and the second to `i64:4607182418800017408` to get 1.0. That integer encodes the bits of 1.0 in binary64.

| Signature name | C type on x86-64 System V | Wasm type | C request tag |
| --- | --- | --- | --- |
| [`Bool`](#passing-a-boolean-or-checking-a-word) | `_Bool` | `i32` containing 0 or 1 | `SIGMAL_BOOL` |
| [`U8`](#passing-bytes-across-a-call) | `uint8_t` | `i32` with zero extension | `SIGMAL_U8` |
| [`U16`](#adding-a-network-byte-pair-to-a-checksum) | `uint16_t` | `i32` with zero extension | `SIGMAL_U16` |
| `U32` | `uint32_t` | `i32` | `SIGMAL_U32` |
| `U64` | `uint64_t` | `i64` | `SIGMAL_U64` |
| [`I8`](#adding-signed-bytes) | `int8_t` | `i32` with sign extension | `SIGMAL_I8` |
| `I16` | `int16_t` | `i32` with sign extension | `SIGMAL_I16` |
| `I32` | `int32_t` | `i32` | `SIGMAL_I32` |
| `I64` | `int64_t` | `i64` | `SIGMAL_I64` |
| `Float32` | `float` | `f32` | `SIGMAL_FLOAT32` |
| `Float64` | `double` | `f64` | `SIGMAL_FLOAT64` |
| [`Unit`](#calling-a-writer-that-returns-void) (result only) | `void` | no result | `SIGMAL_UNIT` |

List up to 64 input types separated by commas, then `->` and one result type. Omit spaces. A signature such as `'->Float64'` takes no arguments. A numeric arity still selects `U32` in every position. A signature can describe a pure export or the scalar part of an entry with [operation bindings](#calling-c-with-different-scalar-types). [Byte folds](#folding-a-borrowed-byte-slice) use a separate interface.

In Rust, given the checked unit `unit`, the following binding requests the same LLVM IR as the first command.

```rust
use sigmal::{Export, Scalar::*};

let entry = Export::new("sampleOr", 3)
    .with_scalars(&[U32, U64, Float64], Float64)?;
let ir = entry.llvm_ir(&unit)?;
```

In C, set `request.arity` to 3. Supply one byte per argument in declaration order and a final byte for the result. Use the same [resolver](#reading-source-on-demand) and [delivery rules](#keeping-or-borrowing-an-artifact) as for `sigmal_build_into`.

```c
const uint8_t tags[] = { SIGMAL_U32, SIGMAL_U64, SIGMAL_FLOAT64, SIGMAL_FLOAT64 };
sigmal_status status = sigmal_build_scalars_into(
    &request, NULL, (sigmal_bytes){ tags, sizeof tags }, delivery);
```

The `.machine` record also provides `toBits64 : Float64 -> U64` and `fromBits64 : U64 -> Float64`. Their binary32 counterparts are `toBits` and `fromBits`. The [C client](../examples/scalar-client.c) calls all four through separately compiled Sigmal exports on both targets. It checks the input and output directions independently. The prototype supports literal rounding, selection and bit-preserving calls. The [binary32 addition dictionary](#adding-binary32-values-in-sigmal) implements arithmetic with integer operations. The machine interface has no floating-point arithmetic primitives.

### Passing full-width C records by value

The Rust API can export a pure Sigmal function with flat C records on x86-64 System V. The full-width form accepts `U64`, `I64`, and `Float64` members, each occupying eight bytes with eight-byte alignment. Scalar parameters and results outside a record accept the ordinary scalar export types; `Unit` is valid only as a result. Narrow scalars use the same sign or zero extension as ordinary scalar exports. The caller gives the C field order explicitly; Sigmal checks the exact field keys and types without depending on their source order. It accepts one or two full-width fields in registers when all required registers remain. Otherwise it passes the complete record on the stack. Results larger than two fields use caller-provided storage. A nominal struct can supply a record parameter or result when its public payload matches the C record exactly. Wasm follows its own record ABI; Windows records are not yet supported.

A record export is rejected when the checked unit graph carries ownership contracts or proof packages. This boundary has no ownership grant for constructing a record from caller data or returning one to the caller, and a proof package can omit a contract. A saved interface checked against source remains usable. This restriction can also reject a record unrelated to the contract; the caller still chooses a valid foreign representation for any accepted record.

The [source function](../examples/c-abi-bump.sigmal) takes a record and returns one. Its value field comes from `bias`, and its count increases by one.

```sigmal
{{#include ../examples/c-abi-bump.sigmal}}
```

With `unit` checked from that source, the Rust embedding requests the C declaration `struct Sample bump(struct Sample, double)`, where `Sample` has a `double value` followed by a `uint64_t count`. Build `sigmal` with `llvm-x86` or `llvm` to call `object`.

```rust
use sigmal::{CAbiType as C, Export, Scalar::{Float64, U64}};

let fields = [("value", Float64), ("count", U64)];
let entry = Export::new("bump", 2).with_c_abi(
    &[C::Record(&fields), C::Scalar(Float64)], C::Record(&fields))?;
let object = entry.object(&unit)?;
```

The C embedding may choose a different field order. Give `sigmal_build_c_records_into` one descriptor per argument and one for the result; the returned artifact stays in memory until the caller chooses to save or link it. This example uses `struct Sample { uint64_t count; double value; }`.

```c
sigmal_c_field fields[] = {
    {B("count"), SIGMAL_U64}, {B("value"), SIGMAL_FLOAT64}
};
sigmal_c_type types[] = {
    {SIGMAL_C_RECORD, 0, fields, 2},
    {SIGMAL_C_SCALAR, SIGMAL_FLOAT64, NULL, 0},
    {SIGMAL_C_RECORD, 0, fields, 2}
};
request.operation = SIGMAL_OBJECT;
request.target = SIGMAL_X86_64;
request.arity = 2;
sigmal_status status = sigmal_build_c_records_into(&request, NULL, types, 3, delivery);
```

Here `B` constructs a `sigmal_bytes` view of a string literal, as in the [C test](../../../compiler/c-api/test.c). This record uses `U64` and `Float64`; `I64` is also supported. Scalar entries outside records accept the ordinary scalar tags, with `Unit` only as a result. The [C embedding caller](../examples/c-api-record-caller.c) links the object returned by this call and checks its result.

`object` returns ELF object bytes in memory. The embedding can pass them to the [in-memory linker](#linking-a-separately-compiled-function) or store them through its own provider. The [C caller](../examples/source-record-caller.c) checks this return, a three-field result, two-register results, and a call in which a two-field argument moves wholly to the stack so a following scalar still gets the last integer register. The Rust test links and runs that caller on x86-64 Linux. The C ABI rule is [specified separately](ffi-layout.md#passing-records-by-value-on-x86-64-system-v).

For wasm32, call `entry.llvm_ir_for(&unit, Target::Wasm32)` or, with the `llvm-wasm` feature, `entry.object_for(&unit, Target::Wasm32)`. The C embedding uses the same `sigmal_c_type` table with `request.target = SIGMAL_WASM32`. The IR test checks a direct one-field record, indirect two- and three-field records, and a mixed floating-point argument. The C API test checks the two-field signature and, with the LLVM and Wasm tools, links the object with a C caller that checks both returned fields. The [wasm32 C ABI rule](ffi-layout.md#passing-records-by-value-on-wasm32) gives the external shape; the x86-64 methods above keep their existing signatures.

The same result binding accepts a nominal struct with that record payload. This [source unit](../examples/c-abi-nominal-result.sigmal) returns `Box`, whose brand is checked before the payload is projected into C field order.

```sigmal
{{#include ../examples/c-abi-nominal-result.sigmal}}
```

Bind `branded` with one `U64` argument and a one-field C record result `[("value", U64)]`. The [Rust test](../../../compiler/tests/c_abi_records.rs) checks the generated IR and rejects a result field declared as `I64` or an extra payload field. The C caller checks the returned value. A result with a different brand remains a different Sigmal type; the C declaration only selects its checked payload representation.

A C caller can also pass that record to a pure function taking `Box`. The adapter checks the payload row, constructs the public `Wrap` value, and then calls the checked Sigmal function. The [one-field source](../examples/c-abi-nominal-argument.sigmal) and [reversed two-field source](../examples/c-abi-nominal-pair-argument.sigmal) are checked by the Rust test. The C caller checks both, including a C field order different from the Sigmal declaration. The C embedding test checks a two-field nominal round trip and rejects mismatched parameter and result descriptors separately. A mismatched scalar type or an extra payload field is rejected.

#### Passing two 32-bit fields

A record can also contain exactly two `U32` or `I32` fields, including one of each. On x86-64 System V, the pair occupies one `i64` argument or result slot; on wasm32, it uses `byval` and `sret` pointers with alignment four. A third narrow field and mixed narrow and full-width fields remain unsupported. The [Sigmal export](../examples/c-word-pair-swap.sigmal) subtracts the first field from the second before exchanging them. The [import example](../examples/c-word-pair-call.sigmal) sends a pair to C and subtracts both returned fields. Their [C caller](../examples/c-word-pair-caller.c) checks both directions on x86-64 and wasm32. The Rust API uses `CAbiType::Record(&[("code", U32), ("len", U32)])`; the C API uses two `sigmal_c_field` entries with `SIGMAL_U32`.

#### Passing one 32-bit field

A single `U32`, `I32`, or `Float32` record field crosses the x86-64 System V or wasm32 C boundary as that scalar. The C adapter still checks the field key and type. A `Float32` field uses an XMM argument register on x86-64 when one remains, even after all six integer argument registers are occupied. After all XMM registers are used, the complete float record goes on the stack; `U32` and `I32` records do so after all six integer registers are used. The [first export](../examples/c-one-float-after-words.sigmal) checks separation between integer and XMM registers. The [stack export](../examples/c-one-float-stack.sigmal) checks a float record after eight float arguments and before a trailing scalar. The [import example](../examples/c-one-float-call.sigmal) sends and receives a one-field float record. Their [C caller](../examples/c-word-pair-caller.c) runs all three on x86-64 and wasm32. One-field byte, halfword, and Boolean records remain unsupported.

#### Returning a checked result to C

An explicit adapter can turn a nominal `Result` into a record for a C boundary. The [checked byte conversion](../examples/checked-byte-c-record.sigmal) returns `status = 0` and the byte value on success, `status = 1` below range, or `status = 2` above range. Both error cases initialize `value` to zero.

```sigmal
{{#include ../examples/checked-byte-c-record.sigmal}}
```

Bind the result as `[ ("status", U64), ("value", U64) ]` with one `I64` argument. On x86-64 System V, the two members return in integer registers. The [C caller](../examples/checked-byte-c-record.c) checks every byte and both signed endpoints. The Rust test also checks that the source selects the expected result for success and both errors, and rejects a C descriptor with the wrong field key. The encoding is explicit in Sigmal; no new enum layout or trusted conversion rule is needed.

### Calling a C function that returns a record

A checked function that calls C with a record parameter or receives a record result is rejected when its unit graph carries ownership contracts or proof packages. The call binding has no ownership grant for a record crossing that boundary. Scalar-only calls remain available, and a saved interface checked against source does not count as proof-package evidence.

An operation binding can receive a flat C record on x86-64 System V or wasm32. The Sigmal source describes the request and gives the complete record to its continuation. This [example](../examples/c-record-call.sigmal) reads both fields of a result with one integer and one floating-point member.

```sigmal
{{#include ../examples/c-record-call.sigmal}}
```

The Rust embedding binds the operation key to a C symbol with the same name. The result fields use the C declaration order; the checker requires the exact Sigmal keys and types.

```rust
use sigmal::{CAbiType, Export, Scalar::{Float64, U64}, Target};

let fields = [("left", U64), ("right", Float64)];
let entry = Export::new("runPair", 1)
    .with_scalars(&[U64], U64)?
    .with_record_call("makePair", &[CAbiType::Scalar(U64)], &fields)?;
let object = entry.object(&unit, Target::X86_64)?;
```

The target calls `makePair` once and supplies its result as a structural Sigmal record. A nominal type can be introduced explicitly with its public `Wrap` constructor. The [nominal adapter](../examples/c-record-call-nominal-adapter.sigmal) receives the same C payload, constructs `Pair.Wrap row`, and passes the resulting `Pair` to a function requiring its brand. The compiler checks the record fields and rejects an operation signature that claims to return `Pair` directly. A [three-field version](../examples/c-record-call-wide.sigmal) uses the C hidden result pointer. The [C caller](../examples/c-record-call-caller.c) counts calls and checks both results. The same test supplies a C object to the embedded linker, then runs a client against the resulting shared library.

Select `Target::Wasm32` in `object` or `llvm_ir_for` for the [wasm32 C ABI](ffi-layout.md#passing-records-by-value-on-wasm32). A record with one supported field travels as that scalar. A record with two or more fields uses an indirect argument or hidden result pointer, regardless of earlier scalar arguments. The [Rust IR test](../../../compiler/tests/c_record_calls.rs) checks these cases and keeps the targetless `llvm_ir` spelling equivalent to x86-64 System V.

#### Passing a record argument

An imported C function can also take a flat record. Pass `CAbiType::Record(&fields)` in the argument list. The [register example](../examples/c-record-argument.sigmal) sends an integer and a nonzero floating-point field; the [stack example](../examples/c-record-argument-stack.sigmal) sends two integer fields after five scalar arguments. On x86-64, the latter record cannot fit in the one remaining integer register, so the following scalar receives that register. A [third call](../examples/c-record-argument-sret.sigmal) returns three fields through a hidden result pointer, leaving five argument registers before its record parameter. The [C caller](../examples/c-record-argument-caller.c) checks all three calls. Other record layouts and target ABIs still need adapters. With the embedded LLVM and LLD build available, run `cargo test --offline -p sigmal --features llvm-x86 --test c_record_calls`. The source and IR checks run without that feature.

The C embedding uses the same `sigmal_c_type` descriptors for a record import. Give a `sigmal_typed_binding` the kind `SIGMAL_RECORD_CALL`, an empty scalar signature, and its parameter types followed by one record result type. Set `request.target` to `SIGMAL_X86_64` or `SIGMAL_WASM32` for IR or objects. An x86-64 executable with caller-supplied startup can use `SIGMAL_X86_64_EXE` when linking. The same binding works inside `sigmal_bound_field_export`.

```c
sigmal_c_field members[] = {
    {B("left"), SIGMAL_U64}, {B("right"), SIGMAL_FLOAT64}
};
sigmal_c_type types[] = {
    {SIGMAL_C_RECORD, 0, members, 2},
    {SIGMAL_C_RECORD, 0, members, 2}
};
sigmal_typed_binding operation = {
    B("swapPair"), SIGMAL_RECORD_CALL, {0}, types, 2
};
```

This describes the [register example](../examples/c-record-argument.sigmal): `swapPair` receives and returns the same C record. The [C API test](../../../compiler/c-api/test.c) builds both a direct export and a selected field from an export record with this descriptor. With the LLVM and Wasm tools, the [Wasm C caller](../examples/c-record-call-wasm-caller.c) calls the generated function and checks the returned fields and call count. For ordinary scalar calls, callbacks, memory operations, and repeats, set `types` to null and `type_count` to zero.

On Linux x86-64, the C API test also links an executable from the same Sigmal source, a [freestanding C import](../examples/c-record-call-exe-import.c) and a [caller-supplied startup](../examples/linux-entry.S). The process exits with status 67 after the record's integer and floating-point fields cross the call and return boundaries.

Two exports may call the same C symbol with different Sigmal field keys when their ordered scalar layouts agree. Each operation still checks its exact record keys against its own source. The compiler emits one C declaration for the shared physical signature.

### Passing a Boolean or checking a word

Suppose a device sends the value 256 in a flag register. A C caller that converts it to `_Bool` sends true. A caller that keeps only the low byte sends zero. To detect the invalid code, pass the whole word to [`decode_word`](../examples/flag-bindings.sigmal).

```sh
sh compiler/run-guest.sh wasm32 --export 'from_bool=Bool->U32' \
    --export 'decode_byte=U8->U32' --export decode_word=1 --export 'invert=Bool->Bool' \
    < book/src/examples/flag-bindings.sigmal > flags.wasm
wasm-interp flags.wasm -r decode_word -a i32:256
wasm-interp flags.wasm -r invert -a i32:0
```

The [LLVM kernel](#booting-a-rust-kernel-in-qemu) builds four functions in one module. The first call returns 2, the error code for any word other than 0 or 1. The second returns 1. To see the IR in the [16 MiB kernel](#booting-the-compiler-without-a-c-runtime), replace `wasm32` with `ir` and omit the output redirection. The hosted CLI accepts the same export list.

A `Bool` slot expects the standard `.std.core.Bool` or an alias. A separately defined `#{ False; True; }` needs an explicit conversion. Use `Scalar::Bool` in Rust and `SIGMAL_BOOL` in C. The [same calling convention](ffi.md#passing-a-boolean-or-decoding-a-numeric-flag) applies to linked functions and callbacks.

## Folding a vector of runtime arguments

The [two-word example](../examples/fold-digits.sigmal) builds a vector of length two and combines its entries from left to right. It imports the [left fold](../examples/fold-left.sigmal) and the [vector family](../examples/vector-family.sigmal) as separate compile units.

```sigmal
{{#include ../examples/fold-digits.sigmal}}
```

```sh
target/release/sigmalc ir append 2 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit left=book/src/examples/fold-left.sigmal \
    < book/src/examples/fold-digits.sigmal
```

For inputs `4` and `2`, the accumulator starts at `0`, becomes `4` and ends at `42`. The length and both constructors are known at compile time. That lets the compiler unfold both steps, leaving word arithmetic on the two arguments. The exported function accepts any two unsigned words and wraps modulo 2³².

Inside the [fold](core/type-system.md#a-recursive-call-with-a-changing-accumulator), `Cons _ x tail` leaves the tail length unnamed. The checker infers it from the type of `tail` in `foldFrom _ _ step _ tail (step acc x)`. Passing the original length fails the argument check. Passing the original length and the original vector together fails the termination check.

### Keeping a fixed argument after the length

This [greeting](../examples/vector-greeting.sigmal) writes the three bytes of `b"OK\n"`. The caller supplies the result `next` to return once all the writes succeed. Here that result is `done 42`. A failed write stops the program with status 1.

```sigmal
{{#include ../examples/vector-greeting.sigmal}}
```

The checker reads the length from `Vec U8 n`. In the recursive call, `k` is the length of `tail`. The argument between them stays fixed because `next : R` works at every length. Changing the call to `write k (done 42) tail` fails. The definition must work for any `next`, even though this particular caller always passes `done 42`.

The [16 MiB kernel](#booting-the-compiler-without-a-c-runtime) can check the [same four outcomes](#running-one-program-on-linux-and-qemu) as the version that writes each byte separately. Compare their proof packages from separate boots.

```sh
for name in greeting vector-greeting; do
    sh compiler/run-guest.sh prove --unit "greeting=book/src/examples/$name.sigmal" \
        < book/src/examples/greeting-proof.sigmal > "$name.cbor"
done
cmp greeting.cbor vector-greeting.cbor
```

The [kernel with LLVM and LLD](#booting-a-rust-kernel-in-qemu) also builds both programs as bootable x86-64 images. The test compares the images byte for byte and boots each one to check the output and exit status.

### Reversing a vector onto another vector

Suppose the input contains `2` followed by `4`, and the accumulator already contains `7`. Prepending each input element in turn gives `4, 2, 7`. Each step shortens the input by one and lengthens the accumulator by one.

```sigmal
{{#include ../examples/vector-reverse.sigmal}}
```

The input `xs` determines when recursion stops. The parameters after it, `m` and `acc`, become arguments of the [function returned by the recursor](core/indexed-elimination.md#an-accumulator-with-a-dependent-type). In the `Cons` arm, `revInto A k tail` accepts any new length and a vector of that length. Passing `m` with the longer vector fails the type check. Passing `n xs` in place of `k tail` fails the termination check.

The [proof of element order](../examples/vector-reverse-proof.sigmal) compares the result with a list fold for every element type, input and accumulator. At `Nil`, both sides return the accumulator’s elements. At `Cons`, both prepend `x`. The induction hypothesis applies to the tail with this longer accumulator.

```sh
target/release/sigmalc check \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit revInto=book/src/examples/vector-reverse.sigmal \
    < book/src/examples/vector-reverse-proof.sigmal
```

The [digit example](../examples/reverse-digits.sigmal) stores `y` before `x`, reverses the pair and folds it. Its LLVM IR matches the [direct fold](#folding-a-vector-of-runtime-arguments). Both compute `10 * x + y` modulo 2³².

```sh
target/release/sigmalc ir append 2 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit revInto=book/src/examples/vector-reverse.sigmal \
    --unit left=book/src/examples/fold-left.sigmal \
    < book/src/examples/reverse-digits.sigmal
```

### Proving the order of a reversed fold

Start with input `[2, 4]`, accumulator `[7]` and seed `0`. If each step appends a decimal digit, folding the reversed result `[4, 2, 7]` gives 427. You can get the same answer without constructing that vector. Fold the input from the right to get 42, then fold the accumulator from the left starting at 42.

This [proof](../examples/reverse-fold-proof.sigmal) works for any element type, result type, step and seed. The two folds take the arguments to the step in opposite orders, so `flip` exchanges them. No arithmetic laws are needed.

```sigmal
{{#include ../examples/reverse-fold-proof.sigmal}}
```

The annotation after `^ xs :` gives the claim at an arbitrary length `i` and vector `ys`, keeping the current `m` and `acc` in scope. The recursive answer for `tail` takes a new length and accumulator. In the `Cons` arm, the new accumulator starts with `x`. Its first left-fold step is precisely the last step of the right fold on the original input. This makes the recursive answer a proof of the required equality.

The compiler can also infer the motive from the declared result. Removing the colon and the parenthesized function after `^ xs` gives the same proof bytes. The [independent claim](../examples/reverse-fold-claim.sigmal) uses the same three operations and contains no recursive proof.

```sh
ex=book/src/examples
cli=target/release/sigmalc
set -- --unit "vector=$ex/vector-family.sigmal" --unit "revInto=$ex/vector-reverse.sigmal" \
    --unit "left=$ex/fold-left.sigmal" --unit "right=$ex/fold-right.sigmal"
"$cli" prove "$@" < "$ex/reverse-fold-proof.sigmal" > order.cbor
"$cli" replay "$ex/reverse-fold-claim.sigmal" "$@" < order.cbor
```

Try changing `step b x` to `b` in the claim. The function still has the right type, but it skips every input element. The original proof fails replay. Both [QEMU kernels](#checking-a-proof-across-boots) test this change on a fresh boot.

### Printing the digits without reversing the vector

The [writer](../examples/reverse-print.sigmal) uses the [same proof](#proving-the-order-of-a-reversed-fold) with a function as its accumulator. An accumulator of type `R -> R` describes what to print before continuing with a given `R`. The function `empty` returns its argument unchanged. Appending a digit asks the previous function to run first, then sends the ASCII byte for that digit. A failed write ends the program with status 1.

```sigmal
{{#include ../examples/reverse-print.sigmal}}
```

The type of `_proof` ties the function `write` to the reference implementation that reverses the vector first. The checker verifies the equality while both vectors and their lengths are still arbitrary. Replace `acc prefix` with `acc empty` and the program loses the digits from `xs`. It still produces an `R -> R`, but the proof no longer has the required type. For the two fixed vectors in this example, the compiler emits identical LLVM IR for `write` and `reference`.

Build the [compiler kernel with the x86-64 backend](#booting-a-rust-kernel-in-qemu). Then run these commands from the repository root.

```sh
ex=book/src/examples
sh compiler/run-guest.sh x86_64-exe run 0 --startup qemu-pvh --call-u32 emitByte/1 \
    --unit "vector=$ex/vector-family.sigmal" --unit "revInto=$ex/vector-reverse.sigmal" \
    --unit "left=$ex/fold-left.sigmal" --unit "right=$ex/fold-right.sigmal" \
    --unit "order=$ex/reverse-fold-proof.sigmal" < "$ex/reverse-print.sigmal" > digits.elf
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel digits.elf \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio || status=$?
test "$status" -eq 85
```

The first guest compiles the program and sends the ELF image to the host. A fresh guest boots the image, prints `427` and a newline, and returns 42 through the [startup adapter](#running-one-program-on-linux-and-qemu). The proof covers the order of the requests. The guest test checks the bytes that reach the console.

### Inferring a starting offset

The same `advance` function can tell the checker how far a position has moved. In the last line, the checker must find a starting offset `m` such that `advance 4096 m` equals `4138`.

```sigmal
{{#include ../examples/infer-offset.sigmal}}
```

Run `target/release/sigmalc check < book/src/examples/infer-offset.sigmal`. With `m` still unknown, the checker sees 4,096 successors of `m`. It cancels those successors against the numeral and checks the call with `42`. Changing `4138` to `4095` leaves no natural number that can fill the hole.

The evaluator stores the length and base of an open successor chain along with its immediate predecessor. When a step applies `λ m. Sⁱ m` to `S m` under the same binder, it can extend the existing chain by one node. A different base requires ordinary substitution.

## Binding constructor fields together

The following match needs both fields of `Mk`. The flag tells the checker whether to run `advance n 1`. This function increments its second argument before each recursive call. The [fixed increment shortcut](#checking-a-wide-offset-by-recursion) applies to increments of a recursive answer, so this version visits every predecessor of `n`.

```sigmal
&{ Nat; Bool; } = .std.core.prelude;
advance = \ (n : Nat) (m : Nat) -> Nat = ^ n {
    Zero => m;
    S k => advance k (Nat.S m);
};
Pair = #{ Mk (n : Nat) (b : Bool); };
read = \ (p : Pair) -> Nat = ^ p {
    Mk n b => ^ b { True => 0; False => advance n 1; };
};
read (Pair.Mk 340282366920938463463374607431768211455 Bool.True)
```

The result is `0`. With `Bool.True`, the checker can select the zero branch as soon as it substitutes the two fields. It skips `advance`. Change the flag to `Bool.False` and the recursion on 2¹²⁸ − 1 exceeds the checking step budget. Using `41` and `Bool.False` gives `42`.

The [test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/naturals.rs) covers both a direct match and a match inside a function. The checker still checks the types of both arms. When the flag sits inside another constructor, the inner match can use it before computing the successor. In a recursive match, the arm receives the induction hypotheses along with the fields.

Two matches can share a calculation even when they use different names for their fields. The checker records which values it substituted. Before reusing a result under a different substitution, it checks that every free variable in the calculation still has the same value. The [regression test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/machine.rs) doubles `1` through 23 pairs of matches and gets `8,388,608`.

## Using a later argument to select a branch

The [same calculation with two parameters](../examples/guarded-call.sigmal) works without a pair. The local default supplies `Bool.True` at the call to `choose`. The checker can return zero without running `advance` on 2¹²⁸ − 1.

```sigmal
{{#include ../examples/guarded-call.sigmal}}
```

```sh
target/release/sigmalc ir apply 1 < book/src/examples/guarded-call.sigmal
```

The generated function adds two to its input. In the [16 MiB kernel](#supplying-source-at-boot), run `sh compiler/run-guest.sh ir < book/src/examples/guarded-call.sigmal` to see the same IR.

The checker still checks the arguments from left to right. It substitutes each argument into the remaining parameter types as it goes. For the value of the call, it can substitute several arguments into consecutive lambda bodies together. It uses the same operation as a [constructor arm](#binding-constructor-fields-together). A trailing argument that still refers to a local variable is applied separately so that [shared continuations](#resuming-after-a-nested-decision) can reuse their code.

Try replacing the `_` argument to `choose` with `Bool.False`. The selected branch now needs the full recursion and the checker reports its step limit. Pass `1` for that flag and the checker reports a type error at the argument. Both branches of `choose` must type-check in every case.

## Selecting a branch after partial application

You can supply the flag after binding a partially applied function. In [this example](../examples/partial-call.sigmal), `select 2` fixes the first count. Applying `left` to the large number fixes the second. Only the last line decides which count to compute.

```sigmal
{{#include ../examples/partial-call.sigmal}}
```

After [building the 16 MiB kernel](#booting-the-compiler-without-a-c-runtime), pass the example to QEMU at boot.

```sh
sh compiler/run-guest.sh ir < book/src/examples/partial-call.sigmal
```

With `Bool.True`, the guest compiles a function that adds two to its input. Calling `apply(40)` gives `42`. With `Bool.False`, the checker tries to count to 2¹²⁸ − 1 and hits its step limit.

The checker can postpone an arm of a nonrecursive match on the standard `Bool` when a numeral fills the arm’s only free variable. It still computes any part of the result type needed to check the next argument. If the flag comes from a runtime input, code generation needs both arms. For example, replace the large number with `41` and the last line with `\ (x : U32) -> U32 = either (.machine.eqWord x 0)`. The function returns `2` at zero and `41` elsewhere.

## Recursing through fields and functions

In the [pair tree](core/kernel-inductives.md#recursive-children-inside-nested-fields), both nested records have a field named `child`. The score doubles the contribution from the left. The tests get `7` for a deeper left subtree and `5` for a deeper right subtree, even when the declaration lists the right field first.

A [function returning a record](core/kernel-inductives.md#when-a-function-returns-a-record-of-children) can choose a different pair of children at each argument. For `r = f 3`, the right child has index `Nat.S r.index`. Calling `follow _ r.right` lets the checker infer that index. Supplying `Nat.S (f 0).index` fails because `f` can return different indices at `0` and `3`.

```sh
target/release/sigmalc check < book/src/examples/pair-tree.sigmal
target/release/sigmalc check < book/src/examples/function-children.sigmal
```

The compiler also checks a call on `(g 3).take 4` when `g` returns a record whose `take` field selects a child. Projection and application each follow one step in the constructor’s declared field type. Both arguments reach the recursive result.

### Summing a shared tree

Each `Fork` in [this example](../examples/shared-tree.sigmal) stores the same child twice. At depth 30 the tree has 31 distinct nodes and 2³⁰ paths to a leaf. The sum counts the leaf once per path.

```sigmal
{{#include ../examples/shared-tree.sigmal}}
```

```sh
target/release/sigmalc ir sumTree 1 < book/src/examples/shared-tree.sigmal
```

The generated function has 30 additions. Each addition doubles the previous result. With input `3` it returns `3221225472`. With input `4` it wraps to zero. The [small kernel](#booting-the-compiler-without-a-c-runtime) emits the IR in 16 MiB. The [larger kernel](#booting-a-rust-kernel-in-qemu) links both targets and the host calls each version with both inputs.

During one fold, the evaluator remembers completed answers when it has several children to visit. A second reference to the same stored child can reuse an answer if the family, parameters and indices agree. This includes two projections from a [record of children](core/kernel-inductives.md#recursive-children-inside-nested-fields). A separate fold has its own motive and arms and starts with no saved answers.

Change the `Fork` arm to `Fork l _ => sum l;`. The function now returns its input. The evaluator skips the unused recursive answer for the right field. The checker still checks every arm and rejects a recursive call on the parent, even inside a discarded binding. The [tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/children.rs) also cover a fold that describes a foreign call at every leaf. Sharing the description for two pairs of leaves still produces four calls.

### Following one child of a record

In [this tree](../examples/left-branch.sigmal), a leaf tells `advance` how many times to add one. The left leaf asks for two additions. The right leaf asks for 2⁶⁴. Both fields belong to one record.

```sigmal
{{#include ../examples/left-branch.sigmal}}
```

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/left-branch.sigmal
```

Look for two `add i32` instructions. The host compares the [small QEMU guest’s](#booting-the-compiler-without-a-c-runtime) output with the IR for [adding one twice](../examples/inspected-field.sigmal). The [guest with LLVM and LLD](#booting-a-rust-kernel-in-qemu) produces the same Wasm and ELF bytes for both programs.

Change `p.left` to `p.right`. The program still has the right type, but the requested fold now exceeds the default step budget. A mistake in the type of either field is an error whichever path `run` takes.

The [checked arm](core/kernel-inductives.md#checking-the-path-to-each-child) receives one record of recursive answers. During evaluation the compiler gives each answer a temporary parameter and substitutes the record of parameters into the arm. Projecting `left` leaves no reference to the right parameter, so the evaluator skips that recursive call. If a function produces the children, each parameter takes the arguments along its own path. Reading `(f 3).left` still uses `3`.

The evaluator can reuse this arrangement for later forks. Each fork supplies its own children and indices. If a match has to wait for an unknown child, the original arm stays in the match. Exporting and replaying the proof therefore uses the original record of answers.

### Resuming a match after a reply

A request carries a function that chooses the rest of the batch. A reply of `0` ends the batch. Any positive reply continues with the remaining requests. The counter includes the request that received the reply.

```sigmal
{{#include ../examples/request-batch.sigmal}}
```

```sh
target/release/sigmalc check < book/src/examples/request-batch.sigmal
```

The final expression in the Sigmal example has value `4096`. The `check` command exits successfully without printing the value. Change it to `count 0 (batch 4096)` and the result is `1`. An empty batch gives `0` for either reply.

When the checker first visits `Ask`, it builds a function for the recursive answer. The next constructor depends on the function’s argument, so the match waits. Applying the function to `code` selects a branch of `reply`. The checker saves the pending successor on its work stack and resumes the match on the selected child. It can finish the whole batch without a Rust call frame for each reply.

The [recursion tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/recursion.rs) also build a prefix of 200 requests with an unknown tail. Supplying `Done` later must give the same chain as using `Done` from the start. The checker accepts a proof by reflexivity for those two chains. It rejects the proof if the second chain has one more request.

## Interpreting two requests

The [Free library](effects.md#the-free-construction) represents a computation as a result or a request with a continuation. Here each request offers two answers. The handler `first` chooses the incremented word, and `bind` passes it to the next step.

```sigmal
{{#include ../examples/two-offers.sigmal}}
```

```sh
target/release/sigmalc ir addTwo 1 --unit free=book/src/examples/free.sigmal \
    < book/src/examples/two-offers.sigmal
```

The input word is unknown during compilation. The handler always selects the first field, so the generated function contains two additions. Change `pair.first` to `pair.second` in the handler. The function now contains two subtractions. Starting at `40` gives `42` with the first handler and `38` with the second. Neither handler performs I/O.

## Choosing a result at runtime

The [comparison example](../examples/compare-words.sigmal) takes two unsigned words. It returns `0` when the first is smaller, `1` when the two are equal and `2` when the first is greater.

```sigmal
{{#include ../examples/compare-words.sigmal}}
```

Run `target/release/sigmalc ir compare 2 < book/src/examples/compare-words.sigmal`. Both comparisons return the standard `Bool`. The compiler looks up each arm by constructor key, so reversing the order of `True` and `False` preserves the result. Here it emits an unsigned comparison, an equality test and two LLVM `select` instructions. Both alternatives contain only total, pure operations that can run on every input.

## Checking nominal structs and enums

Run `target/release/sigmalc check < book/src/examples/standard-identities.sigmal` to check this unit.

```sigmal
{{#include ../examples/standard-identities.sigmal}}
```

The type annotation on `short` selects the same constructor as `Id.Wrap`. Both `projected` and `matched` evaluate to 7. Try replacing `read explicit` with `read (&{ value = 7; })`. The parameter of `read` supplies the expected type `Id`, so this also checks. If you bind `r = &{ value = 7; };` first, `r` has a structural type. Pass it as `read (Id.Wrap r)`.

Each `&@{}` or `#@{}` introduces its own identity. Two units can also share one by importing a key or using the same text key. The [hand-written wrapper](core/kernel-inductives.md#the-same-wrapper-from-another-compile-unit) shows why the family declaration and the payload still have to agree.

A selective binding such as `&{ value = a; value = b; } = short;` gives both names the value 7. Repeating a destination name is an error. The prototype checks the pure projections. The [ownership rules](owned-fields.md#selecting-the-same-field-twice) will also distinguish copying a number from moving the same handle twice.

An enum keeps its declared parameters even when its constructors store no data. For example, `F = \ (A : $ { 0 }) -> $ { 0 } = #@{} { K; };` gives distinct types `F Nat` and `F Bool`. If the body is instead `{ X = #@{} { K; }; X }`, the inner family `X` has no parameters and uses nothing from `A`. Both calls then return the same type. [Family parameters](core/kernel-inductives.md#inferring-the-parameter-prefix)

### Choosing a nominal identity with a parameter

A driver can use a different packet type for each channel. In this [example](../examples/packet-tag.sigmal), `advance` accepts a packet for any channel and returns a packet for that same channel. A caller that expects a receive packet cannot pass a send packet, even though both carry a single `U32`.

```sigmal
{{#include ../examples/packet-tag.sigmal}}
```

`Packet.Data rx U32` and `(Packet rx).Data U32` construct the same kind of packet. Try replacing `advance rx (make x)` with `advance (TextSym "send") (make x)`. The checker rejects the call because `make` uses `TextSym "receive"`.

The prototype uses the [ordinary nominal expansion](core/kernel-inductives.md#expansion-of-a-nominal-family). Imagine writing the underlying family with parameters `brand : Sym`, `key : Sym` and `A : $ { 0 }`. The type `Packet rx U32` supplies `rx` twice, once for the hidden brand and once for the declared parameter. The two arguments can differ in other examples. For a numeric parameter `n` and identity `@{ NatSym n }`, they are `NatSym n` and `n`.

The compiler can select a constructor before it has all the arguments if the function exposes the family and forwards its parameters unchanged. For example, if `next n` returns `D (Nat.S n)`, apply `next` first and write `(next 0).Pack`. The prototype cannot resolve `next.Pack 0` because the argument to `D` is computed.

A key can depend on [uniform parameters](core/kernel-inductives.md#inferring-the-parameter-prefix). If a constructor changes an index, the checker still requires the same brand for the parent and its recursive children. The prototype reports an unsupported declaration when the normalized key still depends on an index.

```sh
target/release/sigmalc ir apply 1 < book/src/examples/packet-tag.sigmal
```

The result for 40 is 42. Only two wrapping additions remain in the IR. The [small kernel test](#booting-the-compiler-without-a-c-runtime) compares this IR with the output for two direct additions. The [compiler kernel test](#booting-a-rust-kernel-in-qemu) compares the linked Wasm and ELF bytes as well.

## Compiling a complex product

The [generic multiplication function](core/numbers.md#complex-numbers-over-a-component-type) takes its scalar operations as arguments. This client uses wrapping `U32` arithmetic and returns the real part of the product.

```sigmal
{{#include ../examples/complex-real.sigmal}}
```

The arithmetic unit also defines addition on complex numbers. Give its resolver the [type of an addition dictionary](../examples/add-dictionary.sigmal) under the key `Add`.

```sh
target/release/sigmalc ir complexReal 4 \
    --unit Add=book/src/examples/add-dictionary.sigmal \
    --unit complex=book/src/examples/complex-arithmetic.sigmal \
    < book/src/examples/complex-real.sigmal
```

For inputs `7 2 8 7`, the result is `7 × 8 − 2 × 7 = 42`. For `1 2 3 4`, the result wraps to `4294967291`. The emitted function takes four words. Only two multiplications and one subtraction remain after specialization and projection.

### Dividing complex numbers exactly

The [division function](core/numbers.md#exact-division-with-rational-components) computes `1 / (1 + 2i)` as `1/5 − 2i/5`. It uses the same `Complex` declaration as the product above. Two more compile units supply [signed integer arithmetic](../examples/signed-arithmetic.sigmal) and [rational arithmetic](../examples/rational-operations.sigmal).

Run these commands together from the repository root. The first command builds the CLI with the checker and IR generator.

```sh
cargo build --locked --offline --release -p sigmal --features cli
cli=target/release/sigmalc
ex=book/src/examples
set -- --unit "Add=$ex/add-dictionary.sigmal" --unit "complexArithmetic=$ex/complex-arithmetic.sigmal" \
    --unit "integers=$ex/signed-arithmetic.sigmal" --unit "rationalOps=$ex/rational-operations.sigmal" \
    --unit "divide=$ex/complex-division.sigmal"
claim=$ex/complex-division-claim.sigmal
"$cli" prove "$@" --unit "claim=$claim" < "$ex/complex-division-proof.sigmal" > fifths.cbor
"$cli" replay "$claim" < fifths.cbor
"$cli" ir coordinate 2 "$@" < "$ex/complex-coordinate.sigmal"
```

The [source proof](../examples/complex-division-proof.sigmal) multiplies the quotient by the divisor to recover 1. It also checks the two other quotients in the [examples](core/numbers.md#exact-division-with-rational-components), a negative reciprocal and division by zero. In `(-0.4)` the local binding `- = sub 0;` subtracts the exact decimal from zero.

The package carries the first quotient and a proof that it matches the [requested pair](../examples/complex-division-claim.sigmal). Both components have type `Rat`. The [profile slot](checked-interfaces.md#referring-to-a-standard-family) lets the consumer check the fractions without importing the arithmetic units or the local brand of `Complex`. The claim writes the real part as `0.2` and constructs the imaginary part with numerator `Int.NegativeStep 1` and denominator `5`. Replay checks that result. Run `prove` again to check the calculations that produced it. Both [QEMU kernels](#checking-a-proof-across-boots) reject a request for the opposite imaginary sign.

After [building the small kernel](#booting-the-compiler-without-a-c-runtime), keep the same shell variables and unit arguments to check the proof in QEMU. A second boot can verify it with just the claim and the package.

```sh
sh compiler/run-guest.sh prove "$@" --unit "claim=$claim" < "$ex/complex-division-proof.sigmal" > guest.cbor
cmp fifths.cbor guest.cbor
sh compiler/run-guest.sh replay "$claim" < guest.cbor
```

### Using an exact quotient in machine code

The [coordinate function](../examples/complex-coordinate.sigmal) computes the real part of `(5a + 5bi) / (1 + 2i)` for two machine words. The input words can arrive at runtime. The divisor is known during checking.

```sigmal
{{#include ../examples/complex-coordinate.sigmal}}
```

The type of `payload` depends on the result of division. It returns a complex value on success and `unit` on error. The annotation `v : C` therefore rules out a zero divisor. Each call to `coefficient` also needs a proof that scaling by five left a denominator of one. Replacing the first `mul 5` with `mul 4` leaves 4/5 and fails at `Eq.Refl 1`.

The IR uses the coefficients 1 and −2. Subtracting the second product gives `a + 2b` modulo 2³². For `40` and `1` the result is `42`. No division runs on the target. The [backend tests](#choosing-an-output-target) call the function from C on x86-64 and from a Wasm interpreter.

With the [kernel that embeds LLVM and LLD](#booting-a-rust-kernel-in-qemu), compile the function inside QEMU and run its Wasm output on the host. Use the same five unit arguments as above.

```sh
sh compiler/run-guest.sh wasm32 coordinate 2 "$@" < "$ex/complex-coordinate.sigmal" > coordinate.wasm
wasm-interp coordinate.wasm -r coordinate -a i32:40 -a i32:1
```

## Checking string and symbol values

The checker compares decoded values. For example, the two spellings of the same text below produce the same symbol, so reflexivity checks.

```sh
target/release/sigmalc check <<'EOF'
&{ Sym; TextSym; } = .std.core.prelude;
Same = \ (x : Sym) (y : Sym) -> $ { 0 } = #{ Refl : Same x x; };
key = TextSym "é";
proof : Same key (TextSym "\u{e9}") = Same.Refl key;
proof
EOF
```

Replace `\u{e9}` with `e\u{301}` and the proof fails. Those two scalars differ from the single scalar in `key`. The compiler also keeps the symbol constructors distinct. For example, `TextSym "A"`, `NatSym 65` and `BytesSym b"A"` give three keys. [Symbol identity](core/symbols.md#text-derived-symbol-identity)

The compiler checks the [symbol definitions](core/symbols.md#how-the-rust-compiler-builds-symbols) from embedded Sigmal source. In the [proof example](../examples/symbol-proof.sigmal), `NatSym n` and `TextSym s` have different constructor tags even while `n` and `s` are unknown. An empty match on their assumed equality checks. Replace `TextSym s` with `NatSym 0` and the checker requires a `Refl` arm because `n` could be zero.

The [selection example](../examples/symbol-choice.sigmal) gives each constructor of `Tag` a different symbol index. A value at `Tag (TextSym "A")` can only be a `Letter`. The generated `chooseByte` tests the flag and selects 255 for zero or 42 otherwise. No symbol comparison runs in the generated code.

```sh
target/release/sigmalc check < book/src/examples/symbol-proof.sigmal
target/release/sigmalc ir chooseByte 1 < book/src/examples/symbol-choice.sigmal
```

Two more examples use symbols in types. The [single-key example](core/kernel-records.md#keeping-an-unknown-key-in-a-type) returns 17 after checking the key of the supplied number. The [pointwise proof](compile-units.md#when-two-symbol-constructors-agree-pointwise) uses an equality witness to move a value between two types that depend on a symbol.

```sh
target/release/sigmalc check < book/src/examples/one-key.sigmal
target/release/sigmalc check < book/src/examples/pointwise-keys.sigmal
```

### Importing the standard prelude

The [prelude client](../examples/core-prelude.sigmal) opens thirteen fields and looks up three distinct keys, `TextSym "A"`, `NatSym 65` and `BytesSym b"\x41"`. Give a second compiler invocation the record type as a claim and the package as evidence. The client can then open `.base` and produce exactly the same proof.

```sh
cli=target/release/sigmalc
src=book/src/examples/core-prelude.sigmal
{
    sed '/^:: ANCHOR_END: interface/,$d' "$src"
    printf '%s\n' Prelude
} > target/prelude-type.sigmal
printf '%s\n' .std.core.prelude | "$cli" prove > target/prelude.cbor
sed 's/\.std\.core\.prelude/.base/' "$src" |
    "$cli" prove --unit base=target/prelude-type.sigmal --evidence base=target/prelude.cbor \
    > target/imported.cbor
"$cli" prove < "$src" > target/direct.cbor
cmp target/imported.cbor target/direct.cbor
```

The [QEMU test](#checking-a-proof-across-boots) repeats this comparison across fresh boots. The claim checks that the fields fit together. To check that they also have the standard values, [compare the records by conversion](compile-units.md#exchanging-two-carriers-and-their-symbol-constructors).

```sh
"$cli" check --unit Prelude=target/prelude-type.sigmal \
    --unit base=target/prelude-type.sigmal --evidence base=target/prelude.cbor \
    < book/src/examples/prelude-same.sigmal
```

The package uses [version 3](checked-interfaces.md#referring-to-a-symbol-constructor) for the three symbol constructors. The writer can also export applications such as `NatSym 65` and `\ (x : Text) -> Sym = TextSym x`. It can reconstruct a byte string even if a byte is `Fin.Next 255 i` for an unknown `i : Fin 255`.

A closed proof cannot carry a local symbol from `@{}`. Use a [saved interface](#checking-an-interface-against-source) when the consumer has the producer source. Export can also fail when reduction discards evidence. For example, `TextSym` reads the number from `Scalar.Make n valid` and drops `valid`. If `n` remains unknown, the writer may lack the proof it needs to rebuild that scalar. Passing the whole `Scalar` as a parameter preserves it.

### Checking the Unicode tables

The compiler reads [bare names and symbolic operators](core/source-tokens.md#source-text-and-bare-names) using the same Unicode 17.0.0 tables on every host. In the [source fixture](../examples/chunked-input.sigmal), the bare name `é` refers to a binding written with backticks.

```sh
target/release/sigmalc check < book/src/examples/chunked-input.sigmal
```

The repository includes the generated tables, so a build works offline. To verify them, put [DerivedCoreProperties.txt](https://www.unicode.org/Public/17.0.0/ucd/DerivedCoreProperties.txt), [DerivedGeneralCategory.txt](https://www.unicode.org/Public/17.0.0/ucd/extracted/DerivedGeneralCategory.txt) and [PropList.txt](https://www.unicode.org/Public/17.0.0/ucd/PropList.txt) together in a directory. Set `UCD` to its path and run these commands from the repository root.

```sh
mkdir -p target
rustc --edition=2024 compiler/tools/unicode.rs -o target/generate-unicode
target/generate-unicode "$UCD" > target/unicode.rs
cmp target/unicode.rs compiler/src/lexer/unicode.rs
```

## Checking computed keys

This unit returns `7`. The first field shadows the outer `k` when the checker resolves the next label.

```sh
target/release/sigmalc check <<'EOF'
&{ TextSym; } = .std.core.prelude;
k = TextSym "outer";
r = &{ k = TextSym "inner"; @{ k } = 7; copy = inner; };
r.copy
EOF
```

Replace `r.copy` with `{ &{ k; inner = @{ k }; } = r; outer }`. This also returns `7`. The checker resolves the [selection](core/syntax.md#destructuring-bindings) and its local names before it binds either field. The outer `k` therefore supplies the name `outer` for the value of `r.inner`. The same rule applies to the names in a constructor pattern.

The [quoted keys](../examples/quoted-keys.sigmal) unit distinguishes CRLF from LF inside a name. In the [selected record](core/kernel-records.md#forming-a-record-type-after-refining-its-key) unit, matching on the selector tells the checker which key to use. The two calls read `7` from the text field `size` and `11` from the numeric field `0`.

```sh
target/release/sigmalc check < book/src/examples/quoted-keys.sigmal
target/release/sigmalc check < book/src/examples/selected-record.sigmal
```

The [word selector](../examples/select-word.sigmal) takes three machine words. A zero flag selects the first value by the natural key `65`. Any other flag selects the second value by the byte key `b"A"`. The checker resolves the keys in separate match arms. The generated function needs only an integer comparison and a selection.

```sh
target/release/sigmalc ir selectWord 3 < book/src/examples/select-word.sigmal
```

## Checking several units

The [identity function](../examples/level-identity.sigmal) takes a universe level, a type at that level and a value of the type. The [second unit](../examples/level-api.sigmal) returns a record containing the function. The [client](../examples/level-client.sigmal) applies it at two levels.

```sh
target/release/sigmalc check \
    --unit id=book/src/examples/level-identity.sigmal \
    --unit api=book/src/examples/level-api.sigmal \
    < book/src/examples/level-client.sigmal
```

On success `check` exits silently. For a source error, the CLI reports `path:line:column: message` on standard error, using one-based line and UTF-8 byte column numbers. It shows `<stdin>` for the entry source and the supplied `--unit` path for a dependency. A proof package, saved interface, or error without a source position keeps its logical unit and byte range. These paths belong to the command-line adapter; the compiler sees the logical keys `id` and `api`. The CLI keeps small source bytes or an open handle to a large regular file for diagnostics. On the ordinary check and build path, it releases those inputs after checking and before producing output; an evaluation or session keeps them to report later diagnostics.

The Rust library uses `core` and `alloc`. A host can supply the same bytes from any storage it controls. The following call checks the [opening example](../index.md#a-first-compile-unit) and reads its result.

```rust,ignore
let mut compiler = sigmal::Compiler::new();
compiler.add_unit("signal", b"Signal = #{ Idle; Ready; }; Signal.Ready")?;
let unit = compiler.check(b"^ .signal { Idle => 0; Ready => 1; }")?;
assert_eq!(unit.as_nat(), Some(1));
```

`Compiler::add_unit_owned` transfers a `Vec<u8>` without copying its buffer. `Compiler::unit_source` returns the registered bytes for diagnostics. `Compiler::add_unit` accepts a borrowed slice and copies it into the in-memory table.

### Checking source units from pinned storage

`Compiler::check_pinned` reads an entry source through the `no_std` `PinnedSource` trait. Its `read_at(offset, output)` call asks for bytes at successive 64-bit offsets. `Some(nonzero_length)` is a successful read, which may be short; `None` confirms the end. The caller must keep the selected revision fixed until the request completes. A forward-only stream can implement this contract by accepting the requested next offset, while a file or object store can serve the same requests by range. An empty but nonfinal chunk from a push provider must wait for more data or return a provider error. It cannot report end of source.

```rust,ignore
use sigmal::{Compiler, PinnedSource, ProviderError};

struct Reader<'a>(&'a [u8]);
impl PinnedSource for Reader<'_> {
    fn read_at(&mut self, offset: u64, out: &mut [u8])
        -> Result<Option<core::num::NonZeroUsize>, ProviderError> {
        let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
        let available = self.0.get(start..).unwrap_or_default();
        let count = out.len().min(available.len());
        out[..count].copy_from_slice(&available[..count]);
        Ok(core::num::NonZeroUsize::new(count))
    }
}

let compiler = Compiler::new();
let mut source = Reader(b"x = 7; x");
let checked = compiler.check_pinned(&mut source, None,
    |_, _| Err(ProviderError::Missing),
    |_, _, _| Err(ProviderError::Missing),
    |_, _| Err(ProviderError::Missing))?;
assert_eq!(checked.as_nat(), Some(7));
```

The first callback selects a logical ID for an import key; it never receives `Lookup::Read` on this path. The second reads the selected source by ID, offset and caller-owned output buffer. A selected source reaches confirmed end before its imports are checked. Aliases reuse a successfully checked ID. The entry and selected imports must remain pinned until their reads finish. Registered raw and portable evidence keeps its existing path; a registered raw store remains range-readable.

`Compiler::replay_pinned` uses the same source readers for a claim and its imports while taking the proof package as a complete byte slice. The claim and its selected imports must remain pinned through replay. The `sigmalc` CLI uses these paths for source checks, proof creation, proof references, evaluation, and replay. It keeps regular `--unit` files above 64 KiB open and reads them in ranges when selected. Smaller files and nonregular inputs are buffered; stdin is buffered so diagnostics can still report its line and column. `eval` and `session` stream large regular source files. The CLI opens and validates every supplied unit, including unused ones. Set `--source-bytes N` to raise the 1 MiB limit for each source, proof package, or saved interface; `--resolver-bytes N` covers selected imports. Selected source IDs and bytes now count toward this resolver allowance, as they do in the pinned Rust and C APIs. Keep source files unchanged until the command finishes. The CLI checks the length and modification time of each streamed file during reads, but that check cannot establish an immutable snapshot against every concurrent writer. Evidence packages and proof input still use complete buffers. Many large supplied units can exhaust the host's open-file limit.

C callers can use the same path through `sigmal_build_with_inputs_into`. Set `sigmal_build_inputs.read_source` and `source_ctx`, and leave `sigmal_request.source` and its unit table empty. The callback receives an empty ID for an anonymous entry, the resolver's entry ID for a named entry, or the selected nonempty ID for an import. It fills a caller-owned buffer at the requested `uint64_t` offset, sets the byte count on every successful call, and explicitly reports end with zero bytes. The resolver callback selects IDs but does not receive `LOOKUP_READ`. A source read failure becomes `SIGMAL_PROVIDER_FAILED`; a returned end must mean that the pinned revision is complete. Set `source_bytes` and `resolver_bytes` on the input descriptor to raise their separate 1 MiB and 16 MiB defaults. The callback can read forward from a file descriptor, object storage, or flash without giving the compiler a complete source slice. The returned artifact owns its bytes and retains no source callback. See [the C callback contract](../../../compiler/c-api/sigmal.h).

The compiler decodes UTF-8, scans comments and tokens, and finishes each source token transcript before checking that unit's imports or terms. It keeps tokens and checked terms, but not the complete source bytes. The first profile still limits each source to 65,536 tokens and one token spelling to 16 MiB. Raise `Limits::source_bytes` when the caller can supply a larger unit; its default is 1 MiB. Selected IDs and imported source bytes share `Limits::resolver_bytes`. The other C entries and table-backed Rust source units still use complete source buffers. The Rust API, synchronous C build API and CLI accept externally backed raw units. [Large-input status](implementation-gaps.md#large-inputs-and-self-hosting)

For binary data, `Compiler::add_raw_unit("weights", bytes)` registers an immutable `ByteString` value. `bytes` can be an owned vector or a borrowed slice; the latter is copied for this in-memory table. The registered allocation is shared with checked and cloned kernels. `Compiler::add_raw_store("weights", store)` instead accepts an owned `RawStore` with a `u64` length and fallible reads at 64-bit offsets. The trait requires `Send + Sync + RefUnwindSafe`. A read may return a short nonempty chunk; `None` confirms the end at the declared length. The store must return one pinned revision and remain readable while a checked value retains it. Importing the unit scans its bytes once to establish its snapshot and a digest for each 64 KiB range. Later reads verify the range before use; a changed or unavailable range reports provider failure. Set `Limits::resolver_bytes` high enough for the selected unit. Length queries can use the stored extent without materializing the value. Exact byte comparison still reads the bytes. Proof writing, byte-list elimination, and program lowering currently materialize no more than 16 MiB of one stored value; large values require incremental versions of those paths.

C callers can supply the same range-backed value through `sigmal_build_with_inputs_into`. Set `sigmal_build_inputs.raw_stores` and `raw_count` to an array of `sigmal_raw_store` descriptors. Each descriptor gives a logical ID, a `uint64_t` length, and a `read_at` callback. The callback may fill less than the offered buffer, but must make progress before the declared end and report zero bytes when probed at that end. It must supply the same pinned bytes for repeated reads. The call returns an owned artifact and retains no callback or context. Set `resolver_bytes` in the input descriptor when selected dependencies and ID bytes exceed the 16 MiB default; an unused raw store consumes none of that allowance. Set `source_bytes` when a source or produced proof or interface package exceeds the 1 MiB default. Zero keeps either default. Neither field changes the 16 MiB raw value materialization limit. Evidence packages, saved interfaces, and raw stores can share one build request, with distinct IDs across their tables. See [the C callback contract](../../../compiler/c-api/sigmal.h).

Pass `--raw weights=weights.bin` to `sigmalc` to make the file's exact bytes available as `.weights`, including invalid UTF-8 and zero bytes. A regular file larger than 64 KiB stays open and is read in ranges only if imported; keep its bytes unchanged until the request ends. Set `--resolver-bytes N` to admit a selected asset beyond the 16 MiB default. Smaller and nonregular inputs still use the bounded in-memory path. The C `sigmal_build_with_evidence_into` entry uses `SIGMAL_EVIDENCE_RAW` in its evidence table and buffers the raw bytes; `sigmal_build_with_inputs_into` accepts a range reader instead. A registered raw ID takes precedence over resolver source lookup for that ID. Source units continue to use `--unit` or `Compiler::add_unit`. Program IR generation charges its work allowance during formatting of a large embedded byte literal. [Large storage-backed units](implementation-gaps.md#large-inputs-and-self-hosting) remain a release gate for the other paths.

The returned `Checked` value also offers `as_u8`, `as_u16`, `as_u32`, `as_u64`, the corresponding [signed accessors](#adding-signed-bytes), [floating-point bit accessors](#rounding-a-literal-to-a-floating-point-format) and `llvm_ir`. With [an embedded backend](#choosing-an-output-target), `object` and `link` take an export name, an argument count and a target. Each returns an owned byte vector on success. Keep the supplied snapshot so you can interpret [diagnostic locations](compiler-library.md#locating-a-diagnostic-in-source). For a failed lookup, the compiler reports the key of the unit that performed the lookup and the byte range of the missing name. In `U.Bad` the range covers only `Bad`. For a quoted name it includes both backticks and the original escape sequences.

For C, build `sigmal-c-api` and include [sigmal.h](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/sigmal.h). The [C client](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/test.c) calls `sigmal_compile` with the entry bytes, a table of units, an operation and a synchronous receiver. Copy any bytes you want to keep before the receiver returns. The `sigmal_compile` entry point accepts complete buffers. Hosted builds use Rust’s standard library to catch unwinding panics. On `x86_64-unknown-none` and [UEFI](#calling-the-compiler-from-c-in-uefi), define `SIGMAL_FREESTANDING` before including the header and implement `sigmal_alloc`, `sigmal_free` and a nonreturning `sigmal_abort`. A panic calls that hook and cannot return to the C caller. Rust applications using the `sigmal` crate directly supply their own allocator and panic handler. Use [owned delivery](#keeping-or-borrowing-an-artifact) to keep the compiler’s output allocation after the call.

The C package builds a static archive and a Rust `rlib` for every supported host. A hosted build with dynamic C runtime support also gets a C dynamic library. On GNU/Linux, build and run the existing C client against it as follows. The shared library contains the enabled backends; with `--features llvm`, LLVM and LLD are embedded rather than loaded from another shared library. The GNU/Linux build links the unwinder statically, leaving libc and its loader as its dynamic dependencies. The same `rlib` and static archive remain available for static and freestanding callers; a bare target drops the unsupported dynamic artifact.

```sh
cargo build --locked --offline -p sigmal-c-api
cc -std=c11 -Icompiler/c-api compiler/tests/eval-program-caller.c \
    -Ltarget/debug -lsigmal_c_api -Wl,-rpath,"$(pwd)/target/debug" \
    -o shared-client
./shared-client
```

LLD writes directly into the [final Rust buffer](compiler-library.md#returning-a-complete-artifact). The library finds an aligned range inside the allocation, even when a byte vector starts at an odd address. A custom allocator need only provide the alignment it receives. Its hooks can run under the backend lock, so they must never call back into the compiler.

Use distinct unit keys and leave `std` and `machine` to the compiler. A duplicate or reserved key fails the C request with `SIGMAL_REQUEST_FAILED`. The receiver gets that key and the range `[0,0)`. The C interface validates the operation, any required target and the requested export before checking the source. For example, asking for a 65-argument export fails the request even if the source has a type error. Rust callers can check the export name and arity up front with `sigmal::validate_export(name, arity)`. In a C build request, set nonzero `check_nodes` or `check_steps` to replace the default work allowance. Node or step exhaustion reports `SIGMAL_CHECK_INCOMPLETE`, and the caller can retry with a larger allowance. Other incomplete diagnostics may have a different cause. Rebuild C clients against the current header when the request layout changes. [Request outcomes](compiler-library.md#what-a-request-returns)

The CLI accepts positive decimal `--check-nodes N` and `--check-steps N` on source-backed requests, including `check`, `interface`, and `eval`. They replace the corresponding defaults of 131,072 nodes and 1,000,000 steps for that invocation. For example, `sigmalc interface --check-steps 2000000 < unit.sigmal` retries interface export with a larger step allowance. Raise `--check-nodes` for `term limit exceeded` and `--check-steps` for `checking step limit exceeded`. Evaluation and replayed session steps share the budget already spent checking; retained session steps renew it. Other fixed limits still apply, and these flags do not cap memory allocation.

### Reading source on demand

Use `Compiler::check_with` when the host can look up a unit as the compiler needs it. Leave the unit table empty and pin the same snapshot for the whole check. The resolver first selects a logical unit ID for a root key. The compiler asks for that ID’s source once, even if two keys select it.

```rust,ignore
use sigmal::{Compiler, Lookup, ProviderError};

let compiler = Compiler::new();
let source = br#"_ = .data; .@{ .std.core.BytesSym b"x\x00y" }.answer"#;
let mut reads = 0;
let result = compiler.check_with(source, Some("Entry"), |query, offer| {
    match query {
        Lookup::Text("data") | Lookup::Bytes(b"x\0y") => offer(b"Row")?,
        Lookup::Read("Row") => {
            reads += 1;
            offer(b"&{ answer = ")?;
            offer(b"42; }")?;
        }
        _ => return Err(ProviderError::Missing),
    }
    Ok(())
})?;
assert_eq!(reads, 1);
assert_eq!(result.as_nat(), Some(42));
```

The two keys above share a row because the host chose the same ID for them. A host can also keep [text and byte keys with identical contents](compile-units.md#dots-and-embedded-zeros-in-resolver-keys) distinct. The compiler supplies the text keys `std` and `machine` itself. A storage ID of `std` still names a caller-supplied unit. IDs are nonempty UTF-8 strings of at most 4,096 bytes. Give the entry its own ID if a root key can refer back to it. That lets the checker report a cycle before trying to read the entry again. Use `None` for an anonymous entry.

In C, call `sigmal_build_resolved` with a `sigmal_request`, a `sigmal_resolver`, an optional [operation table](#passing-ram-and-callbacks-to-a-function), a receiver and its context. Set `unit_count` to zero. Use a zero-length entry ID for an anonymous entry. The [C tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/test.c) exercise each query. The [SQLite example](compilation.md#checking-the-same-program-from-sqlite-files-and-a-boot-image) shows how a resolver keeps the selected revision when the live source changes between queries.

| Rust query | C tag | Key bytes in C |
| --- | --- | --- |
| `Lookup::Text` | `SIGMAL_LOOKUP_TEXT` | UTF-8, including embedded zeros |
| `Lookup::Nat(n)` | `SIGMAL_LOOKUP_NAT` | For `n` through `u128::MAX`, the shortest unsigned little-endian encoding. Zero uses no bytes. |
| `Lookup::WideNat(bytes)` | `SIGMAL_LOOKUP_NAT` | Larger naturals use the same encoding. Rust and C receive at least 17 bytes, ending with a nonzero byte. |
| `Lookup::Bytes` | `SIGMAL_LOOKUP_BYTES` | The original bytes |
| `Lookup::Local` | `SIGMAL_LOOKUP_LOCAL` | The producer ID, empty for an anonymous entry |
| `Lookup::Read` | `SIGMAL_LOOKUP_READ` | The selected ID |

Handle both numeric cases in a Rust resolver. They represent the same kind of symbol. In either language, a byte string with the same bytes as a natural still selects a different key. [Symbol identity](core/symbols.md)

For a [local key](compile-units.md#looking-up-a-root-field-with-an-imported-local-symbol), `Lookup::Local { producer, site }` supplies the original producer and an opaque byte path to the introduction. The C callback receives the same path in its `site` span. It is empty on every other query. Keep the whole path as a byte sequence: neither a source offset nor a display name identifies the site. Formatting and unrelated named siblings leave the path unchanged. A forwarding unit preserves the producer and path. The compiler distinguishes named owners by their resolved keys and anonymous expressions by their structural positions. Inside a computed record label, inserting a text-keyed field leaves its site path unchanged; another computed label before it can change the path. A site declared in the sole field of a generic record keeps one identity across specializations, even when the field key is a rigid `Sym` parameter. Using two returned symbols as labels fails the duplicate-key check. [Site identity](core/symbols.md#identity-of-a-local-symbol)

### Checking records with open symbol keys

This generic record function is an ordinary value. `read` receives it before either function sees the concrete key. The final expression returns `7`:

```sigmal
&{ Sym; Nat; TextSym; } = .std.core.prelude;
make = \ (K : Sym) -> &{ @{ K } : Nat; } = &{ @{ K } = 7; };
read = \ (f : \ (J : Sym) -> &{ @{ J } : Nat; }) (K : Sym) -> Nat
    = (f K).@{ K };
read make (TextSym "answer")
```

The first profile admits one open key per record. It rejects a second field while that key remains open, because the caller could supply the second field’s key. The open key becomes a concrete symbol on specialization; the [version 7 proof form](checked-interfaces.md#replaying-an-open-record-key) preserves the binder when another unit imports the generic function.

A variant returning `U32` selects the field after specialization. The compiler test compares its LLVM IR and linked Wasm and ELF bytes with a direct `U32` identity function. The symbol and record need no runtime representation for that call.

For an anonymous nominal type identity, a block result keeps its site when the block adds no dependency to the normalized owner. `T = &@{} {};`, `T = { &@{} {} };`, and `T = { u = 0; &@{} {} };` produce the same site path in separate revisions of one logical unit. Binding-free wrappers preserve the site of an inner definition, and bindings in a returned block keep their slots when the blocks are flattened. The checker counts repeated names within that result chain, so nested shadowed bindings remain distinct. An argument site also survives a block or ascription around a partial call in function position.

Keep a resolver's path-to-unit mapping under the selected producer revision, including for an anonymous entry. The path locates an introduction within that revision; it does not prove that the introduction has the same normalized owner after the producer changes. The saved-interface check can reuse a direct site's fixed definition, a named owner's replay-checked definition, a restricted chain of three or more nested named definitions, a site under text-keyed fields of a record bound within a top-level initializer when each named owner contains only that site, a terminal nominal identity with a replayed named outer owner, or a site in a text-named field already pinned by the final record judgment. Rechecking still needs the resolver mapping for the selected revision, even when the path stays the same. A resolver cannot reuse its mapping across revisions without separately checked owner evidence. [Saved-interface limits](implementation-gaps.md#s6-symbol-identity-and-bootstrap)

When a client re-exports a site from another unit, its saved interface uses the dependency transcript even if the producer's site lies behind a projection that would require exact tokens in the producer itself. An unrelated local binding in the client can then leave its interface unchanged. Changing the producer's tokens or portable package bytes invalidates the old client interface, including through a forwarding unit. A client-owned site without owner evidence or a registered ownership contract still makes the whole interface use exact-token fallback.

Offer the answer in order. The host can reuse each buffer as soon as `offer` returns. Stop if the compiler refuses a chunk. In Rust, `?` propagates the error. In C, return the nonzero status from `offer`. Only a successful return from the lookup completes the answer. A successful read with no bytes gives the empty unit. Report a confirmed absent key with `ProviderError::Missing` or `SIGMAL_INPUT_MISSING` before offering any bytes. If a lookup fails or a selected unit cannot be read in full, the compiler reports `ProviderFailed` or `SIGMAL_PROVIDER_FAILED` and discards the bytes. [Callback lifetimes](compiler-library.md#how-long-a-callback-can-use-the-bytes)

The default limits allow 1 MiB of source per unit and 16 MiB per check for IDs and source bytes offered by the resolver, proof imports and [unit evidence](#importing-a-checked-function) used by the client. A dependency chain can have up to 16 units below the entry. The checker also limits expression depth across units. Rust callers can set `limits.source_bytes` and `limits.resolver_bytes`; the C build input descriptor exposes both allowances. The buffered path takes a complete entry source, while the pinned Rust and C paths read it through callbacks. Object inputs can also come from a [provider](#reading-objects-on-demand).

The checker streams the [source-token snapshot](checked-interfaces.md#checking-a-saved-interface-against-source) into SHA-256. It does not keep a second buffer containing every token's spelling. The small kernel tests this path with 32,768 tokens in its 8 MiB heap.

The CLI applies the same 1 MiB limit to the entry, each `--unit` source, each claim and each proof package. It keeps one extra byte to detect overflow. If a pipe delivers 1,048,577 bytes, the CLI can report the error while the writer still has the pipe open. At exactly 1,048,576 bytes it needs the next byte or end-of-file to decide. The CLI reads every named source and `--evidence` or `--portable` file before checking the entry. It opens regular `--raw` files larger than 64 KiB but scans their bytes only when imported, charging the selected length to `resolver_bytes`. Use `--resolver-bytes N` to raise the default 16 MiB allowance. Smaller and nonregular `--raw` inputs still use a bounded memory buffer, including for an unused ID. The CLI opens a `--package` file only when replay requests its digest. A [booted kernel](#supplying-compile-units-at-boot) reads a dependency’s source only when the checker asks for it.

## When a later field determines a type

In [this record](../examples/later-carrier.sigmal), `x` needs the type stored in `A`, and the initializer for `A` mentions `x`.

```sigmal
{{#include ../examples/later-carrier.sigmal}}
```

The result of `choose` is always `U32`. That tells the checker how to read `7`. The checker still verifies that `x` is a valid argument to `choose` and that the actual result agrees with the type used for `x`. Replacing `choose x` with `choose {}` fails because the empty block has type `Unit`. Writing `x = A` would require an outer binding named `A`. Later fields supply type information without entering the lexical scope of earlier initializers.

Compile the example with `target/release/sigmalc ir seven 0 < book/src/examples/later-carrier.sigmal`. The result is a function returning `7`. [Record rules and examples](core/kernel-records.md#when-a-later-call-needs-the-current-field)

### When the selector inspects its argument

In [this example](../examples/inspected-field.sigmal), the type stored in `A` depends on the value of `amount`.

```sigmal
{{#include ../examples/inspected-field.sigmal}}
```

The signature of `pick` requires a `U32` argument. That gives the numeral `1` its type. Now `pick 1` reduces to `U32`, so the stored type agrees with the type of `amount`. Change the initializer to `amount = 2;` and the argument still fits, but `pick 2` returns `Nat`. The checker rejects the record.

```sh
target/release/sigmalc ir addTwo 1 < book/src/examples/inspected-field.sigmal
```

A block can supply the numeral too. With `amount = { 1 };`, the final expression of the block still takes its type from the call. With `amount = { one = 1; one };`, the local definition must finish before the checker can use `one`. Its numeral defaults to `Nat` and the call fails. Writing `amount = { one : U32 = 1; one };` makes the call check again. [Inference at a local definition](core/lexical-defaults.md#inference-at-a-local-definition)

The selector runs during checking. The generated code adds one twice. The [QEMU guest](#booting-a-rust-kernel-in-qemu) compares the linked output with the [direct version](../examples/add-two.sigmal) on each enabled target.

The [next record](../examples/inspected-default.sigmal) needs a default before its selector can reduce.

```sigmal
{{#include ../examples/inspected-default.sigmal}}
```

The first value argument of `right` fixes `T` to `Bool`. The last argument takes the registered value `Bool.True`. This makes `chooseFlag copy` reduce to `Bool`, and the final match returns 42. Register `Bool.False` instead and `A` becomes `Nat`. Both stored values still have type `Bool`, so the record fails. [Shared defaults](core/syntax.md#when-several-initializers-share-a-type)

```sh
target/release/sigmalc check < book/src/examples/inspected-default.sigmal
```

### Inferring a type across a constructor binding

The [vector reader](../examples/constructor-default.sigmal) puts the first element of a nonempty vector in a record. It writes `item` before the field that supplies its type.

```sigmal
{{#include ../examples/constructor-default.sigmal}}
```

The length `Nat.S n` rules out `Nil`, so the [constructor binding](core/syntax.md#destructuring-bindings) can name the head. In `identity _ _`, the first hole asks for the type of `item`. The record requires that type to equal `A`. Since `carrier` returns its argument, its hole asks for the same type.

The `item` block has a default value for `U32`, but no default for a type. The `A` block supplies `U32`. Now the second hole of `identity` asks for a `U32` and finds `head` in its own block. The name `head` stays inside the match. Writing `carrier head` in the next field would fail name lookup.

The proof compares the two readers at an arbitrary length before the final call supplies the one-element vector. The compiler checks the proof by reflexivity. The call returns `42`.

```sh
target/release/sigmalc ir answer 0 < book/src/examples/constructor-default.sigmal
```

### Reading a vector before its element type and length are known

This [reader](../examples/inferred-subject.sigmal) drops the first element of a nonempty vector. It binds the vector and its tail before supplying the element type and tail length.

```sigmal
{{#include ../examples/inferred-subject.sigmal}}
```

The declaration of `xs` tells the checker two things immediately. The first hole in `identity _ _` must be a vector type, so the local type default `Nat` cannot fill it. The length is a successor, so `Cons` is the only possible constructor. The checker can give `tail` the type `Vec A n` while it waits for `A` and `n`.

The last two initializers supply `T` and `m`. The second hole in `identity _ _` now asks for a `Vec T (Nat.S m)` and finds `values`. The checker verifies the whole record and the proof that `read` agrees with the explicit match for every `T` and `m`. The example drops `7` from the pair and returns `42`.

```sh
target/release/sigmalc ir answer 0 < book/src/examples/inferred-subject.sigmal
```

To pass the two words at runtime, replace the last two lines starting at `pair =` with this function.

```sigmal
\ (first : U32) (second : U32) -> U32 = {
    pair = Vec.Cons U32 1 first (Vec.Cons U32 0 second (Vec.Nil U32));
    ^ read U32 1 pair { Cons _ x _ => x; }
}
```

Run `target/release/sigmalc ir second 2` with the revised source on standard input. The body reduces to `ret i32 %arg1`. The vector, record and proof require no storage at runtime.

Try a second binding `Cons _ x _ = tail;` inside `rest`. The length `n` could be zero, so coverage fails. The final call with two elements cannot justify that binding in the generic reader. Likewise, writing `identity (Vec A n) tail` there would fail name lookup. The field declarations constrain the types, and the written order of the initializers determines which names are in scope. [Shared field constraints](core/syntax.md#when-several-initializers-share-a-type)

## Building the embedded backends

The optional backends build on x86-64 Linux. Use a C++17 toolchain with GNU ld, LLVM 20.1 with the selected targets enabled, and matching LLD headers and static archives. To build all three code generators, install the archives listed by `llvm-config-20 --link-static --libnames x86 aarch64 webassembly lto option`, including Polly if listed. For one code generator, omit the other targets from that command. You also need static libstdc++, GCC runtime support and the libraries selected by LLVM’s configuration, which can include zlib, Zstandard and libxml2.

For a dynamically linked glibc host, also install the [math archives](#building-the-compiler-for-glibc) before running the build below.

Set `LLVM_CONFIG` to select the configuration tool and `LLD_PREFIX` if LLD’s `include` and `lib` directories live elsewhere. If a required static archive is outside the C++ driver’s library search path, add its directory to `LIBRARY_PATH`. The build uses `llvm-nm`, `llvm-objcopy` and `llvm-ar` from LLVM’s binary directory. It redirects storage calls in private copies of LLD, checks the redirections, and bundles the native code into `libsigmal.rlib`, `libsigmal_c_api.a`, and the hosted C dynamic library. The CLI uses the Rust library. No LLVM installation or linker executable is needed at runtime. When distributing binaries, include the notices for the third-party libraries your build embeds.

With `llvm-x86`, the build also uses the configured C++ driver to assemble the Linux and QEMU startup objects once. Both libraries include the object bytes. Selecting [built-in startup](#running-one-program-on-linux-and-qemu) needs no assembler or external object at runtime.

LLD normally registers every target in its LLVM build. Sigmal redirects registration calls for omitted targets to an empty function in its private copy of LLD. It also limits the archive search to the selected targets, link-time optimization, the option parser and their dependencies. Even one shared C++ function can bring in a whole backend. In one musl build, the linker pulled in SPIR-V to get a `std::string` destructor. The build now checks that the embedded LLVM target registrations match the selection.

The following command builds all three code generators.

```sh
cargo build --locked --offline --release --workspace --features cli,llvm
target/release/sigmalc wasm32 addTwo 1 < book/src/examples/add-two.sigmal > add.wasm
target/release/sigmalc x86_64 addTwo 1 < book/src/examples/add-two.sigmal > libadd.so
wasm-validate add.wasm
wasm-interp add.wasm -r addTwo -a i32:40
```

The last two commands use WABT with support for invoking a named export. The call returns `42`. Use `wasm32-object`, `x86_64-object` or `aarch64-object` for a relocatable object. The library invokes LLVM and LLD in process and exchanges the object and linked image in memory. It serializes backend calls. An [unrecoverable backend failure](compiler-library.md#when-the-linker-can-run-again) can terminate the host.

Run `sh compiler/check.sh` for the Rust, CLI and C tests on a Unix host with a C compiler. Run `sh compiler/check.sh --llvm` on a supported backend host with WABT, LLVM’s `llc`, `llvm-extract` and `opt`, and a Clang build that can target wasm32. The [binary32 addition](#adding-binary32-values-in-sigmal) and [multiplication](#multiplying-complex-binary32-values) tests use the Rust `wasm32-unknown-unknown` target to build their callers. The [two-byte codec test](option-wire.md#running-the-reference-compiler) uses Clang to compile a C adapter and caller. Set `CLANG` to select the executable. The [byte-slice test](#folding-a-borrowed-byte-slice) uses `wasm-objdump`, `wast2json` and `spectest-interp` from WABT. The [RAM and callback tests](#passing-ram-and-callbacks-to-a-function) use `llvm-extract` to replace two handwritten functions and `opt` to check the generated code under optimization. The script uses `llc` to make symbol-free objects and wrong-width objects for negative tests. Add `--release` to either command to exercise optimized builds. The script runs nine versions of `addTwo` in Wasm and from C against the shared library. Inputs `40`, `41` and `4294967295` must give `42`, `43` and `1`. The vector test calls `append` on both targets, including an input that wraps. The [integer complex product test](#compiling-a-complex-product) runs the same three inputs through the checker, Wasm and native code, including a product that wraps. The comparison test runs all 25 pairs drawn from `0`, `1`, `2147483647`, `2147483648` and `4294967295` through the checker, Wasm and native code. The middle pair detects a signed comparison used by mistake.

The `generated-code` CI job runs the same LLVM check on Ubuntu 26.04. It installs `wasm-ld` from LLD 20 and executes the native and Wasm outputs alongside the compiler's Rust tests.

### Choosing an output target

An x86-64 host can produce bare Wasm or AArch64 ELF without embedding an x86 code generator. Choose the feature on `sigmal` for Rust or `sigmal-c-api` for C. The CLI uses the targets enabled on `sigmal`.

| Cargo feature | Output | LLD archives |
| --- | --- | --- |
| `llvm-wasm` | wasm32 objects and modules | `liblldWasm.a`, `liblldCommon.a` |
| `llvm-x86` | x86-64 ELF objects, shared libraries and [static executables](#linking-a-static-executable) | `liblldELF.a`, `liblldCommon.a` |
| `llvm-aarch64` | OS-neutral AArch64 ELF objects, shared libraries and static executables with a caller-supplied entry | `liblldELF.a`, `liblldCommon.a` |
| `llvm` | Wasm and x86-64 and AArch64 ELF | `liblldWasm.a`, `liblldELF.a`, `liblldCommon.a` |
| `llvm-coff` | ELF, [Windows DLLs](#building-a-windows-x86-64-dll) and [console executables](#building-a-windows-x86-64-console-executable) | `liblldELF.a`, `liblldCOFF.a`, `liblldCommon.a` |
| `llvm-uefi` | ELF, Windows PE and [EFI applications](#building-an-x86-64-uefi-application) | `liblldELF.a`, `liblldCOFF.a`, `liblldCommon.a` |

For example, build the CLI and C archive for Wasm output in a separate directory.

```sh
cargo build --locked --offline --release --workspace --features cli,llvm-wasm \
    --target-dir target/wasm-output
target/wasm-output/release/sigmalc wasm32 answer 0 < book/src/examples/answer.sigmal > answer.wasm
wasm-interp answer.wasm -r answer
```

The result is `42`. Cargo combines feature requests for the same crate. To keep the image small, check that no other dependency selects `llvm` or the second backend. The C interface accepts only the targets enabled on `sigmal-c-api`.

Rust callers can use `sigmal::Target::Wasm32.require_backend()?` before requesting any input. An omitted target gives `ErrorKind::Unsupported` on object emission or linking. A saved-object link fails before calling its object provider. The C interface reports `SIGMAL_REQUEST_FAILED` before consulting either provider. The CLI checks availability before reading source or object files.

With no backend, the compiler can still check proofs and produce LLVM IR. For example, `wasm32-ir`, `x86_64-ir` and `aarch64-ir` use the requested pointer width for byte folds regardless of the embedded targets.

### AArch64 ELF for Linux and freestanding callers

`aarch64-object` emits a little-endian LP64 ELF object using the AArch64 procedure call standard. It has no implicit OS imports. The same object can be linked with a Linux entry or with a machine-specific loader and layout. `aarch64` links a shared ELF image; `aarch64-exe` links a static ELF image after the caller supplies an object defining `_start`. The in-memory executable link uses LLD's default address layout. A bare machine needs an entry and load layout appropriate to that machine, so the static ELF by itself is not a boot image. The execution environment must enable AArch64 FP/SIMD for ABI compatibility. Rust callers use `Target::AArch64` and `LinkOptions::link_aarch64_executable`; C callers use `SIGMAL_AARCH64` or `SIGMAL_AARCH64_EXE`. AArch64 C records by value and built-in startup adapters remain open.

The [Linux entry](../examples/aarch64-linux-entry.S) calls the Sigmal export and exits through a direct system call. It uses no libc or OS SDK. On an x86-64 Linux build host with LLVM 20 and `qemu-aarch64`, run:

```sh
cargo build --locked --offline --release -p sigmal --features cli,llvm-aarch64
llvm-mc -triple=aarch64-none-elf -filetype=obj \
    -o entry.o book/src/examples/aarch64-linux-entry.S
target/release/sigmalc aarch64-exe answer 0 --object entry=entry.o \
    < book/src/examples/answer.sigmal > answer.elf
chmod +x answer.elf
status=0
qemu-aarch64 ./answer.elf || status=$?
test "$status" -eq 42
```

The compiler also links a bare object or a shared image directly from `answer.sigmal`. The linker validates the AArch64 machine type, checks the selected `_start` when present, rejects hidden unresolved direct calls to data made with CALL26 or JUMP26 relocations, and returns no image after a failed link. A saved object can be relinked with `aarch64-exe --link-objects`. Source checking and IR generation also build for the `aarch64-unknown-none` Rust target with `core` and `alloc`. Embedding LLVM and LLD in an AArch64 freestanding compiler host remains open.

### Building the compiler for glibc

The dynamic x86-64 GNU/Linux build with LLVM needs two additional archives at build time.

- Install the x86-64 musl development archive. The build looks for `/usr/lib/x86_64-linux-musl/libc.a`. Set `SIGMAL_MUSL_LIBC` to the path of the archive if it lives elsewhere. The build selects individual math and floating-point environment objects by their `.lo` names, as in musl 1.2.5. Startup, allocation and other C runtime calls still use glibc.
- Make GCC’s `libquadmath.a` available to the C++ driver. When LLVM evaluates a binary128 logarithm, the backend calls `logq` so the input and result stay in binary128.

The CLI and C test client load `libc.so.6` and glibc’s ELF loader `ld-linux-x86-64.so.2`. The math functions stay private to the backend, so a C caller can supply its own math library. Try the [C example](../examples/compile-wasm.c) without `-lm` after the release build above.

```sh
cc -std=c11 -Icompiler/c-api book/src/examples/compile-wasm.c \
    target/release/libsigmal_c_api.a -static-libgcc -ldl -lpthread -o compile-wasm
readelf -dW compile-wasm | grep NEEDED
./compile-wasm > answer.wasm
wasm-interp answer.wasm -r answer
```

The call returns `42`. The `--llvm` check also tests both extended and binary128 logarithms on inputs that round to one at lower precision.

For a compiler with no shared dependencies, build the host tools and archives with the static C runtime. This hosted build uses static GNU libm and skips the two extra archives. The [bare Rust kernel](#booting-a-rust-kernel-in-qemu) instead embeds selected musl math and floating-point environment objects and GCC's `libquadmath.a` in the backend. It needs no `-lm` at the final link. The CLI lives under `target/x86_64-unknown-linux-gnu/release/` for this command.

```sh
RUSTFLAGS="-Ctarget-feature=+crt-static -Crelocation-model=static" \
    cargo build --locked --offline --release --workspace --features cli,llvm --target x86_64-unknown-linux-gnu
```

For a static C executable, link the caller with `libsigmal_c_api.a` from the same directory, followed by `-lm`. Use `cc -static -no-pie` to match the relocation model above. For a position-independent executable, use the ordinary hosted archive instead.

### Building the compiler for musl

The GNU/Linux CLI can emit code for a musl target. To run the compiler itself on x86-64 musl, use LLVM, LLD, the C++ runtime and their dependencies built for x86-64 musl. The build checks LLVM’s host triple with `"$LLVM_CONFIG" --host-target`. It relies on you to supply matching LLD and runtime archives.

On an x86-64 Linux build machine, install the Rust `x86_64-unknown-linux-musl` target. Set `CC` and `CXX` to the musl C and C++ drivers. Set `LLVM_CONFIG` and `LLD_PREFIX` as above. The build machine must be able to run the selected LLVM tools. Use native object archives or a toolchain that can read the archives’ link-time optimization data.

The C archive also needs a musl-compatible unwinder at link time. The Rust musl target supplies `libunwind.a` in its `lib/self-contained` directory. The check script uses that archive by default; set `SIGMAL_MUSL_UNWIND` to another compatible archive if the target does not supply it. A `musl-gcc` wrapper can instead select a GNU `libgcc_eh.a` that refers to glibc’s `_dl_find_object`, which musl cannot supply. Building the C archive with `-Cpanic=abort` does not remove every unwind reference from a prebuilt Rust `alloc` library.

```sh
target=x86_64-unknown-linux-musl
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER="$CC"
unwind=$(rustc --print sysroot)/lib/rustlib/$target/lib/self-contained/libunwind.a
mkdir -p target/musl-unwind
ln -sf "$unwind" target/musl-unwind/libgcc_s.so
ln -sf "$unwind" target/musl-unwind/libgcc_eh.a
cargo build --locked --offline --release --workspace --features cli,llvm --target "$target"
RUSTFLAGS="${RUSTFLAGS-} -Ctarget-feature=-crt-static -Lnative=$(pwd)/target/musl-unwind" \
    cargo build --locked --offline --release --workspace --features cli,llvm \
    --target "$target" --target-dir target/dynamic
```

With the default target directory, the first Cargo command builds a static CLI under `target/x86_64-unknown-linux-musl/release/`. The second builds a dynamic CLI and shared C library under `target/dynamic/x86_64-unknown-linux-musl/release/`. Each directory also contains the Rust library and the C archive. The static musl target does not produce a dynamic C library.

The two library aliases make Rust's linker use the target's static unwinder. Do not point this search at host GCC archives: they may refer to glibc symbols that musl does not supply. The `--musl` and `--musl-core` checks create these aliases in their own temporary directories.

For a C caller, link the same unwinder after the compiler archive. This [example](../examples/compile-wasm.c) supplies the source in memory and writes the Wasm module to standard output before the callback returns.

```c
{{#include ../examples/compile-wasm.c}}
```

```sh
src=book/src/examples/compile-wasm.c
"$CC" -Icompiler/c-api "$src" "target/$target/release/libsigmal_c_api.a" \
    "$unwind" -static -Wl,--no-dynamic-linker -o client-static
"$CC" -Icompiler/c-api "$src" "target/dynamic/$target/release/libsigmal_c_api.a" \
    "$unwind" -static-libgcc -o client-dynamic
./client-static > static.wasm
./client-dynamic > dynamic.wasm
cmp static.wasm dynamic.wasm
wasm-interp static.wasm -r answer
```

The last command prints `answer() => i32:42`.

Without LLVM and LLD archives, run `CC=musl-gcc sh compiler/check.sh --musl-core --release`. It builds static and dynamic Rust CLIs and language servers, tests the CLI and language server, and links and runs static and dynamic C clients. The dynamic Rust builds alias the target's static `libunwind.a` as `libgcc_s` and `libgcc_eh` at link time. The check runs a panic-unwinding probe and verifies that each dynamic executable uses the musl loader and only musl libc. The static executables have no interpreter or shared dependency. This check does not exercise the optional native backends.

Run `sh compiler/check.sh --musl --release` on a machine that can run both builds. The script runs the backend checks and inspects the CLI, the example above and the C test client with `readelf`. The static programs must have no interpreter or shared dependencies. Each dynamic program must use the musl loader and list only musl libc. With the same LLVM and LLD build, the two CLIs must produce identical bytes for `addTwo` on both targets. Both builds of the C example must produce the same Wasm module for `answer`.

For [reproducible builds](compilation.md#reproducible-builds), pin the exact linker build. Two distributions can ship the same LLD version with different vendor labels. If native outputs differ, `readelf -p .comment` shows the label. That section counts toward the comparison even when the machine code is identical.

## Exporting several functions together

A library can offer addition and subtraction in the same binary. Return a record from the entry unit and choose its public functions in the build request. This [example](../examples/arithmetic-exports.sigmal) also includes a signed byte function, a computed constant and a field the caller keeps private.

```sigmal
{{#include ../examples/arithmetic-exports.sigmal}}
```

The prototype accepts repeated `--export NAME=SPEC` arguments. Put the first one immediately after the output format. Each name selects a text field and supplies its public function name. Use up to 255 ASCII letters, digits or underscores, starting with a letter. The adapter reserves `main` and `memory`. To rename a field for the ABI, return a record such as `&{ signed_byte = .report.signed; }`.

An arity such as `2` uses `U32` for every argument and the result. Use a [scalar signature](#passing-a-floating-point-value-across-a-call) for other types.

```sh
src=book/src/examples/arithmetic-exports.sigmal
set -- --export add=2 --export difference=2 --export 'echo=I8->I8' --export answer=0
target/release/sigmalc ir "$@" < "$src"
```

The compiler checks the whole unit once. It projects the requested fields in order and emits four definitions into one LLVM module. The definition of `answer` returns `42`. The field `private` has type `Nat` and needs no machine representation because the request omits it. Asking for `--export private=0` fails because a zero-argument word function must return `U32`. A missing name, a duplicate or a wrong signature anywhere in the list prevents delivery of the entire artifact.

With [both backends enabled](#building-the-embedded-backends), keep the same arguments and change the output format.

```sh
target/release/sigmalc wasm32 "$@" < "$src" > arithmetic.wasm
target/release/sigmalc x86_64 "$@" < "$src" > libarithmetic.so
wasm-interp arithmetic.wasm -r add -a i32:40 -a i32:2
wasm-interp arithmetic.wasm -r answer
```

Both calls return `42`. Use `wasm32-object` or `x86_64-object` to stop after emitting the relocatable object.

### Exporting checksums together

A caller can checksum a whole buffer with `sum` or pass the previous result to `update` as a seed. Both functions take a [borrowed slice](#folding-a-borrowed-byte-slice). The scalar function `combine` adds two partial sums modulo 2³².

```sigmal
{{#include ../examples/checksum-exports.sigmal}}
```

Use `bytes` for the slice alone and `bytes/1` for the slice followed by one `U32`. Each fold can take up to 62 words after the slice. For IR, choose the target so the compiler can set the width of the byte count.

```sh
src=book/src/examples/checksum-exports.sigmal
set -- --export sum=bytes --export update=bytes/1 --export combine=2
target/release/sigmalc wasm32-ir "$@" < "$src"
target/release/sigmalc wasm32 "$@" < "$src" > checksums.wasm
target/release/sigmalc x86_64 "$@" < "$src" > libchecksums.so
wasm-interp checksums.wasm -r update -a i32:65536 -a i32:0 -a i32:42
```

The empty slice at the end of Wasm memory leaves the seed at `42`. In the [Rust kernel](#supplying-source-at-boot), pass the same arguments to `sh compiler/run-guest.sh`. The small kernel can emit `wasm32-ir` and `x86_64-ir`. The kernel with LLVM and LLD can also produce the two linked images.

### Binding operations to each export

A single library can read and write a byte. In this [example](../examples/byte-access.sigmal), `peek` reports the byte it read. `poke` stores the new byte before reporting it. The caller chooses how each function reports the value.

```sigmal
{{#include ../examples/byte-access.sigmal}}
```

Each `--export` starts a new set of [operation bindings](#calling-foreign-functions-in-sequence). The bindings must match that field’s whole operation record. Pure fields and `bytes` fields take no operation bindings. Supply `--unit`, `--object` and `--max-link-bytes` for the build as a whole.

```sh
src=book/src/examples/byte-access.sigmal
set -- --export peek=1 --load-u8 access --callback-u32 report/1 \
       --export 'poke=U32,U8->U32' --callback 'report=U32->U32' --store-u8 access \
       --export sum=bytes
target/release/sigmalc x86_64 "$@" < "$src" > libaccess.so
target/release/sigmalc wasm32 "$@" < "$src" > access.wasm
cc book/src/examples/byte-access.c ./libaccess.so -o call-access
./call-access
```

Pointer arguments start over at each export and follow the order of its bindings. Here `report` takes a function pointer and a state pointer. `access` needs one base pointer. The ordinary scalar parameters come last.

| Export | Argument order |
| --- | --- |
| `peek` | base, callback, state, offset |
| `poke` | callback, state, base, offset, byte |
| `sum` | base, length |

The [C caller](../examples/byte-access.c) and [Wasm caller](../examples/byte-access.wast) use a callback that adds the byte at the state pointer to the reported word. For `peek`, the state holds `25` and the input holds `17`, giving `42`. For `poke`, the caller grants the callback read access to the byte being written and uses its address as the state pointer. Storing `255` before the callback gives `510`. A subsequent call to `sum` reads both bytes and returns `272`.

The Wasm instance exports a [growable function table](#calling-from-another-wasm-instance) and the [fixed one-page memory](#folding-a-borrowed-byte-slice). The caller can change the buffer between folds. It must keep the borrowed bytes stable throughout each fold, including across any reentry. Only `peek` and `poke` can call the callback. The fold’s step is pure.

### Sharing a linked function

Both fields can also call one external function. Compile the provider, then supply its object once.

```sh
printf '.machine.wrapAdd 1\n' | target/release/sigmalc wasm32-object report 1 > report.o
target/release/sigmalc wasm32 --export peek=1 --load-u8 access --call-u32 report/1 \
    --export 'poke=U32,U8->U32' --call 'report=U32->U32' --store-u8 access \
    --object report=report.o < book/src/examples/byte-access.sigmal > linked.wasm
```

Both fields declare `report : U32 -> U32`. The compiler emits one declaration. A linked name must have the same scalar parameter and result types everywhere, even when two types use the same machine width. A linked name must differ from every selected export name. RAM and callback keys belong to the individual field. For example, the two `access` keys above have different signatures.

The [Wasm caller](../examples/byte-access-linked.wast) stores `255` with `poke` and reads it back with `peek`. Both calls return `256`. A Wasm byte fold needs a self-contained entry object, so this link with `report.o` omits `sum`. A saved Wasm object can still contain all three functions. Selecting just `peek` at link time permits `report.o`. On x86-64 the [C caller](../examples/byte-access.c) built with `-DLINKED_REPORT` uses all three functions together.

For a nullary linked call in a record, use `--call-u32 name/0` with the corresponding continuation. The `--import-u32` shortcut applies only to single-function requests.

### Selecting fields from Rust and C

For a Rust caller, `source` holds the [arithmetic record](../examples/arithmetic-exports.sigmal). The request below selects only `add` and `echo`. The fields can also belong to a nominal record. The compiler uses the same projections as Sigmal source, including substitution of earlier fields into dependent field types.

```rust,ignore
use sigmal::{Compiler, Export, RecordExports, Scalar, Target};

let unit = Compiler::new().check(source)?;
let exports = RecordExports::new(vec![
    Export::new("add", 2).with_scalars(&[Scalar::U32, Scalar::U32], Scalar::U32)?,
    Export::new("echo", 1).with_scalars(&[Scalar::I8], Scalar::I8)?,
])?;
let image = exports.link(&unit, Target::Wasm32)?;
```

For the [checksum record](#exporting-checksums-together), pass `sigmal::FieldExport` values to `RecordExports::from_fields`. Use `FieldExport::ByteFold { name: "update", words: 1 }` for the seeded fold and `FieldExport::Scalar` for a scalar binding. For a [buffered runtime `Nat`](#passing-an-arbitrary-runtime-nat) field, use `FieldExport::Nat { name: "bump", arity: 1 }` or arity 2. Call `exports.llvm_ir_for(&unit, target)` to emit IR. The target-independent `llvm_ir` method accepts only scalar fields. The first emitter rejects a Wasm selection containing both kinds of field: the fold fixes memory to one page, while the buffered entry needs growable memory for arbitrary input lengths. This also keeps saved-object links from selecting an incompatible pair without a Nat marker.

Use `LinkOptions::link_record` to keep the [owned artifact](#keeping-or-borrowing-an-artifact) or limit its size. For [per-field operations](#binding-operations-to-each-export), apply `with_operation`, `with_callback` and `with_call` to each `BoundExport` before passing it to `RecordExports::new`. Pass any trusted dependencies to `LinkOptions::link_record_with` in an `unsafe` block.

To relink saved objects, pass the names to `LinkOptions::link_object_exports`. The first input must be a relocatable object defining every requested function. A later input cannot supply a missing entry. These name checks apply to the trusted entry object and cannot establish the original Sigmal types. On ELF, a saved object may expose other visible symbols too. Select the fields when generating the object to control which functions it contains.

In C, pass an array of `sigmal_field_export` to `sigmal_build_exports_into`. Each entry contains two byte ranges, the name and the signature. The last signature byte gives the result type. For `echo` both bytes are `SIGMAL_I8`. For `update` use `{ SIGMAL_BYTES, SIGMAL_U32, SIGMAL_U32 }`. The first tag represents both the pointer and the length. For a buffered `Nat` field, use `{ SIGMAL_NAT, SIGMAL_NAT }` or three `SIGMAL_NAT` tags for two arguments. The [buffer contract](#passing-an-arbitrary-runtime-nat) is the same as for a single buffered entry. Folds and buffered `Nat` fields require a target even for `SIGMAL_IR`. Leave the request’s single name, arity and import empty. With this entry point only custom executable links accept extra link inputs. The call uses the same [source resolver](#reading-source-on-demand) and [delivery options](#keeping-or-borrowing-an-artifact) as `sigmal_build_into`. For `SIGMAL_LINK_OBJECTS`, supply a trusted entry object, any supplemental inputs, empty signatures and a null source resolver.

For operation bindings in C, use `sigmal_build_bound_exports_into`. Each `sigmal_bound_field_export` holds the field descriptor, a pointer to its `sigmal_typed_binding` array and the number of bindings. Use the same [operation tags](#calling-c-with-different-scalar-types) as for `sigmal_build_typed_into`. Supply a null pointer and zero count for a pure field, byte fold or buffered `Nat` field. On a link request, `request.objects` supplies the trusted dependencies shared by the fields. A Wasm byte fold still requires a single input.

## Linking a separately compiled function

The [entry unit](../examples/return-word.sigmal) returns the word it receives.

```sigmal
{{#include ../examples/return-word.sigmal}}
```

To export `answer()`, bind the first parameter to the result of calling `other()`. The host chooses the binding. The source checker still checks the function for every `U32`. It never runs `other` or assumes that it returns a particular value.

Build the [definition of `other`](../examples/answer.sigmal) separately, then supply its object to the linker.

```sh
cli=target/release/sigmalc
"$cli" wasm32-object other 0 < book/src/examples/answer.sigmal > other.o
"$cli" wasm32 answer 0 --import-u32 other --object provider=other.o \
    < book/src/examples/return-word.sigmal > answer.wasm
wasm-interp answer.wasm -r answer
```

The last command prints `answer() => i32:42`. Use `x86_64-object` and `x86_64` for an ELF build. The CLI opens `other.o` when the compiler requests `provider` after emitting the entry object. The library receives the logical key and the bytes. Supply additional `--object KEY=PATH` arguments in link order. An additional input can be an indexed, self-contained GNU archive of relocatable objects for that target. LLD selects only the members it needs. The first input in a saved link must still be a relocatable object defining the requested export. The compiler rejects thin archives, missing indices, bitcode and wrong-target members before linking.

This binding supports one external function with the C signature `uint32_t other(void)` or the Wasm signature `() -> i32`. The exported function calls it once per invocation, even if the Sigmal function ignores the result or uses it twice. The export arity counts the remaining `U32` parameters. The names must differ and follow the [export restrictions](#what-the-prototype-accepts). The binding author must check the external signature. An ELF symbol alone cannot establish the C prototype. The hosted test uses a C function that increments a counter on each call. Both a continuation that adds the word to itself and one that always returns `7` must advance the counter exactly once.

### Running one program on Linux and QEMU

The [greeting](../examples/greeting.sigmal) writes `OK` and a newline. It returns 42 if all three writes succeed and 1 at the first failure.

```sigmal
{{#include ../examples/greeting.sigmal}}
```

The program describes each request by calling `io.emitByte` with a word and a continuation. A reply of 1 lets the program continue. The [proof](../examples/greeting-proof.sigmal) uses a handler that records every attempted byte. It allows zero, one, two or three successful writes. With a budget of one, for example, the program tries `O`, tries `K`, then returns 1 without requesting the newline.

Build the [x86-64 backend](#choosing-an-output-target) and run these commands on x86-64 Linux.

```sh
cli=target/release/sigmalc
program=book/src/examples/greeting.sigmal
"$cli" check --unit "greeting=$program" < book/src/examples/greeting-proof.sigmal
"$cli" x86_64-exe run 0 --startup linux --call-u32 emitByte/1 < "$program" > greet
chmod +x greet
status=0
./greet || status=$?
test "$status" -eq 42
```

The `linux` adapter calls `run()` and passes its result to the Linux exit system call. For each `emitByte` it makes one write of the low byte to file descriptor 1. It replies 1 if the syscall returns 1 and 0 for any other return. The test closes standard output before launching the program and checks that it exits with status 1. The adapter leaves signal handling to the process.

To build the same program inside a [Rust compiler kernel](#booting-a-rust-kernel-in-qemu), choose `qemu-pvh`. The host supplies only the source and the binding options. It saves the resulting ELF image and starts a fresh VM with that image as its kernel.

```sh
sh compiler/run-guest.sh x86_64-exe run 0 --startup qemu-pvh --call-u32 emitByte/1 \
    < book/src/examples/greeting.sigmal > greet.elf
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel greet.elf \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio || status=$?
test "$status" -eq 85
```

The PVH adapter switches to long mode and calls `run()`. It sends the low byte of each request to port `0xe9` and replies 1. The console device gives no delivery acknowledgment. The final word goes to the debug exit device at `0xf4`. QEMU prints `OK` and exits with status 85 for the Sigmal result 42. To build the image on the host, replace `sh compiler/run-guest.sh` with `target/release/sigmalc`.

Both adapters require a single export named `run` with no arguments and a `U32` result. For a [pure program](../examples/answer.sigmal), omit `--call-u32 emitByte/1`. A [repeat field](#repeating-a-server-step) can restart either program with no scalar arguments. For other operations, signatures, or additional objects, [supply your own startup code](#linking-a-static-executable). The names `run` and `emitByte` belong to these two bindings. Neither name has a special meaning in the language.

In Rust, pass the checked greeting to `link_program`. The compiler checks the binding, supplies the startup bytes and enforces the output limit without calling an object provider.

```rust,ignore
use sigmal::{Export, LinkOptions, Startup};
let entry = Export::new("run", 0).with_calls(&[("emitByte", 1)])?;
let image = LinkOptions::default().link_program(Startup::Linux, &entry, &checked)?;
```

Choose `Startup::QemuPvh` to produce the boot image. In C, use `SIGMAL_LINK` with `SIGMAL_X86_64_LINUX` or `SIGMAL_X86_64_QEMU_PVH`. Set the export name to `run`, leave the arity and object count at zero and pass one `SIGMAL_CALL_U32` binding for `emitByte` with arity 1 to `sigmal_build_operations`.

### Building a Windows x86-64 DLL

Enable `llvm-coff` to emit COFF objects and link PE32+ DLLs from checked Sigmal source. The feature includes `llvm-x86`. Like `llvm-uefi`, it needs the matching LLD source tree at `LLD_SOURCE` to build the in-memory COFF writer. The linker adds no entry point, import library, manifest, default library or Windows SDK. Use this path for code that needs no DLL initialization. It supplies `_fltused` for compiler-generated floating-point code. Other runtime helpers must come from explicit trusted link inputs. Supplemental inputs may include indexed, self-contained archives of COFF objects in COFF or GNU format, such as import libraries; thin archives are rejected. A trusted object's linker directives may add exports beyond those requested by the Sigmal caller. [Cross-target link inputs](compilation.md#cross-linking-windows-and-macos-without-a-vendor-sdk)

```sh
cargo build --locked --offline --release --workspace --features cli,llvm-coff
target/release/sigmalc windows-x86_64 addTwo 'U32->U32' \
    < book/src/examples/add-two.sigmal > add-two.dll
llvm-readobj-20 --coff-exports --coff-imports add-two.dll
```

The image exports `addTwo`, has no imports, and records a zero timestamp. Use `windows-x86_64-object` for a relocatable COFF object. Rust callers select `Target::WindowsX86_64`; C callers select `SIGMAL_WINDOWS_X86_64` with `SIGMAL_OBJECT`, `SIGMAL_LINK` or `SIGMAL_LINK_OBJECTS`. The [two-object test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/windows.rs) links a checked function that calls a second checked object. Run `sh compiler/check.sh --uefi` to include its Rust and C checks. Set `CLANG` if the Clang executable is not in LLVM's binary directory.

### Building a Windows x86-64 console executable

This [Sigmal entry](../examples/windows-process.sigmal) requests `ExitProcess 42` through an explicit OS operation record. The `--call` binding maps that operation to the Win32 import. The checked source is total. At the foreign boundary, `ExitProcess` ends the process instead of returning a `Unit` reply to its continuation.

```sigmal
{{#include ../examples/windows-process.sigmal}}
```

With `llvm-coff` enabled, generate the import library from a declaration in the book, then link the checked source. The build needs no Windows SDK or C entry object.

```sh
split-file book/src/examples/hosted-target-inputs.txt windows-inputs
llvm-dlltool -m i386:x86-64 -d windows-inputs/kernel32.def -l kernel32.lib
target/release/sigmalc windows-x86_64-exe sigmal_entry '->Unit' \
    --call 'ExitProcess=U32->Unit' --object kernel32=kernel32.lib \
    < book/src/examples/windows-process.sigmal > answer.exe
llvm-readobj --file-headers --coff-imports answer.exe
```

The compiler also accepts a trusted [C entry adapter](../examples/windows-exit.c) that calls the checked [answer function](../examples/answer.sigmal). Compile it for the Windows ABI and supply it as a separate object.

```sh
clang --target=x86_64-pc-windows-msvc -std=c11 -O2 -ffreestanding \
    -fno-stack-protector -funwind-tables -c book/src/examples/windows-exit.c -o entry.obj
target/release/sigmalc windows-x86_64-exe answer 0 \
    --object entry=entry.obj --object kernel32=kernel32.lib \
    < book/src/examples/answer.sigmal > answer.exe
llvm-readobj --file-headers --coff-imports answer.exe
```

Both images have a console subsystem, a code entry, and an import of `KERNEL32.dll!ExitProcess`. Neither example adds a PE export table or an implicit library. A Windows process entry must arrange to terminate; a returning entry would violate that contract. The compiler checks the image shape but cannot prove how a foreign function behaves. [Windows entry-point selection](https://learn.microsoft.com/en-us/cpp/build/reference/entry-entry-point-symbol?view=msvc-170)

`windows-x86_64-exe --link-objects` can relink a saved Sigmal object with the same explicit inputs. Rust callers use `LinkOptions::link_windows_executable` or `link_windows_executable_objects`; C callers use `SIGMAL_WINDOWS_X86_64_EXE` with `SIGMAL_LINK` or `SIGMAL_LINK_OBJECTS`. The [compiler gate](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/windows.sh) checks both entries, a byte-identical relink, missing imports, and a wrong-architecture archive. Runtime execution of these compiler-produced images remains to be checked on Windows or Wine.

### Building an x86-64 UEFI application

In this [firmware example](../examples/firmware-status.sigmal), Sigmal chooses a status from the signature of the EFI system table. The program deliberately returns `EFI_ABORTED` on a match so the parent can tell whether the child ran.

```sigmal
{{#include ../examples/firmware-status.sigmal}}
```

The entry adapter in `compiler/native/uefi.ll` receives the image handle and system table pointer from [UEFI](https://uefi.org/specs/UEFI/2.11/04_EFI_System_Table.html#efi-image-entry-point). If either is null, it returns `EFI_INVALID_PARAMETER`. Otherwise it reads the first aligned 64-bit word in the table, calls `run` with that word and returns the status unchanged. The firmware must supply a readable table. Sigmal receives only the signature.

Enable `llvm-uefi` on an [x86-64 backend build](#building-the-embedded-backends). The feature includes `llvm-coff` and `llvm-x86`. It also needs `liblldCOFF.a` and the LLVM components `libdriver`, `windowsdriver`, `windowsmanifest` and `debuginfopdb`. A static libxml2 built with XZ support needs `liblzma.a`. Set `LLD_SOURCE` to the matching LLD source tree containing `COFF/Writer.cpp`. The build uses `llvm-tblgen` from LLVM’s binary directory unless you set `LLVM_TABLEGEN`. These extra inputs let the build [make an output allocation failure recoverable](compiler-library.md#returning-a-complete-artifact). The tests use [LLVM and LLD 20.1.8](https://github.com/llvm/llvm-project/releases/tag/llvmorg-20.1.8).

```sh
cargo build --locked --offline --release --workspace --features cli,llvm-uefi
target/release/sigmalc x86_64-exe run 'U64->U64' --startup uefi \
    < book/src/examples/firmware-status.sigmal > child.efi
```

The library emits the function and the adapter in one COFF object. The embedded linker produces an unsigned PE32+ EFI application with a zero timestamp. The link accepts no additional objects and needs no Windows SDK. The only optional operation is [console output](#writing-to-the-firmware-console). Ordinary `x86_64-object` output remains ELF. To include Wasm in the same compiler, build with `--features cli,llvm,llvm-uefi`.

```rust,ignore
use sigmal::{Export, LinkOptions, Scalar, Startup};
let entry = Export::new("run", 1).with_scalars(&[Scalar::U64], Scalar::U64)?;
let image = LinkOptions::default().link_program(Startup::Uefi, &entry, &checked)?;
```

In C, pass `SIGMAL_LINK`, `SIGMAL_X86_64_UEFI`, the name `run` and arity 1 to `sigmal_build_scalars_into`. Both signature bytes are `SIGMAL_U64`. Use `sigmal_link_into` to set the [output limit](#limiting-the-linked-image). Run `sh compiler/check.sh --uefi` for the hosted checks. Add `--musl` to compare static and dynamic builds.

#### Writing to the firmware console

The [console program](../examples/firmware-console.sigmal) checks the table signature, then writes `Sigmal42` followed by CR and LF. It stops on the first nonzero reply, including a warning, and returns that status to its caller. The text is a constant. The compiler reduces the list traversal and the conversion from each scalar to a word, leaving ten conditional calls.

```sigmal
{{#include ../examples/firmware-console.sigmal}}
```

Bind the operation explicitly. The [signature-only program](#building-an-x86-64-uefi-application) still works without a console.

```sh
target/release/sigmalc x86_64-exe run 'U64->U64' --startup uefi \
    --callback 'outputChar=U32->U64' < book/src/examples/firmware-console.sigmal > console.efi
```

The adapter passes a callback and its state to `run`. Sigmal receives the [operation record](#calling-c-with-different-scalar-types). The adapter keeps the system table pointer private. Only an `outputChar` request can reach [the firmware console](operating-systems.md#borrowing-the-firmware-console). Checking the program, reducing it and generating the image perform no output requests.

In Rust, add the callback to the scalar binding before linking.

```rust,ignore
use sigmal::{Export, LinkOptions, Scalar, Startup};
let entry = Export::new("run", 1)
    .with_scalars(&[Scalar::U64], Scalar::U64)?
    .with_callback("outputChar", &[Scalar::U32], Scalar::U64)?;
let image = LinkOptions::default().link_program(Startup::Uefi, &entry, &checked)?;
```

In C, use `sigmal_build_typed_into` with the same request and two-byte entry signature as for the pure program. Pass one `sigmal_typed_binding` with the name `outputChar`, kind `SIGMAL_CALLBACK` and signature bytes `SIGMAL_U32, SIGMAL_U64`. Startup supplies the function and state. The [guest C caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/caller.c) compares the linked bytes with the Rust result.

The [proof](../examples/firmware-console-proof.sigmal) replaces the console with a pure handler that records the attempted characters and final status. It checks a bad signature with no writes, a warning at the first character, a device error at the second and the complete greeting. Changing `False => done status` to `False => done 0` breaks the proof.

```sh
target/release/sigmalc prove --unit program=book/src/examples/firmware-console.sigmal \
    < book/src/examples/firmware-console-proof.sigmal > console.cbor
```

#### Loading the guest's output in firmware

Build the [compiler kernel](#booting-a-rust-kernel-in-qemu) with the EFI adapter. The Rust and C callers link both applications. For the signature-only program they test a budget one byte short and retry at the exact limit. The Rust caller also refuses a real allocation. The test checks that the failed requests release their storage.

```sh
SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh
SIGMAL_GUEST_TARGET=uefi sh compiler/run-guest.sh x86_64-exe run 'U64->U64' \
    --startup uefi < book/src/examples/firmware-status.sigmal > child.efi
```

To run the child, install the Rust target `x86_64-unknown-uefi`. Set `R_EFI_DIR` to the unpacked `r-efi` 5.3.0 crate and `OVMF_CODE` and `OVMF_VARS` to the [firmware and variable store template](operating-systems.md#replaying-the-parent-and-child-in-qemu). The image policy must permit the unsigned fixture. Run `sh compiler/check-uefi.sh` with the kernel and static CLI from the preceding build. To try a smaller compiler guest, export `SIGMAL_GUEST_RAM_MIB=96` before building it and keep that setting for both scripts. Both 96 and 128 MiB worked in the tests. The separate OVMF guest uses 128 MiB.

The script gives the source to the compiler guest and compares its output with the static CLI’s. A second VM boots a Rust parent under OVMF. The parent loads the child from memory, checks the returned status and rejects an invalid image. QEMU exits with 85. Changing one digit of the signature in Sigmal still lets the child load, but it changes its return value. The parent reports the mismatch and QEMU exits with 25.

The script then runs the console application on an OVMF build that sends console output to the first serial port. The parent expects `EFI_SUCCESS`. The test checks the last ten bytes of the serial log, including CR and LF. The [host test](operating-systems.md#borrowing-the-firmware-console) exercises failures that a working console rarely produces.

### Linking a static executable

Use `x86_64` for a shared library and `x86_64-exe` for a static ELF executable. Both use the same x86-64 object code. An executable needs a startup object that defines `_start`. You can [select a built-in adapter](#running-one-program-on-linux-and-qemu) or provide one as shown below. The adapter decides how to call the Sigmal function and what to do with its result.

On x86-64 Linux, the [startup code](../examples/linux-entry.S) passes 40 to `addTwo` and uses the returned 42 as the process exit status.

```sh
cc -c book/src/examples/linux-entry.S -o start.o
target/release/sigmalc x86_64-exe addTwo 1 --object entry=start.o \
    < book/src/examples/add-two.sigmal > add-two
chmod +x add-two
status=0
./add-two || status=$?
test "$status" -eq 42
```

Only the adapter depends on Linux. The same Sigmal source can [boot on QEMU](#booting-an-executable-built-by-the-guest) with a different adapter. A [second Linux example](operating-systems.md#a-static-x86-64-linux-executable) passes the process argument count to a function with signature `U64->U32`.

Supply trusted x86-64 relocatable objects in link order. The linker expects one strong global `_start` definition pointing inside executable code. It rejects missing, weak, duplicate and data definitions. It adds no runtime or libraries. Before returning the image it checks that the ELF entry lies in a file-backed executable segment and rejects interpreter and dynamic segments. The adapter must satisfy the platform’s entry contract and the ABI of every function it calls. Checking the symbol cannot establish either property.

In Rust, pass the startup object and any other dependencies through [the same buffer interface](#reading-objects-on-demand) as for shared libraries. Here `startup` borrows the bytes of `start.o` and `checked` holds the result of checking `add-two.sigmal`.

```rust,ignore
use sigmal::{ExecutableExports, Export, LinkInput, LinkOptions};
let add = Export::new("addTwo", 1).with_calls(&[])?;
let objects = [LinkInput { key: "entry", bytes: Some(startup) }];
// The startup object comes from the matching trusted assembler and calls addTwo as U32 -> U32.
let image = unsafe {
    LinkOptions::default().link_executable(ExecutableExports::Function(&add), &checked, &objects)?
};
```

Use `ExecutableExports::Record` for a selection of fields or `ExecutableExports::ByteFold` for a byte fold. With saved objects, call `LinkOptions::link_executable_objects` with the function names and the complete input list. The first object must define those functions. In C, select `SIGMAL_X86_64_EXE` on a `SIGMAL_LINK`, `SIGMAL_BYTES_LINK` or `SIGMAL_LINK_OBJECTS` request. Both APIs accept [object providers and output size limits](#reading-objects-on-demand).

### Linking buffers with Rust and C

Use trusted toolchain outputs. LLVM and LLD parse the bytes inside the calling process. The compiler rejects [wrong formats and targets](compiler-library.md#when-a-build-requires-a-relocatable-object) before passing objects to LLD. It gives the linker generated names, so a key such as `@provider` cannot turn into a response file.

```rust,ignore
let binding = sigmal::Export {
    name: "answer",
    arity: 0,
    import_u32: Some("other"),
};
let target = sigmal::Target::Wasm32;
let entry = binding.object(&checked, target)?;
let inputs = [
    sigmal::LinkInput { key: "entry", bytes: Some(&entry) },
    sigmal::LinkInput { key: "provider", bytes: Some(&other) },
];
// Both objects came from this build's trusted compiler.
let image = unsafe { sigmal::link_objects(target, "answer", &inputs)? };
```

Here `checked` is the checked entry unit and `other` holds the provider object. To emit and link in one request, call `unsafe { binding.link(&checked, target, &inputs[1..]) }`. Use `None` for a missing object. A present empty buffer is an invalid object.

In C, zero-initialize a [`sigmal_request`](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/sigmal.h). Set `import_u32` to the external name for IR, object or linked output. For `SIGMAL_LINK`, pass only the dependencies in `objects`. To reuse a saved entry, select `SIGMAL_LINK_OBJECTS` and put the entry first. Leave the source, units, import name and arity empty on this second route. The [guest C caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/caller.c) exercises both routes through `sigmal_build`.

### Reading objects on demand

Suppose the kernel has kept the entry object and can read the object for `other` only in small chunks. Give the entry its bytes and leave the second buffer absent. A `LinkOptions` provider fills that slot. The example uses a slice for storage so you can run it with the objects above.

```rust,ignore
let plan = [
    sigmal::LinkInput { key: "entry", bytes: Some(&entry) },
    sigmal::LinkInput { key: "provider", bytes: None },
];
let mut read = |key: &str, offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
    if key != "provider" {
        return Err(sigmal::ProviderError::Missing);
    }
    for part in other.chunks(17) {
        offer(part)?;
    }
    Ok(())
};
let options = sigmal::LinkOptions {
    provider: Some(&mut read),
    provider_bytes: other.len(),
    output_bytes: image.len(),
};
// Both objects came from the same trusted compiler as before.
let linked = unsafe { options.link_objects(target, "answer", &plan)? };
assert_eq!(linked.as_bytes(), image);
```

The library requests each absent buffer in link order. It skips supplied buffers, including empty ones. The provider can reuse a chunk as soon as `offer` returns. The library keeps the assembled objects in memory through the link. It finishes the reads before entering LLD, so a provider can start a nested link. Keep the [snapshot](compilation.md#one-snapshot-from-resolution-through-linking) fixed through source resolution and object reads.

| Provider outcome | Link result |
| --- | --- |
| Confirmed absence before any offer | Missing input, with the key |
| A failed read, or absence reported after an offer | Provider failure, even if the bytes already form a valid object |
| Successful read of zero bytes | Object format error, with the key |
| Success after the library refused a chunk | The refusal still fails the request |

To emit and link in one request, create fresh options and call `options.link(&binding.with_calls(&[])?, &checked, target, &plan[1..])` in an unsafe block. The compiler emits the entry before calling the object provider. For a self-contained byte fold, call `options.link_byte_fold(fold_export, &checked_fold, target)` with a fold export that has no imports.

In C, use `sigmal_link_into` with the same [delivery descriptor](#keeping-or-borrowing-an-artifact) as `sigmal_build_into`. For a saved entry, set `request.operation` to `SIGMAL_LINK_OBJECTS`. A null `contents` requests the corresponding key. A pointer to a zero-length descriptor supplies an empty object.

```c
sigmal_link_options options = {
    .read_object = read_object, .ctx = store,
    .provider_bytes = input_budget, .output_bytes = image_budget
};
sigmal_status status = sigmal_link_into(&request, NULL, options, delivery);
```

The callback takes the storage context, the UTF-8 key, an offer function and its sink. Use the full key length, including any embedded zero. Follow the [source callback rules](#reading-source-on-demand) for offering chunks and reporting completion. For `SIGMAL_LINK`, you can pass a source resolver as the second argument and supply either an operation table or a scalar signature in the options. `SIGMAL_BYTES_LINK` takes only the source inputs and the output limit.

### Limiting the linked image

`provider_bytes` counts the bytes of all chunks from the object provider in one request. `output_bytes` counts the final image. Both limits are inclusive. Rust defaults to `usize::MAX` for each. In C, set each unused limit to `SIZE_MAX`. Zero allows zero bytes.

The linker checks the output limit before allocating the image. Alignment padding, already supplied link inputs, LLVM’s intermediate object and compiler working memory fall outside these budgets. Exceeding either limit reports `ErrorKind::Backend` in Rust or `SIGMAL_REQUEST_FAILED` in C. No artifact reaches the destination. A caller can retry with a larger budget. [How LLD writes the buffer](compiler-library.md#returning-a-complete-artifact)

In the CLI, `--max-link-bytes` sets the output limit. This example uses the exact length of the first module.

```sh
size=$(wc -c < answer.wasm | awk '{print $1}')
"$cli" wasm32 answer 0 --import-u32 other --object provider=other.o \
    --max-link-bytes "$size" < book/src/examples/return-word.sigmal > again.wasm
cmp answer.wasm again.wasm
```

### Keeping or borrowing an artifact

A linker can take its entry object straight from an earlier request. With an owned result the object stays readable until you release it, even if another request fails in the meantime. Use borrowed delivery if you only need the bytes for one call.

In Rust, `link_artifact` returns an `Artifact` that owns the buffer LLD wrote. Borrow it with `as_bytes` or use `deliver` to lend the bytes to a receiver once. `deliver` releases the buffer when the receiver returns and passes its `Result` through unchanged. This example needs the `llvm` feature.

```rust,ignore
use sigmal::{Compiler, Target};

let unit = Compiler::new().check(b"answer : .machine.U32 = 42; answer")?;
let link = || unit.link_artifact("answer", 0, Target::Wasm32);
let module = link()?;
let delivery = link()?.deliver(|bytes| {
    (bytes == module.as_bytes()).then_some(()).ok_or("images differ")
});
assert_eq!(delivery, Ok(()));
drop(unit);
assert!(module.as_bytes().starts_with(b"\0asm"));
```

For saved objects, use `Artifact::link_objects`. For a bound entry or a byte fold, use `BoundExport::link_artifact` or `Export::link_byte_fold_artifact`. To keep an object or IR the same way, pass the object vector or `ir.into_bytes()` to `Artifact::from`. The older link methods return `Vec<u8>`. Like `Artifact::into_vec`, they may need to move the bytes to the front of the allocation.

In C, `sigmal_build_into` accepts the same request as `sigmal_build` plus an optional [resolver](#reading-source-on-demand), an optional [operation table](#passing-ram-and-callbacks-to-a-function) and a delivery descriptor. For proof, IR, object or linked output, choose one destination. For `SIGMAL_CHECK`, leave both destinations null. Always supply a diagnostic receiver. It runs once on failure with empty output and the failure status.

Here `request` asks for a linked module, `report` is a `sigmal_receiver` and `consume` finishes reading before it returns.

```c
sigmal_artifact *module = NULL;
sigmal_delivery delivery = { .out = &module, .diagnostic = report, .ctx = ctx };
sigmal_status status = sigmal_build_into(&request, NULL, NULL, 0, delivery);
if (status == SIGMAL_OK) {
    size_t length;
    const unsigned char *data = sigmal_artifact_view(module, &length);
    consume(data, length);
    sigmal_artifact_release(module);
}
```

Give each owned build a fresh slot. On failure the slot holds `NULL`. Releasing a live handle ends every borrow of its bytes. Release it exactly once, through the library that issued it, on the calling thread. Keep the library and allocator available until then. [Handle lifetime](compiler-library.md#reading-and-releasing-an-owned-result)

For a borrowed result, leave `out` null and set `accept` to a function taking `void *ctx` and `sigmal_bytes`. Return `SIGMAL_OK` to accept. Any other return value causes `SIGMAL_REQUEST_FAILED`. The receiver runs after the backend releases its lock. The [C tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/test.c) start a second build inside the receiver and verify that the first bytes stay readable.

## Calling foreign functions in sequence

A device returns a sample for a port. If the sample is zero, leave the saved word alone. Otherwise add a bias and send the result to that port. In both cases ask the device for the saved word.

```sigmal
{{#include ../examples/port-transfer.sigmal}}
```

The program takes a result type `R`, a function `done` that returns a word to the caller and a record of operations. An operation takes its word arguments followed by a continuation of type `U32 -> R`. For example, `samplePort` passes its answer to the function that tests for zero. The continuation of `sendWord` ignores the acknowledgement. The write must still happen before `finishTransfer`.

### Checking the program with a model

A [pure model](../examples/port-proof.sigmal) clears the low bit of the port number to obtain its sample. Ports zero and one both give a zero sample. It chooses `R = U32 -> U32` so the saved word travels through each step as an ordinary argument. A write passes the new word to the rest of the computation. A read passes the current word.

```sigmal
{{#include ../examples/port-proof.sigmal}}
```

The two equations cover every bias and initial saved word at ports one and forty. They establish properties of this handler. The [C test provider](../examples/port-provider.c) separately checks the call order and port number.

### Linking the device

Use a CLI [built with LLVM](#building-the-embedded-backends), Clang with wasm32 support and WABT. Each `--call-u32 NAME/ARITY` supplies a field of the operation record. The name also identifies the linker symbol. Only the word arguments cross the foreign ABI. For example, `sendWord/2` designates a function of type `uint32_t sendWord(uint32_t, uint32_t)`. Its result goes to the continuation in the generated code.

```sh
cli=target/release/sigmalc
src=book/src/examples/port-transfer.sigmal
"$cli" check --unit "transfer=$src" < book/src/examples/port-proof.sigmal
set -- transfer 2 --call-u32 samplePort/1 --call-u32 sendWord/2 --call-u32 finishTransfer/0
"$cli" ir "$@" < "$src"
clang --target=wasm32-unknown-unknown -ffreestanding -O2 -c \
    book/src/examples/port-provider.c -o ports.o
"$cli" wasm32 "$@" --object ports=ports.o < "$src" > transfer.wasm
wasm-interp transfer.wasm -r transfer -a i32:40 -a i32:2
```

The call returns `42`. On a fresh device, `transfer(0, 2)` returns `0`. In the native test, calling `transfer(1, 99)` immediately after `transfer(40, 2)` returns the saved `42`. The host links the same C source as position-independent code for x86-64.

For this all-word binding the entry must accept `R : $ { 0 }`, `done : U32 -> R`, the exact structural record of operations, and the declared number of `U32` arguments, in that order. Its result has type `R`. Even an operation used only in a branch that reduces away must appear in the binding if it belongs to the record. The compiler checks field names and signatures by conversion, so the host can list them in any order. Names must be distinct, including the export, and follow the [export restrictions](#what-the-prototype-accepts). The ABI allows up to 64 word arguments per function. A long chain of arrows or applications can reach the source nesting limit first. For a 64-argument import, define `Eight T` as eight word arguments followed by `T`. Compose it eight times and give each group of eight applications a local name.

The host is responsible for the actual provider ABI. Both backends resolve calls against linked objects. If the symbol falls outside the supported alphabet, give it an adapter with an accepted name.

The handler marks foreign declarations and their calls with [LLVM’s `nobuiltin` attribute](https://releases.llvm.org/20.1.0/docs/LangRef.html#function-attributes). A provider named `abs` can have observable effects even if the program ignores its answer. The Wasm link uses [LLD’s `--fatal-warnings` option](https://lld.llvm.org/WebAssembly.html#function-signatures) so a provider returning `void` where the continuation expects a word fails the build. The [ELF check](compiler-library.md#checking-a-linked-function) can catch a missing function, but it cannot detect that signature mismatch.

The compiler supplies fresh placeholders for the operations. It never calls the provider during checking or emission. Reaching `done` returns its argument. Reaching an operation emits one call and applies the continuation to a fresh variable for the reply. A runtime Boolean can choose an operation, its continuation or an entire computation. The compiler carries any pending applications into each branch and emits separate control flow. A pure choice of word arguments can still use `select`.

Without [an explicit repeat binding](#repeating-a-server-step), each path issues a finite sequence of calls. When the branches have distinct continuations, the generated code can grow much faster than the source. The adapter charges the emitted function body against the work remaining after source checking. A limit diagnostic leaves the request incomplete.

### Calling C with different scalar types

A data logger reads a fresh sample or uses the last one, then asks the caller to record it. A sample has type `Float64`. The result of the whole computation is the writer’s signed 16-bit status.

```sigmal
{{#include ../examples/log-sample.sigmal}}
```

A zero `live` selects `lastSample`. Any other value selects `readSample`. Both pass a sample to `save`, so the generated code can join the two paths before calling `record` once. The compiler keeps the sample’s 64 bits through the join. The types of the continuation arguments determine which values may meet there.

The [pure handler](../examples/log-sample-proof.sigmal) records each request and reply in a trace. For `live = 1` it proves the trace is a read, a write of the fresh sample and a return of the writer’s status. For `live = 0` the write uses the cached sample. Both proofs quantify over the channel, slot, two samples and status. They cover the Sigmal program under that handler. The target tests below exercise the actual ABI.

```sh
cli=target/release/sigmalc
examples=book/src/examples
logger=$examples/log-sample.sigmal
"$cli" prove --unit "logSample=$logger" < "$examples/log-sample-proof.sigmal" |
    "$cli" replay "$examples/log-sample-claim.sigmal" --unit "logSample=$logger"
```

The verifier supplies its own [claim](../examples/log-sample-claim.sigmal) and its own copy of the logger. To test the difference, change `io.readSample channel slot save` to `io.lastSample channel save` in the verifier’s copy alone. That program still type checks. Its live path now reads the cached sample, so the original proof fails the claim comparison.

The two calls use known flags. The checker reduces both comparisons before export. The package still needs the exact types of the channel, slot, samples and status. [Experimental version 2](checked-interfaces.md#referring-to-a-standard-family) names those types. If the flag comes from the caller, [version 3](checked-interfaces.md#referring-to-a-word-operation) can carry the comparison itself.

Give each operation its own [scalar signature](#passing-a-floating-point-value-across-a-call). For a linked function, `--call` uses the field key as the external symbol. For a callback, `--callback` adds a function pointer and a state pointer to the exported parameters. Omit those pointers from the scalar signatures. The callback receives its state first.

On x86-64 Linux, run this example with the [C provider](../examples/sample-provider.c) and [C caller](../examples/log-sample.c).

```sh
cli=target/release/sigmalc
src=book/src/examples/log-sample.sigmal
set -- logSample 'U32,I8,U16->I16' \
    --call 'readSample=I8,U16->Float64' --call 'lastSample=I8->Float64' \
    --callback 'record=U16,Float64->I16'
cc -std=c11 -O2 -fPIC -c book/src/examples/sample-provider.c -o samples.o
"$cli" x86_64 "$@" --object samples=samples.o < "$src" > libsamples.so
cc -std=c11 -O2 book/src/examples/log-sample.c ./libsamples.so -o log-sample
./log-sample
```

The caller passes the writer and its state before the three scalar arguments.

```c
typedef int16_t (*writer)(void *, uint16_t, double);
int16_t logSample(writer, void *, uint32_t live, int8_t channel, uint16_t slot);
```

The test uses channel −128 and slot 65,535. The cached sample carries the NaN bits `0x7ff8000000000042`. The live sample is negative zero. The writer checks the slot, saves the bits and returns −32,768. The [Wasm caller](../examples/log-sample.wast) installs the writer in the [function table](#calling-from-another-wasm-instance) and checks those bits, the call count and the sign-extended status. Run `sh compiler/check.sh --llvm` to exercise both callers.

In Rust, build the same binding from the checked entry `unit`.

```rust,ignore
use sigmal::{Export, Scalar::*};

let entry = Export::new("logSample", 3)
    .with_scalars(&[U32, I8, U16], I16)?
    .with_call("readSample", &[I8, U16], Float64)?
    .with_call("lastSample", &[I8], Float64)?
    .with_callback("record", &[U16, Float64], I16)?;
let ir = entry.llvm_ir(&unit)?;
```

Use `with_operation` to add [RAM operations](#binding-an-operation-record) in the same chain. The `--call-u32` and `--callback-u32` forms still describe calls with `U32` in every scalar position. For example, `--call-u32 samplePort/1` and `--call 'samplePort=U32->U32'` use the same adapter.

In C, give `sigmal_build_typed_into` the entry’s [signature bytes](#passing-a-floating-point-value-across-a-call) and an ordered array of `sigmal_typed_binding`. Use `SIGMAL_CALL` or `SIGMAL_CALLBACK` with the parameter tags followed by the reply tag. Memory operations and [`SIGMAL_REPEAT`](#repeating-a-server-step) take an empty signature. The request’s `arity` counts only scalar inputs. The caller must supply trusted link inputs, matching function signatures and live callback states. On Wasm, `I8` and `U8` both travel in an `i32`, so a successful link alone cannot establish the extension rule.

### Calling a writer that returns void

A driver sends a byte through a linked function or a callback. After either write it must flush once. All three operations return [`Unit`](ffi.md#returning-without-a-payload).

```sigmal
{{#include ../examples/route-byte.sigmal}}
```

The caller passes the callback and its state first. The [C test](../examples/route-byte.c) uses these declarations.

```c
typedef void (*writer)(void *, uint8_t);
extern void route(writer alternate, void *state, _Bool alt, uint8_t byte);
```

Use `Scalar::Unit` in Rust or `SIGMAL_UNIT` in C as the last tag in each signature. The signature for `flush` consists of that one tag. The callback still receives its state pointer.

```sh
examples=book/src/examples
set -- route 'Bool,U8->Unit' --call 'sendByte=U8->Unit' \
    --callback 'alternate=U8->Unit' --call 'flush=->Unit'
sh compiler/run-guest.sh ir "$@" < "$examples/route-byte.sigmal"
```

In the [small kernel](#booting-the-compiler-without-a-c-runtime), look for `call void` on each branch and one `call void @flush()` after they meet. Both paths pass the same constructor to `finish`, so the match on `ack` reduces without a register for the reply.

To run the writer on bare x86-64, keep the same shell arguments. Build the [LLVM kernel](#booting-a-rust-kernel-in-qemu) first. On x86-64 Linux the host compiles the C caller and startup code. The compiler kernel builds `route.o` and [links the three objects](#relinking-a-saved-entry). Put the caller first because it defines `run`.

```sh
cc -std=c11 -O2 -ffreestanding -fPIC -c "$examples/route-byte.c" -o caller.o
cc -c compiler/native/qemu-pvh.S -o start.o
sh compiler/run-guest.sh x86_64-object "$@" < "$examples/route-byte.sigmal" > route.o
sh compiler/run-guest.sh x86_64-exe --link-objects run \
    --object caller=caller.o --object writer=route.o --object startup=start.o > route.elf
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel route.elf \
    -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
test "$status" -eq 85
```

The fresh VM tries both destinations for all 256 bytes. The caller checks the order of the calls and the received byte. It returns 42 on success, 1 for a wrong sequence and 2 for a wrong byte. QEMU reports these results as 85, 3 and 5. The compiler tests run the same caller on Wasm and x86-64 Linux.

The [trace handler](../examples/route-byte-trace.sigmal) records the destination, the byte, the flush and the return. The [proof](../examples/route-byte-proof.sigmal) splits on the destination and applies to every byte. To check it against your own copy of the driver, use two boots.

```sh
printf '.trace.Claim\n' > route-claim.sigmal
set -- --unit "trace=$examples/route-byte-trace.sigmal" --unit "route=$examples/route-byte.sigmal"
sh compiler/run-guest.sh prove "$@" < "$examples/route-byte-proof.sigmal" > route.cbor
sh compiler/run-guest.sh replay route-claim.sigmal "$@" < route.cbor
```

Replace `io.flush done` with `done ack` in a copy of the driver. Replaying the original proof with that copy fails because the trace now lacks the flush.

### Sharing a continuation across branches

In this example, one step requests either `nextWord()` or `mix(x, n)`. Each operation passes its result to the same function `k`. Composing three groups of eight steps gives 24 requests per execution.

```sigmal
{{#include ../examples/word-steps.sigmal}}
```

```sh
target/release/sigmalc ir probe 1 --call-u32 nextWord/0 --call-u32 mix/2 \
    < book/src/examples/word-steps.sigmal
```

The generated code branches before the call. An LLVM `phi` instruction takes the word from the branch that ran. Both paths resume at one copy of `k` with that word. Only facts that held before the split remain available there. For example, if `k` tests `n` again, the compiler cannot assume it was zero just because the first branch required zero.

The [integration test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/ports.sh) supplies two separately compiled Sigmal functions. One returns `7`. The other subtracts the second argument from the first, wrapping at 32 bits. For `probe(40)` the accumulator starts at `40`, falls to zero, then alternates between `7` and `33`. The last step returns `7`.

A second provider records which function ran at each step. For 256 inputs, the native test compares the call count, the order of all 24 calls and the final word with a C loop. This catches a skipped or repeated call even when the final word happens to agree.

### Resuming after different numbers of calls

Each step of the [countdown](../examples/countdown.sigmal) makes one call if the counter is zero and two otherwise. In the second branch, the first reply supplies the next call’s argument. Both branches pass their last reply to `k`.

```sigmal
{{#include ../examples/countdown.sigmal}}
```

The test supplies two callbacks. `nextWord` returns 7. `mix a b` subtracts `b` from `a` with 32-bit unsigned wraparound. Starting at 69, the first 23 steps each subtract 1 and then 2. The last step sees zero and calls `nextWord`, so the result is 7. Starting at 72, the last step takes the counter from 3 to 0. There is no further step to reset it.

```sh
target/release/sigmalc ir countdown 1 --callback-u32 nextWord/0 --callback-u32 mix/2 \
    < book/src/examples/countdown.sigmal
```

The output has 24 branches, 24 `phi` instructions and one return. At each join the compiler emits the rest of the program once. The first `mix` reply stays in its branch. Moving either `mix` call before the test would make a callback observable even on a reset.

The compiler follows a sequence of requests as long as each intermediate continuation is a lambda whose body starts with another request. It can join the paths when the last requests pass the same type of reply to the same continuation in the checked term. That continuation must work without any earlier reply local to either path. If both paths also end with the same operation and the same independent arguments, the operation itself can run after the join. In the [port example](#calling-foreign-functions-in-sequence), `finishTransfer` runs once after the optional `sendWord`. The acknowledgement stays in the write branch.

The [proof](../examples/countdown-proof.sigmal) replaces the callbacks with a pure handler. It counts resets and subtractions separately and allows any `U32` as the reset value. Starting at 69, the result must be that value after one reset and 46 subtractions. Starting at 72, the result must be zero after 48 subtractions and no resets.

```sh
target/release/sigmalc check --unit countdown=book/src/examples/countdown.sigmal \
    < book/src/examples/countdown-proof.sigmal
```

Try changing the second arm to `False => ops.mix n 3 k;`. The counter still reaches the same values at the end of each step, but the proof fails because the handler observes one subtraction instead of two.

The [native test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/machine.sh) checks the order and arguments of every callback for starting values 0 through 255. The [Wasm caller](../examples/check-machine.wast) checks the result and the number of calls to each callback, including the case where the first subtraction leaves zero and the second wraps.

### Resuming after a nested decision

What if the first reply determines whether to call `mix` again? The [saturating countdown](../examples/saturating-countdown.sigmal) uses the same callbacks as the wrapping version. Each nonzero step subtracts up to three without going below zero.

```sigmal
{{#include ../examples/saturating-countdown.sigmal}}
```

After subtracting one, the step passes zero straight to `k`, subtracts one more from 1, or subtracts two from any larger reply. Only a step that **starts** at zero resets the counter. In particular, a step from 1 makes just one call.

```sh
target/release/sigmalc ir saturatingCountdown 1 --callback-u32 nextWord/0 --callback-u32 mix/2 \
    < book/src/examples/saturating-countdown.sigmal
```

The compiler can collect replies from several branches before it emits the rest of the computation. The requests must pass the same reply type to the same lambda in the checked term, with the same captured values. A `phi` selects the reply from the block where each request finished. The compiler keeps only decisions common to every incoming path. The branch that calls `k 0` skips a request and can rejoin other paths at a later call.

The generated IR has 72 conditional branches, 24 `phi` instructions and 119 call sites. A single run visits only some of those sites. Starting at 67, for example, the program makes 46 calls.

The [second proof](../examples/saturating-countdown-proof.sigmal) uses the counting handler from the first proof. After 22 steps, starting values 67 and 68 have fallen to 1 and 2. Step 23 takes one or two calls to reach zero. Step 24 resets the counter. The proof checks that both runs return the supplied reset value, with one reset and exactly 45 or 46 subtractions respectively.

```sh
cli=target/release/sigmalc
examples=book/src/examples
set -- --unit "countdown=$examples/saturating-countdown.sigmal" \
    --unit "counts=$examples/countdown-proof.sigmal"
"$cli" prove "$@" < "$examples/saturating-countdown-proof.sigmal" |
    "$cli" replay "$examples/saturating-countdown-claim.sigmal" "$@"
```

The [claim](../examples/saturating-countdown-claim.sigmal) specifies both counts for every reset value. Try replacing `k 0` with `ops.mix 0 0 k` in the verifier’s copy of the countdown. The extra subtraction leaves the answer unchanged, but replay fails because the run from 67 now makes 46 subtractions.

The checker applies the countdown to the counting handler before it knows the starting value. At that point it cannot tell whether the second subtraction will use `ops.mix m 1 k` or `ops.mix m 2 k`. Expanding both paths at every step would exhaust the term budget. The checker can keep a pending substitution inside each arm of an undecided Boolean match. Once it knows the starting value, it can follow the selected path.

Sometimes the test has already computed a value that one arm returns. For example, the [binary32 multiplier](#multiplying-complex-binary32-values) repeatedly tests a shift count and either keeps it or increases it. The checker reuses that count when it rewrites both arms in the same scope. A chain of 24 such decisions emits 24 LLVM `select` instructions.

This changes when the checker computes an expression. The rules for comparing two expressions stay the same. For example, when `m` is unknown, the test `eqWord m 1` alone does not make `m` convertible to `1` in the true arm. A proof about two open matches can still require the checker to compare both pairs of arms.

### Repeating a server step

The [server](../examples/serve.sigmal) accepts one connection, handles it and closes it. A status of zero asks for another connection. Any other status ends the run after the close.

```sigmal
{{#include ../examples/serve.sigmal}}
```

The first command checks a [pure model](../examples/serve-proof.sigmal) of one step. The model records a trace for an arbitrary connection and counter. It proves the order of events for status zero and for error code 7. The second command gives the same source a [repeating handler](effects.md#repeating-a-scalar-step).

```sh
cli=target/release/sigmalc
source=book/src/examples/serve.sigmal
"$cli" check --unit "serve=$source" < book/src/examples/serve-proof.sigmal
"$cli" ir serve 1 --callback 'acceptOne=->U32' \
    --callback 'handleOne=U32,U32->U32' --callback 'closeOne=U32->Unit' \
    --repeat again < "$source"
```

Look for three callback calls in the IR. After `closeOne` returns, the server either returns the status or branches back with the next count. LLVM’s `phi` instruction selects the initial count on entry and the updated count on later visits. The loop uses constant stack space between steps. The counter wraps after `0xffffffff`, so it cannot serve as a unique connection ID.

Bind at most one field per scalar export with `--repeat KEY`. In a group of exports, put it after the corresponding `--export`. The key is local to that operation record. Its field takes the export’s scalar inputs in order and returns `R`. With zero inputs, use a field of type `R`. The binding adds no external symbol or argument. The caller must keep the callbacks, their state and any memory grants valid for the entire run.

A checked word-backed `Nat` fold may compute a repeat state value. In the [two-fold example](../examples/repeat-word-nat.sigmal), both next values come from the old state. The backend computes them before branching back to the repeat header. The native and Wasm callers check a run with two folds and a second step from zero; the IR keeps both folds inside the repeating arm.

The [Linux line counter](operating-systems.md#counting-newline-bytes-with-a-linux-handler) uses this repetition with a byte fold and a raw syscall handler to read stdin until EOF.

The Rust API uses `Operation::Repeat`. For example, the following binding has the same argument order as the command above.

```rust,ignore
use sigmal::{Export, Operation, Scalar::{U32, Unit}};

let server = Export::new("serve", 1)
    .with_operations(&[("acceptOne", Operation::CallbackU32(0))])?
    .with_callback("handleOne", &[U32, U32], U32)?
    .with_callback("closeOne", &[U32], Unit)?
    .with_operation("again", Operation::Repeat)?;
```

In C, use `SIGMAL_REPEAT` with an empty signature in a typed table or arity zero in a word table. The compiler derives the state from the export signature. The [C caller](../examples/serve.c) reuses four connection numbers and stops with status 7 after 100,001 closes. Run `sh compiler/check.sh --llvm` to try it on x86-64 and Wasm. The callbacks simulate a server without opening a socket.

### Stopping a bounded byte scan

The [zero-byte scanner](../examples/bounded-zero-scan.sigmal) uses the same explicit repeat effect with a machine byte load. It returns the index of the first zero byte at or after `index` and before `limit`, or `limit` if it finds none.

```sigmal
{{#include ../examples/bounded-zero-scan.sigmal}}
```

```sh
target/release/sigmalc ir scanZero 2 --load-u8 load --repeat again \
    < book/src/examples/bounded-zero-scan.sigmal
```

The export takes a readable base pointer, then `limit` and `index` as `U32` values. It tests `index < limit` before loading. A nonzero byte passes the next index to `again`; a zero returns the current index without another load. If the starting index is at or above the limit, it returns `limit` without reading memory. The caller must grant every byte the chosen execution reaches and keep those bytes unchanged during the call. In particular, if no zero occurs, the range from the starting index to `limit` must be readable. Concurrent writers need a separate synchronization contract.

The native caller checks empty, terminated and unterminated ranges against a protected page, both before and after LLVM optimization. The Wasm test places `FF` and then zero in the final two bytes of linear memory, calls with a much larger limit, and verifies that execution returns at index one instead of trying to read past memory. The QEMU compiler guest emits both scan modules; the host compares them with direct builds and runs the same boundary checks. Both use the same checked source and a loop with two state `phi` values. The [pure handler](../examples/bounded-zero-scan-proof.sigmal) checks four closed runs with finite fuel, recording both the result and the number of loads. Zero fuel returns the bound without loading, one step loads a nonzero byte, and two steps reach zero after two loads. Changing that load count makes the proof fail. These runs do not establish a theorem for every byte sequence.

`Repeat` itself promises no progress: replacing `again limit (wrapAdd index 1)` with `again limit index` could loop forever. The scanner advances on every nonzero byte, and its `U32` index cannot wrap while it is below `limit`. This loop belongs to the explicit execution handler. A [word-bounded pure recursor](#recursing-over-a-word-converted-to-nat) has a separate finite lowering.

### Incrementing a number in caller storage

The [byte successor](../examples/byte-successor.sigmal) increments a nonnegative integer in a caller-owned byte buffer. The first `length` bytes hold a little-endian payload; an empty payload means zero, and a nonempty payload must end in a nonzero byte. The caller grants readable and writable access to the same `capacity` bytes, with no concurrent writer, and starts the three internal state arguments `index`, `pivot`, and `phase` at zero. This is a raw machine entry; its pointer grant is a caller obligation. A wrapper offered to untrusted callers must fix those three arguments at zero, since other phase values can bypass validation.

```sigmal
{{#include ../examples/byte-successor.sigmal}}
```

The entry validates the length and canonical form before writing. It then scans for the first byte below 255. If every payload byte is 255, it checks for one spare byte before changing anything. The write phase clears the lower bytes and increments the pivot byte, or appends a byte with value 1. The result is a `U32` status:

| Status | Meaning |
| ---: | --- |
| 0 | Success; the payload length is unchanged. |
| 1 | Success; the payload length increases by one. |
| 2 | Insufficient capacity; the buffer is unchanged. |
| 3 | Noncanonical payload; the buffer is unchanged. |
| 4 | Length exceeds capacity; the buffer is unchanged. |

The [C caller](../examples/check-byte-successor.c) compares the emitted x86-64 and Wasm objects with a separate successor implementation. It checks guard bytes, 32-byte carry, failure before writes, and repeated increments across a length change. Run `sh compiler/check.sh --llvm` to replay it. This demonstrates explicit machine effects on arbitrary-length caller storage. The [buffered pure export](#passing-an-arbitrary-runtime-nat) lowers affine compositions of fixed-stride folds, an exact two-input product or one-input square, saturating subtraction, and the predecessor with fixed successors over runtime `Nat` values. It also combines one checked product or subtraction with affine input terms.

### Supplying the operations from memory

In Rust, pass the pairs to `Export::with_calls`. The returned binding supports `llvm_ir`, `object` and `link` with the same inputs as [the single-call adapter](#linking-buffers-with-rust-and-c).

```rust,ignore
let binding = sigmal::Export::new("transfer", 2).with_calls(&[
    ("samplePort", 1), ("sendWord", 2), ("finishTransfer", 0),
])?;
let ports = sigmal::LinkInput { key: "ports", bytes: Some(provider) };
// The provider is a trusted object compiled for this target.
let image = unsafe { binding.link(&checked, target, &[ports])? };
```

In C, pass a nonempty array of `sigmal_word_import` entries to `sigmal_build_calls` with a zero-initialized `sigmal_request` filled in for `SIGMAL_IR`, `SIGMAL_OBJECT` or `SIGMAL_LINK`. The [guest caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/caller.c) builds the same image with the operations in a different order. Keep `import_u32` empty. That field and the CLI option `--import-u32` select the older adapter, which always issues one nullary request.

## Passing RAM and callbacks to a function

The [two machine programs](machine-and-memory.md#checking-both-observations-in-sigmal) describe a write between two reads and a pair of consuming reads. In the proofs, a Sigmal function supplies each answer. At a native entry point, the caller can supply memory and a callback instead.

```sh
cli=target/release/sigmalc
"$cli" x86_64 store_delta 0 --load-u8 load --store-u8 store \
    < book/src/examples/store-delta.sigmal > ram.so
"$cli" x86_64 read_second 0 --callback-u32 read/0 \
    < book/src/examples/read-second.sigmal > device.so
```

The zero after each export name counts ordinary word arguments. The bindings add the pointer parameters in the order given on the command line.

```c
uint32_t store_delta(const uint8_t *parent, uint8_t *view);
uint32_t read_second(uint32_t (*read)(void *), void *state);
```

With byte 4 initially 17, `store_delta(p, p + 4)` stores 42 and returns 25. With a fresh buffer, `store_delta(p, p + 5)` stores 42 in the adjacent byte and returns zero. The [test caller](../examples/check-lowering.rs) checks the bytes as well as the results. A callback that yields 17 and then 42 advances its cursor twice, even though `read_second` returns only the second word.

### Sharing an atomic counter through a callback

The [counter request](machine-and-memory.md#sharing-an-atomic-counter) needs one indivisible increment each time it runs. Sigmal can describe the request using its existing callback binding. The checked function calls `next` once and returns the old value that the handler supplies. The host callback provides the atomicity and memory access grant; the Sigmal type alone cannot establish either property.

```sigmal
{{#include ../examples/atomic-callback.sigmal}}
```

Build `ticket` with `--callback-u32 next/0`. Its native signature is `uint32_t ticket(uint32_t (*next)(void *), void *state);`. On x86-64 Linux with LLVM 20 tools, run:

```sh
target/debug/sigmalc ir ticket 0 --callback-u32 next/0 \
    < book/src/examples/atomic-callback.sigmal > ticket.ll
llc-20 -mtriple=x86_64-unknown-linux-musl -relocation-model=pic \
    -filetype=obj ticket.ll -o ticket.o
rustc --edition=2024 book/src/examples/check-atomic-callback.rs \
    -C link-arg=ticket.o -o check-atomic-callback
./check-atomic-callback
```

The [Rust caller](../examples/check-atomic-callback.rs) keeps an `AtomicU32` alive and uses relaxed `fetch_add` in the callback. Two threads collect each old value from zero through 8,191 exactly once. The test also checks wraparound and a call whose return value the Rust caller ignores. The caller gives the callback permission to access the counter and uses no ordinary non-atomic access while calls are active. The callback does not publish unrelated memory; that would need a stronger ordering contract. This example runs on the native target. The existing callback adapter also emits Wasm, but a shared counter there needs a host handler and shared-memory contract.

### Binding an operation record

Use the same generic entry shape as for [linked calls](#calling-foreign-functions-in-sequence). Here `R` is the entry’s result parameter. A word call of arity `n` takes `n` curried `U32` arguments before the continuation. A [typed call](#calling-c-with-different-scalar-types) uses the parameter and result types from its signature.

| CLI option | Rust operation or method | Field type after the call’s scalar arguments | Parameters added to the export |
| --- | --- | --- | --- |
| `--load-u8 key` | `LoadU8` | `U32 -> (U8 -> R) -> R` | Readable base pointer |
| `--fold-u8 key` | `FoldU8` | `U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R` | Readable base pointer |
| `--store-u8 key` | `StoreU8` | `U32 -> U8 -> (Unit -> R) -> R` | Writable base pointer |
| `--read-register-u32 key` | `ReadRegisterU32` | `U32 -> (U32 -> R) -> R` | x86-64 register base pointer |
| `--write-register-u32 key` | `WriteRegisterU32` | `U32 -> U32 -> (Unit -> R) -> R` | x86-64 register base pointer |
| `--callback-u32 key/n` | `CallbackU32(n)` | `(U32 -> R) -> R` | Function pointer, then state pointer |
| `--call-u32 name/n` | `CallU32(n)` | `(U32 -> R) -> R` | None |
| `--callback key=…->T` | `with_callback` | `(T -> R) -> R` | Function pointer, then state pointer |
| `--call name=…->T` | `with_call` | `(T -> R) -> R` | None |
| [`--repeat key`](#repeating-a-server-step) | `Repeat` | All export scalars in order, then `R` | None |

The record must have exactly the named fields, including those that execution skips. Each key names one field. Only a linked call needs its field name to be a linker symbol. A callback receives the state pointer first and the scalar arguments in source order. It must use the target C calling convention and return the declared type normally. The caller must keep the callback and its state valid through every call. Each function can take at most 64 parameters, counting pointers. A callback therefore has room for 63 scalar arguments.

For word, memory and repeat bindings in Rust, pass the list to `Export::with_operations`. The order of fields in the Sigmal record has no effect on the ABI. The order of the bindings does.

```rust,ignore
use sigmal::{Export, Operation};
let entry = Export::new("store_delta", 0).with_operations(&[
    ("load", Operation::LoadU8),
    ("store", Operation::StoreU8),
])?;
let ir = entry.llvm_ir(&checked)?;
```

The [C API](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/c-api/sigmal.h) takes an ordered array of `sigmal_binding` entries through `sigmal_build_operations`. Register read and write use `SIGMAL_READ_REGISTER_U32` and `SIGMAL_WRITE_REGISTER_U32`. Leave `import_u32` empty and set `arity` to zero for memory and repeat bindings.

To relink saved objects, put the entry first. Use [`--link-objects`](#relinking-a-saved-entry) on the CLI, `sigmal::link_objects` in Rust or `sigmal_build` with `SIGMAL_LINK_OBJECTS` in C. Leave the C request’s source, units and `import_u32` empty and set `arity` to zero, even if the entry takes word arguments. Keep the original signature with the object. The linker cannot reconstruct the Sigmal type or verify pointer order.

### What the caller grants

The byte operations access ordinary RAM. For each access that execution reaches, the caller must supply a non-null base and grant access to the addressed byte. The unsigned offset counts bytes from the corresponding base. The base and the addressed byte must lie in the same live allocation, with no address wrap. Loads need initialized readable bytes. Stores need writable bytes. The views may overlap. An integer offset alone grants no access. The adapter supplies no implicit length check or synchronization.

A fold has the same access requirements as loading each byte in the range. Every offset must fit in `U32`. For a nonempty range, check `start + count ≤ 2³²` in widened arithmetic as well as the allocation bounds. Keep the range readable and unchanged for that request. A zero count allows any offset and a null base. A store or callback between folds may change the bytes. Keep the bases and allocations needed by later requests live at their original addresses.

LLVM can remove an unused ordinary RAM load or an overwritten store. For a consuming 8-bit device, use a callback or linked function that performs the device access.

Each register binding adds one base pointer and requires an x86-64 target. Its `U32` offset counts bytes from that base. For every executed request, the caller must grant access to a valid mapped four-byte register at the resulting address, aligned to four bytes, with no address wrap. The mapping attributes must preserve the width, count, and order of register accesses; an uncached x86 mapping is one way to satisfy this precondition. Reads and writes lower to LLVM `load volatile i32` and `store volatile i32` with alignment 4. [LLVM preserves their count and order relative to other volatile accesses](https://llvm.org/docs/LangRef.html#volatile-memory-accesses). This contract promises no ordering against ordinary RAM accesses. The first profile rejects these bindings for Wasm32 because core Wasm memory has no device-access contract.

The [register example](../examples/register-u32.sigmal) reads at byte offset 4, writes the successor at offset 8, and returns the value read. Its native caller passes the same base for both operations.

The [visitor](../examples/visit-byte.sigmal) checks the offset before making a request. The caller supplies the actual length. Passing a null base and callback for an empty range works because this branch reaches neither operation.

```sigmal
{{#include ../examples/visit-byte.sigmal}}
```

```sh
target/release/sigmalc ir observe 2 --callback-u32 visit/2 --load-u8 load \
    < book/src/examples/visit-byte.sigmal
```

The callback can have permission to change the same byte. In the [native and Wasm tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/machine.sh), it receives 255, writes 42 and returns 255. The program reads the byte again and returns 297. The emitted LLVM IR widens the unsigned offset before [`getelementptr`](https://releases.llvm.org/20.1.0/docs/LangRef.html#getelementptr-instruction) so bit 31 never becomes a sign bit on a 64-bit target.

A [four-step program](../examples/byte-views.sigmal) passes two views of one array and a callback that changes the array. The tests try every ordering of the three bindings with 256 inputs and five offsets between the views. On both targets, the returned word, call count and each final byte must agree with the [C model](../examples/check-byte-views.c).

### Folding a range before and after a store

How much does changing one byte affect a checksum? `patchDelta` adds up the bytes in a window, writes the low byte of `value` through a second pointer, then sums the same window again. It returns the difference modulo 2³². An empty window skips the store.

```sigmal
{{#include ../examples/fold-patch.sigmal}}
```

`scan` takes a byte offset, a byte count, a pure step, a starting value and a continuation. Start with the seed. For each byte in increasing offset order, apply the step to the accumulator and the byte. Pass the final accumulator to the continuation. A zero count passes the seed straight through. The step can use earlier replies and ordinary word expressions. It cannot issue requests.

The offset, count and seed may each come from a checked word-backed `Nat` fold. The [RAM example](../examples/ram-fold-bounds.sigmal) doubles all three inputs and each byte before scanning; a [borrowed slice example](../examples/byte-fold-nat-seed.sigmal) selects a folded seed in each branch. A [per-byte step](../examples/byte-fold-nat-step.sigmal) may also run a word-backed fold, including inside one arm of a Boolean match. A [selected step function](../examples/byte-fold-selected-step.sigmal) runs its fold only on the selected path. Each nested loop runs for every selected byte, so a fold independent of the accumulator is repeated for each byte. Native and Wasm C callers check these examples, including an empty slice, bytes zero and 255, order-dependent results, and a huge count in an inactive step.

```sh
cli=target/release/sigmalc
src=book/src/examples/fold-patch.sigmal
"$cli" check --unit "patch=$src" < book/src/examples/fold-patch-proof.sigmal
"$cli" x86_64 patchDelta 3 --fold-u8 scan --store-u8 store < "$src" > patch.so
"$cli" wasm32 patchDelta 3 --fold-u8 scan --store-u8 store < "$src" > patch.wasm
```

Each binding adds one base pointer. The three word arguments follow them. In C, select `SIGMAL_FOLD_U8` and `SIGMAL_STORE_U8`, both with arity zero. The generated function has this signature.

```c
uint32_t patchDelta(const uint8_t *read_base, uint8_t *write_base,
                    uint32_t start, uint32_t len, uint32_t value);
```

Start each call with `p` pointing at the four bytes `[0, 7, 17, 0]`. The window at offset 1 has length 2 and sums to 24.

| Call | Final bytes | Result |
| --- | --- | --- |
| `patchDelta(p, p + 2, 1, 2, 42)` | `[0, 7, 42, 0]` | 25 |
| `patchDelta(p, p + 3, 1, 2, 42)` | `[0, 7, 17, 42]` | 0 |
| `patchDelta(NULL, NULL, UINT32_MAX, 0, 42)` | No access | 0 |

The [proof unit](../examples/fold-patch-proof.sigmal) supplies a pure memory model for lengths zero and two. It checks the overlap case for every replacement word, plus concrete adjacent and empty cases. The [Rust caller](../examples/check-word.rs) and [Wasm caller](../examples/check-machine.wast) test all 45 windows of an eight-byte array, all eight store positions and three replacement words. They check the entire array as well as the result.

A [second example](../examples/fold-choice.sigmal) gets a prefix value from either a fold or a callback. Both paths [resume at the same continuation](#sharing-a-continuation-across-branches), which folds a suffix of 2 or 67 bytes using the prefix in its seed and step. Each LLVM `phi` takes its fold results from the corresponding loop exits. The [C caller](../examples/check-fold-choice.c) changes the first byte of the suffix during the callback and checks that the next fold sees the change on both targets.

### Calling from another Wasm instance

Replace `x86_64` in the two build commands with `wasm32`. A RAM pointer or state pointer is a 32-bit offset into the module’s exported memory. The [Wasm caller](../examples/check-machine.wast) grows that memory by one page and uses the new bytes. It keeps offset zero reserved for null.

When an entry takes a callback, the compiler directs LLD to [export a growable function table](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/lld/wasm/Options.td#L182-L186). The caller imports `__indirect_function_table`, grows it with a function of the required signature and passes the new index. Table index zero is reserved for null. The function receives its state offset as its first argument. A table index is meaningful only in the table that supplied it. The export exposes the whole table. Use a trusted caller that fills only its own slots.

The compiler lists the comma-separated names of the exports that take callbacks in a `sigmal.callbacks` [custom section](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/llvm/lib/Target/WebAssembly/WebAssemblyAsmPrinter.cpp#L385-L400) of the Wasm object. Keep each entry in its original object with this section intact. Combining multiple entries into a single relocatable object can concatenate their names and lose the table export. Supply the other objects separately at link time. The linker exports the table only when the section in the first object names the selected entry. This works even if optimization removes every callback call. A callback used only inside a dependency leaves the table private. The final module may still contain the section and the dependency’s name. Check the module’s exports to see which tables a caller can use.

## Passing bytes across a call

Suppose a pixel channel holds an unsigned byte. Brightening it by 2 should take 40 to 42 and 254 to 255. The [Sigmal function](../examples/saturating-add8.sigmal) widens both operands to `U32` before adding them. The largest sum is 510, so the addition is exact. Only a sum below 256 goes through `lowByte`.

```sigmal
{{#include ../examples/saturating-add8.sigmal}}
```

The C declaration is `uint8_t satAdd8(uint8_t, uint8_t)`. Request a byte in all three slots. In Rust use `.with_scalars(&[Scalar::U8, Scalar::U8], Scalar::U8)`. In C pass three `SIGMAL_U8` tags.

The `ir` command works with the basic CLI. To run the example on Wasm, [build the CLI with the Wasm backend](#building-the-embedded-backends).

```sh
cli=target/release/sigmalc
src=book/src/examples/saturating-add8.sigmal
"$cli" ir satAdd8 'U8,U8->U8' < "$src"
"$cli" wasm32 satAdd8 'U8,U8->U8' < "$src" > sat.wasm
wasm-interp sat.wasm -r satAdd8 -a i32:128 -a i32:128
```

The result is `i32:255`. The [Wasm C ABI](ffi.md#narrow-integers-in-wasm32-c-calls) carries each byte in an `i32`. The caller must clear the high 24 bits of each argument. The callee does the same for the result. In the LLVM IR, look for `define zeroext i8 @satAdd8(i8 zeroext %arg0, i8 zeroext %arg1)`. The [extension attributes](https://llvm.org/docs/LangRef.html#parameter-attributes) belong to the call boundary. Inside the function the return instruction uses `ret i8`.

For a host that can send any 32-bit word, expose a `U32` parameter and decide how to handle values above 255. For example, this adapter clamps the input. Calling it with 256 returns 255. Taking the low byte of 256 directly would give zero.

```sigmal
&{ U8; U32; ltWord; lowByte; } = .machine;
\ (x : U32) -> U8 = ^ ltWord x 256 { True => lowByte x; False => 255; }
```

Use `'U32->U8'` for this adapter. Both `'U32->U8'` and `'U8->U8'` give a Wasm function with one `i32` argument and one `i32` result. The Sigmal compiler checks the declared types and rejects the second signature for this source.

The [C client](../examples/scalar-client.c) calls the separately compiled `satAdd8` on all 65,536 input pairs on both targets. The [guest kernel](#booting-a-rust-kernel-in-qemu) also calls the native export on every pair.

## Choosing an overflow policy

A buffer holds `count` elements of `stride` bytes each, plus a 16-byte header. Even when the product fits in a `U64`, adding the header can overflow. [This function](../examples/checked-size.sigmal) checks both operations.

```sigmal
{{#include ../examples/checked-size.sigmal}}
```

Inside Sigmal, `size` returns `Result U64 Overflow`. The exported function returns one machine word. It can use zero for failure because even an empty buffer needs the header.

```sh
cli=target/release/sigmalc
"$cli" wasm32 size 'U64,U64->U64' < book/src/examples/checked-size.sigmal > size.wasm
wasm-interp size.wasm -r size -a i64:3 -a i64:8
wasm-interp size.wasm -r size -a i64:4294967296 -a i64:4294967296
wasm-interp size.wasm -r size -a i64:18446744073709551600 -a i64:1
```

The first call returns 40. In the second call the payload alone needs 2⁶⁴ bytes. In the third, only the final addition overflows. Both return zero. Replacing `checked.mul` with `wrapping.mul` fails at the match because the product would be a word with no `Ok` or `Err` constructor.

### Selecting the operations

The prototype checks [one Sigmal definition](../examples/fixed-arithmetic.sigmal) for all eight types. Select `i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64` or `u64` under `.std.low`. Each selection gives a `Policies T` record for the corresponding machine type `T`. These names are provisional.

| Dictionary for `I8` | Result of multiplying −65 by 2 |
| --- | --- |
| `.std.low.i8.checked` | `Err` carrying `Overflow.Below` |
| `.std.low.i8.wrapping` | 126 |
| `.std.low.i8.saturating` | −128 |

All three dictionaries have type `Operations T R` for their own result type `R`. The fields `add`, `sub` and `mul` take two operands. The field `neg` takes one. Wrapping and saturating operations return `T`. Checked operations return the standard `Result T Overflow` with the exact answer or an error. The two error constructors distinguish a result below the minimum from one above the maximum.

A [lexical default](typeclasses.md#choosing-between-two-additions) can choose a policy for one block. Each operation is also an ordinary value. For example, compile the saturating multiplier directly.

```sh
printf '%s\n' '.std.low.i64.saturating.mul' |
    target/release/sigmalc ir clamp 'I64,I64->I64'
target/release/sigmalc check < book/src/examples/fixed-arithmetic-proof.sigmal
```

The [proofs](../examples/fixed-arithmetic-proof.sigmal) check both sides of the unsigned limit and both directions of signed overflow. Multiplying the smallest `I64` by −1 gives `Above`, multiplying by 2 gives `Below`, and multiplying by 1 returns the original value. The [multiplication algorithm](core/numbers.md#checking-a-product-without-a-wider-word) uses only the operand width.

## Converting between integer types

To read a signed 64-bit input as a byte, call `.std.low.convert.i64.u8`. The source name comes first. Every value from 0 through 255 yields `Ok`. A negative input yields `Err Below`. An input above 255 yields `Err Above`.

```sigmal
{{#include ../examples/checked-byte.sigmal}}
```

The [example](../examples/checked-byte.sigmal) returns a `U16` so a foreign caller can distinguish all 256 bytes from the two error codes. The success arm widens the byte directly. Every `U8` fits in `U16`, so that call needs no second match.

```sh
target/release/sigmalc ir checkedByte 'I64->U16' < book/src/examples/checked-byte.sigmal
target/release/sigmalc check < book/src/examples/integer-conversion-proof.sigmal
target/release/sigmalc check --unit add=book/src/examples/narrow-add.sigmal \
    < book/src/examples/narrow-add-proof.sigmal
```

The [Sigmal definitions](../examples/integer-conversions.sigmal) cover every pair of `u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `nat` and `int`. These names under `.std.low.convert` are provisional. A conversion from `S` to `D` has type `S -> D` when the [entire source range fits](core/numbers.md#integer-conversions). Otherwise it has type `S -> Result D RangeError`, even for a literal that fits. The constructors `Below` and `Above` belong to `.std.low.convert.RangeError` here. The identically named constructors of `.std.low.Overflow` have a different type.

The checker evaluates closed conversions involving `Nat` and `Int`. The [boundary proofs](../examples/integer-conversion-proof.sigmal) cover the largest `U64`, its successor and the smallest `I64`. The [addition proofs](../examples/narrow-add-proof.sigmal) check [narrowing before a saturating addition](core/numbers.md#widening-narrowing-and-saturating-in-one-call). Runtime scalar exports still require machine types. The [Rust caller](../examples/check-conversions.rs) compares all 64 machine integer conversions with `TryFrom` on x86-64 and Wasm. It checks every input at 8 and 16 bits and values near the limits at 32 and 64 bits.

### Recursing over a word converted to Nat

A pure `Nat` recursor can consume a runtime machine word in a narrow case. This [power function](../examples/word-nat-power.sigmal) converts its `U32` count to `Nat`, then recursively multiplies a `U32` accumulator. The compiler checks the ordinary recursive definition and emits a finite counted loop. The count comes from the checked `.std.low.convert.u32.nat` conversion; the successor arm uses the recursive answer without inspecting the predecessor.

```sigmal
{{#include ../examples/word-nat-power.sigmal}}
```

The same lowering accepts a `U64` result. The [64-bit power function](../examples/word-nat-power64.sigmal) converts a `U64` count and multiplies a `U64` accumulator.

```sigmal
{{#include ../examples/word-nat-power64.sigmal}}
```

```sh
target/release/sigmalc ir wordPower 2 < book/src/examples/word-nat-power.sigmal
target/release/sigmalc ir wordPower64 'U64,U64->U64' \
    < book/src/examples/word-nat-power64.sigmal
```

The loop starts at zero, compares its `U64` index below the converted word, and increments only after a successful comparison. The generated code therefore performs exactly the input count of multiplications, including when the count is zero. The [C caller](../examples/check-word-nat.c) checks linked native and Wasm results against wrapping multiplication at both result widths. It also checks a [computed seed and an accumulator-dependent branch](../examples/word-nat-walk64.sigmal). This is still a total pure computation: a machine word bounds every run, although a large count can take a long time.

The fold state can also be a nonempty structural record of machine scalar fields. The [Fibonacci example](../examples/word-nat-record-fib.sigmal) stores two `U64` values and computes each next field from the old pair. The [swap example](../examples/word-nat-record-swap.sigmal) uses both fields after one loop; sequentially updating one field before the other would give a different result. A state with `U32`, `U64`, and `Bool` fields can [return its prior value from a selected arm](../examples/word-nat-record-mixed.sigmal). A [nested example](../examples/word-nat-record-nested.sigmal) runs another checked word-backed fold inside one state update. The native and Wasm C caller checks these results, including the Fibonacci wrap at count 94.

```sh
target/release/sigmalc ir fibRecord 'U32->U64' \
    < book/src/examples/word-nat-record-fib.sigmal
```

The backend emits one loop with a header value for each state field. It evaluates each next field against the old state, then advances the loop. Two projections from one bound record state share that loop. The record must be structural and its fields must have fixed scalar types. A `Nat` field and a nominal record state still need other lowering. A step may inspect the predecessor through a nested match or another word-backed fold. The loop computes every state field, including fields the final result does not select. A step that returns the prior state can use its seed directly. A step independent of the prior state selects its zero or successor result without iterating, even for the largest `U64` count.

A direct recursive fold may keep several arguments fixed. In the [pair example](../examples/word-nat-fixed-pair.sigmal), the zero arm returns `3 × a + b`, and each successor multiplies the previous result by ten before adding `b` and the predecessor. Before using one scalar accumulator, the exporter checks by conversion that the step uses the recursive result at arguments equal to the ones supplied at this call. Exchanging two distinct open arguments in the recursive call fails this lowering. At `(a, b) = (7, 9)`, counts zero, one, and two return 30, 309, and 3100. The native and Wasm callers also check wrapping arithmetic.

```sh
target/release/sigmalc ir fixedPair 'U32,U32,U32->U32' \
    < book/src/examples/word-nat-fixed-pair.sigmal
```

Several curried scalar arguments can also serve as one tail-recursive state. This [Fibonacci function](../examples/word-nat-tail-fib.sigmal) passes two changing `U64` values to its recursive call. The compiler checks that the successor arm calls the induction hypothesis once, with the same number of arguments, and that none of the next arguments uses the hypothesis. Each state slot must keep one machine scalar type across updates. The loop advances all values together and applies the zero arm to the final values. The [predecessor example](../examples/word-nat-tail-index.sigmal) reads the decreasing index and combines both final state values; its results for `(n, a, b)` of `(0, 7, 9)`, `(1, 7, 9)`, and `(2, 7, 9)` are 79, 97, and 89. The [constant-step example](../examples/word-nat-tail-constant.sigmal) returns the sum of the final pair; when the step ignores its prior state, a nonzero count needs only one update. An unchanged state, or a zero arm that ignores the state, needs no loop. Native and Wasm callers check all three functions, including a maximum `U32` count for the constant step.

```sh
target/release/sigmalc ir tailFib 'U32,U64,U64->U64' \
    < book/src/examples/word-nat-tail-fib.sigmal
```

When the successor arm ignores the recursive answer, the backend checks whether the count is zero and evaluates only the selected arm. The [U32](../examples/word-nat-constant.sigmal) and [U64](../examples/word-nat-constant64.sigmal) constant examples exercise the successor path with the largest `U64` count. The [zero-arm example](../examples/word-nat-zero-arm-fold.sigmal) places a fold in the other arm; calling it with a nonzero count and the largest `U64` fold count returns without running that fold. A step that just returns the prior answer returns the seed directly. The backend also handles a plain match with the same result shape.

A `Bool` match can also choose between whole-result folds. In the [choice example](../examples/word-nat-choice64.sigmal), the compiler emits a separate loop for each arm. Nested `Bool` matches may choose a fold in an inner arm. A match whose arms contain only scalar expressions keeps its `select`.

A fold can also feed strict scalar arithmetic in the returned result. The [U32 example](../examples/word-nat-after.sigmal) multiplies the fold result by three and adds one. The [U64 choice](../examples/word-nat-after-choice64.sigmal) performs the addition inside each selected arm, so the other arm's fold does not run. A [match operand](../examples/word-nat-match-operand.sigmal) puts the choice inside an addition; the compiler tests the outer choice first and never evaluates the inner condition or fold on its other path. A [second choice](../examples/word-nat-test.sigmal) uses a fold to decide which arm to run, and a [Boolean result](../examples/word-nat-bool.sigmal) compares a fold in just one arm. In the [nested example](../examples/word-nat-nested.sigmal), one finite fold supplies the count of another. The [foreign call examples](../examples/word-nat-call-argument.sigmal) pass a completed fold or [a choice containing one](../examples/word-nat-choice-call-argument.sigmal) to `sendWord`. The latter joins the selected value before one call site; the inactive arm accepts the largest `U64` count without running its loop. A [projected field](../examples/word-nat-projected-call.sigmal) from a Boolean-selected record also joins before one foreign call. A [selected enum](../examples/word-nat-projected-enum.sigmal) can choose a record whose field directly contains the fold when the Boolean arms name its nullary constructors; the inactive arm accepts the largest `U32` count without running it. Native and Wasm callers check these values and call counts against C.

An ordinary scalar fold may produce any supported machine scalar except `Unit`; a flat record fold supplies scalar fields through projection. The [Boolean toggle](../examples/word-nat-bool-result.sigmal) carries an `i1` loop value, and the [wrapping byte counter](../examples/word-nat-byte-result.sigmal) carries an `i8` loop value. A successor arm may inspect the predecessor while it remains a checked word-backed `Nat` value. A scalar successor arm may compute another word-backed fold, including a [record fold alongside a scalar fold](../examples/word-nat-scalar-nested-step.sigmal). Its nested loops finish before the outer loop advances. The example also places a fold in one `Bool` arm and uses the outer accumulator as another inner count. An inner fold independent of the accumulator still runs on each outer step; a large count can make this expensive. This scalar-state example takes one argument after the `Nat` argument. The exporter checks by conversion that the recursive step needs the previous result only at that supplied argument. It also lowers a [tail-recursive update of that argument](../examples/word-nat-accumulator.sigmal) when the zero arm returns it unchanged and the successor arm calls the induction hypothesis once with a next value independent of the hypothesis. The native and Wasm C caller compares the result with a wrapping word loop. The same fixed-argument check permits a [flat record state with one trailing argument](../examples/word-nat-record-trailing.sigmal). Both projections from its bound result share one loop. A fold may be the whole scalar result, a strict operand of scalar arithmetic or conversion, a `Bool` match condition, a nested fold's count or seed, or a scalar argument to a foreign call, memory operation, repeat binding, byte-fold bound, seed, or step. A fold needed only by a selected match arm runs only on that path, including when the match supplies an argument. The compiler joins such argument values before issuing one call. A [folded field reused through later selected projections](../examples/word-nat-shared-projected.sigmal) lowers to one loop in the tested scalar result. Other non-Boolean matches still need lowering for folds in their fields. Using the same fold in two foreign or repeat arguments may run the loop twice. Nested choices can duplicate shared work in their generated branches; the output budget bounds this expansion. A [separate buffered export](#passing-an-arbitrary-runtime-nat) handles constants, affine compositions of fixed-stride folds, an exact product, saturating subtraction, and the predecessor with fixed successors over arbitrary runtime `Nat` values. For a replayed proof package, emission rebuilds the fixed standard conversion under a separate bounded profile allowance, then checks the subject against it using the caller's remaining budget. The correctness of the checked word-to-`Nat` converter for all word values remains a compiler proof obligation; boundary tests alone do not establish it.

A [tail-recursive record update](../examples/word-nat-record-accumulator.sigmal) follows the same rule. Both fields read the prior state before the loop advances; the native and Wasm caller checks their results against a two-variable C loop.

The [predecessor index example](../examples/word-nat-index.sigmal) reads `k` through another checked `Nat` fold. A direct recursive step sees `k` from zero upward; a tail-recursive update sees it from the count's predecessor downward. At inputs `(3, 0)`, the combined result is `12210`. The [single-step example](../examples/word-nat-last.sigmal) also checks a successor arm independent of the previous result: it reads the count's predecessor for an ordinary match and zero for the last tail update. Its results are `4000` at `(5, 9)` and `9009` at `(0, 9)`. The target caller checks both examples against C on native and Wasm builds. This lowering recognizes the checked word-to-`Nat` conversion; converting the open predecessor back to a machine word still needs another rule.

### Passing an arbitrary runtime Nat

The first pure `Nat -> Nat` export accepts a number of any byte length. It lowers a checked result equal to the argument followed by a fixed number of `S` constructors. The [one-step](../examples/runtime-nat-plus1.sigmal), [256-step](../examples/runtime-nat-plus256.sigmal), and [identity](../examples/runtime-nat-identity.sigmal) units exercise carry, a closed recursive definition, and zero successors. It also accepts a result whose checked normal form is a closed numeral, such as [zero](../examples/runtime-nat-constant0.sigmal), [five](../examples/runtime-nat-constant5.sigmal), or [a 301-byte value](../examples/runtime-nat-constant300.sigmal). Its byte length must fit the target's `size_t`. The entry still validates the input encoding, then returns the numeral's shortest bytes. The [standard predecessor](../examples/runtime-nat-pred.sigmal) returns zero for zero and removes one `S` from a nonzero input. [One](../examples/runtime-nat-pred-plus1.sigmal), [two](../examples/runtime-nat-pred-plus2.sigmal), or [256 successors](../examples/runtime-nat-pred-plus256.sigmal) can then be applied to that checked predecessor. Any fixed positive successor count uses one byte loop: the initial carry is the count for zero input and one less for nonzero input. An outermost [nonrecursive match](../examples/runtime-nat-uniform-match.sigmal) whose arms return the same `Nat` without using constructor fields is also lowered, even when its subject stays open.

It also lowers a recursive equation with a fixed positive stride: `F Zero = seed` and `F (S k) = S^stride (F k)`. The seed and subject may themselves use these recognized forms. The [double](../examples/runtime-nat-double.sigmal), [triple plus five](../examples/runtime-nat-triple5.sigmal), and [stride 257](../examples/runtime-nat-stride257.sigmal) units exercise a single fold. The [twice](../examples/runtime-nat-twice.sigmal), [fourfold](../examples/runtime-nat-fourfold.sigmal), and [three times plus one](../examples/runtime-nat-three-plus1.sigmal) units exercise a seed or subject that depends on the input and nested folds. [Nine times plus twenty](../examples/runtime-nat-nine-plus20.sigmal) and [four times plus two](../examples/runtime-nat-four-plus2.sigmal) check that an offset is multiplied through an outer fold. The checker verifies the source recursion; the backend combines its recognized terms into a coefficient and offset. This is a structural subset of affine expressions: a recursive step that inspects the predecessor beyond the recognized patterns still needs another lowering. This recognition depends on the checked recursive arm exposing a fixed successor chain; other equivalent equations may still need a different lowering. The direct byte loop needs a coefficient that fits `U32` and an offset that fits `U64`. Larger compositions can use the plan below. The checker's node budget can bind before these backend limits. These are limits on this export, not on `Nat` in the core.

A `Nat,Nat->Nat` entry lowers a checked affine result with one `U32` coefficient per argument and a `U64` offset. The [addition](../examples/runtime-nat-add.sigmal), [weighted sum](../examples/runtime-nat-weighted.sigmal), and [left projection](../examples/runtime-nat-left.sigmal) units cover both arguments and an unused argument. It also lowers the exact [product](../examples/runtime-nat-mul.sigmal) whose checked zero arm is zero and whose recursive step adds the other argument once. The emitter multiplies the input bytes by rows; it never iterates the numeric value of either input. The same product loop handles a one-input [square](../examples/runtime-nat-square.sigmal): both operands are the one validated argument. [Saturating subtraction](../examples/runtime-nat-sub.sigmal) lowers the checked equation `sub a Zero = a` and `sub a (S k) = pred (sub a k)` to a byte loop, rather than iterating the numeric value of `b`. The result is zero when `b > a`. The [swapped call](../examples/runtime-nat-sub-swap.sigmal) uses the same equation. A fixed positive successor count can follow the checked [subtraction](../examples/runtime-nat-sub-plus1.sigmal), [product](../examples/runtime-nat-mul-plus1.sigmal), or [square](../examples/runtime-nat-square-plus511.sigmal). The result stays in scratch while one more byte loop adds the count, including after zero or underflow. [Swapped subtraction](../examples/runtime-nat-sub-swap-plus1.sigmal) and [511 successors after a product](../examples/runtime-nat-mul-plus511.sigmal) check operand order and carry growth. A [closed constant](../examples/runtime-nat-two-constant.sigmal) can exceed the affine offset limit; the entry still validates both inputs. A [nonrecursive match](../examples/runtime-nat-two-uniform-match.sigmal) returning the same field-independent value in every arm can also select an affine result. An applied function-valued fold is lowered when its checked successor arm adds a fixed positive stride and passes its carried argument unchanged to the recursive answer. [Addition by matching the first argument](../examples/runtime-nat-add-first.sigmal) exercises this form. [Stride two](../examples/runtime-nat-first-stride2.sigmal) checks argument order, and [a zero arm referring to the matched input](../examples/runtime-nat-subject-zero.sigmal) checks its seed. This path does not recognize a recursive answer applied to a different open argument. An unused argument still needs a canonical encoding.

The exporter can also combine one checked product or saturating subtraction with affine uses of the original arguments. The [product composition](../examples/runtime-nat-product-affine.sigmal) uses two source folds for the same product and adds both inputs and a fixed offset. The [subtraction composition](../examples/runtime-nat-sub-affine.sigmal) adds an input after underflow has been settled; its [swapped form](../examples/runtime-nat-sub-swap-affine.sigmal) selects the other argument as minuend. A one-input [square composition](../examples/runtime-nat-square-affine.sigmal) uses the same path. These common cases use a single scratch slot.

For other checked compositions, the emitter builds a plan from input values, closed constants, fixed-stride folds, products, saturating subtractions, and the standard predecessor. Each computed value gets its own caller-owned scratch region until the entry returns. The [absolute difference](../examples/runtime-nat-abs-difference.sigmal) combines subtractions in both directions; the [nested product](../examples/runtime-nat-nested-product.sigmal) multiplies a computed sum; [predecessor in a product](../examples/runtime-nat-nested-pred.sigmal) first removes one from an input; and [subtraction of squares](../examples/runtime-nat-products-sub.sigmal) uses two products. Equivalent operations share one plan slot. A product's addend must be independent of the step's predecessor and recursive answer, so a triangular-number fold cannot be mistaken for multiplication. The plan still recognizes only these checked equations; arbitrary recursion and other match shapes need further lowering.

If flattening an affine expression would exceed the direct loop's coefficient or offset limit, the same plan can keep its checked operations separate. [Four stride-257 folds](../examples/runtime-nat-wide-scale.sigmal) compute `257^4 * n` with four stages. [Addition with a wide closed seed](../examples/runtime-nat-wide-add.sigmal) preserves the full `2^64` seed. Each stage still has its own representable stride and uses caller-owned scratch. The C fixtures exercise both entries on x86-64 and Wasm, including scratch exhaustion without an output write.

A nonrecursive match on the standard `Nat` can choose different results for `Zero` and `S k`. The successor arm receives the exact predecessor, so [choosing the predecessor](../examples/runtime-nat-choice.sigmal), [returning the original input](../examples/runtime-nat-choose-input.sigmal), [nesting those choices](../examples/runtime-nat-nested-choice.sigmal), and [choosing between two inputs](../examples/runtime-nat-two-choice.sigmal) all lower through the plan. The entry validates every input first, then evaluates both arms and selects by whether the subject has zero bytes. Both arms are total; scratch must also hold work for the unselected arm. When the final choice might return a borrowed input, the plan stages one final copy in scratch before writing output, preserving overlapping input and output buffers. Recursive matches still need one of the recognized arithmetic shapes.

On Windows x64, a plan may contain at most 64 computed operations, including choices. The exporter rejects a larger plan before LLVM can introduce an external stack-probe call. This limit applies to the plan path, not to the supported direct byte loops.

```sigmal
{{#include ../examples/runtime-nat-plus1.sigmal}}
```

```sh
target/release/sigmalc x86_64-ir runtimePlus1 'Nat->Nat' \
    < book/src/examples/runtime-nat-plus1.sigmal
target/release/sigmalc wasm32-object runtimePlus1 'Nat->Nat' \
    < book/src/examples/runtime-nat-plus1.sigmal > runtime-plus1.o
target/release/sigmalc wasm32-object runtimeAdd 'Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-add.sigmal > runtime-add.o
target/release/sigmalc x86_64-ir runtimeMul 'Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-mul.sigmal
target/release/sigmalc x86_64-ir runtimeSub 'Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-sub.sigmal
target/release/sigmalc x86_64-ir runtimeSquare 'Nat->Nat' \
    < book/src/examples/runtime-nat-square.sigmal
target/release/sigmalc wasm32-object runtimeNestedProduct 'Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-nested-product.sigmal > runtime-nested-product.o
```

`Export::new("runtimePlus1", 1).nat_ir(&checked, target)` provides the same IR from Rust; `nat_object` uses the embedded LLVM backend. This request needs a target-specific IR or relocatable object format. A caller supplies the input, output, and scratch buffers. Wasm objects use static relocations for a static link into a bare module. A nonzero one-input constant or a two-input constant above `U64` adds private data that the linker places in the module's memory; its object has no external symbols. Other exports can refer to linker-supplied stack or table symbols. The compiler does not yet emit position-independent objects for shared Wasm modules. No allocator, libc function, or implicit runtime state belongs to the generated entry.

A [record of buffered functions](../examples/runtime-nat-record.sigmal) can export both arities from one checked unit. Select `bump=Nat->Nat` and `left=Nat,Nat->Nat` with `--export`; each name is a text field key and a public entry name. The [C caller](../examples/check-runtime-nat-record.c) runs both entries from one object on ELF and Wasm, including a scratch-exhaustion call that leaves output unchanged. For example:

```sh
target/release/sigmalc wasm32-object --export 'bump=Nat->Nat' \
    --export 'left=Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-record.sigmal > runtime-nat-record.o
```

Use `wasm32` or `x86_64` in place of `wasm32-object` to link the selected fields directly. Rust uses `RecordExports::link`, and a C embedder uses `SIGMAL_LINK` with `SIGMAL_NAT` field tags.

The reference Wasm linker exports a bare module's defined memory by default and leaves it growable unless a fixed maximum was requested. An external host can obtain a disjoint buffer grant by calling `memory.grow` and using only the newly added pages. Another grant is valid when the caller can prove it does not overlap linked data or the stack. The returned old page count gives the first new byte offset as that count times 65,536; a failure result provides no new grant. When growing, request enough pages for the input, output, scratch, and an aligned `output_len`, then keep those ranges valid for the call. This avoids guessing where the linker placed constants or the stack. The fixed one-page [byte-fold exchange buffer](#folding-a-borrowed-byte-slice) keeps its separate contract. [LLVM 20 Wasm linker memory defaults](https://llvm.googlesource.com/llvm-project/+/refs/tags/llvmorg-20.1.4/lld/wasm/Driver.cpp)

C embedders use `SIGMAL_NAT_IR` or `SIGMAL_NAT_OBJECT` with `sigmal_compile` or an in-memory build request. Set `export_name` to the function name, `arity` to 1 or 2, and `target` to `SIGMAL_WASM32`, `SIGMAL_X86_64`, or `SIGMAL_WINDOWS_X86_64`. Leave operation bindings, imports and supplemental objects empty. IR needs no LLVM backend; object output needs the selected embedded backend. A wrong source type or an unsupported body returns `SIGMAL_REQUEST_FAILED`. `SIGMAL_NAT_BYTES` is the separate operation for a closed value computed while checking. The C request status is separate from the generated entry's return codes below.

The C entry has this signature on x86-64 System V, Windows x64, and wasm32. `size_t` has the target pointer width.

```c
uint32_t runtimePlus1(const uint8_t *input, size_t input_len,
                      uint8_t *output, size_t output_cap, size_t *output_len,
                      uint8_t *scratch, size_t scratch_cap);
uint32_t runtimeAdd(const uint8_t *a, size_t a_len,
                    const uint8_t *b, size_t b_len,
                    uint8_t *output, size_t output_cap, size_t *output_len,
                    uint8_t *scratch, size_t scratch_cap);
```

Each input is the shortest little-endian byte representation: zero has length zero; every nonzero value ends in a nonzero byte. The output uses the same form. Each nonzero-length buffer must cover its stated length or capacity. A zero-length buffer may have a null pointer. `output_len` must point to a writable `size_t`. Inputs may overlap each other and the output. Scratch and `output_len` must be disjoint from the inputs, output, and each other. Writable caller buffers must not overlap the object's linked data, including a closed numeral's bytes in Wasm memory. Scratch content after a call is unspecified.

| Return | Meaning | Changes visible to the caller |
| --- | --- | --- |
| `0` | Success | Writes the exact output bytes and their length. |
| `1` | Noncanonical input | Leaves output and `*output_len` unchanged. |
| `2` | Scratch exhausted | Leaves output and `*output_len` unchanged. |
| `3` | Output too small | Leaves output bytes unchanged; writes the required length to `*output_len`. |

The entry checks every input form before writing output or scratch. Computed results stage each byte in scratch, so input and output may share storage. For a two-input constant above `U64`, the entry checks that scratch can hold the result, then copies from private data without writing scratch. Scratch exhaustion takes priority over a short output. For a recognized one-input affine expression emitted as one direct byte loop, `max(input_len + 4, 8) + 1` scratch bytes suffice when that sum fits in `size_t`. The predecessor needs `input_len` scratch bytes, including when the result loses its highest byte; zero needs none. Positive fixed successors after the predecessor need scratch for the final result length; `input_len + 8` suffices when that sum fits in `size_t`. For an affine or product two-input result emitted as one direct loop, `a_len + b_len + 9` suffices when that sum fits in `size_t`. A product of two nonzero inputs requires scratch for `a_len + b_len` bytes even when its shortest result uses one byte less. For a one-input square, the product step needs `2 * input_len` scratch bytes when the input is nonzero. A zero input makes the product zero and needs no scratch. Subtraction needs the minuend's byte length in scratch when the minuend is nonzero and the subtrahend has at most as many bytes; otherwise it needs none. This also applies when the source exchanges the two arguments. Successors after a product, square, or subtraction require the larger of that producer's scratch requirement and the final result length. A closed numeral needs its own byte length, which can exceed the input length. A multi-operation plan retains each computed result in scratch. Its required capacity is the maximum, over its computed stages, of the lengths of all preceding results plus that stage's full working capacity, including its result. A subtraction can need its full minuend length even when it returns zero; a predecessor can need its input length even when its result shrinks. Product working bytes can likewise exceed the shortest result. The four stages of `257^4 * 1` need 14 bytes: 2 + 3 + 4 + 5. A choice evaluates both arms and may reserve a final copy of its selected result, even if one arm is not used at runtime. These scratch bounds describe the current experimental emitter; callers can grow scratch and retry after status `2`, which leaves `output_len` unchanged. The [one-input C caller](../examples/check-runtime-nat.c) and [two-input caller](../examples/check-runtime-nat-two.c) check 300-byte inputs, a 600-byte product, nested operations, a 17-byte closed constant, successors after checked operations, wide subtraction, invalid encodings, short capacities, and overlapping buffers on native code and Wasm. Other runtime `Nat` operations and more arguments remain open. The CLI can link a single entry directly from source, or the caller can save and relink its object. Record selections can also link directly.

For a direct producer-plus-successor composition, scratch must hold the larger of the checked producer's working bytes and the final result. An underflowed subtraction contributes zero bytes to the second pass; an input added afterward can still require scratch. The C callers check that case, as well as equivalent product folds and overlap between input and output. A separate C caller checks the Windows x64 calling convention on a Linux host, and the COFF objects link without imports. Native Windows execution remains unverified.

### Running a checked natural-number program

The buffered `Nat` exporter above recognizes particular arithmetic shapes. A separate pure-program export runs checked `Nat -> Nat` and `Nat -> Nat -> Nat` functions through the scratch-backed evaluator. It accepts the [parity example](../examples/program-nat-parity.sigmal), whose recursive answer is matched again. The arithmetic exporter rejects that body. The two exports have different lowering paths; the compiler does not silently switch paths.

```sigmal
{{#include ../examples/program-nat-parity.sigmal}}
```

```sh
target/release/sigmalc x86_64-object parity 'Nat->Nat@program' \
    < book/src/examples/program-nat-parity.sigmal > parity.o
target/release/sigmalc x86_64-object weightedPair 'Nat,Nat->Nat@program' \
    < book/src/examples/program-nat-pair.sigmal > weighted-pair.o
target/release/sigmalc x86_64 weightedPair 'Nat,Nat->Nat@program' \
    < book/src/examples/program-nat-pair.sigmal > libweighted-pair.so
```

The two-input program matches its second argument and computes twice the first plus the second. Both arguments can exceed a machine word. The same source can link directly to a Windows x86-64 DLL. The [direct-link test](../../../compiler/tests/direct_links.rs) checks its export and lack of static imports; running it on Windows remains open.

Rust uses `Export::new("parity", 1).nat_program_ir(&checked, target)` or `nat_program_object`; use arity 2 for the [two-input example](../examples/program-nat-pair.sigmal). C embedders request `SIGMAL_NAT_PROGRAM_IR` or `SIGMAL_NAT_PROGRAM_OBJECT` with arity 1 or 2, a C ABI target, and no imports, bindings, or supplemental objects. The entry uses the buffered `Nat` arguments shown above, including a second input pointer and length at arity 2, followed by `uint64_t *scratch, size_t scratch_words`. Scratch capacity counts eight-byte words, unlike the byte count in the arithmetic export. Each input and the output use shortest little-endian bytes. The inputs may overlap each other and the output; scratch and `output_len` must be disjoint from both inputs, the output, and each other.

Status `0` writes the value and its length. Status `1` rejects either noncanonical input before using scratch and changes neither output nor length. Status `2` means insufficient scratch, a Wasm scratch range above 4 GiB, or writable storage overlapping linked literal data; it also changes neither. Status `3` writes the required length without changing output bytes. The [C caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/nat-program-caller.c) is compiled and run on x86-64 and Wasm by `sh compiler/check.sh --llvm`; it checks zero, parity, carries across 64-bit limbs, malformed input in either position, short output, scratch exhaustion, and overlapping input and output.

The [2048-successor example](../examples/program-nat-add-2048.sigmal) computes an offset over an open input through a checked fold. The kernel still checks the fold, but the VM lowers its resulting successor chain to one addition over packed limbs. Its IR and scratch use stay small relative to the offset. The C caller checks the carry through two full limbs. For a checked fold with `F Zero = seed` and `F (S k) = S^stride (F k)`, the VM multiplies its subject by a fixed positive stride and adds the seed in one pass over packed limbs. The [stride-two](../examples/program-nat-stride-two.sigmal) and [stride-257](../examples/runtime-nat-stride257.sigmal) examples check carry across limbs. The recognized stride must fit `U32`.

The [power-of-two program](../examples/program-nat-power-two.sigmal) uses a two-argument `add` that recurses on its last argument. It doubles the previous result at each step, so inputs 64 and 100 produce wide results without walking every successor of the intermediate value. A [second power-of-two program](../examples/program-nat-applied-add.sigmal) recurses on the first argument instead and passes its second argument unchanged to each recursive call. The VM captures the first argument once when this fold returns a function. A [runtime match selecting a partial application](../examples/program-nat-partial-add.sigmal) then calls it with a distinct argument: input `5` gives subject `5`, argument `6`, and result `11`. The same packed operation handles a [stride-257 fold with a carried seed](../examples/program-nat-carried-stride-257.sigmal); a [second fixture](../examples/program-nat-carried-repeat.sigmal) calls one stored fold with two different seeds. The [unequal-width sum](../examples/program-nat-wide-sum.sigmal) tests carry across limbs of different lengths. A [changing carried argument](../examples/program-nat-changing-argument.sigmal) stays on the ordinary recursive path. Larger source folds can still reach the checking budget before emission.

The evaluator stores positive naturals as packed limbs, so a shallow match can inspect a very wide value. Other recursive programs can still need scratch proportional to the **numeric value**, rather than its byte length. Parity on a huge input is therefore likely to return status `2` with any practical buffer. Accumulator updates outside the recognized fixed-stride forms still use the ordinary recursive path. The arithmetic exporter remains the appropriate path for its recognized wide operations. This program boundary accepts one or two `Nat` inputs and one `Nat` output; other signatures and unsupported runtime terms remain open.

### Running a checked integer program

The pure-program exporter accepts checked `Int -> Int` and `Int -> Int -> Int` functions. Select [negation](../examples/program-int-negate.sigmal) with `Int->Int@program`:

```sh
target/release/sigmalc x86_64-object negate 'Int->Int@program' \
    < book/src/examples/program-int-negate.sigmal > negate.o
```

For two inputs, the [subtraction fixture](../examples/program-int-sub.sigmal) calls the checked standard arithmetic library:

```sh
target/release/sigmalc x86_64-object subtract 'Int,Int->Int@program' \
    --unit integers=book/src/examples/signed-arithmetic.sigmal \
    < book/src/examples/program-int-sub.sigmal > subtract.o
```

Rust callers use `Export::new("negate", 1).int_program_ir(&checked, target)` or `int_program_object`; use arity 2 for subtraction. C embedders request `SIGMAL_INT_PROGRAM_IR` or `SIGMAL_INT_PROGRAM_OBJECT` with arity 1 or 2, a C ABI target, and no imports, bindings, or supplemental objects. The entry has the same input pointer and length pairs, output, and word-counted scratch parameters as the `Nat` program entry at that arity.

Each input and the output start with a tag byte: `0` for `Int.Nonnegative`, `1` for `Int.NegativeStep`. The remaining bytes encode the constructor's `Nat` payload in shortest little-endian form, with an empty payload for zero. Thus `[0]` is zero, `[1]` is −1, and `[1, 1]` is −2. An empty input, another tag, or a payload with a zero most significant byte is invalid. The inputs may overlap each other and the output; scratch and `output_len` must be disjoint from both inputs, output, and each other.

Status `0` writes the result and length. Status `1` rejects a malformed input before scratch use, and status `2` reports scratch exhaustion or an invalid writable range; neither changes output or length. Status `3` leaves output bytes unchanged and writes the required length. The C caller checks subtraction order, zero, malformed second inputs, scratch exhaustion, short output, and output overlapping the second input on both x86-64 and Wasm. Scratch use depends on the checked program. In particular, the signed arithmetic library's `difference` walks the smaller magnitude one successor at a time, so subtracting large same-sign operands can exhaust scratch.

## Extracting the low bits of an integer

A checked [conversion](#converting-between-integer-types) of −255 to `U8` reports `Below`. A caller that needs just the low byte can ask for the low eight bits instead. The result is 1 because −255 and 1 differ by 256.

```sigmal
{{#include ../examples/low-bits-add.sigmal}}
```

The [bit operations](../examples/bit-operations.sigmal) live under the provisional name `.std.low.bits`. The example uses `Int.NegativeStep 254` for −255. The constructor `Positive.Succ 7` witnesses that 8 is positive. It cannot supply evidence for width zero.

| Expression | Type | Value in this example |
| --- | --- | --- |
| `lowBits 8 (Positive.Succ 7) (Int.NegativeStep 254)` | `Fin 256` | Position 1 |
| `toU8` applied to that position | `U8` | 1 |
| `widen` applied to that byte | `U32` | 1 |

Only the first step discards high bits. The [byte adapter](collections.md#converting-a-byte-string-to-a-vector) accepts exactly `Fin 256`. A five-bit extraction gives `Fin 32`, even when the position itself fits in a byte.

```sh
target/release/sigmalc check < book/src/examples/low-bits-proof.sigmal
target/release/sigmalc ir addTwo 1 < book/src/examples/low-bits-add.sigmal
```

The checker computes the byte before code generation. The IR contains the same two additions as [the original function](../examples/add-two.sigmal). In [QEMU](#booting-a-rust-kernel-in-qemu) the kernel compares the two linked images byte for byte on each enabled target.

### Keeping the width in the type

The [proof unit](../examples/low-bits-proof.sigmal) passes an unknown positive width through a function. Its result keeps that width in the bound.

```sigmal
{{#include ../examples/low-bits-proof.sigmal:1:5}}
```

Use `value (pow2 k) i` to read the natural number at position `i`. At 257 bits, −(2²⁵⁶ + 1) gives the position 2²⁵⁶ − 1. Expanding that value would require 2²⁵⁶ − 1 calls to `Fin.Next`. The checker keeps the bound and position as two closed naturals. A match exposes one constructor, and comparison with an explicit constructor uses the same expansion. The profile’s `value` function reads the index directly. A caller can also [define a reader by induction](#replaying-a-257-bit-position).

The [reference definitions](../examples/low-bits.sigmal) compute `pow2 k` by adding one to a mask. The mask starts at zero. Each step doubles the previous mask and adds one, so after `k` steps the mask has exactly `k` low bits set. For a closed width the checker can build those bits directly. It checks that both recursions start at zero and that the inner one doubles the previous answer. Doubling the predecessor instead would give 7 at width 4, where the mask must be 15.

The [replay test](#replaying-a-257-bit-position) also runs at width 4,096. The consumer spells the expected mask with 1,024 hexadecimal digits. Replacing its first `f` with `7` clears a single bit and makes replay fail.

### Checking a 4,096-bit index in a small kernel

The [range example](../examples/range-status.sigmal) checks the last valid position and the first invalid one. The low 4,096 bits of −1 give the last position. Adding one gives the size, `2^4096`. Its binary representation takes 4,097 bits.

```sigmal
{{#include ../examples/range-status.sigmal}}
```

After [building the 16 MiB kernel](#booting-the-compiler-without-a-c-runtime), ask it for the LLVM IR.

```sh
sh compiler/run-guest.sh ir rangeStatus 0 < book/src/examples/range-status.sigmal
```

Both checks finish during compilation. The generated function contains just `ret i32 42`. Change the first request from `last` to `size` and the function returns 1. Starting from the original, change the second request from `size` to `last` and it returns 2. Only the status word crosses the machine interface.

The [Agda model](../examples/PositionCycle.agda) proves that the algorithm gives the specified position. The compiler tests compare the accelerated results with a separately checked copy of the Sigmal definitions at small widths. At larger widths they compare each output bit with the corresponding input bit or its complement. The compact representation stays inside the checker. [Experimental version 2](checked-interfaces.md#referring-to-a-standard-family) can name the standard `Fin` family. The scalar ABI still requires an explicit machine representation for runtime inputs and outputs.

### Checking the low byte of −1

The [producer](../examples/last-byte-proof.sigmal) computes the low eight bits of −1. Its proof identifies the result with itself. The [consumer](../examples/last-byte-claim.sigmal) asks for a more specific check. It defines the last position by induction and asks for that position on both sides of the equation.

```sigmal
{{#include ../examples/last-byte-claim.sigmal}}
```

Run the producer and consumer in [separate boots](#checking-a-proof-across-boots).

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove < "$ex/last-byte-proof.sigmal" > last-byte.cbor
sh compiler/run-guest.sh replay "$ex/last-byte-claim.sigmal" < last-byte.cbor
```

The reader checks that the supplied proof has the requested type. The equality check compares position 255 with the consumer’s `last 255`. Replace `last 255` with `Fin.First 255` in the claim and replay fails. Both positions have type `Fin 256`.

Writing 255 nested applications of `Fin.Next` would exhaust the reader’s nesting budget. Instead, the writer includes the following [checked function](../examples/fin-position.sigmal) and applies it to 0 and 255. The reader checks the function body using the ordinary rules for recursion.

```sigmal
{{#include ../examples/fin-position.sigmal}}
```

For position `i` in `Fin n`, the first argument is `n − i − 1`. The constructor `First` accounts for the first place, and each `Next` adds one to both the position and the bound. The [Agda proof](../examples/PositionCycle.agda) shows that these two arguments reconstruct both the bound and the position for every `Fin` value.

### Replaying a 257-bit position

The [producer](../examples/last-position-proof.sigmal) takes the low 257 bits of −1. The [consumer](../examples/last-position-claim.sigmal) writes the expected index in hexadecimal and defines its own functions to construct the last position and read its index.

```sigmal
{{#include ../examples/last-position-claim.sigmal}}
```

```sh
ex=book/src/examples
sh compiler/run-guest.sh prove < "$ex/last-position-proof.sigmal" > top.cbor
sh compiler/run-guest.sh replay "$ex/last-position-claim.sigmal" < top.cbor
```

The [package](checked-interfaces.md#referring-to-a-standard-family) contains the same function as in the byte example. Its arguments are 0 and 2²⁵⁷ − 1. After checking both arms, the compiler can compute `position b i` directly on the digits. Its index is `i` and its bound is `b + i + 1`. The checker recognizes the standard constructors by their declaration and brand. A separate type with constructors named `First` and `Next` keeps its own recursion.

The reader’s `rank` starts at zero and adds one for each `Next`. More generally, when `First` returns a constant `a` and `Next` adds a fixed number `s` of successors to the recursive answer, the result at index `i` is `a + s × i`. For example, with a four-byte header and three bytes per entry, position 3 starts at byte 13. If the first arm reads the remaining bound or the step inspects the previous position, the checker may still have to visit every predecessor.

Try replacing the last `top` in the final line with `(Fin.First mask)`. This changes the requested position while keeping its type. Replay rejects the claim.

## Adding signed bytes

A signed byte can hold −128 through 127. The [saturating adder](../examples/saturating-add-i8.sigmal) widens two bytes to `I32` before adding them. Their sum lies between −256 and 254, so it fits exactly. The function clamps the sum at both ends and keeps the low byte of any result in range.

```sigmal
{{#include ../examples/saturating-add-i8.sigmal}}
```

`fromBitsI8 0x80` reads the bits of a `U8` as an `I8`, giving −128. The reverse operation, `toBitsI8`, returns 128. Both preserve all eight bits. An ordinary numeral in an `I8` position must already fit. For example, binding `- = wrapSubI8 0;` lets you write `-1`, but [`-128` fails](core/source-literals.md#checking-a-whole-number) because the argument 128 exceeds 127.

The C declaration is `int8_t satAddI8(int8_t, int8_t)`. In Rust, request `.with_scalars(&[Scalar::I8, Scalar::I8], Scalar::I8)`. The C API takes three `SIGMAL_I8` tags. Look for [`signext`](https://llvm.org/docs/LangRef.html#parameter-attributes) on both arguments and the result in the LLVM IR, `sext` for the two widening operations and `icmp slt` for signed comparisons.

```sh
cli=target/release/sigmalc
src=book/src/examples/saturating-add-i8.sigmal
"$cli" ir satAddI8 'I8,I8->I8' < "$src"
"$cli" wasm32 satAddI8 'I8,I8->I8' < "$src" > signed-byte.wasm
wasm-interp signed-byte.wasm -r satAddI8 -a i32:4294967168 -a i32:4294967295
```

The [Wasm C ABI](ffi.md#narrow-integers-in-wasm32-c-calls) carries −128 as `0xffffff80` and −1 as `0xffffffff`. WABT prints those words as unsigned decimals. The result is `i32:4294967168`, the lower limit of −128. The [C caller](../examples/scalar-client.c) checks every pair of signed bytes on both targets.

The prototype’s `.machine` record provides the following operations at `I8`, `I16`, `I32` and `I64`. Replace the `I8` suffix with the operand type. Both arguments of a binary operation have the same type.

| Names at `I8` | Result |
| --- | --- |
| `wrapAddI8`, `wrapSubI8`, `wrapMulI8` | Low bits of the exact answer at the operand width, interpreted in two’s complement |
| `bitAndI8`, `bitOrI8`, `bitXorI8` | Bitwise result at the input width |
| `eqI8`, `ltI8` | Standard `Bool` for equality or signed order |
| `shiftLeftI8`, `shiftRightI8` | Left shift with zero fill or right shift with sign fill |
| `toBitsI8`, `fromBitsI8` | Same bits in the corresponding unsigned or signed type |

The shift count uses the low three, four, five or six bits at widths 8, 16, 32 or 64. For example, `shiftRightI8 (fromBitsI8 0x80) (fromBitsI8 0xff)` shifts −128 right by seven and returns −1.

`widenI8` and `widenI16` return `I32`. `widenI32` returns `I64`. All three preserve the signed value. For a closed result, Rust’s `Checked::as_i8`, `as_i16`, `as_i32` and `as_i64` each require the exact type.

## Adding a network byte pair to a checksum

The [Internet checksum](https://www.rfc-editor.org/rfc/rfc1071.html#section-1) groups adjacent bytes into 16-bit words. The first byte is the high byte. For example, the pair `01 02` contributes 258. The following function adds one pair to a running sum. Passing the bytes separately makes their order explicit on either target.

```sigmal
{{#include ../examples/add-pair.sigmal}}
```

Each byte fits in a `U16`. The function uses `widen` to convert the byte to `U32` and `low16` to keep its low 16 bits. A wrapped sum smaller than `acc` indicates a carry. Add that carry back into the low bit. The largest possible sum is `0x1fffe`, so the extra addition always fits.

The compiler can evaluate the four pairs in [RFC 1071’s example](https://www.rfc-editor.org/rfc/rfc1071.html#section-3) before emitting code.

```sh
cli=target/release/sigmalc
src=book/src/examples/add-pair.sigmal
"$cli" ir sum '->U16' --unit "pair=$src" <<'SIGMAL'
a = .pair 0 0 1;
b = .pair a 0xf2 3;
c = .pair b 0xf4 0xf5;
.pair c 0xf6 0xf7
SIGMAL
```

The function returns `i16 56818`, or `0xddf2`. This is the running sum. To finish the checksum, complement it once with `.machine.bitXor16 0xffff`, which gives `0x220d`. If the input has an odd number of bytes, supply zero as the low byte of the last pair before taking the complement.

For a runtime call, the C signature is `uint16_t addPair(uint16_t, uint8_t, uint8_t)`. The [Wasm C ABI](ffi.md#narrow-integers-in-wasm32-c-calls) carries all four slots in `i32`. The caller must zero-extend the arguments and the callee zero-extends the result. Use the [embedded Wasm backend](#building-the-embedded-backends) to try a carry.

```sh
"$cli" wasm32 addPair 'U16,U8,U8->U16' < "$src" > pair.wasm
wasm-interp pair.wasm -r addPair -a i32:65535 -a i32:0 -a i32:1
```

The result is `i32:1`. Changing the last byte to zero gives `i32:65535`. A `U16` literal must fit exactly. The compiler rejects `65536` in a `U16` slot. To discard bits deliberately, `low16 65536` takes the low 16 bits of a `U32` and gives zero. In the other direction, `widen16 : U16 -> U32` preserves every value.

## Saturating a 64-bit counter

Suppose a byte counter must stay at its maximum once it fills up. The prototype provides wrapping addition and an unsigned comparison. Those two operations suffice to define [saturating addition](../examples/saturating-add64.sigmal) in Sigmal.

```sigmal
{{#include ../examples/saturating-add64.sigmal}}
```

When the exact sum fits, adding an unsigned increment leaves the counter unchanged or increases it. When the sum overflows, `wrapAdd64` subtracts 2⁶⁴. The increment is smaller than 2⁶⁴, so the wrapped sum is strictly less than the old count. Only that case selects the maximum.

```sh
cli=target/release/sigmalc
src=book/src/examples/saturating-add64.sigmal
"$cli" ir satAdd64 'U64,U64->U64' < "$src"
```

The generated function uses one `add i64`, one unsigned comparison (`icmp ult`) and one `select`. Adding 1 to 4,294,967,295 returns 4,294,967,296. Adding 1 to 2⁶⁴ − 1 leaves the counter at 2⁶⁴ − 1.

The prototype’s `.machine` record supplies these unsigned operations at four widths. Use the names below for `U32`. Append `8`, `16` or `64` for the other widths. For example, `wrapAdd8 255 1` returns zero and `wrapAdd16 255 1` returns 256. Both operands have the selected type. Comparisons return the standard `Bool`. All other results have the operand type.

| Operation | Name at `U32` | Example at another width |
| --- | --- | --- |
| [Wrapping arithmetic](core/numbers.md#fixed-width-arithmetic) | `wrapAdd`, `wrapSub`, `wrapMul` | `wrapMul16` |
| Bitwise logic | `bitAnd`, `bitOr`, `bitXor` | `bitXor8` |
| [Logical shifts](#shifting-a-word) | `shiftLeft`, `shiftRight` | `shiftRight64` |
| Equality and unsigned order | `eqWord`, `ltWord` | `ltWord16` |

To change widths, use `widenWord : U32 -> U64` or `lowWord : U64 -> U32`. Widening fills the upper bits with zeros. Extracting the low word discards the upper 32 bits. For instance, `lowWord 0x1_0000_002a` gives 42. The [C client](../examples/scalar-client.c) checks the arithmetic, bit operations, shifts and comparisons on 169 pairs of words for each target.

## Shifting a word

The [machine profile](machine-and-memory.md#signed-division-remainder-and-shifts-in-wasm) in the unreleased compiler supplies `shiftLeft` and `shiftRight`. Each takes a `U32` value and a `U32` count. Both shifts fill with zeros and use the low five bits of the count. Shifting 1 left by 31, 32, 33 and `0xffff_ffff` gives `0x8000_0000`, 1, 2 and `0x8000_0000`. Shifting `0x8000_0000` right by 31 gives 1.

`shiftLeft8` and `shiftRight8` use the low three bits of a `U8` count. The `U16` variants use the low four bits of a `U16` count. For example, `shiftLeft16 1 16` gives 1, and `shiftRight8 128 9` gives 64.

`shiftLeft64` and `shiftRight64` take a `U64` value and a `U64` count. They use the low six bits of the count. Shifting by 64 preserves the input. Shifting by 65 has the same effect as shifting by 1. To pass a `U32` count, write `shiftRight64 x (widenWord n)`.

For `I32`, [the signed operation](#adding-signed-bytes) is `shiftRightI32`. For code that represents Wasm integers as `U32` bit patterns, the signed right shift and both rotations from the [Wasm inventory](machine-and-memory.md#the-integer-instructions-of-wasm32) have short Sigmal definitions. The following compile unit returns them as a record.

```sigmal
{{#include ../examples/word-shifts.sigmal}}
```

For a rotation by `n`, the low five bits of `wrapSub 0 n` give the count in the other direction. At a multiple of 32 both shifts preserve the input. For a signed right shift, `sign` is either zero or all ones. When the top bit is set, complementing the input and then the result turns each new zero into a one.

```sh
cli=target/release/sigmalc
examples=book/src/examples
printf '%s\n' '.bits.rotateLeft' |
    "$cli" ir rotateLeft 2 --unit "bits=$examples/word-shifts.sigmal"
```

The checker reduces shifts on known words. For runtime counts the [LLVM adapter](llvm-lowering.md#checking-wasm-integer-operations-through-llvm) masks the count before shifting, including inside a choice. Each target can choose its own instructions.

## Computing CRC-32 over eight bytes

To compute a checksum for the eight ASCII digits `12345678`, pack the first four into a little-endian word, `0x3433_3231`, and the next four into `0x3837_3635`. The [checksum function](../examples/crc32.sigmal) takes those two words in order and returns `0x9ae0_daaf`. It uses the [CRC-32 calculation from gzip](https://www.rfc-editor.org/rfc/rfc1952.html#section-8).

```sigmal
{{#include ../examples/crc32.sigmal}}
```

The register starts with all bits set. XOR each word into the register and apply `step` 32 times before taking the next word. Each step tests the low bit, shifts right and, if that bit was set, XORs the result with `0xedb8_8320`. The last XOR complements the result. Each step returns the `value` field of the selected record. The second arm uses its `feedback` field to compute `value`.

```sh
cli=target/release/sigmalc
crc=book/src/examples/crc32.sigmal
"$cli" ir crc32Words 2 < "$crc"
printf '%s\n' '.crc 0x3433_3231 0x3837_3635' | "$cli" ir digits 0 --unit "crc=$crc"
```

The first command leaves the words as parameters. Each test depends on the preceding step. The checker keeps pending operands and match arms on a stack so it can reuse each intermediate result within a substitution. The emitted IR has 64 shifts and 64 selections. The second command supplies both words. The checker computes the checksum and the generated function returns the constant `2598427311`.

The [Rust caller](../examples/check-word.rs) checks the same eight bytes by feeding one byte at a time into a register that shifts left. It tests every single-bit input, all zeros, all ones and the eight digits in both orders. The [integration test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/machine.sh) runs all 68 cases on Wasm and x86-64 and repeats the native checks after `O3` optimization.

## Checking signed division in Sigmal

The [Wasm integer contract](machine-and-memory.md#signed-division-remainder-and-shifts-in-wasm) has a useful boundary case. Dividing −2³¹ by −1 overflows. Taking the remainder of the same two words succeeds and returns zero.

The [Sigmal model](../examples/word-division.sigmal) accepts the two’s-complement bits of each operand as a `U32`. It returns a `Result U32 Fault`, reusing the [result type from the codec](../examples/option-inputs.sigmal). `Fault.ByZero` applies to both operations and `Fault.Overflow` applies only to the quotient. Checking the model or evaluating a failure constructs an ordinary value. The [raw Wasm fixture](llvm-lowering.md#checking-wasm-integer-operations-through-llvm) exercises the actual traps.

| Inputs | Quotient | Remainder |
| --- | --- | --- |
| −7 and 3 | `Ok 0xffff_fffe` (−2) | `Ok 0xffff_ffff` (−1) |
| 7 and −3 | `Ok 0xffff_fffe` (−2) | `Ok 1` |
| 7 and 0 | `Err ByZero` | `Err ByZero` |
| −2³¹ and −1 | `Err Overflow` | `Ok 0` |

### How the 32 steps work

The function first takes both magnitudes. Negating `0x8000_0000` with wrapping arithmetic leaves its bits unchanged, so the unsigned calculation can use the magnitude 2³¹. At each step `p.q` holds the unread dividend bits followed by the quotient bits found so far. The remainder is `p.r`.

```sigmal
{{#include ../examples/word-division.sigmal:11:21}}
```

The next dividend bit enters the low end of `trial`. Each step starts with a dividend prefix at most 31 bits long. The remainder is no larger than that prefix, so doubling it and adding a bit still fits in a word. For a positive divisor `d` the previous remainder is below `d`. The trial value is therefore below `2d`, and one conditional subtraction suffices.

Five applications of `twice` give 32 steps. The quotient gets the sign of the product and the remainder gets the dividend’s sign. This gives truncation toward zero. Each exported function contains one copy of each step. The example uses the existing operations on words and needs no division primitive.

### Running the examples

```sh
cli=target/release/sigmalc
examples=book/src/examples
set -- --unit "types=$examples/option-inputs.sigmal" \
    --unit "division=$examples/word-division.sigmal" --unit "entry=$examples/division-entry.sigmal"
"$cli" check "$@" < "$examples/division-proof.sigmal"
printf '%s\n' '.entry (.division.quotient)' |
    "$cli" ir wordQuotient 2 --callback-u32 fail/1 "$@"
```

The [proof unit](../examples/division-proof.sigmal) checks the displayed cases. It also checks that −2³¹ divided by 1 gives −2³¹ and divided by itself gives 1. Each of these proofs covers the given inputs.

The [export adapter](../examples/division-entry.sigmal) passes a successful word to its caller. On failure it calls `fail(state, code)` once and returns the callback’s answer. Code 1 means a zero divisor and code 2 means quotient overflow.

Run `sh compiler/check.sh --llvm` for both targets. The [C adapter](../examples/check-division.c) verifies the callback count, code and returned word. This test and the [separate LLVM fixture](llvm-lowering.md#checking-wasm-integer-operations-through-llvm) use the same [C caller](../examples/wasm-i32-operations.txt) to compare results with division in 64 bits. The test covers 70,068 pairs, including divisors on either side of powers of two.

### Returning a result with its proof

The same unit also checks an equality before the caller supplies either input. Here `Out` is the result type, `same` is equality at that type, and `refl` constructs the proof when both sides agree by conversion.

```sigmal
{{#include ../examples/division-proof.sigmal:20:24}}
```

The second field ties the first to `quotient x d`, including the result on failure. Changing only `value` to `quotient d x` or `remainder x d` invalidates the proof. This checks which computation the record returns. Proving the division algorithm correct for all inputs would require a separate argument about its steps.

Each division step uses the tentative remainder to compute both the next quotient bit and the next remainder. The checker can reach the same pair of expressions by many paths. It keeps a list of operand and match comparisons and records each pair before unfolding either side. That lets two arms share the comparison of a suspended call. Every pending pair must agree. When two lambdas bind different internal variables, the checker gives their parameters one fresh name. It only rewrites a body that uses its parameter. For a pattern like `S _`, this lets the checker reuse the comparison of a shared result even across separately written matches.

Only `value` reaches the export. The [guest test](#booting-a-rust-kernel-in-qemu) compiles `checkedQuotient` inside the kernel and `quotient` on the host. Both routes have to produce the same Wasm and ELF bytes.

## Reading a word in either byte order

The [reader](../examples/read-word.sigmal) implements the [unaligned read example](machine-and-memory.md#width-alignment-and-byte-order) using the existing [byte and callback bindings](#passing-ram-and-callbacks-to-a-function). Give it a stable, readable array of `len` bytes. A null base works for an empty array. A nonzero `aligned` asks the reader to check that the offset is a multiple of four. The caller must also align the base if the address itself must be four-byte aligned. An `order` of zero selects little-endian decoding. Any other value selects big-endian decoding.

```c
uint32_t readWord(const uint8_t *base, uint32_t (*fail)(void *, uint32_t),
                  void *state, uint32_t len, uint32_t i,
                  uint32_t order, uint32_t aligned);
```

The reader checks `i < len` before subtracting. It can then check that `len - i` is at least four without wrapping either calculation. A short range calls `fail(state, 1)`. If all four bytes fit but the requested alignment fails, the call is `fail(state, 2)`. Both paths return the callback’s answer without reading the array. The callback can record the error in `state`. Every word, including `0xffff_ffff`, is a possible successful result.

For the bytes `44 33 22 11` at offsets 1 through 4, allowing an unaligned read gives `0x11223344` in little-endian order and `0x44332211` in big-endian order. Requiring alignment reports error 2. If the array ends before offset 4, error 1 takes priority.

```sh
cli=target/release/sigmalc
examples=book/src/examples
"$cli" check --unit "bits=$examples/word-shifts.sigmal" \
    --unit "reader=$examples/read-word.sigmal" < "$examples/word-proof.sigmal"
"$cli" x86_64 readWord 4 --load-u8 load --callback-u32 fail/1 \
    < "$examples/read-word.sigmal" > reader.so
"$cli" wasm32 readWord 4 --load-u8 load --callback-u32 fail/1 \
    < "$examples/read-word.sigmal" > reader.wasm
```

The [proof unit](../examples/word-proof.sigmal) supplies a handler that records each read, failure and return. It checks these examples by reduction, including a three-byte remainder at the end of a range of length `0xffff_ffff`. Its successful traces contain four consecutive byte requests. The compiler may combine ordinary RAM reads when that preserves the [observable result](machine-and-memory.md#what-a-ram-optimization-must-preserve).

The [Rust caller](../examples/check-word.rs) checks 960 combinations of length, offset, order and alignment against native code. It generates the same assertions for a [Wasm caller](../examples/check-machine.wast). A [second entry](../examples/shift-word.sigmal) selects one of the five shifts and rotations at runtime. The caller compares each operation with Rust on six inputs and 67 counts per input, including every count from 0 through 64. The test repeats both comparisons after optimizing the LLVM IR at `O3`.

## Folding a borrowed byte slice

Use `bytes` to fold over a borrowed slice once per call. Use [`--fold-u8`](#folding-a-range-before-and-after-a-store) when a program chooses a range or combines folds with stores and calls.

The [checksum](ffi.md#exporting-a-checksum) adds the bytes of a caller’s buffer modulo 2³². Its only dependency is an ordinary [compile unit](../examples/checksum-inputs.sigmal) that selects six names from `.machine` and packages `foldBytes` as `bytes.foldLeft`.

```sigmal
{{#include ../examples/checksum.sigmal}}
```

Use the same source for both exports. These commands assume a release build with the embedded backends.

```sh
src=book/src/examples/checksum.sigmal
inputs=checksumInputs=book/src/examples/checksum-inputs.sigmal
target/release/sigmalc wasm32 checksum bytes --unit "$inputs" < "$src" > checksum.wasm
target/release/sigmalc x86_64 checksum bytes --unit "$inputs" < "$src" > libchecksum.so
```

The word `bytes` selects the calling convention. A native caller passes a `const uint8_t *` and a `size_t`. Wasm takes an offset and count as two `i32` values. The [one-page memory contract](compilation.md#a-memory-contract-for-the-checksum-fixture) gives the caller the upper 32 KiB. Keep every byte in the slice readable and unchanged until the call returns. A zero count permits a null native pointer or the Wasm end offset `65536`.

When you request this export, the compiler applies the checked function to a symbolic slice. Every path must reduce to one call to the machine profile’s `foldBytes` on that slice. A [runtime choice](#choosing-a-fold-before-reading-the-slice) can select the call. The checksum starts at zero. A [fold with extra word arguments](#passing-words-to-a-byte-fold) can compute its seed from them. The partial application `bytes.foldLeft step 0` works too. The step takes a `U32` accumulator and a `U8` byte. Its body must reduce to arithmetic, comparisons, scalar selections and byte widening. For instance, a runtime match can select a byte to widen. It can also [select the function](#choosing-a-function-while-reading-bytes) that receives the byte. Checking the program reads no caller memory.

The generated loop tests the unsigned index before each read. It visits bytes in increasing order and returns the seed immediately on empty input. This adapter is for ordinary shared storage. It does not provide volatile device reads, validate the caller’s grant or retain a pointer after return.

| Output | CLI command before the export name | Rust method on `Checked` | C operation |
| --- | --- | --- | --- |
| LLVM IR | `wasm32-ir` or `x86_64-ir` | `byte_fold_ir` | `SIGMAL_BYTES_IR` |
| Object | `wasm32-object` or `x86_64-object` | `byte_fold_object` | `SIGMAL_BYTES_OBJECT` |
| Linked image | `wasm32` or `x86_64` | `link_byte_fold` | `SIGMAL_BYTES_LINK` |

All three Rust methods take the export name and target. Even the IR depends on the target’s count width. For this checksum, pass the target and set `arity` to zero in C. Leave `import_u32` and the object list empty. The Wasm object’s `sigmal.byte_fold` custom section lists the names of the exported folds, separated by commas. A single fold still uses just its name.

When you [relink a saved object](#relinking-a-saved-entry), selecting any of those names requires the entry object to be the only input. All selected folds share the same one-page memory. The linker puts a 16 KiB stack at the start of the page. The current emitter generates functions without static data. The adapter rejects a fold object with data segments to keep the exchange buffer clear. The caller can use bytes `[32768, 65536)` for every call. Selecting only scalar fields leaves the memory layout at the linker’s defaults. A fold in a dependency cannot set the entry’s memory layout.

Use the same compiler build to emit and relink Wasm byte folds. Older linkers can mistake a list of fold names for one unknown name and omit the memory limit. Rebuild older objects that lack the section. A stripped marker leaves the linker unable to distinguish a fold from an ordinary function with the same machine signature. When using an external linker, supply the [memory layout](compilation.md#a-memory-contract-for-the-checksum-fixture) explicitly.

Run `sh book/src/examples/check-checksum.sh --compiler target/release/sigmalc` to execute both outputs. The [callers](compilation.md#running-the-checksum-from-sigmal-source) check an empty range, a subslice, overflow and a second step that detects reversed input.

### Folding a pure list of caller bytes

The `bytes` export mode also accepts a pure `List U8 -> U32` function when the result is one supported fold over the whole input. The [left-fold example](../examples/list-byte-fold.sigmal) uses the standard nominal `List` and its checked `foldLeft` definition.

```sigmal
{{#include ../examples/list-byte-fold.sigmal}}
```

The exporter checks the recursor after elaboration. For a left fold, its `Nil` arm must return the accumulator. Its `Cons` arm must directly call the recursive hypothesis with a next accumulator computed from the current accumulator and byte, without using the tail or the whole input in that computation. Branches belong inside that next accumulator. The emitted loop reads bytes from first to last. With seed `1` and `acc := 2 × acc + byte`, bytes `17, 42, 255` return `415`, while an empty list returns `1`.

A direct recursive match returning `U32` can instead use the recursive result in the `Cons` arm. The [right-fold example](../examples/list-byte-right-fold.sigmal) starts at `5381` and computes `33 × result + byte`:

```sigmal
{{#include ../examples/list-byte-right-fold.sigmal}}
```

This loop reads the bytes from last to first. For `[1, 2]`, it returns `5859976`; empty input returns `5381`. The `Cons` body may use the current byte and recursive result, but cannot inspect the tail or the whole input separately. A trailing argument applied to the recursive match is not yet a supported right-fold shape; capture caller words before the list parameter if needed. A copied list family and work after the scalar fold remain unsupported.

The machine signature is the same as for the borrowed `Bytes` fold above. The adapter interprets the range as a logical `List U8` for this call under the [read and lifetime contract](ffi.md#exporting-a-pure-byte-list). It allocates no list nodes. `sh book/src/examples/check-checksum.sh --compiler target/release/sigmalc` runs the pure list fixture on native code and Wasm, including an input at the end of Wasm memory.

The same `bytes` export mode accepts a checked `ByteString -> U32` fold over `bytes.toList s`. Each caller byte denotes the corresponding `Fin 256` octet in `s`; there is no terminator, and zero is an ordinary byte. The checked standard conversion supplies the `List U8` view. A function not convertible to that view, a copied nominal string type, or a fold over a different list cannot claim this lowering. The [runtime string fold](../examples/runtime-byte-string-fold.sigmal) sums all octets; the native and Wasm C caller checks all 256 byte values and empty input.

A caller may supply up to 62 `U32` words after the pointer and length. The [two-word example](../examples/list-byte-fold-words.sigmal) takes a base for its step and a seed, so a caller can continue the fold over another chunk by passing the first chunk's result as the next seed. Select it with `bytes/2`:

```sigmal
{{#include ../examples/list-byte-fold-words.sigmal}}
```

For base `2`, seed `1`, and bytes `1, 2, 3, 4`, the result is `42`. Splitting after byte `2` gives `8` for the first chunk, then `42` for the second chunk with seed `8`. Empty input returns the supplied seed. The `bytes` export mode still requires the list parameter first, exactly the requested number of `U32` arguments, and a `U32` result. Branches that choose between whole folds remain outside this lowering; put the choice in the step or seed.

The accumulator may instead be a nonempty structural record whose fields are ordinary machine scalar types. The exporter lowers the one checked fold to one byte loop and computes the final `U32` from its fields. The [two-field example](../examples/list-byte-record-fold.sigmal) updates `a` and `b` on each byte, then returns `b × 65536 + a` modulo 2³²:

```sigmal
{{#include ../examples/list-byte-record-fold.sigmal}}
```

For bytes `17, 42, 255`, it returns `25755963`; an empty input returns `1`. `sh compiler/check.sh --llvm` runs the linked C caller on x86-64 and Wasm. The record fields must have scalar machine types. The result may project or combine fields of one checked fold term; another use of the input or an independently rebuilt copy of that fold is unsupported. The `Nil` arm must return the accumulator itself, and the `Cons` arm must directly call the recursive hypothesis with a new record state.

### Exporting a checked variant

The `variant/KEY[:TYPE+TYPE][,KEY...][::RESULT][/1]` export accepts one closed, unindexed inductive family argument and a machine scalar result. `RESULT` defaults to `U32`; it may be `Bool`, an unsigned or signed fixed-width integer, or `Float32` or `Float64`. `Unit` is excluded. The optional `/1` requires `::RESULT` and one additional `U32` argument in the checked function. Every constructor must appear once in the tag list. A field type is a machine scalar or `Self`, meaning a direct child of the same family. The order of keys assigns tags starting at zero, independently of the family’s internal key order. The compiler checks every field against its constructor and lowers a direct match on the input, including a structural recursive match with answers of the declared result type. A recursive arm cannot inspect the original input captured outside the match; the lowering only supplies its fields and recursive answer or accumulator state. A directly recursive function can match its current parameter again; a nonrecursive match can inspect its input again.

```sigmal
{{#include ../examples/variant-score.sigmal}}
```

`sigmalc x86_64-object variantScore variant/Red,Green:U8,Blue:U32+Bool,Float:Float32` exports the single-node example. The `Float` arm returns the exact binary32 bit pattern, including a NaN payload. The same ABI also accepts a tree. This source subtracts two child results or chooses one and adds a bias:

```sigmal
{{#include ../examples/variant-expr.sigmal}}
```

Compile it with `sigmalc x86_64-object evalExpr variant/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self`. Bare wasm32 uses `wasm32-object`; Windows x64 uses `windows-x86_64-object`. All three use the following C shape, with the target's `size_t` and calling convention:

```c
uint32_t evalExpr(const uint64_t *nodes, size_t word_count,
                  uint64_t *scratch, size_t scratch_cap, uint32_t *out);
```

The [wide sum](../examples/variant-wide-sum.sigmal) demonstrates `variant/Leaf:U64,Pair:Self+Self::U64`; recursive answers retain all 64 bits. The [Boolean fold](../examples/variant-computed-bool.sigmal) uses `variant/Leaf:U32,Flag:Bool,Wrap:Self::Bool`, inspects a recursive Boolean answer, and writes one C `_Bool` byte. These forms use the same node stream and one-word-per-node scratch rule as the default `U32` fold.

The [tree search](../examples/variant-runtime-key.sigmal) takes a `U32` key after its tree and returns `Bool`. Export it with `sigmalc x86_64-object searchTree variant/Leaf:U32,Fork:Self+U32+Self::Bool/1`. Its C entry adds the key between `word_count` and `scratch`:

```c
uint32_t searchTree(const uint64_t *nodes, size_t word_count, uint32_t key,
                    uint64_t *scratch, size_t scratch_cap, _Bool *out);
```

The key may determine the accumulator seed and may be used in match arms. The checked function must take exactly one `U32` after the family argument; a `U64` argument does not match `/1`. The original descriptor keeps its five-argument C signature.

A [bottom-up keyed fold](../examples/variant-keyed-fold.sigmal) captures the key in its recursive arm values and uses the child answers. It uses the same `/1` entry shape with a `U32` result.

The [list accumulator](../examples/variant-list-fold.sigmal) uses the same `variant/Nil,Cons:U32+Self` boundary. It starts at 7 and updates the state with `acc * 10 + x`, so a list containing 1, 2 and 3 returns 7123. This lowering accepts one machine-scalar seed, which may use the optional `U32` argument, and one tail call on a direct child in each continuing arm. A terminal arm returns the declared machine scalar. The [Boolean result](../examples/variant-list-bool.sigmal) carries `U64` state and returns `Bool`; a [binary tree example](../examples/variant-right-path.sigmal) follows its second child. A [choice in a tree arm](../examples/variant-choice-tail.sigmal) can update the state, select a direct child, or return a scalar early. The [Boolean output example](../examples/variant-choice-bool.sigmal) returns through a full C `_Bool` byte on either path. The entry first validates every node and records its word offset in one scratch word, then follows one child path from the root. Unused nodes are still validated. A short scratch buffer returns status 2 before writing `out`. A choice within the next state can use ordinary scalar lowering. Non-tail calls, nested recursive calls, two accumulators and a seed that depends on the input family value remain unsupported.

`nodes` is a sequence of 64-bit words. Each node begins with its tag and then its constructor fields in declaration order. A `Self` field holds the zero-based ordinal of an earlier node. The final node is the root; earlier nodes may be shared or unused. For example, `{0, 50, 0, 8, 1, 0, 1}` represents `Sub (Lit 50) (Lit 8)`, and `evalExpr` returns 42. A one-node flat variant is simply its tag followed by its scalar fields.

A scalar slot contains its raw bits in the low positions, with unused high bits zero. `Bool` accepts zero or one. A signed `I8` value of −1 uses `0xff`, zero-extended to the slot. Floating-point fields keep their exact IEEE bits. Child ordinals are validated as full 64-bit values before any target-size conversion. A bottom-up fold processes nodes from first to last and stores each answer's exact low bits in one caller-owned `scratch` word; an accumulator fold stores each node's word offset instead. A capacity of at least `word_count` words suffices. `nodes`, `scratch`, and `out` must have valid, disjoint ranges for the supplied lengths; leave `nodes` unchanged until return. A zero-length `nodes` range may be null. `out` points to the declared result type's C representation: `_Bool`, an integer type, `float`, or `double`. The compiler writes only that object's width. The caller must match the descriptor to the checked result and pass a correctly typed output object.

Status zero writes the root answer to `out`. Status one means an empty or malformed stream, an unknown tag, a truncated node, an invalid scalar slot, or a child that is not earlier. Status two means scratch storage was exhausted. Neither failure writes `out`; scratch may contain answers or node offsets for nodes already processed. The compiler allocates no nodes or dynamic storage in the entry.

The Rust API exposes `Export::variant_scalar_ir` and `Export::variant_scalar_object`, with `VariantField::Scalar` and `VariantField::Child` in each constructor description. `variant_ir` and `variant_object` retain the original `U32` form. The C embedding uses `sigmal_build_variant_scalars_into` for a described result or `sigmal_build_variants_into` for `U32`, with `SIGMAL_IR` or `SIGMAL_OBJECT`; each case supplies a constructor key and one byte per field, using the scalar tags or `SIGMAL_VARIANT_CHILD`. Its [C caller](../../../compiler/tests/variant-caller.c) runs objects built through that API on x86-64 and Wasm. CLI keys cannot contain commas or colons. The first lowering accepts one to 64 text-key constructors and direct same-family children. It rejects indexed families, nested recursive shapes, function or proof fields, Nat folds outside the shared machine-scalar lowering, and checked units carrying ownership contracts or proof packages. The boundary has no ownership grant, and a proof package can omit contracts. The caller remains responsible for choosing a valid foreign representation. The C API also emits Windows COFF objects; their native execution remains unverified. A C caller tests the same IR rebuilt as Linux ELF with the Win64 calling convention; it does not execute the COFF object. General runtime collections, non-tail accumulators and more than one state value still need [representations and lowering](implementation-gaps.md#o4-allocation-and-collections).

### Returning a checked variant to caller storage

The `variant-result/KEY[:TYPE+TYPE][,KEY...]` export uses the same case table and input stream, but accepts a checked function from that family back to itself. This example changes literal fields, keeps recursive results in `Sub`, and either constructs a new parent or returns one recursive result in `Pick`:

```sigmal
{{#include ../examples/variant-map.sigmal}}
```

Use `sigmalc x86_64-object mapExpr variant-result/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self` for ELF, or choose the bare Wasm or Windows x64 object target. The C embedding uses `sigmal_build_variant_results_into` with the same `sigmal_variant_case` table. The generated entry has the target's `size_t` and calling convention:

```c
uint32_t mapExpr(const uint64_t *nodes, size_t word_count,
                 uint64_t *scratch, size_t scratch_cap,
                 uint64_t *output, size_t output_cap, size_t *output_len);
```

Capacities count `uint64_t` words. Scratch holds two words for each processed input node: the root ordinal of its output and the end of the prefix containing that root. Two scratch words per input node suffice. The output uses the input's tag and field format. A constructed child is emitted before its parent, and a recursive answer uses the child's **output** ordinal. The reported output is the prefix of `*output_len` words, whose final node is the root. The prefix can contain nodes that are not reachable from its root. Processing can also write unused nodes beyond that prefix. The output capacity must cover all writes, and callers must consume only the reported prefix. A short output can be retried with a larger buffer.

Status zero writes `*output_len`. Status one reports malformed input, two reports short scratch, and three reports short output. The first failure encountered wins, so short output can be reported before a malformed later input node. On failure the length is unchanged, while scratch and output may have been partly written. The caller supplies valid, pairwise disjoint ranges for input, scratch, output, and the length cell and does not modify them during the call. The entry can read output nodes it has already written. A zero-length input may use a null pointer and fails as an empty stream. The entry allocates no storage.

This lowering accepts same-family constructor results, including nested constructors, recursive child answers, and Boolean choices among them. The [standard `Nat` bump](../examples/variant-nat-bump.sigmal) uses `variant-result/Zero,S:Self` and the same node ABI. A planned output tree has a depth limit of 64; repeated constructor subexpressions can produce repeated output nodes. It rejects a raw input child returned in place of its transformed answer, indexed or nested recursive families, and checked units carrying ownership contracts or proof packages. The [C caller](../../../compiler/tests/variant-caller.c) passes the output to the `U32` evaluator on x86-64 and Wasm, checks a `Nat` result, and checks root truncation and each status. Windows COFF links and the Win64 ABI is exercised through Linux ELF; native Windows execution remains unverified.

The `variant-map/INPUT_CASES::OUTPUT_CASES` export uses independent constructor tables when the checked result belongs to another closed family. For example, [the `toChain` fixture](../examples/variant-cross-family.sigmal) maps a `Tree` to a `Chain`, then matches a transformed `Chain` child. Run `sigmalc x86_64-object toChain variant-map/Leaf:U32,Wrap:Self::Item:U32+Self,Nil,Spare` to emit its ELF object. The Rust API offers `Export::variant_map_ir` and `variant_map_object`; the C API offers `sigmal_build_variant_maps_into` with separate input and output case tables. `Self` in each table means that table's family. The entry uses the same buffers and statuses as `variant-result`; output tags follow the output table's order. The compiler validates every constructor and field in both tables before emission, including constructors the function does not build. The result family must be fixed independently of the input value. This form does not yet lower a dependent or indexed result, an outer operation around the input match, or a recursive fold over a transformed result. CLI keys cannot contain commas, colons, or the `::` table separator.

A [computed Boolean result](../examples/variant-computed-bool.sigmal) can use a bound `Bool` input field or a direct machine comparison such as `eqWord` to select the standard nominal `Bool` constructor. The selected tag follows the output case table, even when that table lists `True` first. A match on a transformed Boolean child still uses the ordinary result-match lowering. In the [recursive Boolean example](../examples/variant-bool-answer.sigmal), one answer becomes the test of a later match. The exporter reads that answer's checked output tag; the native and Wasm C caller checks all four pairs of leaf values. Some other computed variant expressions, including a match on a raw recursive input inside an output arm, are not yet lowered.

A Boolean choice can also select a function before its arguments are supplied. [The `chooseResult` example](../examples/variant-choice-head.sigmal) applies two arguments to the selected function; one arm constructs a single node and the other a nested tree. The exporter splits that application into the checked Boolean arms; it does not add a new core reduction rule. The C caller checks both results and their exact buffer lengths on x86-64 and Wasm, and through the Win64 calling convention on Linux.

A direct match on a transformed recursive child can inspect its constructor and bind scalar or direct-child fields. [The `rewriteTree` example](../examples/variant-inspect-child.sigmal) returns a matched grandchild, reads a matched scalar, and uses one matched child twice. The [scalar field example](../examples/variant-scalar-child.sigmal) uses such a match inside machine arithmetic to construct a `U32` field. A [selected-answer example](../examples/variant-selected-answer.sigmal) first chooses between two transformed child answers with a Boolean match, then inspects the chosen answer for a scalar field. [Nested selection](../examples/variant-nested-selected-answer.sigmal) chooses among three such answers before inspecting one. The entry finds the matched node by scanning committed output records. This leaves the two-word scratch ABI unchanged, but repeated matches may take quadratic time. A match that recursively folds a transformed result, or matches an arbitrary computed variant result rather than a bound or Boolean-selected answer, is not yet lowered. The C callers check all three choices, the returned prefix, shared child ordinals, exact output capacity, and a chain of matches; one feeds a result with unused earlier nodes back into the same entry.

A [selected-result example](../examples/variant-selected-result.sigmal) chooses a transformed answer and matches it to return that answer or construct a node containing it and a matched child. [Nested selection](../examples/variant-nested-selected-result.sigmal) chooses among three transformed answers before one result match. [Returning the selected answer](../examples/variant-nested-selected-return.sigmal) reports the prefix through that answer even when later child results have already been written. The exporter selects an output ordinal and plans the constructor match once. The C callers check each choice, the returned prefix lengths, and a result that is matched again.

Deeply nested selections can duplicate emitted branch bodies and reach the compiler's output budget. Independent scalar matches join their operands once.

### Writing a pure byte list into a caller buffer

The `list` export mode accepts one checked function from `List U8` or `ByteString` to `List U8`, optionally followed by caller-supplied `U32` words, and emits target-specific IR or an object. The [escape example](../examples/list-byte-escape.sigmal) writes a second zero after each zero in the input:

```sigmal
{{#include ../examples/list-byte-escape.sigmal}}
```

The first exporter recognizes one recursive match on the whole input. The `Nil` arm builds a fixed finite list, which may depend on caller words. The `Cons` arm may choose branches using the current byte and caller words, emit zero or more bytes computed from them, then use the recursive result exactly once at the end. It cannot use the tail separately, inspect the recursive result, duplicate it or reorder input. This is a lowering limit, not a change to the meaning of `List`.

The same export can carry one `U32` state. Its seed is computed from caller words before reading the input. Each `Cons` arm supplies the next state to its recursive hypothesis; emitted bytes and branch conditions may use the current byte, state, and caller words. The `Nil` arm may use the final state and caller words. The [newline example](../examples/list-byte-tidy.sigmal) suppresses repeated and leading newlines and appends a final newline when needed. The native and Wasm caller checks `a\n\n\nb` becoming `a\nb\n`, a short output, and empty input. A [second example](../examples/list-byte-state-fold.sigmal) computes the next state and last byte with a checked Nat fold, testing control flow opened inside those scalar expressions. Both count and write passes compute the state, so expensive state steps run twice.

The checker also accepts a [reverse function with a `List U8` accumulator](../examples/program-reverse.sigmal). The `list` exporter rejects it because its state slot holds only `U32`. The separate [`program` export](#running-a-checked-pure-list-program) gives constructed lists and closures caller-owned scratch storage.

```sh
target/release/sigmalc x86_64-object escape list < book/src/examples/list-byte-escape.sigmal > escape.o
target/release/sigmalc wasm32-object escape list < book/src/examples/list-byte-escape.sigmal > escape-wasm.o
target/release/sigmalc windows-x86_64-object escape list < book/src/examples/list-byte-escape.sigmal > escape.obj
```

At arity zero the entry has the C shape `uint32_t escape(const uint8_t *input, size_t input_len, uint8_t *output, size_t output_cap, size_t *output_len)`. Size widths follow the selected target. Nonempty ranges must be initialized and valid; zero-length input or output may use null. The two buffers must be disjoint. Keep input unchanged throughout the call and make `output_len` writable and disjoint from both buffers. The result is written from the start of `output`; the function retains no pointers.

A linked byte-list or `ByteString` producer uses the same growable Wasm memory. An external host can allocate its buffers in newly grown pages using the [buffered Wasm memory rule](#passing-an-arbitrary-runtime-nat); the entry needs no scratch region.

The same `list` export accepts the [identity function](../examples/list-byte-identity.sigmal). Its caller gets a byte-for-byte copy with the same buffer and status contract. An alias of that function reduces to the same form before lowering.

`list/N` adds `N` caller-supplied `U32` words after the input length and before the output pointer, for `0 <= N <= 59`. `list` and `list/0` are equivalent. The [keyed producer](../examples/list-byte-keyed.sigmal) uses two words to select a byte to mark and to seed a trailing count. The [byte-string form](../examples/runtime-byte-string-keyed.sigmal) produces the same IR through `bytes.toList`; the [five-word example](../examples/list-byte-five-words.sigmal) exercises stack-passed arguments in both native calling conventions. A helper may capture fixed words before matching the list and use one `U32` state after the match. The first emitter does not lower a match with two post-match arguments. An ignored word still occupies its ABI slot.

It also accepts `ByteString -> List U8` when the result is the checked `bytes.toList` view or one supported forward producer over that view. The [copy](../examples/runtime-byte-string-copy.sigmal) and [zero-escaping producer](../examples/runtime-byte-string-escape.sigmal) use caller-owned string bytes with the same five-argument ABI. The C caller checks all 256 octets, embedded zero, empty input, and a short output on native and Wasm objects. This path does not yet return a nominal `ByteString` or accept strings inside records.

The entry first counts the required bytes, then writes them. Status `0` writes the result and its length. Status `3` means the output is too small: it writes the required length and leaves the output bytes unchanged. Status `2` means the required length exceeds `size_t`: it leaves both output and `*output_len` unchanged. The [C caller](../examples/check-list-output.c) also exercises the identity function, caller words, and a [filter with a nonempty empty-input result](../examples/list-byte-filter-suffix.sigmal) on native and Wasm objects. No target allocator or scratch buffer is needed. Source checking and IR generation need no LLVM backend; object output needs the selected embedded backend. The first emitter limits nested output choices to 64 and charges generated IR against the compiler budget. The C API operations are `SIGMAL_LIST_IR` and `SIGMAL_LIST_OBJECT`.

Windows x64 uses the same argument order with its C calling convention. The C caller runs against an ELF build of that convention on Linux. Before returning a Windows object, the compiler links it in memory to reject any unresolved helper. Target-specific IR does not perform that link check. Native Windows execution remains unverified.

A word-dependent Nat fold inside a byte step can run for many iterations on each input byte in both the count and write passes. Wider arithmetic or nested folds can increase that work further.

### Running a checked pure list program

The [byte-string choice](../examples/program-byte-string-choice.sigmal) returns a literal label from a function, then converts it to `List U8`. The emitter selects the Boolean arm before expanding the chosen literal's octets. Deeply nested choices with shared arms can repeat work and exhaust the emission budget. Other literal-producing shapes can still receive an export diagnostic.

The [list match](../examples/program-byte-string-match.sigmal), [three-constructor enum match](../examples/program-byte-string-enum.sigmal), and [nested list match](../examples/program-byte-string-nested-match.sigmal) also return byte-string literals. The emitter moves the consumer into each constructor arm when it finds a literal leaf through nonrecursive matches. The enum's `One` arm chooses its label from the bound payload; the nested list match distinguishes one input byte from several. Each constructor field gets a fresh binder, so a surrounding value keeps its original binding. Large matches can repeat the consumer enough to exhaust the emission budget. Other literal-producing shapes can still receive an export diagnostic.

The [structural record choice](../examples/program-byte-string-record-choice.sigmal), [nominal row choice](../examples/program-byte-string-nominal-record.sigmal), and [list-selected row](../examples/program-byte-string-record-match.sigmal) select records containing literal labels. The emitter selects the branch before building a record field that holds a literal. The latter two examples also project a scalar `mark` from the same row. The [option-held value](../examples/program-byte-string-value.sigmal) carries a closed `ByteString` through a runtime constructor before converting it to `List U8`. The VM builds its checked `Wrap`, `octets`, list, and `Fin 256` cells in caller scratch. A NUL byte and `0xff` retain their exact values; a short scratch buffer returns status `2` without changing output.

A direct checked call `bytes.toList b"..."` builds the ordinary `List U8` constructors with byte words during checking. For a closed list of at least four such words, the program emitter stores the bytes once and builds its list cells in a VM loop. A regression test checks a 1 KiB literal containing all 256 byte values four times; both target IR forms stay below 100 KiB. Calls through another function can still perform the ordinary octet recursion and reach the checking limit. The [proof writer](checked-interfaces.md#a-portable-proof-package) splits a long closed `List U8` across checked definitions, so that same 1 KiB value can cross a proof or saved-interface boundary.

The [type-constructor program](../examples/program-type-constructor.sigmal) passes `List` to a function stored in a record chosen by the first input byte. The function applies that type constructor to `U8` and returns either the input tail or an empty list. It also passes a function type and a record type through a selected function; both occupy inert runtime words. Native and Wasm callers check both choices and scratch exhaustion. A partially applied family runs as a closure until its remaining arguments have been supplied; the resulting type value occupies an inert runtime slot. Applying a selected family to a large `Nat` index can still consume scratch while evaluating that argument. A direct complete family application is erased before its index is evaluated.

The `program` export lowers a checked pure `List U8` function returning `List U8`, `Nat`, `Result (List U8) (List U8)`, or `Result Nat (List U8)` to target-specific LLVM IR, an object, or a static Linux executable with the built-in adapter below. It evaluates checked applications, lambdas, byte values, closed natural values, constructor values, primitive, function, record, and universe type values, inductive family types and their partial applications, concrete-key record values, and direct matches on families whose runtime fields are supported. An [internal `Option U8` choice](../examples/program-option-choice.sigmal) can hold a byte or skip it without changing the input and output format; a [recursive filter](../examples/program-option-filter.sigmal) removes zero bytes through the same choice. A [three-field variant](../examples/program-variant-fields.sigmal) and a choice between two nullary constructors also run through the evaluator. Recursive runtime matches accept direct child fields and evaluate their answers in field order. A [two-child tree program](../examples/program-tree.sigmal) builds a tree from caller bytes and folds it back to a list; [reverse with a list accumulator](../examples/program-reverse.sigmal) uses a recursive answer as a function without a special reverse rule. The [indexed `Vec` example](../examples/program-vec-first.sigmal) converts a runtime list to a length-indexed vector, matches its constructors, and returns the first byte when present. A [round trip through `Vec`](../examples/program-vec-roundtrip.sigmal) checks the recursive match on its tail. The vector length is carried through the checked term; it is not a separate runtime type tag. A [byte escape program](../examples/list-byte-escape.sigmal) uses checked word operations, a `U8` to `U32` cast, and a direct `Bool` match. A [line tidier](../examples/list-byte-tidy.sigmal) threads an additional word state through recursive calls and nested choices. A [scalar operand choice](../examples/program-scalar-choice.sigmal) feeds a direct `Bool` match into word addition. A [variant scalar program](../examples/program-scalar-variant.sigmal) also feeds an internal `Option U32` match into the addition; its enclosing `Bool` choice evaluates only the selected arm. Scalar expressions can combine bound word variables, word literals, word operations, and these checked matches. Casts support the same-width word types, the bit views `Float32`/`U32` and `Float64`/`U64`, and `U8`/`U32`, `U16`/`U32`, `U32`/`U64`, `I8` to `I32`, `I16` to `I32`, and `I32` to `I64` in the stated directions. Unsupported runtime terms receive an export diagnostic. Checked ownership contracts and portable package evidence do not add a runtime effect or bypass lowering checks. Constructor fields must themselves lower to a supported runtime value, with at most 64 fields per constructor. Fields with unsupported proof or type values, imported effects, and scalar operands containing unsupported record projections still need lowering.

For object and IR output, `program/N` adds `N` caller-supplied `U32` arguments after the input list, with `0 <= N <= 57`. The [word argument example](../examples/program-word-argument.sigmal) adds one word to every input byte with wrapping arithmetic. Build it with `sigmalc x86_64-object addKey program/1` or `sigmalc wasm32-object addKey program/1`; the C entry receives `key` immediately after `input_len`. The [two-word example](../examples/program-two-words.sigmal) checks their order and full 32-bit width. The word arguments are bound in source order. The built-in Linux executable adapter and `session` still take no extra words.

The Rust library can evaluate a checked function with the pure-program signature without LLVM or target lowering. `checked.eval_program(input)` constructs a closed `List U8` from the supplied bytes and reduces the checked function in the kernel. Checked ownership contracts and package evidence can accompany the unit: evaluation computes its pure term and performs no host operation. The target program emitter can also compile those units when their terms lower to its runtime representation. Each call builds a fresh `List U8` from input bytes and copies the result into caller-owned output. A published ownership contract on the entry governs Sigmal calls; the byte ABI imposes no move or loan obligation on its external caller. The evaluator can also handle checked terms outside the current object emitter's runtime representation. The outer `Result` reports a diagnostic, including a resource limit; the inner `Result` carries the bytes from the standard `Ok` or `Err` constructor. A bare `List U8` or `Nat` result uses `Ok`. A `Nat` payload uses shortest unsigned little-endian bytes, with zero encoded as empty. For the [external-reply replay program](../examples/program-free-external-replay.sigmal), input `[7, 1, 9]` returns `Ok([0, 9])`, while `[7, 2]` returns `Err([])`. The [owned byte program](../examples/program-owned-byte.sigmal) imports a branded handle type and checked transfer contracts; input `ab` returns `bb`, while using its moved handle again fails during checking. Move checking applies where an interface publishes a contract; it is not inferred for arbitrary functions. The [16 MiB bare Rust guest](#booting-the-compiler-without-a-c-runtime) also evaluates the [byte-reversal fixture](../examples/program-reverse.sigmal) and checks that `[7, 1, 9]` becomes `[9, 1, 7]`. Evaluation uses the node and step budgets left after checking. Some inputs that run in the target VM can reach a kernel limit here, including a 50,000-byte copy with default limits. The guest's fixed arena can abort before returning a diagnostic for a larger input. This gives a reference result for small runs; it is not a target runtime or a persistent continuation.

For a function with trailing `U32` parameters, `checked.eval_program_with_words(input, words)` substitutes the supplied words in order before reducing the result. The number of words must match the function's checked signature; pure evaluation has no target ABI limit of 57 words. `eval_program(input)` supplies none. The [one-word](../examples/program-word-argument.sigmal) and [two-word](../examples/program-two-words.sigmal) fixtures compare the reference result with generated native code without changing the pure evaluator's target-independent meaning.

The CLI exposes that evaluator without LLVM. Repeat `--word N` to supply decimal `U32` arguments in source order; an out-of-range value or a mismatched count fails before writing output. It reads the source from the named path and binary input from standard input. `--unit KEY=PATH` supplies an imported compile unit. A `List U8`, `Nat`, or `Result.Ok` result writes its bytes to standard output and exits `0`; `Result.Err` writes its bytes to standard error and exits `4`. A compiler diagnostic exits `1`. The CLI rejects input longer than 65,536 bytes without evaluating a truncated prefix. The kernel's checking budget can reject shorter inputs.

`--portable ID=PATH` supplies a checked package at its own type for `eval` or `session`. `--evidence ID=PATH` supplies one against a separately supplied `--unit ID=CLAIM`. Neither option makes an external effect available to kernel evaluation.

```sh
printf 'abc' | target/debug/sigmalc eval book/src/examples/program-free-bind.sigmal \
    --unit free=book/src/examples/free.sigmal
```

This prints `aabdc` with no newline. It evaluates the checked term, not generated machine code.

The CLI can also drive a checked program one request at a time. `session` accepts either a `List U8 -> Result (List U8) (List U8)` function or a [retained `start` and `step` record](#retaining-pure-state-across-calls). Its first input is `[]`. For a function, the program returns `Ok([1, len_lo, len_hi] ++ request ++ state)`, where the two length bytes give the request size in little-endian order. The adapter writes and flushes `request`, reads one byte, then calls the function with `[1, reply] ++ state`. On EOF it supplies `[0] ++ state`. Each call starts pure evaluation again with the explicit state in the frame.

For a retained record, the result is `Ok([1, len_lo, len_hi] ++ request)` with no state suffix. The evaluator keeps the record's checked state between calls and passes only `[1, reply]` or `[0]` as the next input. `Checked::session()` exposes the same stepping evaluator to Rust hosts. It copies its checked state before each step so a diagnostic cannot commit a partial update; long sessions can spend increasing time and memory on these copies. A zero-length request in either form still reads one reply. `Ok([0] ++ final)` writes `final` and exits `0`; `Err(payload)` writes `payload` to standard error and exits `4`. The host may perform arbitrarily many calls, subject to its resources and the program's behavior.

Each input frame and each result payload is limited to 65,536 bytes. The adapter rejects an empty or unknown `Ok` tag, a request missing its two length bytes, a length extending past the result, a state suffix in a retained request, and a further request after it has delivered EOF; those cases exit `1`. A result that exceeds the frame limit also exits `1` in the CLI. The type check proves the `Result` signature; the adapter checks the byte framing at runtime. Extra input bytes cannot affect a completed session, although CLI stdin buffering may read ahead before exit.

The length and tag are internal to the adapter. Standard output carries only request and final bytes, so the peer protocol must supply any boundaries it needs.

```sh
printf '\007\001\011' | target/debug/sigmalc session book/src/examples/program-stateful-session.sigmal
```

This prints bytes `10, 7, 1, 9, 9`: four requests followed by the last reply. With empty input it prints `10, 0`: one request and the final state after EOF.

The [retained session fixture](../examples/program-retained-session.sigmal) produces the same output without copying its state through result frames. A reply byte of `255` returns `Err([255])` after the first request. The CLI and static Linux executable check both paths.

The [wide frame example](../examples/program-session-wide.sigmal) writes a 256-byte request and carries two state bytes. The CLI and native tests check its length's high byte and both state bytes after a reply.

C hosts can call `sigmal_eval_program_into(source, resolver, input, &is_err, delivery)` with all bytes in memory. Supply a null resolver for a self-contained unit, or a `sigmal_resolver` for abstract imports. On `SIGMAL_OK`, `is_err` is zero for a bare `List U8`, `Nat`, or `Result.Ok` and one for `Result.Err`; the delivery receives the payload bytes. The borrowed delivery callback runs before `is_err` is written, so use an owned artifact if the tag is needed while consuming the bytes. A compiler failure leaves `is_err` unchanged and an owned output slot null. The [standalone C check](../../../compiler/tests/check-eval-program.sh) exercises both delivery forms, resolver imports, a nonempty error payload, invalid arguments and a resource limit without LLVM. The same C caller also runs in the [compiler gate](../../../compiler/check.sh). Each call checks the source and the required pure-program signature; it does not run target lowering. Allocation exhaustion can abort; on a freestanding host it invokes the host's `sigmal_abort` hook.

For trailing `U32` arguments, use `sigmal_eval_program_words_into` with a readable word range and count. Repeated callers use `sigmal_program_open_words` to check the signature and `sigmal_program_eval_words_into` to supply each call's values. A null word pointer is valid for count zero; a mismatched count or an invalid range returns a request failure. The existing entry points supply zero words. The C test checks a two-word result, reuse of an opened handle, and failures that leave the result slot and output untouched.

C hosts that evaluate repeatedly can call `sigmal_program_open(source, resolver, &program, diagnostic, ctx)`, then `sigmal_program_eval_into(program, input, &is_err, delivery)` for each input, and finally `sigmal_program_release(program)`. Opening checks the pure-program signature and resolves imports once. The handle owns the checked result, so source and resolver storage may be reused after opening. Each evaluation starts with the same remaining kernel budget; the host must bound total work across calls. Each call clones kernel state, so a bare host whose allocator does not reclaim frees may exhaust memory after repeated calls. Keep the handle on its opening thread and do not release it during a callback. An owned output artifact can outlive it. The C test changes the source and resolver after opening, observes no further lookups, recovers from an evaluation limit, and reads an artifact after releasing the handle.

For a retained record, C hosts can call `sigmal_session_open`, then `sigmal_session_step` for each input, and `sigmal_session_release` when finished. The handle owns the checked state after opening. A successful step returns an owned artifact and advances state for either `Ok` or `Err`. A failed call leaves the last state and `is_err` unchanged, so a corrected request can be retried. This interface has no borrowed delivery callback; it allocates the artifact handle before advancing state. The [C test](../../../compiler/tests/eval-program-caller.c) checks both result tags, an evaluation limit, a failed output-slot request, retry, and release without LLVM. Each step gets a fresh node and step budget but copies the growing checked arena. A host with a nonreclaiming allocator must budget for those copies; allocation exhaustion can abort. The handle stays on its opening thread and must not be used concurrently.

The freestanding Rust and C guests boot in QEMU and evaluate the [one-word program](../examples/program-word-argument.sigmal) from in-memory source. The C guest exercises both the one-shot call and a reusable checked-program handle; neither guest needs LLVM or libc to evaluate it.

The [bare C guest](../../../compiler/check-minimal-c-api.sh) prepares and links the `x86_64-unknown-none` archive without LLVM or libc and boots it in QEMU. Its C host supplies allocation and abort hooks, checks `[7, 1, 9]` against `[9, 1, 7]` first with the one-shot call, then with a checked-program handle opened from the same fixture. It also opens a retained session, steps twice, and reads the second artifact after releasing the session. It overwrites the first input and freed session storage before reading that artifact. The guest switches to a 2 MiB application stack before calling C. The test resets its fixed 32 MiB bump arena between phases, after all allocations are released. It does not test object generation. The preparation step hides Rust's internal symbols so a C host can provide its own floating-point helpers. Run the test on x86-64 Linux with the Rust bare target, a C compiler, binutils, `readelf`, `timeout`, and QEMU.

The [function-child program](../examples/program-function-child.sigmal) stores both `U8 -> Tree` and `U8 -> U8 -> Tree` alongside a direct `Tree` child. Each function-valued recursive answer is a closure: calling it applies the stored function, then enters the same checked match on the resulting child. The closure keeps the constructor field and the environment from the match invocation. It does not expand another copy of the match during compilation. Native and Wasm callers check the order of all three children, two argument positions, a captured byte, empty input, and scratch exhaustion. On exhaustion, output bytes and length stay unchanged. The [record-child program](../examples/program-record-function-child.sigmal) follows a single recursive function stored inside a constructor's record field. It emits the input bytes followed by `7`; both target callers check three nested steps and a scratch failure. The [direct record-child program](../examples/program-record-direct-child.sigmal) follows a nested record path to a recursive child. The final child reached through the second record path is a nullary `Leaf`, whose runtime value is zero. Native and Wasm callers check both child positions, output order, and scratch exhaustion. The [grouped record-child program](../examples/program-record-grouped-children.sigmal) puts two recursive children in one field, with one nested behind another record. The exporter splits their recursive answers with the kernel's checked template, then runs the existing child evaluator. Native and Wasm callers check input `[9, 5, 6]` against `[9, 5, 6, 42]`, empty input, and scratch exhaustion. A [grouped answer with an unused sibling](../examples/program-record-unused-child.sigmal) checks that only the projected child's recursive answer is scheduled.

The [grouped function-child program](../examples/program-record-grouped-function.sigmal) stores a function returning two recursive children in one record field. It calls that function with different bytes for each child, and the exporter builds separate recursive answer closures from the kernel's template. Native and Wasm callers check the output and scratch exhaustion.

The [stop-at-zero program](../examples/program-stop-at-zero.sigmal) returns the input prefix before its first zero byte. The exporter can defer a recursive answer when a path through plain matches avoids it and the decisions along that path do not inspect it. The [nested stop](../examples/program-stop-nested.sigmal) uses the answer in both outer `Bool` arms, but an inner `Option U8` arm binds a byte and can stop before reading it. The [specialized fold](../examples/program-stop-specialized.sigmal) uses one generic definition for both an eager copy and the early stop; each specialization keeps its own recursive answer binding. The native C caller checks a zero followed by 200 bytes with 1,024 scratch words and the prefix before a later zero. Deferral adds closure and memo storage when the child is needed, so an input that continues through every branch can require more scratch than eager evaluation. A match directly on the recursive child stays eager. Recursive matches, answer-dependent decisions, and other child shapes may still evaluate the answer before a branch runs.

In the nested list stop, a continuing inner branch matches the deferred recursive answer and then returns it. The VM reuses that answer under the same environment. The native C caller checks that `[2, 3, 0, 9]` returns `[2, 3]`.

The [nested scalar stop](../examples/program-stop-nested-scalar.sigmal) returns one byte from a `U32` sum. Its recursive answer is used as a word operand on the paths that continue. The native C caller checks a zero before a long tail, the sum before a later zero, and wrapping at 255.

The [Free reverse program](../examples/program-free-reverse.sigmal) imports `Free` and `run` from a separate compile unit. Each input byte becomes a `Step` with two offered values; its continuation receives the second, which is the byte plus one with wrapping `U8` arithmetic. The pure interpreter returns the replies in reverse order, so input `[9, 5, 6]` produces `[7, 6, 10]`. Native and Wasm callers check that result, the empty list, and scratch exhaustion. The static Linux adapter also runs this source. The answer is fixed in the checked source; this export does not pause for an external reply.

The [bound Free program](../examples/program-free-bind.sigmal) applies the imported `bind` to a chain of `Step` values built from the caller's tail bytes. A pure trace records one marker for each step before returning the reversed replies. Input `[9, 5, 6]` produces `[9, 9, 10, 7, 6]`: two markers, then the first byte's reply and the tail replies. Native and Wasm callers check this trace, one-byte and empty inputs, and scratch exhaustion; the static Linux adapter checks `abc` becomes `aabdc`. This checks that runtime continuations are neither dropped nor duplicated. The answers still come from checked source rather than an external handler.

The [external-reply replay program](../examples/program-free-external-replay.sigmal) imports `Free` and interprets a caller-owned list of earlier replies. Each request carries a checked `U8 -> Option X` decoder, so its continuation receives an `X` only after a successful decode. Status `0` returns a tagged list: `[1, 10]` requests the first reply, `[1, 7]` requests the next after reply `7`, and `[1, 12]` requests the third after replies `7, 1`. The third reply `9` finishes with `[0, 9]`; replies `7, 0` instead request `[1, 11]` and a third reply `0` finishes with `[0, 42]`. Status `4` rejects an invalid Boolean byte or a surplus reply. Native and Wasm C callers check both branches, repeated request bytes at distinct positions, overwriting scratch between calls, short-output retry, and scratch exhaustion. The host performs a request only after seeing it and appends its reply before the next call. Each call starts pure evaluation again; the export does not preserve a pending continuation or a borrow across calls.

### Retaining pure state across calls

The `retained` export keeps a checked value in caller-owned scratch. The source returns a structural record with `start : S` and `step : S -> List U8 -> &{ state : S; output : Result (List U8) (List U8); }`. The compiler infers `S` from `start` and checks both fields. A step consumes the previous state and the current input, then returns the state for the next call and a byte-list result. The [small example](../examples/program-retained.sigmal) returns the previous input and saves the current one; a [nonempty initial state](../examples/program-retained-initial.sigmal) returns byte `90` on its first call. The [Free example](../examples/program-free-retained.sigmal) stores a continuation: an empty first input requests byte `10`, reply `7` requests byte `7`, and reply `9` completes with bytes `7, 9`. It does not replay earlier replies.

Build an object with `sigmalc x86_64-object retained retained < book/src/examples/program-retained.sigmal` or use `wasm32-object`. The Rust API has `Export::retained_program_ir` and `Export::retained_program_object`; the C API operations are `SIGMAL_RETAINED_PROGRAM_IR` and `SIGMAL_RETAINED_PROGRAM_OBJECT`. The entry takes a leading `uint32_t resume_mode`, followed by the buffered pure-program input, output, length and scratch arguments. Zero starts a new run, ignoring old scratch. A nonzero mode resumes the last call that returned status `0` or `4`. Status `0` returns `Ok` bytes; status `4` returns `Err` bytes. Either commits the returned state. Status `2` leaves output and length unchanged when scratch is insufficient, Wasm scratch is out of range, or writable storage overlaps linked literal data. Status `3` reports the required output length without changing the output bytes. A failed resume preserves the last committed state. Mode zero starts over and may discard an older state even if it fails; a failed fresh call leaves no new state to resume. Correct the buffer and retry with the same mode and input.

After a retained call returns status `0` or `4`, scratch word `5` holds the committed prefix length in 64-bit words, at least eight. Preserve words `[0, scratch[5])` for the next call. The caller may copy that prefix to a larger buffer before resuming or retrying; it must never offer fewer than `scratch[5]` words. The saved state belongs to the exact compiled object and target. VM references are indices in the scratch buffer, so the prefix can move, but its words cannot be edited by the caller. A failed resume may change transient header words `0` through `4` and `7`; it leaves words `5` and `6` and the committed data cells from `8` onward intact. The next call resets word `7` before evaluation. Scratch remains disjoint from input, output and output length. Input and output may overlap. The [retained C caller](../../../compiler/tests/program-retained-caller.c) and [Free C caller](../../../compiler/tests/program-free-retained-caller.c) run on native and Wasm targets. They check a moved prefix, short-output retry, and two shared recursive terms over 40 input bytes. The [closure example](../examples/program-retained-closure.sigmal) evaluates a captured input from an earlier call. Its cache entries use the transient header chain when their environment belongs to the committed state, so a failed attempt cannot change that environment. A call that visits many distinct old environments may spend quadratic time searching this chain. A resumed call that returns the exact previous state keeps the previous prefix length after copying its reply. For a supported closed first-order state made of words, naturals, records, and unindexed families, a changed state is copied into a compact prefix when scratch has room for the copy; the copy preserves sharing and takes time proportional to the live graph. If the copy cannot fit, the call still commits using the append-only prefix. States containing closures keep the append-only path.

This interface stores pure values, including `Free` continuations. It rejects any unit with checked ownership contracts, including contracts unrelated to the selected state: the prototype cannot prove that an arbitrary retained state carries no grant. It does not retain a borrowed grant or an OS handle. The handler owns any external request and its reply protocol. It must record whether an effect ran before retrying a call after a host failure.

The [token seed](../examples/program-token-seed.sigmal) also compiles to an x86-64 retained object with `sigmalc x86_64-object tokenSeed retained --check-steps 10000000 --check-nodes 1000000 < book/src/examples/program-token-seed.sigmal`. Its [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-token-seed-caller.c) checks chunks, EOF, errors, and output retries. The seed recognizes ASCII names, whole decimal and lowercase `0b`, `0o`, and `0x` runs, symbolic runs, punctuation, line comments, and ASCII byte strings. Record kinds are `1` for a text name, `2` for a number, `3` for an ordinary symbolic name, `5` for EOF, and `132` for a byte string. Single-character punctuation uses its ASCII byte value; `->`, `=>`, `&@`, and `#@` use `128` through `131`. Records carry ranges but not spellings. Unsupported source forms return an error record. The seed uses its own input frames, not the CLI session protocol.

For fixed scratch, the [explicit-state wrapper](../examples/program-token-replay.sigmal) imports that seed and exposes an ordinary `program` export. Each input starts with 18 state bytes, followed by the seed's frame. With a complete state prefix, either `Ok` or `Err` output starts with the next 18 state bytes, followed by token records; a short prefix returns an empty `Err`. A caller starts with 18 zero bytes and passes returned state back unchanged after status `0` or `4`. For tests, equal offset and first values with mode and fault zero also start a run. Other state bytes are not validated. Status `2` or `3` can be retried with the same input after enlarging scratch or output as needed. The [native test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-token-replay-caller.c) scans 1 MiB in 13-byte chunks through a fixed 256 KiB scratch buffer, then scans the seed's own source and the wrapper source against token-record hashes from the Rust lexer. Larger frames can exhaust that buffer; split the frame or supply more scratch. The gate also validates a wasm32 object. This frame format belongs to the library program export, not the CLI session protocol.

The [item outline](../examples/program-item-outline.sigmal) is a separate `program` export. Build it with `sigmalc x86_64-object itemOutline program --check-steps 10000000 --check-nodes 1000000 < book/src/examples/program-item-outline.sigmal`; the gate also validates its wasm32 object. Input begins with 19 outline-state bytes: `first : U64`, `depth : U8`, `stack : U64`, `seen : U8`, and `fault : U8`, followed by complete 17-byte lexer records from the same pinned source revision. Initialize the state to zero and pass returned state back unchanged; arbitrary state and record bytes are not validated. A short state prefix returns an empty `Err`, and a truncated record gives error kind `253`. Output begins with the next 19 bytes and then 17-byte item records. Kind `59` spans an item ending at a top-level semicolon. Kind `5` spans the final item through EOF, including trailing whitespace and comments, or has an empty range if no final item remains. Successful EOF stores marker `254`; another call reports `254` as an error. Kinds `245`, `246`, and `247` report a mismatched closer, an unclosed opener at EOF, and depth above 64. Lexer read failure `251` returns `Err` with outline state unchanged; terminal lexer errors return `Err` with a terminal outline fault. Their error records remain in the output. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-item-outline-caller.c) runs both exports with caller-owned state and fixed 1 MiB scratch, committing both states only when both calls deliver complete output. These ranges are provisional until the selected source revision reaches confirmed EOF. The outline does not check an item's syntax or resolve names.

The [composed program](../examples/program-token-outline.sigmal) imports the scanner and outline as ordinary values. Its input is the 18-byte scanner state, the 19-byte outline state, then a scanner frame; `Ok` and `Err` output carry both next states followed by item or error records. A prefix shorter than 37 bytes returns an empty `Err`; exactly 37 bytes without a frame returns error record `253`. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-item-outline-caller.c) checks its item ranges across two source chunks and retries a failed read with unchanged state. A [freestanding Wasm caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-token-outline-wasm.c) checks a completed item, EOF, and a mismatched closer. The embedded LLVM backend applies its O1 module pipeline to pure-program objects and divides term dispatch into bounded internal functions. This lets the combined import compile on both targets without changing the scalar export path. On Wasm, object generation rejects an optimizer-created data global that lacks a caller-buffer overlap check. Its shared resume and case handling is still large; a full parser and checker written in Sigmal belong to the later self-hosting milestone.

The [expression parser seed](../examples/program-item-parse.sigmal) accepts the scanner's 17-byte token records for a complete expression, including the EOF record, and one `U32` parser-step allowance. Export it with `sigmalc x86_64-object itemParse program/1 --check-steps 100000000 --check-nodes 5000000 < book/src/examples/program-item-parse.sigmal`. It recognizes the scanner's ASCII text and symbol names, including bare `&`, `#`, `$`, and `@`, whole numerals, grouping parentheses, rooted import paths and chains of text-name projections before application, right-associated `->` function types, named lambdas with several parameters, structural enum expressions with text constructor keys and grouped field binders, matches with one or more semicolon-terminated arms and up to 63 bare name or `_` binders per arm, and blocks with zero or more unannotated local bindings and a final expression. Empty matches, empty blocks, statement results, grouped typed pattern binders, and nested enum expressions in constructor field domains return `Err` byte `2` for unsupported syntax. An annotated local binding, a truncated record, or invalid grouping returns byte `1`; spending the step allowance returns `3`, and exceeding the fixed depth limit returns `4`. Scanner fault records retain their codes from `248` through `253`, including failed read `251` and unsupported source byte `250`. `Ok` contains 17-byte tree and marker records: kind `1` for a text name, `2` for a numeral, `3` for a symbolic name, `4` for application, `5` for a function type, `6` for a binder, `7` for a binder close, `10` for an external root, `11` for a folded sort, `12` for the first arm key, `13` for each later arm key, `14` for a match close, `15` for projection with the text key's span, `17` for an enum constructor key, `18` for its close, `20` for a local binder after its initializer, `21` for a local close, `22` for a block open, `23` for a block close, `24` through `27` for record open, fields, and close, and `28` for an expression ascription, each followed by little-endian `U64` start and end offsets. Leaf and binder spans cover their source tokens. The outermost composite row includes grouping except external roots and projections, whose rows keep their keys' spans; inner lambda closes retain their written spans. Binder rows follow their domain rows. Match binders close in reverse written order after each arm body. Local binders close in reverse order after the block result. Projection binds before application, and application binds before the arrow, which binds before ascription. The seed accepts a bare text receiver or an external root followed by text keys, including whitespace around each dot. A root can also be a complete operand, as in `f (.a)`. The [chained projection source fixture](../examples/selfhost-record-projection-chain-root-source.sigmal) replays through the Sigmal-written checker and matches Rust elaboration. Computed keys and grouped or computed receivers remain unsupported. Spelling is not included, so key validation belongs to the source checker. The caller supplies the allowance as the word argument before the output pointer; one step consumes one token record, a folded sort and its numeral, or a folded bare-name or rooted projection chain, while work within a step can vary. The [native and Wasm caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-item-parse-caller.c) checks grouping, local block rows, error classes, depth boundaries, nested application, lambdas, exact match rows, and the pattern-binder limit with 2 MiB scratch. The Rust test passes bounded chunks through the Sigmal scanner, then compares parser tree shape and spans with the reference parser. The result is provisional until the selected source revision reaches confirmed EOF. This seed expects records from the pinned scanner; it does not validate every byte of an arbitrary record stream. Missing EOF is invalid once reached; exhausted allowance takes precedence before the next record is read.

An explicit record produces kind `24` at its opening `&`, kind `25` after each type field or kind `26` after each value field, and kind `27` at its close. Kind `29` carries a value field's key span before its initializer; kind `26` carries that span after the initializer. A block emits kind `30` before a local initializer and still binds the local at kind `20` after it. The parser accepts a nonempty record with bare ASCII text keys and one consistent field separator; it allows a final semicolon. Empty records, computed keys, quoted keys, and record selection bindings remain outside this seed. The resolver opens a local scope at kind `24`, binds each field after its expression, rejects duplicate keys, and closes that scope at kind `27`. It does not look up a field label as an expression name. The native tests check row order and a later field's reference to an earlier field.

The restricted [Sigmal-written checker](../examples/program-source-check-dependent-core.sigmal) uses the early field row to pass a simple expected type into a direct nested literal. It also uses the nearest function parameter's record type to check a direct record argument, so `f (&{ x = 7; })` can give `x` type `U8` when `f` expects `&{ x : U8; }`; nested calls use the inner function's parameter. In the [record fixture](../examples/selfhost-record-expected-root-source.sigmal), the result type makes the inner `fault = 0` a `U8` value. It also passes a lambda's written result type to record literals in [fieldless enum matches](../examples/selfhost-record-match-enum-root-source.sigmal), including a [nested match](../examples/selfhost-record-match-nested-root-source.sigmal) or an [arm-local block result](../examples/selfhost-record-match-arm-block-root-source.sigmal). A [block local](../examples/selfhost-record-match-open-local-root-source.sigmal) before the match does not change which return type its arms use. A direct call inside a local initializer can also pass its parameter's record goal to a literal; the initializer's source boundary prevents an enclosing function or record from supplying a stale goal. A [match passed as an argument](../examples/selfhost-record-match-argument-root-source.sigmal) still infers its own record type. A lambda declared inside a local initializer can use its written record result type across a fieldless enum match or local block when that result is written inside the initializer. Expected dependent fields and other contextual record positions need the full record solver.

The [state-fold fixture](../examples/selfhost-record-state-fold-root-source.sigmal) writes a recursive list match with an explicit `State -> Scan` result. Each arm supplies that function, and a recursive call can give its answer a newly computed state. Rust replays the package from the Sigmal-written source checker and re-exports the same bytes as Rust source elaboration. The Rust backend then compiles that checked package to a native object; the [C caller](../../../compiler/tests/program-selfhost-state-fold-caller.c) checks input `[0, 7, 9, 5]` produces `[0, 0, 7, 9]` and empty input produces `[0]`. The token seed now uses that recursion form. The automated whole-prefix gate stops at `fresh`, before `move`. An [anonymous-binder fixture](../examples/selfhost-anonymous-lambda-root-source.sigmal) checks two parameter slots and a reference to the second; its Sigmal-checked proof matches Rust elaboration. For nested matches without word alternatives, the source checker carries the inferred result claim until it checks the completed definition or final result; the kernel still rejects a wrong branch before proof output. In `step`, explicit U8 annotations supply two nested record fields whose types the restricted checker does not yet receive through nested List match arms. A separate gate checks the actual `step` definition with [typed stand-ins](../examples/selfhost-token-step-stubs.sigmal), replays its native proof, and compares Rust source elaboration. With wildcard pattern binders supported, the standalone Sigmal resolver accepts the whole seed under the test root. At a 262,144-unit allowance, checking the whole seed still exhausts 512 MiB of caller scratch. The [full-seed gate](../../../compiler/check-selfhost-seed.sh) grants 1 GiB: the Sigmal checker emits a portable package, Rust checks and replays it against the declared record type, a wrong type fails, and an LLVM-built retained scanner passes its C caller. A proof-backed replay scanner also passes the token caller with a 64 KiB split stream and 2 MiB of scratch, comparing both source-file token hashes with Rust lexer results. A native differential caller compares returned state and emitted records directly with the Rust source-built scanner. The package is about 20 KiB. The [retained item checker](../examples/program-dependent-retained-step.sigmal) checks the full seed in 39 complete items and emits exactly the same proof as whole-unit checking with a 512 MiB native scratch grant. The first retained frame supplies a little-endian U32 checking allowance; later frames supply complete items or confirmed EOF, and a failed read leaves the checked state unchanged. The host pins the source revision represented by those frames. The resolver receives the allowance for each item, while source-checking work remains cumulative. The native entry compacts supported closed first-order state after successful calls when scratch has room. The serialized item step still rechecks prior logs on every call, and peak single-item work remains a limit for large units. Re-exporting `.p` with `prove` still reaches the normalization depth limit; bounded-memory checking remains open.

The [Option token fixture](../examples/selfhost-option-token-root-source.sigmal) checks the parser's `token` function with a typed `read64` stub. The Sigmal-written source checker opens the nominal `Option` type, checks both `None` and `Some` arms, and emits a package accepted by the Sigmal proof reader. Rust replay matches direct Rust elaboration. A `Some` arm with a record field of the wrong type is rejected. The [word result fixture](../examples/selfhost-option-word-root-source.sigmal) checks an explicit `U8` annotation. The [word retry fixture](../examples/selfhost-option-word-retry-root-source.sigmal) checks a bare `0` against `Option U8`; both arm orders produce Sigmal proofs that replay and match Rust elaboration. A [row-core proof](../examples/selfhost-profile-field-marker.sigmal) calls the binder and word retry functions to distinguish an open `Option` payload at variable index 255 from a structural field's direct-self marker. The [claimed word-arm fixture](../examples/selfhost-option-word-claim-root-source.sigmal) uses a `Bool` payload with no closed sample; the completed arm's result claim supplies only the retry width. Its [generic variant](../examples/selfhost-option-word-claim-generic-root-source.sigmal) forwards an unknown type parameter. Both native proofs match Rust elaboration, and an arm with the wrong result type is rejected. A [closed `Some` match](../examples/selfhost-option-reduce-root-source.sigmal) also reduces to the type used by a subsequent ascription. The [stored-container fixture](../examples/selfhost-stored-container-root-source.sigmal) checks `Bool`, `Option Tree`, and `List Tree` inside a nested record stored by an enum constructor. Its native Sigmal proof replays and matches Rust elaboration. The native Sigmal checker now also checks the real parser's declarations and its prefix through `encode`. The `read64` and `encode` matches return accumulator functions. A final record returns `read64`, `token`, and `encode`; its native proof replays and matches Rust elaboration. A separate gate checks the actual `merge` and `finishArrows` definitions with their required declarations. `finishArrows` returns its accumulator function. The gate exports both functions; its native proof replays and matches Rust elaboration. A second isolated gate checks the actual `closeOuter` definition with its `BinderType` context; its native proof also matches Rust elaboration. Another checks the actual `closeAscription` and its nested `Result` match against Rust's proof. The 1 GiB [full-seed gate](../../../compiler/check-selfhost-seed.sh) checks the real `closeBodies` after it returns the changing accumulators as a function; typed stubs supply its already tested dependencies. Its proof matches direct Rust elaboration, and the parser's native caller still passes. The actual `closeBinders` checks with its type declarations after moving its trailing parameters into the returned function; its native proof matches Rust and a wrong byte field is rejected. Leaving an unchanged parameter outside the returned function produces different neutral recursors in the two frontends, even though both proofs replay at the same type. The whole-unit native source checker exhausts 1 GiB of scratch on the contiguous parser through `badMatchToken`. A third checks both arm orders of `hasCloser`. The source checker now samples closed `Option` and `List` fields in `Group`'s `Base` payload; both native proofs replay to the same Rust result. A `Group` arm returning `Option Tree` where `Bool` is required is rejected with type error 7. Sample-based inference for open or dependent element types still needs checked record-field substitution. The retained item checker covered the preceding parser entry with a checked ordinary converter. That raw package checked against the original final expression; re-exporting the package remains open. The current rooted-operand revision still needs a completed full retained check. The [first-arm fixtures](../examples/selfhost-option-first-bool-root-source.sigmal) now infer field-independent results from arm claims for `Bool`, a [generic payload](../examples/selfhost-option-first-generic-root-source.sigmal), a [pure result](../examples/selfhost-option-first-pure-root-source.sigmal), and a [result typed by an outer generic parameter](../examples/selfhost-option-first-return-generic-root-source.sigmal); their native proofs match Rust. A dependent first-arm result still needs a supported field sample, and a direct self field still needs an earlier arm.

The compacting retained entry checks the real [expression parser seed](../examples/program-item-parse.sigmal) through `enumPhaseStep` in 57 items with 1 GiB of caller scratch and 4,194,304 work units. With `enumPhaseStep` as the final value, its committed prefix is 111,950 words. The [automated gate](../../../compiler/check-selfhost-seed.sh) also returns the otherwise unused definitions; importing and re-exporting its raw Sigmal-written package produces the same proof bytes as Rust source elaboration for those definitions. Before compaction, the item run completed with 2 GiB and exhausted 1 GiB at `closeBodies`; the raw package had extra family rows then as it does now. A lower work allowance of 262,144 units stopped at `closeBodies` with code 3 in the earlier run. These measurements do not establish a fixed memory bound. The [remaining gaps](implementation-gaps.md#large-inputs-and-self-hosting) describe the work beyond this prefix.

The preceding parser revision checked through `advance` in 95 retained items with 1 GiB of caller scratch and 4,194,304 work units after the closing-group case moved into `closeGroup`. Rust imported and checked that raw package. The current source outlines to 96 items; its full retained check has not completed. The [advance conversion fixture](../examples/selfhost-parser-advance-conversion.sigmal) checks that the imported function equals Rust elaboration; changing one state argument makes the equality fail. The unsplit source completed in 94 items with 2 GiB but exhausted 1 GiB at `ordinaryCore`. Canonical proof export of the larger prefix still reaches the kernel's normalization-depth guard at 80, so the exact proof-byte comparison remains limited to the 57-item gate. The unchanged final call now parses; checking it needs a checked import of the standard U32-to-Nat converter.

The [self-hosting gate](../../../compiler/check-selfhost-seed.sh) also checks an [ordinary U32-to-Nat converter](../examples/selfhost-word-nat-root-source.sigmal) with the Sigmal-written frontend, replays its package to the same proof as Rust elaboration, and checks definitional equality with `.std.low.convert.u32.nat`. Changing the nonzero rotation count from 64 to 63 fails the equality check. This covers the open conversion as a language function. On the preceding revision, the same gate composed the parser's final expression with this checked converter. The preceding 103-item revision passed the Sigmal-written checker with 1 GiB scratch and 4,194,304 work units; Rust replayed its raw package. The current rooted-operand source outlines to 104 items, but its full Sigmal-written check has not completed. For that preceding revision, a conversion proof equated the checked entry with the original final expression using the standard converter, and changing the allowance to zero failed at the proof declaration. LLVM compiled its checked package, and the native parser caller passed. The current parser also passes its direct native caller. The backend lowers the checked converter by equality, so the caller does not run its source body. The unmodified source expression now parses; the Sigmal-written checker still needs a checked standard converter import. Bounded storage remains open, and closed evaluation of the copied converter remains slow in the reference checker.

The [unit resolver seed](../examples/program-unit-resolve.sigmal) imports the scanner and expression parser and exports `unitResolve` as `program/1` on native and Wasm targets. The [self-hosting gate](../../../compiler/check-selfhost-seed.sh) checks the resolver core's real prefix through `lookup` with Sigmal's own checker. It replaces four rooted U64-to-Nat calls with a checked ordinary converter, and Rust replays the package. Closed proofs cover `append`, `flatten`, `encode`, length, dropping, skipping, byte comparison, external validation, and span and lookup cases. Open proofs compare the exported converter, selected earlier functions, and the functions from `validExternal` through `lookup` with Rust elaboration of the production source. Mutations in conversion, recursion, duplicate scanning, fault selection, and lookup fail at their proof declarations.

The resolver defines wrapping U64 subtraction from ordinary U32 and U64 operations. Six closed edge cases agree with standard `wrapSub64`, and a changed complement constant fails. The native resolver caller passes with this helper and the accumulator functions returned by recursive matches; it also rejects a duplicate found only in the tail.

Tag `0` carries one length-prefixed external key followed by the complete source bytes; a zero length supplies no key. Tag `1` carries two distinct, nonempty length-prefixed keys followed by source bytes. They occupy external slots 0 and 1. Tag `2` reports a failed source read before parsing. The trailing `U32` word limits parser steps after the scanner has materialized the complete source, including EOF. Selection also charges its emitted root, path, field, and definition rows against that allowance. On success it returns 17-byte postorder rows. The parser's numeral, application, function-type, binder, and binder-close kinds are `2`, `4`, `5`, `6`, and `7`; match arm keys and the match close use `12`, `13`, and `14`; kind `8` replaces each resolved name and gives the use's start offset followed by its binder's start offset; kind `9` closes a definition and gives its binder start and semicolon end. Kind `10` has the external key index as its end field. It appears for rooted operands in any expression position and for the root of a whole-unit selection such as `&{ List; Nat; } = .std.core;`. That selection emits kind `15` for projections in the initializer path, kind `19` for each selected field, then kind `9` for each definition. The simple checker reports kind `19` as unsupported; the dependent checker verifies selection through the caller-supplied checked root. All projections start from the same external root value; the resolver does not treat the fields as independent imports. The resolver folds `$ { numeral }` into two synthetic token records. The parser emits the numeral as kind `2`, then the sort as kind `11` spanning the whole expression; grouping widens the sort span. The pair spends one parser allowance unit. A direct lambda definition that refers to itself starts with kind `16`; the dependent checker accepts only checked calls on a matched child, while the simple-type checker reports that row and sorts as unsupported code `2`. An empty unit returns no rows. Error status `4` carries one byte: `1` for invalid unit syntax, `2` for syntax outside this subset, `3` for allowance exhaustion, `4` for depth exhaustion, `5` for an unbound or mismatched external name, `6` for a duplicate top-level, same-arm, or same-block binder name, or scanner codes `248` through `253`. Lambda parameters may shadow each other. Code `248` can describe valid full Sigmal source such as `1e5` that this scanner does not yet support. Status `2` from the compiled program means caller scratch exhaustion and is distinct from error byte `2`; status `3` requests a larger output buffer without changing its bytes. The [native and freestanding Wasm caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-unit-resolve-caller.c) checks those outcomes and the Rust test checks corresponding lexical target offsets. A lambda binder enters scope after its domain rows, and a match-arm binder enters scope after its key. Both leave scope at the corresponding kind `7` close row. A local block binder enters after its initializer at kind `20` and leaves at kind `21`; kinds `22` and `23` separate nested block scopes. Arm semicolons stay within the brace-delimited item. A local binder takes precedence over an earlier top-level name. The input must be the complete pinned revision. This resolver does not typecheck arm keys or results, resolve general imports or fields, or bound memory independently of source size. The dependent source checker checks the restricted `Zero`/`S` match; the simple checker still reports it as unsupported.

The `unitResolve` export is a small wrapper around the [shared resolver core](../examples/program-unit-resolve-core.sigmal). Direct builds must supply that compile unit alongside `tokenSeed` and `itemParse`.

The [storage-backed item seed](../examples/program-unit-store.sigmal) exports `unitStore` as `program` on native and Wasm. Its initial 25-byte input is tag `0`, then little-endian `U64` token-store start, token-store end and source end. A successful request returns a phase byte, 136 state bytes and sometimes request data. It accepts `name = atom;` declarations and an optional final atom, where an atom is a decimal `U64` numeral or an earlier name. Phase `7` reads up to 32 numeral bytes; a value above `2⁶⁴ − 1` returns unsupported code `2`. For a reference initializer, the program first rejects a duplicate declaration name, then finds the earlier name and stores its definition slot. A final reference only looks up its name. Phase `6` offers a 64-byte row containing the name span, eight-byte prefix, term kind and payload at `state.logEnd`. The caller echoes the output and appends reply tag `0` with the requested bytes, or tag `1` for a failed operation. It pins the source and token store, writes each row at its requested offset before acknowledging it, and accepts an identical retry at that offset. `Ok [8, logEnd, finalKind, finalValue]` confirms EOF and gives the exact log length. Final kind `0` is a numeral, `1` is a definition slot, and `2` is the empty unit result with value zero. `Err [5]` reports an unbound reference, `Err [6]` a duplicate name, and `Err [251]` a failed storage operation. Other one-byte errors report invalid, unsupported or malformed input. The native caller checks 512 declarations with fixed 4 MiB scratch, duplicate and unbound names, final atoms, references with shared prefixes and different name lengths, offsets past 2³², output retries, and numeral boundaries including 41 digits split across reads. The token store must come from the pinned scanner; this seed does not reject every forged overlap between items. This is a fixture protocol with quadratic name search. It can report a numeral error before finding a duplicate name in the same item; full-unit diagnostics have their own order.

The [Sigmal log proof writer](../examples/program-unit-log-proof.sigmal) takes that pinned 64-byte-row log and emits a version 2 portable package. Its initial input is tag `0` followed by the checker’s 25-byte completion packet, which carries the log length and final kind and value. This packet records confirmed EOF; the host must supply it from the same pinned run because the bytes are not an authenticity token. Each result gives a phase, row offset, log end, next proof offset, write offset, final kind and value, and a bounded output chunk. The host writes the chunk at the stated offset, then sends step tag `1`, the three state offsets, the final kind and value, and reply tag `0` with one row (or reply tag `1` for a failed read). Repeating a write at the same offset is safe after a lost reply. Phase `2` ends the pass. The package claims `Unit` when there is no final expression, or `Nat` for a final atom, and carries each checked numeric or earlier-definition term. A Rust test lowers both Sigmal programs to native and Wasm IR without LLVM; the embedded-backend gate also executes a two-row proof pass with a reference on freestanding Wasm. A 512-row package replays in the Rust kernel. Native tests compare numeric packages, reference chains through slots 23 and 24, and final Nat atoms with packages from the complete Sigmal source checker. The writer rejects a reference slot that is not earlier than its row, an out-of-range final slot, an unknown final kind, and nonzero reserved row bytes. Mutating a stored numeric value or final claim can leave a well-typed package that still replays, while the byte comparison against the pinned source fails. The host must preserve the source, completion packet and log revision selected by item checking. General expressions and types need a richer checked row format before this path can replace the complete-unit elaborator.

The request phase and returned state determine the storage range. The comparison target is the declaration name except in search mode `2`, when it is the initializer name. Mode `3` looks up a final name at its own span. `window` is `min(32, target length − state.search.compared)`. The host reads exact bytes or reports failure; it must not silently shorten a read.

The 136 state bytes are seventeen little-endian `U64` words, in this order: `tokenPos`, `tokenEnd`, `sourceEnd`, `logEnd`, `name.first`, `name.end`, `name.prefix`, `search.scan`, `search.priorFirst`, `search.priorEnd`, `search.compared`, `search.lastEnd`, `name.digitAt`, `name.digitEnd`, `name.value`, `name.kind`, and `search.mode`. The initializer span remains in `digitAt` and `digitEnd` during a reference lookup. Search modes `0`, `1`, `2`, and `3` mean duplicate search for a numeral, duplicate search for a reference, reference lookup for an initializer, and final-name lookup. A row contains the source name span, its first eight bytes as a padded little-endian word, term kind `0` for a numeral or `1` for a reference, the `U64` numeral or definition slot, and three zero words. Error byte `1` means an invalid record, range or numeral, `2` means an unsupported source form or numeral width, `5` means an unbound reference, `6` means a duplicate name, `251` means storage failure, and `253` means a malformed request or reply.

| Phase | Storage operation |
| --- | --- |
| `1` | Read 17 bytes at `state.progress.tokenPos` when 17 bytes remain, 34 bytes when a final atom and EOF remain, or 68 bytes for four declaration records. |
| `2` | Read `min(8, target length)` source bytes at the target's first offset. |
| `3` | Read 64 binding-log bytes at `state.search.scan`. |
| `4` | Read `window` source bytes at the target's first offset plus `state.search.compared`. |
| `5` | Read `window` source bytes at `state.search.priorFirst + state.search.compared`. |
| `6` | Write the 64 trailing request bytes at `state.progress.logEnd`; acknowledge only after the write commits. |
| `7` | Read `min(32, name.digitEnd − name.digitAt)` numeral bytes at `name.digitAt`. |
| `8` | Completion packet: log length, final kind and value after confirmed EOF; no host reply follows. |

The subset accepts scanner name kinds `1` and `3`; special punctuation name tokens are still unsupported. The embedded LLVM backend caps Wasm jump tables at 4,096 entries. A larger table from this program's term dispatcher previously produced an object that passed `wasm-validate` but trapped on a valid term; the linked Wasm caller checks the executable behavior. When compiling exported `wasm32-ir` with external LLVM 20, pass `-max-jump-table-size=4096` or an equivalent safe limit.

The static Linux adapter drives either session form without libc. Build it with `sigmalc x86_64-exe run session --startup linux` and pass either [the frame source](../examples/program-stateful-session.sigmal) or [the retained source](../examples/program-retained-session.sigmal) on standard input. It reserves 64 KiB each for input and output and has a 64 MiB scratch region. A request frame has three bytes before the request; only the frame form appends state bytes. A final frame has one byte before the final output. The adapter writes each request before reading one reply byte with a raw syscall, and delivers EOF once. Protocol outcomes exit `0`, `1`, or `4`; the target VM can also return `2` for scratch exhaustion or `3` for an output that exceeds 64 KiB. The retained form keeps pure state, including a continuation, in scratch but cannot hold a borrowed grant. Its committed data grows when the retained state changes. The separate [external-reply replay program](../examples/program-free-external-replay.sigmal) uses a growing log rather than either session form's state.

The [nonempty vector program](../examples/program-vec-nonempty.sigmal) chooses one of two `Vec U8 (S n)` values from the caller's list at runtime, then matches only `Cons`. The source checker proves `Nil` impossible at that index; the generated eliminator still has a checked branch for it. Native and Wasm callers receive byte 42 for an empty list or 43 for a nonempty list, followed by the original list.

An [IEEE bit-carrying program](../examples/program-float-literals.sigmal) chooses `Float32` and `Float64` literals at runtime and stores bit-exact float values in internal options. The VM carries their raw bits through `toBits` and compares the full words, including negative zero and signaling NaN payloads. The fixture uses no floating-point arithmetic.

The [record choice program](../examples/program-record-choice.sigmal) selects a nominal record at runtime, projects its function and scalar fields, and calls a stored word operation and cast. The VM stores each concrete record key with its value in caller-owned scratch. An unresolved key cannot be assigned a runtime key ID, so the exporter rejects it. Record fields that need an unsupported runtime value, including text and unreduced proof terms, still receive an export diagnostic. The evaluator computes every field of a selected record, including fields the result does not use. Repeated projections can also re-evaluate a receiver after source substitution. The memo below applies when the repeated receiver has the same checked term and relevant environment; other record updates may still need rapidly increasing scratch.

The [natural length program](../examples/program-nat-length.sigmal) constructs a runtime `Nat`, chooses a record carrying it and a successor function, copies the count through a recursive `Nat` match, and distinguishes zero, one, and larger counts by inspecting a predecessor. The VM stores positive naturals as canonical little-endian `u64` limbs in caller scratch; zero is immediate. Constructing a successor copies and increments the packed value. A match materializes a packed predecessor for its arm and recursive answer. The direct stride-one copy lowers to a packed sum with a zero seed. The [closed-value example](../examples/program-nat-closed.sigmal) chooses 300 through 303, counts the chosen value at runtime, and emits its low byte. Closed literals of any checked width use one runtime helper and scratch proportional to their bit width. The [wide-value example](../examples/program-nat-wide.sigmal) selects `2^4096`, increments it, and inspects two constructor layers. Native and Wasm callers run it with 1,024 scratch words; 64 words return status `2` without changing the output. Other recursive traversals over every predecessor still take one step per value and retain their allocated cells. The general program exporter also runs the [byte-state fold](../examples/list-byte-state-fold.sigmal): it recognizes the checked standard word-to-`Nat` conversion and constructs a packed value directly. A [similar function](../examples/program-word-nat-lookalike.sigmal) returns 7 for input byte 3 and follows ordinary lowering even though the standard converter is open. Native and Wasm callers check both functions, byte 255 with a larger scratch buffer, and scratch exhaustion.

The [list-length program](../examples/program-list-length.sigmal) returns `Nat` from a `List U8` input. The buffered output uses the shortest unsigned little-endian bytes: zero is empty, 255 is `ff`, and 256 is `00 01`. Status `0` distinguishes zero from a failed call. Native and Wasm callers check both sides of the 255-to-256 boundary, a short output buffer, and scratch exhaustion. A [trailing word example](../examples/program-word-nat-result.sigmal) checks zero and the largest `U32` through the same output contract. A [wide-result example](../examples/program-list-wide-nat.sigmal) checks a 17-byte natural from a list input. Pure evaluation returns the same bytes with an `Ok` result.

The [fallible count program](../examples/program-fallible-count.sigmal) returns `Result Nat (List U8)`. Its `Ok` payload uses the canonical Nat bytes and status `0`; its `Err` payload uses ordinary list bytes and status `4`. Native and Wasm callers check both branches, the 255-to-256 count boundary, and a short output buffer. The Linux process adapter and pure evaluator run the same source. A session still requires `Result (List U8) (List U8)`.

The [repeated scalar example](../examples/program-share-scalar.sigmal) uses one computed recursive result twice as the direct operands of a word operation. The exporter evaluates that blocked result once through a local function application. The [shared branch example](../examples/program-share-branch.sigmal) uses a recursive result both to choose an arm and to return a value from that arm. The [nested scalar example](../examples/program-share-scalar-branch.sigmal) uses one result at different depths of an addition; its temporary binding adds an environment cell. The VM saves selected repeated applications, projections, matches, and constructed values in caller-owned scratch, keyed by checked term and the environment after skipping leading bindings the term cannot read. Each environment carries a list of its saved results; the [older environment example](../examples/program-share-older-env.sigmal) exercises a result whose key was allocated before the recursive calls. The C callers run these examples on 20 or 40 input bytes within 4,096 scratch words and check that exhaustion leaves the output untouched. Memo frames, an extra word per environment, and saved values consume scratch even if a selected term never repeats at runtime, so a previously sufficient scratch size may now return status `2`. In an ordinary `program` export, a lookup scans only the saved entries for its environment. A retained program also scans its call-local overlay for a miss under an older environment. A large number of distinct shared terms can make lookup work grow.

The [constructor-value example](../examples/program-constructor-value.sigmal) stores `Option.Some` and `List.Cons U8 byte` in a record chosen at runtime. The exporter opens a constructor's remaining parameters and fields as ordinary functions. Supplied fields pass through ordinary application first, so calling the stored function later uses their saved values. The example passes `U8` and then `List U8` to the selected `Option.Some` function. The evaluator gives those complete type values placeholder words for the call slots; the constructor ignores them. An [erased field type with a computed key](../examples/program-constructor-computed-key.sigmal) does not block the export. Function, record, and universe type values occupy inert words when passed through the VM. Proof values are not erased by this rule.

```sh
target/release/sigmalc x86_64-object reverseBytes program \
    < book/src/examples/program-reverse.sigmal > reverse.o
target/release/sigmalc wasm32-object reverseBytes program \
    < book/src/examples/program-reverse.sigmal > reverse-wasm.o
target/release/sigmalc wasm32 reverseBytes program \
    < book/src/examples/program-reverse.sigmal > reverse.wasm
```

The linked `wasm32`, `x86_64`, and `windows-x86_64` forms also accept `list`, `Nat->Nat`, `Nat,Nat->Nat`, and the pure-program forms above. They emit a bare Wasm module, an ELF shared object, or a PE DLL directly from checked source. `--max-link-bytes N` limits the final image. Object output remains available for a caller that needs to relink it later.

The [Result program](../examples/program-result.sigmal) returns the standard nominal `Result (List U8) (List U8)`. Its `Ok` payload is delivered with status `0`, and its `Err` payload with status `4`. The caller receives the selected list in the same output buffer. An input containing a zero byte returns the one-byte error `?`; an input without zero bytes is returned unchanged. A local lookalike `Result` or payload types outside the two supported `Result` combinations are rejected. The [error program](../examples/program-result-error.sigmal) checks an empty `Err` and overlapping input and output buffers. With the built-in Linux adapter, a 64 KiB `Err` goes to stderr and exits `4`; one that exceeds the output buffer exits `3` before writing either stream. Status `3` does not identify the result constructor. A failed stderr write exits `1` if the system call returns an error; a pipe with no readers can instead terminate the process with `SIGPIPE`. An empty `Err` exits `4` without writing.

On x86-64 Linux, the CLI can also link one checked source into a static stdin/stdout executable without libc:

```sh
target/release/sigmalc x86_64-exe run program --startup linux \
    < book/src/examples/list-byte-tidy.sigmal > tidy
chmod +x tidy
./tidy < input.bin > output.bin
```

The built-in adapter reads at most 64 KiB, supplies a 64 KiB output buffer and 64 MiB of scratch, and writes either payload only after evaluation completes. It reserves that scratch address space even for empty input, so a host with a tighter address-space limit may refuse to start it. It exits with status 1 on an oversized input or a read or write error, 2 when the program exhausts scratch, 3 when its output exceeds the buffer, and 4 after writing an Err payload to stderr. The tests run reverse at the full input limit and tidy one byte below it; more allocation-heavy programs can still exhaust scratch. A write error can leave a partial payload on stdout or stderr. Larger inputs and different execution environments can use the object export with their own caller.

The C signature is `uint32_t reverseBytes(const uint8_t *input, size_t input_len, uint8_t *output, size_t output_cap, size_t *output_len, uint64_t *scratch, size_t scratch_words)`. The caller owns all ranges. `scratch_words` counts eight-byte cells; scratch must be writable and disjoint from the input, output, and length storage. Input and output may overlap because the entry reads the whole input before writing output. Nonempty ranges need valid pointers, and `output_len` must be writable. The entry keeps no pointers after returning.

Writable scratch, output, and output-length ranges must also be disjoint from the linked module's static data. This matters for a bare Wasm caller that chooses raw linear-memory offsets: a byte-string or closed byte-list literal can occupy a data segment at an offset the caller might otherwise use for a buffer. The generated entry checks its literal segments before writing any of these ranges and returns status `2` on an overlap. The host must allocate writable buffers outside the module's static data to run the program.

Each entry checks its own literal segments. A caller must also keep buffers away from literals used by other entries linked into the same module.

An embedding host can request the same IR or object through `SIGMAL_PROGRAM_IR` or `SIGMAL_PROGRAM_OBJECT` in the C API. Set the export arity to the number of trailing `U32` words, select a C ABI target, and supply no imports, bindings, or additional objects. The IR request needs no LLVM backend; object output needs the selected embedded backend. A Windows object is also link-checked for unresolved helpers.

Status `0` writes a list or Ok payload and length. Status `4` writes an Err payload and length. Status `2` leaves both output and `*output_len` unchanged. It means scratch is too small or wasm32 scratch crosses the address limit; for an entry with literal data, it also reports a writable range that overlaps that data. Status `3` means output is too small; it writes the required length and leaves output bytes unchanged. The evaluator retains temporary list, variant, environment, and closure cells until return. It computes the direct recursive child answers used by an arm in field order. The [shared tree example](../examples/program-tree-shared.sigmal) skips an unused right child; a [rightmost fold](../examples/program-tree-right.sigmal) skips the left child. A recursive answer behind a match whose subject uses it, or behind an unsupported decision shape, may still be evaluated before a later branch skips it. A shared subtree can therefore still be revisited many times. Scratch demand depends on the whole executed program and can exceed the input and output lengths; status `2` gives no required size. Grow a short buffer or move an overlapping one before retrying; a program whose recursion needs more scratch than the target can address still returns status `2`. The [native C fixture](../../../compiler/tests/program-caller.c) exercises reverse, byte escaping, line tidying, an internal `Option U8`, recursive filtering, a scalar operand choice, empty input, overlapping buffers, short output, and scratch exhaustion. The LLVM gate also links and validates bare Wasm objects, calls the empty-input and zero-byte paths, and runs a [freestanding Wasm C caller](../../../compiler/tests/program-wasm-caller.c) through both newline branches, the operand choice, the internal option, filtering, and the two-child tree.

The [retained source checker](../examples/program-dependent-retained-step.sigmal) accepts successive compile units. Start with tag `3` and a little-endian `U32` work allowance, then send complete items with tag `1`. Tag `0` confirms the final window and returns the cumulative proof. After that, tag `4` followed by a nonempty key checks and names the finished value for the next unit. For an intermediate unit, tag `5` instead carries a one-byte key length, that many key bytes, and its final source window. It checks and links the value in one step, returns no proof, and starts the next unit; a later tag `0` cannot export that intermediate unit's proof. A failed tag `5` leaves the old state available for a corrected final window. Later units can use any earlier key, such as `.tokenSeed`. The caller must pin the source revisions, their order, and every key binding; a proof does not attest to those bindings. Duplicate keys return code `6`, empty or 256-byte keys return `253`, and a full 256-entry import table returns code `2`. A unit may finish with all 1024 definition slots occupied, but linking it returns code `2`. Linking spends checking work, so a unit that finishes at its allowance limit may need a reset with a larger allowance.

### Checking a small typed arena in Sigmal

The [simple checker seed](../examples/program-simple-check.sigmal) exports simpleCheck as a pure program with one trailing U32 depth allowance. Input starts with tag 0 and then up to 16 three-byte child-before-parent rows. Each row has a kind, a left byte, and a right byte. Kinds 1 through 7 denote the Nat type, zero, a de Bruijn variable, a simple function type, an annotated lambda, an application, and a let. The last row is the root. A variable uses its left byte as a context index and must have a zero right byte; Nat and zero rows use zero for both unused bytes. Every child row reference must point to an earlier row. Success returns prefix type bytes: 0 for the universe of small types, 1 for Nat, or 4 followed by the two component types for a function. Status 4 returns one byte: 1 for invalid typing, 2 for a malformed arena, 3 for depth or row allowance exhaustion, or 251 when input starts with failed-read tag 2. The depth allowance does not bound total work when rows share children; the fixed row cap bounds this fixture's repeated visits. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-simple-check-caller.c) tests judgments, lexical capture, wrong arguments, malformed rows, and both failure classes. This fixture takes a prebuilt arena and does not check dependent types or source text. The Rust evaluator currently exhausts its term arena on this seed, while compiled code runs with caller-owned scratch.

The [dependent proof reader](../examples/program-dependent-proof-check.sigmal) imports the [dependent term kernel](../examples/program-dependent-kernel.sigmal) and returns a record with `dependentProof`, `decodeDefinitionLog`, `readFamilies`, and `appendFamilies`. The [export wrapper](../examples/program-dependent-proof-export.sigmal) selects `dependentProof` for `program/1`; supply both `--unit dependentProof=book/src/examples/program-dependent-proof-check.sigmal` and `--unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal` when compiling the wrapper. It represents terms with `Var`, `Def`, `Sort`, `Pi`, `Lam`, `App`, `Let`, and `Record`, then checks definitions, infers types, substitutes de Bruijn variables, and compares types after reducing transparent definitions and beta applications. Its leading input byte selects a case: `0` and `1` test the correct and wrong `pick B A` claims; `3` and `4` test conversion through `Arrow A` and its wrong claim. Tags `6` through `16` check universe levels, application arguments, definition validation, binder shifts, and conversion of application arguments and product domains. Tag `17` reads an import-free version 1, 2, or 3 `first` package with transparent definitions. Version 1 accepts fieldless structural enums and direct self fields. Version 2 accepts structural enums with direct self fields or closed fields built from Nat, Unit, unsigned words, Bool, earlier level-zero families, List, Option, and records and standard `Nat`, `Unit`, `Bool`, `List`, `Option`, `Result`, `U8`, `U32`, and `U64` profile slots in any order. The `List` profile checks its type, `Nil`/`Cons` constructors, and eliminator. The nominal `Option A` profile checks `None`/`Some` and its two-arm eliminator, passing only the payload to `Some`. The nominal `Result A E` profile checks construction with distinct `Ok` and `Err` payload types. The direct term kernel checks its dependent eliminator and both constructor reductions, and the package reader decodes it. The Sigmal proof writer encodes the eliminator with Nat and Unit at their checked family slots; the Sigmal source checker constructs it for open `Result Nat U8` and generic `Result A E` matches. A structural enum also checks an open match and reduces a constructor match needed by a later type annotation; [fixtures](../examples/structural-choice-elim.sigmal) replay both arm orders, and a [cross-family type-level match](../examples/structural-choice-elim-cross.sigmal) checks each branch through an equivalent declaration with reversed order. Rust-produced U8, U32, and U64 literals replay; wrong carrier widths or signedness, out-of-range payloads, and noncanonical CBOR heads are rejected. The Sigmal proof writer encodes unsigned word terms and literals; its source checker introduces U8 in the byte-list subset and U32/U64 through ascriptions, contextual calls, local blocks, and structural matches in the root adapter. The native gate replays the Sigmal checker seed's own `length` and `append` packages and a dependent-motive example that returns `Unit` at `Nil` and `Nat` at `Cons`. A kernel probe checks both constructor steps and recursive answers. The reader handles term forms 0 through 9, version 3 byte-operation form 21, and the version 2 `Nat`, `List`, `Option`, `Result`, and structural-enum eliminator form 12, fixed `Nat`, `Unit`, and unsigned word references, structural enum family and constructor references, and compact U64 natural literals and unsigned word literals. `Nat.Zero` and literal zero coincide; a successor and a compact numeral convert by comparing predecessors without word overflow. Form 6 validates a local definition's annotation and initializer, then substitutes the value into the body before inference. It checks canonical CBOR heads through U64 for literal payloads. Other counts and indices admit at most 255, apart from the definition count (at most 1024) and definition references (at most 1023). It checks variable and definition scope and family-slot bounds while decoding, and requires end of input on successful decoding. The kernel checks structural constructor membership. Tag `18` reads a caller-framed canonical CBOR byte string of at most 255 bytes containing exactly one closed goal term, then the unchanged package bytes. The goal cannot reference package definitions, free variables, or structural families; its family slots are fixed at `Nat` then `Unit`, independently of the package's slot order. The caller must keep the goal frame separate from provider-controlled package bytes when assembling the input. Tag `19` instead frames at most 255 bytes containing exactly two consecutive canonical CBOR items: a family array using the version 2 row grammar, then one closed goal term. The goal's family indices resolve only against the caller array; the package's indices resolve only against its own array. The reader places the caller rows before the package rows in one checked kernel table and offsets package references, including those inside stored applications and records. Structural families then convert by level and constructor key set, independent of row positions and constructor order. A malformed caller table, free variable, definition reference, or out-of-range family reference is rejected. Tag `2` represents a failed read; every other tag is malformed. A trailing `U32` supplies both the decoder depth limit and the checker’s shared work allowance. Tag `17` returns `Ok [1]` for the package's own claim. Tags `18` and `19` return it only after checking the evidence against both that claim and the caller's goal. The goal must itself be a well-formed type. This seed checks the evidence again against that goal, using the work left after checking the package claim. Error status `4` returns one byte: `1` for a wrong type, `2` for malformed input, `3` for allowance exhaustion, `4` for an unsupported package or goal form or head whose contents may remain unread, or `251` for a failed read. The [native caller](../../../compiler/tests/program-dependent-proof-caller.c) checks Rust-produced `List.Nil U8` and `List.Cons U8` packages, a `Nat` predecessor match, and an open `Result` match with reversed arm order, including malformed parameter counts, caller-framed goals, type goals, and allowances. A separate kernel probe checks reduction of the match on zero and three. It also checks tag `19` with an independent structural declaration, reordered constructors, different caller and package slot positions, a wrong key set or level, duplicate caller keys, malformed frames, and a structural type shaped like profile `Nat`. It checks the built-in modes across allowances from 0 through 512, exercises externally supplied packages and framed goals, and checks a 13-definition tower at allowance 1024 through the equal-slot shortcut. It accepts two separately built 64-layer towers at allowance 2048, reports incomplete at 1024, and rejects a changed base at allowance 65536. Two small packages reject mismatched left and right slots after caching an equal pair. The native caller repeats its 15 built-in verdict cases and one package case at the maximum U32 allowance within 8 MiB of scratch. The 64-layer tower test uses a separate 32 MiB scratch grant. Peak scratch and execution steps remain unmeasured. The native gate also feeds it the named packages from the Sigmal dependent source elaborator and their Rust-replayed copies. A 300-definition package exercises references at slots 255, 256, and 299, rejects slot 300, accepts a 1024-definition count header before finding its rows incomplete, and rejects a 1025-definition header. Six Rust-generated structural enum packages test construction, structural conversion across slots, a level-one result, a `Nat`-shaped enum that stays distinct from standard `Nat`, constructor conversion, and mixed structural and profile families; the C caller checks malformed and unsupported variants. The tested local-block source package now contains form 6; hand-written fixtures also test malformed forms. For six cases, it checks both copies against a separate caller goal and a wrong goal; source-to-package correspondence remains unverified. The ordinary Rust test checks x86-64 and Wasm IR generation. The package reader leaves imports, families with header binders, dependent or nested recursive stored fields, field types beyond the supported closed forms and direct self, non-text or non-ASCII constructor keys, dependent constructor results requiring reduction, other eliminators, opaque definitions, counts and indices beyond these bounds, and other term forms unsupported. It reports non-ASCII key bytes as unsupported without first validating UTF-8. An invalid declaration can stop decoding before later malformed input is inspected. Pairwise constructor-key uniqueness can exhaust modest allowances for a large enum, including an unused family. The checker passes one remaining-work value through inference, reduction, conversion, and substitution; cache scans for proved-equal definition pairs charge that value too. A linear cache scan can exhaust the allowance on many distinct cheap pairs; applied definitions reduce before pair lookup. Substituting local values can duplicate work exponentially in a chain of reused lets; a later checker needs checked local-definition storage. Byte decoding of packages and framed goals, bounded list lookup, and repeated family-prefix copying are not charged by that value; structural key and outer field comparison is charged; nested row scans are not yet charged. Enum key ordering, field-row lookup, and constructor-spine discovery are also uncharged. Natural-number index comparisons are also uncharged and can grow with shifted indices; caller-owned scratch remains a separate limit. The reader is not yet a general independent package checker. The Rust evaluator exhausts its term arena on the fixture, while compiled native code runs with caller-owned scratch.

The [byte agreement fixture](../examples/byte-fold-agreement.sigmal) checks the ordinary `U8Ops.eq` and `U8Ops.lt` definitions as Sigmal source with explicit imported carriers, emits a native object, and compares both results with C's unsigned-byte comparisons over all 65,536 input pairs. The native kernel probe separately checks the Sigmal kernel's closed reductions on every pair. The proof reader still computes closed byte results with native word operations; it does not replay those definitions itself.

The [kernel probe](../examples/selfhost-kernel-interface.sigmal) compares formed 20-field record rows in aligned and reverse key order within an 8,192-unit allowance. It also checks a shared leading field followed by reordered dependent fields, rejects a changed leading field type, and projects a field past two earlier binders without capture. These are native checks of the Sigmal-written conversion routine; key scans remain uncharged, and literal checking still substitutes into whole row tails.

The native gate now has the Rust compiler produce [a dependent record value](../examples/selfhost-record-package.sigmal), [an open record projection](../examples/selfhost-record-projection.sigmal), [an applied projected function](../examples/selfhost-record-applied-projection.sigmal), and [reordered dependent rows](../examples/selfhost-record-reordered.sigmal), then replays the packages with the Sigmal proof reader. Form 7 binds each field for later field types; form 8 checks initializers by key against the annotated row; form 9 projects a literal or keeps an open receiver. The record seed accepts ASCII text keys and finite levels and compares fields by resolved key. Nontext keys and the Sigmal source elaborator's record syntax remain to be implemented.

The [closed-record enum fixture](../examples/selfhost-closed-record-enum-root-source.sigmal) stores a two-field `Binder` in `Stage.Colon`; the native Sigmal checker emits a proof that both Rust and the Sigmal reader replay, and LLVM runs the checked function. The [nested-record fixture](../examples/selfhost-nested-record-enum-root-source.sigmal) stores a `BinderType` record inside `Phase.Arrow`; the native proof reader needs 32 MiB of caller scratch for this package. The [nested conversion fixture](../examples/selfhost-nested-record-enum-conversion.sigmal) checks inner field order. The [first-arm fixture](../examples/selfhost-closed-record-enum-first-arm.sigmal) checks the record-bearing arm before the nullary arm. The [two-field `Row` fixture](../examples/structural-row-fields.sigmal) replays a Rust-produced open `List Row` match through the native Sigmal proof reader. The [mixed `Nat` and `Unit` fixture](../examples/structural-row-unit.sigmal) checks a second stored field shape. Tag `19` compares a caller-framed `Row` with the package's equivalent family at different slot positions, then rejects a changed field type. The direct kernel probe stores constructors in reverse key order and reduces `Name 3 5` to `3`. The Sigmal source checker now produces structural families with closed Nat fields, closed U8 fields in its byte-list profile, nested closed record fields, and direct self fields; it encodes those fields in portable proofs. Matches over closed Nat and U8 fields lower to the shared structural eliminator, with a constant result type and one binder per stored field.

The [version 1 unary fixture](../examples/structural-unary.sigmal) replays a direct self field without profile slots. The [recursive tree fixture](../examples/structural-tree-fold.sigmal) proves an open `Tree -> U8` fold through a direct self field. A [dependent induction fixture](../examples/structural-tree-induction.sigmal) checks two recursive hypotheses separated by a byte field under an open motive. The Sigmal proof reader checks their constructor signatures and induction answers. A caller-framed copy of the first family with reordered constructors converts across different slots; changing one child type fails conversion. The kernel probe evaluates both leftmost and rightmost folds and rejects the opposite result. The family row uses an internal `Var 255` marker for a direct self field; it resolves to that family's reference before ordinary term checking. The Sigmal source checker now declares direct recursive families, applies their constructors, and inspects direct self fields, including one-argument defining calls on those fields.

The [kernel interface fixture](../examples/selfhost-kernel-interface.sigmal) imports the same term kernel directly. It substitutes a de Bruijn variable with `Term.Sort 0`, infers that result's universe, checks conversion, and validates a closed claim. Export it as `kernelProbe program/1` with the `dependentKernel` unit supplied. Its first input byte selects a probe; its trailing `U32` is the work allowance. The ordinary probes return `Ok [1]` with sufficient work and `Err [3]` with zero work. Tag 16 takes four input bytes: the tag, operation selector, and two operands. It returns `Ok [2]` for true, `Ok [1]` for false, and `Ok [0]` if neither expected Bool constructor matches. It rejects incomplete or extra operands and unknown operation selectors. Tags 19 and 20 check the `Result` recursor with constant and dependent motives, both constructor reductions, wrong arm types, and a neutral recursor. The Rust test also lowers the fixture to Wasm IR. This confirms another Sigmal unit can use the kernel's public judgments; its callers must provide checked definitions and well-formed local contexts.

The [proof writer fixture](../examples/program-selfhost-list-writer.sigmal) imports that kernel and the dependent row core, then exports `selfhostListWriter` as `program/1`. Supply the `dependentKernel`, `sourceCheckCore`, and `sourceCheckDependentCore` units. An empty input selects an open singleton function; bytes `1` and `2` select a closed List recursor and a checked tree with one direct recursive field; bytes `3` and `4` select a dependent record value and an open projection. Byte `5` checks that this profile rejects a non-ASCII key; byte `7` writes the maximum U32 literal. Bytes `6`, `8`, and `9` check a missing Nat profile, a nested forward word-field reference, and invalid word bits. Byte `10` writes an open `Result` match; byte `11` checks shifted Nat recursor, successor, and Unit constructor references; byte `12` rejects a nested forward family reference. Its [native caller](../../../compiler/tests/program-selfhost-list-writer-caller.c) writes seven version 2 packages to standard output. The native gate replays them with both the Sigmal proof reader and Rust portable import. Rust re-exports the `Result` package byte for byte like its own package. The Rust-replayed record packages and U32 literal match the independent Rust source packages byte for byte. The gate also compares Rust-normalized results for `singleton 3` and the recursor with separately written source expressions. The source core exposes `encodeTerm` and `encodeFamilies`; their caller must check terms and validate the matching family rows with `kernel.checkFamilies` before writing. The source parser handles restricted Nat and List matches, List constructor applications, and unannotated blocks with a final result. Empty blocks, annotated local bindings, statement results, empty records, and checking a literal against an expected dependent record type remain unsupported in this seed. A local value remains neutral while its block body is checked, so a type or constructor reached through that value may still be rejected.

The [Sigmal source elaborator](../examples/program-source-check.sigmal) imports `unitResolve` and exports `sourceCheck` as `program/1`. Input uses the resolver's tag-0 single-key frame and a complete ASCII unit. Tag 1 returns unsupported code `2` after resolution, before source offsets are read. A unit can bind the externally supplied `Nat` type with `Nat = .nat;`, then define type aliases and functions. The caller must supply a key that denotes the standard `Nat` type. The trailing `U32` word limits records consumed after scanning, including EOF, and the expanded size of each function type; it does not cap scanning storage or total comparison work. Expanded function types have a depth limit of 63; a deeper type returns exhaustion code `4`. Success returns a deterministic version 2 portable proof package under profile `first`. It includes standard family slots for `Nat` and `Unit`, transparent definitions for written bindings, a claim, and its evidence. Lambda locals use de Bruijn variables, while top-level references use definition positions. An absent final expression claims `Unit`. A whole-number source token above `2⁶⁴ − 1` returns unsupported code `2`. The simple checker also reports sorts, matches, projections, records, and local blocks as unsupported code `2`. Error status `4` otherwise returns one byte: resolver codes `1` through `6`, `7` for ill-typed source, `8` for malformed checked rows, or a scanner fault from `248` through `253`.

The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-source-check-caller.c) checks typed lambdas, multi-parameter application, shadowing, definitions, allowance exhaustion, depth exhaustion, output retry, and failed input with 32 MiB of scratch. Its proof-output form uses the same amount of scratch for a 25-definition case. A two-parameter function's package matches the explicit nested-lambda spelling byte for byte, and both body choices match replayed Rust source proofs. The Rust kernel also replays packages from the Sigmal program for numeric CBOR boundaries, aliases, and functions; normalized results match source-produced reference packages in the tested cases. The replayed identity function is emitted as a native object and executed by a [C caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-source-proof-client.c). The embedded-backend gate also runs both callers and that identity on freestanding Wasm. This fixture covers a simple-type unit subset. Dependent types, general imports, the full source grammar, and storage-backed checking remain open; source and rows are still materialized in memory.

The [dependent source checker seed](../examples/program-source-check-dependent.sigmal) accepts the resolver's one-key Nat and Bool, two-key Nat/List, two-key U8/List, and three-key U8/List/Nat frames and checks limited complete ASCII units. Supply its [row core](../examples/program-source-check-dependent-core.sigmal), the shared [dependent kernel](../examples/program-dependent-kernel.sigmal), the simple row helpers, and the resolver units; export it as `dependentSourceCheck program/1`. The three-key fixture defines a recursive `length : List U8 -> Nat` using `Nat.Zero` and `Nat.S`; both projections become existing kernel terms. An unknown `Nat` projection returns type error `7`. The native gate imports the checked proof, links a static Linux executable through LLVM and LLD, and checks the result on three input bytes. A second Sigmal-produced proof matches the fields of a `Row` and links into a static executable that returns five. The seed's native checker accepts dependent products, annotated lambdas, applications, transparent definitions, restricted nonrecursive Nat and List matches, structural enum matches with one or more arms over closed primitive fields or nested closed record fields, and List constructor calls. It emits version 2 packages that the Sigmal proof reader and Rust portable checker replay. The [fieldless enum fixture](../examples/source-structural-choice.sigmal) constructs and projects a source-declared constructor. The native checker writes its family table into the package, rejects duplicate keys and unknown projections, and agrees with Rust source elaboration after normalization for empty and one- through four-constructor families. It checks and encodes closed Nat fields, including the two-field `Row.Name 3 5` constructor, and closed U8 fields in the byte-list profile; a field-bearing match binds its closed fields and checks the resulting structural eliminator. The C harness and proof comparison cover one- through four-constructor enum matches, fieldful arms in either order, a single fieldful constructor, an outer-type result, a recursive call inside a fieldful arm, reversed declaration keys, names shared with Nat or List constructors, type-valued and lambda-valued branches, and malformed three-arm packages. A source enum under a binder reports unsupported until the seed can encode uniform parameters. Direct recursive Nat and List matches write replayable proofs, including unchanged leading arguments and a type-valued result. The step arm binds its induction answer as a hidden kernel-context variable, so nested lambda bodies and a recursive call used as a nested match subject check in place. The native and Rust proof comparisons cover one and two inner lambdas. A wrong inner annotation returns type error `7`; recursive calls inside a nested structural enum arm, including one with Nat field binders, can use the enclosing Nat or List induction answer. A recursive call inside a nested Nat or List match arm can use the outer defining match's induction answer; the checker rejects a call on a different child. Either arm of a recursive match that mentions the original matched subject returns unsupported code `2` until the step builder can substitute the current constructor; a nonrecursive match may still refer to that subject. The C regression covers a call that otherwise computes four where the Rust source checker computes three. Bare numeral match arms infer Nat by default; an all-numeral structural or Bool match can check at U8 when its expected type supplies that context. Mixed nonword arms and Nat or List match byte results remain unsupported. The checker holds rows, source, and definitions in memory; its native scratch size is a test observation, not a general bound.

In a tag-7 frame, supply one length-prefixed key for standard `Bool`, followed by source such as `Bool = .bool; \ (b : Bool) -> Bool = ^ b { False => Bool.True; True => Bool.False; }`. The checker retains the fixed `Nat` and `Unit` family slots and adds nominal `Bool` in slot 2. The native caller checks the source package with the Sigmal proof reader, then Rust replay compares it with independently elaborated Rust source. The one-key frame cannot yet combine `Bool` with `List` and `U8` in the same unit.

The [root adapter](../examples/program-source-check-root.sigmal) accepts a one-key frame with key `seed` and a checked record whose `core` field contains `Bool`, `Nat`, `List`, `Result`, and `Option`, while `machine` contains `U8`, `U32`, `U64`, and the sixteen operations used by the token and parser seeds. The [seed root](../examples/selfhost-bool-root.sigmal) defines the matching partial record for Rust. The adapter stores its supplied root as one checked transparent definition, and each selected import refers to that definition. The native caller checks an [explicit U32 ascription](../examples/selfhost-word32-root-source.sigmal), an [explicit U64 ascription](../examples/selfhost-word64-root-source.sigmal), a [U64 call with a contextual numeral](../examples/selfhost-word64-call-source.sigmal), a [U32 literal through a local block](../examples/selfhost-word32-block-source.sigmal), [U32](../examples/selfhost-word32-match-source.sigmal) and [U64](../examples/selfhost-word64-match-source.sigmal) Bool matches, opened bindings, both `Result` constructors, and [open `Result` matches](../examples/selfhost-result-match-root-source.sigmal) with either arm order and byte-result retry, plus [a generic `Result A E` match](../examples/selfhost-result-match-generic-root-source.sigmal) and a [same-payload Result match](../examples/selfhost-result-match-equal-root-source.sigmal) that distinguishes the arm order, rejects a missing root or field, a wrong constructor payload, and an arm with the wrong result type, and compares Rust replay with independently checked Rust source. It also checks and replays each machine operation's signature and the selected result of the token seed's prefix through `fresh`. The Sigmal proof reader checks both nominal `Result A E` payload types and its two-arm eliminator. A test-only trap key checks that an import cannot capture a source definition. `consumeImports` rejects captures of source definitions; callers must keep imports fixed across a unit and restrict family references to initial slots. General checked-interface loading remains open.

For the token-prefix gate, the test script rewrites the seed's abstract roots to `.seed.core` and `.seed.machine`, takes source through the `fresh` definition, and appends a record of eight checked functions as the final expression. The test caller uses 256 MiB of source scratch and 64 MiB of proof scratch, with 131,072 source and 32,768 replay work units; these are fixture capacities, not memory bounds. The resulting proof replays in the Sigmal reader and Rust portable checker. The comparison covers the selected result and its reachable definitions; unused `append` and `symbolMode` are typechecked but do not affect it. The whole-unit resolver and row checker advance source windows at completed item boundaries; the row checker keeps a shared item span while opening several names from one record. The separate full-seed gate checks the remaining definitions.

The [combined fixture](../examples/selfhost-combined-open-source.sigmal) imports those roles from both fields and constructs `Result.Ok (List U8) Bool (List.Nil U8)`. Its native proof replays in the Sigmal reader and matches the Rust-checked source after portable replay. A second [fixture](../examples/selfhost-combined-match-source.sigmal) matches `List U8` and returns `Bool`; wrong nested List payloads are rejected. The adapter's fixed family table keeps List at slot 2 and U8 at slot 3, then adds Bool, Result, U32, and U64. This is a partial seed root; loading the full standard and machine interfaces remains open.

The [byte-valued Bool match](../examples/selfhost-bool-byte-match-source.sigmal) checks a numeral in each arm at the function's `U8` result type. The native gate accepts either arm order, replays the proof, and compares it with Rust source elaboration. It rejects `256` and `Nat.Zero` as byte arms. The same checker tests a recursive child arm, a nested match, a match passed to a `U8` function, and a match returned from a local block.

The dependent source seed also checks nonempty explicit record types with bare ASCII keys and projects fields of a record parameter. For example, `R = &{ A : $ { 0 }; item : A; }; \ (p : R) -> p.A = p.item` produces a package that the Sigmal proof reader replays. A field type can refer to an earlier field; its key shadows an enclosing name only inside the record. The native tests check grouped and nested record types and reject a reference to a later field, a duplicate key, and a projection of a missing key. A defining recursive call inside a record field reports unsupported code `2` until the source checker can carry the enclosing match's induction answer into that field. The dependent checker also infers concrete field types for nonempty record values and closes references to earlier value fields. Native cases cover a value-to-value reference, an outer lambda parameter, duplicate and forward field names, and proof packages that replay through the Sigmal reader. Rust replay of the value and open-lambda packages matches independently compiled Rust source. Checking a literal against an expected dependent row still needs an expected-type pass. Earlier record fields remain neutral while later initializers are checked, so an initializer that needs to reduce one can still be rejected.

The source checker also accepts a direct Nat or List recursion with one unchanged parameter after the matched value. The [byte-list `append` case](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-dependent-source-caller.c) follows the token seed's argument order: it matches `left` and calls `append tail right`. A Nat case follows the same rule. Their Sigmal-written proofs replay in the Sigmal reader and normalize to the Rust source proofs. Changing that trailing binder, using a partial recursive call, or calling on another child fails. The checker keeps this recursor inside the trailing parameter's lambda; its type must not depend on the matched value.

A changing accumulator already works when the match explicitly returns a function. Each arm binds its own argument, and a recursive call on the direct child becomes an induction answer that accepts the new argument:

```sigmal
walk = \ (xs : List Nat) -> Nat -> Nat = ^ xs {
    Nil => \ (a : Nat) -> Nat = a;
    Cons h t => \ (a : Nat) -> Nat = (walk t) h;
};
```

The native [source-checker tests](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-dependent-source-caller.c) cover Nat and List recursion with a changing Nat accumulator, including an open function that replaces the accumulator with each list head. Their proof packages replay in the Sigmal reader and match Rust source elaboration. The shorter header `\ (xs : List Nat) (a : Nat) -> Nat = ^ xs { ... }` with a changed recursive argument still needs source lowering that moves the match outside the accumulator lambda. This is a frontend gap, not a missing core recursion rule.

The same source checker accepts a top-level direct recursive family such as `Tree = #{ End; Node(child : Tree); };` and constructs `Tree.Node (Tree.Node Tree.End)`. Its native caller replays the package in the Sigmal proof reader; Rust portable replay agrees with Rust source elaboration. An asymmetric case puts a Nat field before the child and declares another enum first, checking both field order and the family slot. The dependent item step saves the recursive family in one call and constructs a value in the next, with proof bytes matching whole-unit checking.

A match can inspect a direct recursive field without using its induction answer. In the `pred` case, `Node child => child` returns the written child; the checker inserts the recursor’s hidden answer after all visible fields. Native cases cover one child, two children, two children separated by a Nat field, and a result at an outer type parameter. The closed `pred` call and an open two-child function agree with Rust source elaboration after proof replay. A one-argument defining function may call itself on a direct child. Native left and right folds replay in both checkers, a successor fold checks the answer under a constructor, and a function-valued motive passes a changed accumulator to the child's answer. A call on the parent, a branch that captures it, and a call on an inner match's child are rejected; an inner arm can still call on the outer child. This subset infers the result type from the first arm, so a first arm with a direct self field is unsupported. Defining calls in this seed require exactly one matched parameter and a direct child argument.

The [dependent window fixture](../examples/program-source-check-dependent-window.sigmal) exports `dependentWindow program/1`. Supply `unitResolveCore`, `tokenSeed`, `itemParse`, `sourceCheckDependentCore`, `sourceCheckCore`, and `dependentKernel` as units. Its first two source windows define `Nat` and a polymorphic `id`; the input bytes are the final window. The trailing `U32` grants each resolver call its own parser allowance and initializes one dependent checker work allowance carried across all three windows. A confirmed empty final window returns the Unit ending. The [native caller](../../../compiler/tests/program-dependent-window-caller.c) compares its packages byte for byte with whole-unit `dependentSourceCheck` and tests invalid final windows. This fixture retains state in one evaluation; it does not yet resume from external storage.

The [recursive window fixture](../examples/program-source-check-recursive-window.sigmal) exports `dependentRecursiveWindow program/1` with the same six imported units. Its input is one direct recursive definition after the pinned `Nat` item; its trailing `U32` grants parser work per item and one carried dependent checker allowance. The [native caller](../../../compiler/tests/program-dependent-window-caller.c) compares its proof with whole-unit checking and requires wrong recursive arguments to be rejected in both paths. The resolver opens a definition’s own name for a direct lambda or structural enum initializer; this fixture covers the lambda path. The fixture places that name beyond 2³² and tests leading trivia and a shadowed lambda binder. This fixture also retains state in one evaluation. A self reference in the lambda header is rejected, but the current resolver reports malformed rows rather than an unbound name.

The [List window fixture](../examples/program-source-check-list-window.sigmal) exports `dependentListWindow program/1` with the same imported units. It resolves `Nat=.n;` and `List=.l;` in separate windows starting just below 2³², then checks the caller's recursive List definition. The resolver receives both external keys explicitly and rejects duplicate or malformed key descriptors. The [same native caller](../../../compiler/tests/program-dependent-window-caller.c) compares its proof with whole-unit dependent checking. It still carries all source and checker state in one evaluation.

The [dependent item step](../examples/program-dependent-item-step.sigmal) exports `dependentItemStep program/1`. Supply `sourceRootValue`, `unitResolveCore`, `tokenSeed`, `itemParse`, `dependentProof`, `sourceCheckDependentCore`, `sourceCheckCore`, and `dependentKernel`. Each call receives a tag (`1` for a Nat/List definition, `0` for its confirmed EOF, `3` for a U8/List definition, `4` for its confirmed EOF, `5` for a U8/List/Nat definition, `6` for its confirmed EOF, `7` for a seeded-root definition, `8` for its confirmed EOF, `2` for a failed read), a prior definition count byte, an added-family count byte, an eight-byte cursor, names newest first, an eight-byte definition-log length and its oldest-first bytes, an eight-byte family-log length and its oldest-first bytes, then one source window. Each name has an eight-byte start, a size byte, and at most 255 bytes. For tags 0 through 6, a definition reply gives the next cursor and new name, one encoded definition to append, then a count and encoded rows for every family added by that item. Tags 7 and 8 use the same input frame with fixed key `seed` and a checked imported root; a definition reply gives a count and newest-first entries for all introduced names, then all new encoded definitions and the family delta. A final call returns the proof package. The step canonically round-trips both logs, checks the family table and prior definitions, rebuilds name bounds, and checks the new item with the remaining work allowance. Nat/List frames start with the Nat, Unit, and List profiles and keys `n` and `l`; U8/List frames add the U8 profile and use keys `b` and `l`; U8/List/Nat frames use that same profile with `n` as a third key. These profiles accept structural enums with closed Nat and record fields, including inline record domains; the byte-list profile also accepts closed U8 fields. The seeded profile includes Nat, Unit, List, U8, Bool, Result, U32, U64, and Option, plus one checked root definition. The native caller checks a three-name selection, a following use of `Bool`, and a duplicate selection against whole-unit proof bytes, as well as a two-field `Row` match and a mixed U8/Nat row across item windows against whole-unit proof bytes. The host must atomically commit names, counts, and both logs and pin them with the exact key descriptors, imported-root identity, profile mode, source windows, and confirmed EOF to one revision. A canonical, well-typed but altered log can change the program's meaning; this fixture does not prove source-to-log correspondence. Each call still materializes and rechecks the logs in memory. An error reply has one byte. Code `8` means saved state failed decoding, canonical encoding, or checking; `253` means a malformed frame or incomplete window, and `251` means a failed read. Unsupported checkpoint shapes report `2`, while an exhausted allowance reports `3`. Other resolver and checker statuses pass through. An unchanged incomplete window must not be retried.

The [native caller](../../../compiler/tests/program-dependent-item-step-caller.c) checks `Nat`, `List`, an alias, a recursive List function, two separate enums, an enum match, and one item that adds two families. It also checks [named nested record types](../examples/selfhost-item-step-record-source.sigmal) across item windows, stores one in an enum, projects an inner field, and rejects a missing field. An [inline record domain](../examples/selfhost-item-step-inline-record-source.sigmal) yields the same final proof as whole-unit checking; hidden self and function fields remain unsupported. A later item with a local call and record literal also matches whole-unit proof bytes when its source window starts beyond 2³². The caller overwrites scratch between calls. Its packages for all three frames match whole-unit dependent checking byte for byte and are accepted by the Sigmal and Rust proof readers. It rejects bad recursive calls, a final argument of the wrong type, malformed family counts and logs, and malformed definition logs. The frame is a fixture protocol, not a language ABI.

The [seeded resume fixture](../examples/selfhost-seeded-resume.sigmal) starts from a checked `Nat` definition, resumes one logged definition that refers to its slot, rejects a forward reference, and emits a package accepted by Rust replay. `resumeList` offsets source slots after the base definitions, appends family rows to the base profile, rejects a base with pending source work, and preserves the import prefix. The log decoder starts at that base slot. The dependent item step uses this seeded base for tag-7 and tag-8 frames. It checks a `.seed.core` selection across windows and compares the final proof with whole-unit checking; its state still rechecks the full logs on each call.

The [composed program](../examples/program-source-proof-pipeline.sigmal) exports `sourceProof` as `program/2`. Its abstract `.sourceCheck` import can bind to the [simple checker](../examples/program-source-check.sigmal) or the [dependent checker](../examples/program-source-check-dependent.sigmal). For the dependent build, supply `--unit sourceCheck=book/src/examples/program-source-check-dependent.sigmal` and `--unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal` alongside the common units in `compiler/check.sh`. Input starts with one byte giving the length of a complete canonical CBOR closed-goal frame, then that frame, then the source checker's input frame. Two trailing `U32` words bound source and proof checking separately. On source success, the program passes its package to `dependentProof` tag `18` with the caller's goal; errors use `[stage, code]` with stage `0` for source, `1` for proof, and `2` for framing. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-source-proof-pipeline-caller.c) checks both builds. The dependent build accepts a polymorphic `id Nat` against the `Nat -> Nat` goal, rejects a wrong goal, and emits bytes identical to the standalone dependent checker. Rust replay matches Rust's source proof after normalization, and the package emits an identity function executed by a C caller. The dependent source and Sigmal proof stages share the same kernel; Rust replay is the independent checker. Goal frames are at most 255 bytes, and this ASCII source subset remains in memory.

The elaborator imports the [shared row checker](../examples/program-source-check-core.sigmal), whose `consume` function takes resolved rows, a source window, its absolute starting offset and end bound, the type-size allowance, and a carried checking state. Its `Check` type lets a caller annotate that state. Call `finish` only after the resolver confirms EOF on the pinned unit; it turns the state into a proof package but cannot establish EOF itself. The [window fixture](../examples/program-source-check-window.sigmal) uses three calls: it checks `Nat`, then an identity function, then applies that function to a numeral read from a window starting above 2³². Run `sigmalc eval book/src/examples/program-source-check-window.sigmal --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal` with `id 24` on standard input. The result is a portable proof package matching `sourceCheck` on `Nat=.nat;id=\ (x : Nat) -> Nat = x;id 24` with `.nat` mapped to standard `Nat`; `id xx` as input returns malformed-row code `8`. The window and prior definitions still live in memory; this fixture does not carry state through a host round trip.

The [per-item checker](../examples/program-item-check.sigmal) carries selected checked bounds through host calls as byte frames. A definition call returns its key, slot, kind, expanded type and proof chunk. A final-expression call returns the proof head and tail; a separate empty-final mode returns the Unit ending. The host writes checked definition chunks in source order between those parts, retaining the bound metadata needed by later items. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-item-check-caller.c) checks an external `Nat` binding, an identity function, and either `id` or `id 24` in separate calls, including offsets beyond 2³². It also checks a first binding at offset zero followed by an empty final item, a reference to an older definition, output retry, short source windows, missing or misordered bounds, oversized frame lengths and malformed type bytes. The function, applied-numeral and empty-final packages match the complete source checker byte for byte; all four packages replay in the kernel.

Each call still receives a complete item's rows and source window. The host must supply every bound’s key, slot, kind and expanded type from the same pinned checked log, and confirm EOF before its final call. The frame is a test protocol, not a stable language ABI.

The [composed item step](../examples/program-item-step.sigmal) makes the next boundary narrower: `itemStep` scans and resolves one ASCII source window in Sigmal before calling `itemCheck` inside the same pure export. Its frame starts with tag `1` for a definition window, `0` for a final window after confirmed EOF, or `2` for a failed read. It then carries the earlier definition count, window cursor, external key, all earlier name and checked-bound entries, and the source window. Entries run newest first; the step checks their slot sequence, source-key order, and duplicate spellings. A successful definition returns the new cursor, its name and the checker’s checked-bound packet. A final call returns the cursor and proof head and tail. The [native caller](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/program-item-step-caller.c) assembles the separate packets and compares their proof bytes with the complete source checker for `N=.n;f=\ (x : N) -> N = x;f 24`. It checks an empty final, references to older names, incomplete windows, definite syntax errors, duplicate and missing entries, failed reads, output retry, and offsets above 2³². An open delimiter before confirmed EOF returns `253`; a top-level stray closer or bare semicolon returns syntax code `1`. Code `253` also covers invalid item boundaries and framing, so a host must not retry an unchanged window. A direct recursive definition reaches the resolver’s self marker, then returns unsupported code `2` from this simple item checker.

This composition does not prove that earlier entries came from the same pinned unit: the host must preserve that log and the external key, and it must tell the truth about EOF. Every previous entry and the current item still fit in one call. The scanner and parser retain their ASCII subset; full grammar, source-backed name lookup, dependent checking, and target lowering in Sigmal remain work for a self-hosted compiler.

The external key must denote standard `Nat` and stay the same across calls. The `U32` allowance limits records separately in each call; the complete-unit resolver spends one allowance across its unit. For the same source and allowance, the two routes can therefore disagree about exhaustion without disagreeing about a completed check.

## Updating a CRC-32 across buffers

Suppose a driver receives `1234` in one buffer and `56789` in the next. It can release each buffer after reading it. The only state it needs to keep is the 32-bit checksum. Start with zero and pass each result to the next call. An empty buffer leaves the checksum unchanged.

```sigmal
{{#include ../examples/crc32-update.sigmal}}
```

The [eight-byte version](#computing-crc-32-over-eight-bytes) complements the register once at the end. Here the caller needs a finished checksum after any number of bytes. The step complements its input to recover the register, processes eight bits and complements the result. This keeps the accumulator ready to return whenever the slice ends.

```sh
src=book/src/examples/crc32-update.sigmal
target/release/sigmalc wasm32 crcUpdate bytes/1 < "$src" > update.wasm
target/release/sigmalc x86_64 crcUpdate bytes/1 < "$src" > libupdate.so
```

The `1` counts the word after the pointer and length. Wasm takes three `i32` arguments and returns one `i32`. Here is a native caller.

```c
#include <stddef.h>
#include <stdint.h>

extern uint32_t crcUpdate(const uint8_t *, size_t, uint32_t);

int main(void) {
    const uint8_t a[] = "1234", b[] = "56789";
    uint32_t crc = crcUpdate(a, sizeof a - 1, 0);
    crc = crcUpdate(b, sizeof b - 1, crc);
    return crc != UINT32_C(0xcbf43926);
}
```

Save the caller as `caller.c` next to `libupdate.so`. On x86-64 Linux, `cc -std=c11 caller.c ./libupdate.so -o caller` builds the example. Run `./caller` from that directory. An exit code of zero means that the two chunks produced `0xcbf43926`.

In Rust, use `Export::new("crcUpdate", 1).link_byte_fold(&unit, target)` on the checked unit. In C, request `SIGMAL_BYTES_LINK` with `arity = 1`. The same arity applies to IR and object requests.

The [test driver](../examples/check-word.rs) compares both targets with an independent Rust calculation. It tries every split of each prefix of a twelve-byte buffer with four starting checksums. The [Wasm test](../examples/check-machine.wast) places the last byte at offset 65535, so a load past the end would trap. The [guest](#booting-a-rust-kernel-in-qemu) also calls the native function with an empty buffer between chunks.

### Checking the terminator in a borrowed slice

The [`cStringStatus` example](../examples/c-string-status.sigmal) checks a range of initialized bytes supplied by the caller. It reads the whole range once. The caller must keep the entire slice readable and stable through the call, including any bytes after the first zero.

```sigmal
{{#include ../examples/c-string-status.sigmal}}
```

The accumulator records what the fold has seen so far.

| Result | Meaning | Example bytes in hex |
| --- | --- | --- |
| `0` | No zero yet | Empty range or `41` |
| `1` | The only zero ends the range | `00` or `FF 00` |
| `2` | At least one byte follows a zero | `00 00` or `41 00 42` |

Only `1` accepts the entire range as one [encoded C string](#reading-a-terminated-c-string). This operation returns a status word. It neither copies the buffer nor grants access to it after the call. A binding that needs the first string and its suffix can use a [bounded scan](ffi.md#reading-a-c-string-from-a-bounded-buffer).

```sh
src=book/src/examples/c-string-status.sigmal
target/release/sigmalc wasm32 cStringStatus bytes < "$src" > status.wasm
target/release/sigmalc x86_64 cStringStatus bytes < "$src" > libstatus.so
```

The [Rust test](../examples/check-word.rs) uses `CStr::from_bytes_with_nul` to check each subrange of an eight-byte buffer. The [Wasm test](../examples/check-machine.wast) puts the same buffer at the end of memory. The empty range at offset 65536 must return zero without reading a byte.

### Passing words to a byte fold

`bytes/N` requests a function taking `Bytes` and then exactly `N` arguments of type `U32`, returning `M U32`. The pointer and length use two of the 64 ABI slots, leaving up to 62 words. Write `N` in unsigned decimal. Leading zeros are allowed. `bytes` and `bytes/0` mean the same thing. The compiler rejects a request above that limit before checking the source. Once the source checks, a mismatch between the requested and actual parameter types fails the export. The C API reports `SIGMAL_REQUEST_FAILED` in both cases.

The words can determine both the seed and the step. The generated function computes the seed before testing the length. The step can use any of the words on each iteration. In the [62-word example](../examples/fold-arguments.sigmal), the last word selects the operation and supplies a multiplier. The intervening 60 words go unused but retain their argument positions. With first word `42` and last word `2`, the seed is `40` and each step doubles the accumulator and adds a byte. The bytes `00 80 FF` give `80`, `288` and finally `831`.

### Choosing a fold before reading the slice

A packet reader can select its checksum from a header before it reads the payload. In [this example](../examples/byte-digest.sigmal), a zero factor requests the XOR of the bytes, starting at zero. Any other factor starts with the caller’s seed. For each byte, multiply the accumulator by the factor and add the byte, wrapping at 32 bits.

```sigmal
{{#include ../examples/byte-digest.sigmal}}
```

For the three bytes `80 FF 01` in hexadecimal and a seed of `42`, the following calls exercise both branches.

| Factor | Calculation | Result | Result on empty input |
| ---: | --- | ---: | ---: |
| 0 | XOR the three bytes | 126 | 0 |
| 1 | Add the three bytes to 42 | 426 | 42 |
| 256 | Shift in one byte at a time | `0x2a80_ff01` | 42 |

```sh
src=book/src/examples/byte-digest.sigmal
target/release/sigmalc wasm32 byteDigest bytes/2 < "$src" > digest.wasm
target/release/sigmalc x86_64 byteDigest bytes/2 < "$src" > libdigest.so
```

The two words after the pointer and length are `factor` and `seed`. In Rust, use `Export::new("byteDigest", 2)`. In C, use `SIGMAL_BYTES_LINK` with `arity = 2`.

The compiler branches before entering a loop. A selected function can take the slice after the match, and a selected record can carry the slice in a field. On every path the compiler must trace the read back to the original borrow. Nested choices can duplicate loops, so the compiler charges the generated code against the remaining work budget. To [run a second operation after a fold](#folding-a-range-before-and-after-a-store), use an operation record.

The [Rust caller](../examples/check-word.rs) tests 192 combinations of input, factor and seed on native code before and after LLVM optimization. It sends the same cases to the [Wasm test](../examples/check-machine.wast). Every nonempty slice ends at the last byte of the page. Empty slices use a null pointer on x86-64 and offset `65536` in Wasm.

## Choosing a function while reading bytes

This [fold](../examples/first-nonzero.sigmal) returns the first nonzero byte as a word. It returns zero if the input is empty or all its bytes are zero.

```sigmal
{{#include ../examples/first-nonzero.sigmal}}
```

When the accumulator is zero, the step picks `widen`. Otherwise it picks a function that ignores the next byte and returns the accumulator. For input `00 80 FF`, the successive results are `0`, `128` and `128`. This is a full fold. It does not promise to stop reading at the first nonzero byte.

Run `target/release/sigmalc wasm32-ir first bytes < book/src/examples/first-nonzero.sigmal` to see how the compiler handles the choice. It applies both functions to the same byte and selects between two words. The output needs no function pointer. The same technique works for projecting a field from a selected record or matching on a selected constructor. The [two-byte codec](option-wire.md#running-the-reference-compiler) uses both.

This transformation runs during code generation. It leaves kernel conversion and the checked proof unchanged. The compiler can evaluate both alternatives because the supported operations are pure and defined on all their inputs. The byte load remains inside the loop.

## Choosing a value and its reader together

The [packet example](../examples/read-packet.sigmal) chooses a type, an item of that type and a function that can read the item. The expression `p.read p.item` checks because both fields refer to `p.A`. A byte reader in the word branch would fail during checking.

```sigmal
{{#include ../examples/read-packet.sigmal}}
```

```sh
target/release/sigmalc ir readPacket 1 < book/src/examples/read-packet.sigmal
```

For inputs below 512, the reader widens the low byte. The low byte of 298 is 42. Starting at 512, the reader adds one to the full word, wrapping to zero at 4294967295. The generated function compares the input with 512 and selects between two `U32` results. It needs no runtime representation of `p.A`.

The emitter follows the choice of reader into each branch. Within that branch it can use the same decision for the item, even if a later application exposes a second match on a definitionally equal condition. If the condition itself reads a selected value, the emitter resolves that choice first.

The emitter tracks which decisions each result used. Both readers can reuse a computation that depends only on `x`. A result that assumes `p.A` is `U8` stays in the byte branch. Only the supported scalar operations can reach the output. Nested choices can still exhaust the request’s step or node budget.

When a comparison chooses between two record literals, the emitter can select a scalar field directly. For example, if `x` is zero, keep it. Otherwise add one with wrapping arithmetic.

```sigmal
&{ U32; eqWord; wrapAdd; } = .machine;
\ (x : U32) -> U32 = {
    p : &{ v : U32; } = ^ eqWord x 0 {
        True => &{ v = x; };
        False => &{ v = wrapAdd x 1; };
    };
    p.v
}
```

Both the comparison and the selected field use `x`. The [projection test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/choices.rs) repeats this update 128 times. It emits one addition and one selection per update. An input of 1 gives 129. An input of `0xffff_ffff` wraps to zero on the first update and stays there.

The emitter can reuse values computed for the test when both fields use only those values, scalar inputs, literals, word operations and byte conversions. A match inside the test or a further decision in either field can require the original branch assumption. In that case the emitter keeps the decisions separate. Projections through several records and choices inside an existing branch can still reach the compiler’s resource limits.

The [indexed packet reader](../examples/indexed-packet.sigmal) makes the same choice by inspecting the length stored in an [`Entry`](#checking-several-indices-together). The length depends on the runtime input. The checker has to preserve it when expanding the `More` binding inside `storedLength`.

```sigmal
{{#include ../examples/indexed-packet.sigmal}}
```

```sh
target/release/sigmalc ir readPacket 1 \
    --unit vector=book/src/examples/vector-family.sigmal \
    --unit entries=book/src/examples/indexed-entry.sigmal \
    < book/src/examples/indexed-packet.sigmal
```

Both sources produce the same LLVM IR. The host and guest compare the linked Wasm and ELF bytes for the two implementations.

## Running the compiler inside bare WebAssembly

The same Rust library can run on a 32-bit host. This test builds the native CLI and a `no_std` Wasm module. The module has no host imports. It uses the [small kernel’s allocator](#booting-the-compiler-without-a-c-runtime) with an 8 MiB heap. The module can use at most 16 MiB of linear memory.

Install the Rust target `wasm32-unknown-unknown` and WABT with `wasm-validate`, `wasm-objdump` and `wasm-interp -r`. Run this test from the repository root.

```sh
sh compiler/check-wasm-host.sh
```

The script embeds the source and the CLI’s results in the module. The guest checks the [wide offset](#checking-a-wide-offset-by-recursion) and compares the entire proof package with the native one. A fresh checker rejects a claim that adds one to the expected offset, then accepts the original claim. The guest also produces and replays proofs for a [page advance](#advancing-one-page-from-any-starting-offset), the [low byte of −1](#checking-the-low-byte-of-1), a [257-bit position](#replaying-a-257-bit-position), [both index checks](#checking-the-last-element-and-the-end-of-a-range), [their general proofs](#checking-a-position-before-lookup), the [page checker](#exporting-a-page-checker), an [encoded label](#checking-an-encoded-label) and the [encoder itself](#checking-an-encoder-for-every-c-string). Each package must match the CLI’s output byte for byte even though the two compilers use different pointer widths.

The guest also compares the [conversion library](#importing-a-conversion) for `.machine.fromBits64` with the native library byte for byte. It then imports the native library and converts `0xfff8000000000042` and `0x7ff0000000000001` to `Float64`. Both the quiet and signaling NaN must retain every bit. The reader rejects the same library at a signature that returns `Float32`.

The guest [imports the identity proof](#using-a-proof-that-imports-a-library), calls the resulting function at `40` and gets `42`. A new request to the same compiler omits the library. It must report `InputMissing`.

The guest compiles the [checksum](../examples/checksum.sigmal) twice. The slice length is `i32` for Wasm32 and `i64` for x86-64, even though the guest’s own pointers are 32 bits. For each target, the guest and the CLI must emit identical LLVM IR. The guest also checks the IR for the [byte writer](#calling-a-writer-that-returns-void). Its linked functions and callback are needed only when the target runs the writer. The compiler can generate the calls without importing any of them into its own Wasm instance.

Finally, the guest calls the offset function with a base of 39 and an index of 1. The script calls `verify` twice in the same instance to exercise the allocator across calls. Look for two lines of `verify() => i32:42`.

This test stops at LLVM IR. The [larger QEMU kernel](#booting-a-rust-kernel-in-qemu) also runs LLVM and LLD.

## Booting the compiler without a C runtime

The [small Rust kernel](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/minimal.rs) boots on one x86-64 CPU with 16 MiB of RAM. It embeds Sigmal’s checker and LLVM IR generator. It can run the examples in the image or [compile a source unit supplied at boot](#supplying-source-at-boot). It runs without an operating system, disk or network. Any system call fails the test.

Use a recent stable Rust toolchain with the `x86_64-unknown-none` target, `qemu-system-x86_64`, `readelf` and `timeout`. Run this command from the repository root.

```sh
sh compiler/check-minimal.sh
```

The guest checks the [header and payload function](#when-the-second-length-depends-on-the-first-vector), exports its proof and replays it in a fresh compiler. It also evaluates the [byte-reversal fixture](../examples/program-reverse.sigmal) on three bytes. It prints the LLVM IR for a function of two unknown words. Look for `add i32`. The guest then evaluates the Sigmal call on `17` and `25` and sends the result `42` to QEMU. The script checks the log and the expected QEMU exit status of `85`.

The image and log are in `target/minimal/x86_64-unknown-none/release/` by default. The kernel uses the same assembly startup as the [LLVM and LLD test](#booting-a-rust-kernel-in-qemu). Its Rust code uses `core`, `alloc` and an 8 MiB arena. The allocator reuses free blocks of the requested size. When fresh space runs out, it can split a larger free block. This lets the checker reuse memory from the parser’s token buffer. The arena resets when the last allocation is released. The allocator assumes one CPU with interrupts disabled.

The script also checks [word operations](checked-interfaces.md#referring-to-a-word-operation) across boots. One guest exports `addTwo` and another reads the library and reproduces the original IR. A separate package supplies `wrapMul64` and two copies of `0xffffffffffffffff`. Writing out the application forces the guest to check the multiplication. The result must match the package for the `U64` literal `1` byte for byte.

To repeat just that boot, run the saved image with QEMU’s debug console connected to your terminal. The debug exit device encodes the guest’s result as twice the value plus one.

```sh
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot \
    -kernel target/minimal/x86_64-unknown-none/release/sigmal-kernel \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio || status=$?
test "$status" -eq 85
```

The script also checks the signatures of the [Boolean exports](#passing-a-boolean-or-checking-a-word). It boots the same image again with a [function that adds one twice](../examples/inspected-field.sigmal). It then checks that a [direct call](#using-a-later-argument-to-select-a-branch) and [separate partial applications](#selecting-a-branch-after-partial-application) produce identical IR. The guest accepts a [1 MiB entry or dependency](#supplying-source-at-boot). With one extra byte or an unbound name, it returns a diagnostic and no IR.

The hosted lexer accepts up to 65,536 tokens per unit, excluding the end marker. The boot test checks 256 bindings with 128 tokens each. The 8 MiB guest cannot allocate the token buffer after appending `7` at the new byte. A second input has 32,768 names of 30 bytes each. It reaches the parser, which rejects the deeply nested application.

The kernel checks 8,192 bindings of the form `_ = "abcdefghijklmnopqrstuvwxyzABCD";` twice in one boot. Each check uses all 32,768 tokens. Replacing the last initializer with `missing` produces the same unbound-name diagnostic as on the host.

Memory use depends on how the source is written. Both the host and the small kernel accept a 1 MiB unit containing one discarded text literal. Spread the same source budget across 8,192 bindings with 120 spaces per string and the host still accepts it. In the 8 MiB arena, the parser reports `cannot allocate block bindings` at the binding that needs a larger buffer.

A short proof input can also require more memory than the guest has. The boot test supplies a CBOR array of 500,000 zeros. The input takes 500,005 bytes, but each decoded item occupies a separate slot. When the decoder cannot grow the array, it reports `cannot allocate CBOR array` and returns no proof. Other allocations can still exhaust the heap and abort the guest.

## Calling the compiler from C in UEFI

An EFI application can use Sigmal’s checker before it hands control to a kernel. Build the C archive for the firmware target and define `SIGMAL_FREESTANDING` before including `sigmal.h`. The application supplies `sigmal_alloc`, `sigmal_free` and a nonreturning `sigmal_abort`. The library uses Rust’s `core` and `alloc` and needs no Rust startup code.

```sh
cargo build --locked --offline --release --target x86_64-unknown-uefi -p sigmal-c-api
```

The [C test application](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/firmware.c) links `target/x86_64-unknown-uefi/release/libsigmal_c_api.a` into its own image. It makes four calls from the firmware entry point.

1. `sigmal_compile` checks `Eq.Refl (Nat.S 41)` and delivers a proof. The receiver copies the bytes before returning.
2. `sigmal_replay` accepts the proof at `Eq 42 42`.
3. `sigmal_replay` rejects the same bytes at `Eq 42 43` and reports a diagnostic.
4. `sigmal_compile` turns `.machine.wrapAdd 2` into LLVM IR for `plusTwo`. The receiver writes the IR to QEMU’s debug port.

The application reuses a 4 MiB arena. It checks the count of outstanding allocations after each call and resets the arena only when the count reaches zero. The proof copy lives outside the arena.

To run the test, install the Rust target `x86_64-unknown-uefi`, a Clang with x86-64 COFF support, `llvm-config`, `llvm-ar`, `llvm-readobj`, `llvm-as`, `qemu-system-x86_64` and `timeout`. Set `OVMF_CODE` and `OVMF_VARS` to [matching firmware images](operating-systems.md#replaying-the-parent-and-child-in-qemu) that allow an unsigned application. Use `CLANG`, `LLVM_CONFIG` or `RUST_LLD` to select the tools.

```sh
sh compiler/check-firmware.sh
```

The script uses Rust’s bundled linker to build the test application without a platform SDK. It checks the archive for Rust’s standard library and the EFI image for imports. QEMU boots the application from a temporary volume. All compiler inputs and outputs stay in memory. Look for `Firmware accepted Eq 42 42 and rejected Eq 42 43` followed by the IR for `plusTwo`. The host runs `llvm-as` on the received function.

This example embeds the compiler front end. For in-memory LLVM code generation and linking after leaving firmware services, use the [larger compiler kernel](#booting-the-compiler-through-uefi).

## Booting the compiler through UEFI

QEMU can start either compiler kernel directly with PVH or let OVMF start it through UEFI. Both paths use the same ELF image. The [Rust loader](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/loader.rs) takes over from firmware before the compiler runs. To build an application that returns to firmware instead, see [Building an x86-64 UEFI application](#building-an-x86-64-uefi-application).

Build the [small kernel](#booting-the-compiler-without-a-c-runtime) first. Install Rust’s `x86_64-unknown-uefi` target. Set `R_EFI_DIR` to the unpacked `r-efi` 5.3.0 crate and `OVMF_CODE` and `OVMF_VARS` to [matching firmware images](operating-systems.md#replaying-the-parent-and-child-in-qemu). The firmware policy must allow the unsigned test image.

```sh
sh compiler/check-loader.sh
printf '.machine.wrapAdd 7\n' | SIGMAL_GUEST_BOOT=ovmf sh compiler/run-guest.sh ir
```

The first command tests recovery from a stale memory map. Look for `Refreshing the UEFI memory map`, `Left UEFI boot services`, `Vector proof replayed` and `Payload sum is 42`. The script compares the [identity proof](#checking-a-proof-across-boots) from both boot paths byte for byte and replays it under OVMF. It also boots with a new function and checks that an unbound name in a separate request produces a diagnostic and no IR. The second command prints the IR for adding seven.

To run LLVM and LLD after the handoff, pass the image from [the larger kernel build](#booting-a-rust-kernel-in-qemu).

```sh
sh compiler/check-loader.sh target/x86_64-unknown-none/release/sigmal-kernel
```

With the Wasm backend, the guest compiles [a function that adds two](../examples/add-two.sigmal). The host runs it with WABT’s `wasm-interp` and checks that `apply(40)` returns 42. With the x86-64 backend, the compiler guest builds the [greeting](#running-one-program-on-linux-and-qemu). A fresh VM boots the generated executable, prints `OK` and returns 42.

For the [EFI backend build](#loading-the-guests-output-in-firmware), use the image named `sigmal-kernel-uefi`. You can run `SIGMAL_GUEST_BOOT=ovmf sh compiler/check-uefi.sh` to start the compiler through firmware and run its EFI output under a second instance of OVMF.

### What the loader hands to the kernel

The host embeds the trusted ELF in a Rust EFI application. OVMF loads it from a temporary boot volume. The loader reads a [Sigmal ELF note](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/handoff.S) that identifies the 64-bit entry point, page tables and memory budget. The firmware may already own pages at the kernel’s link addresses. The loader requests a contiguous block, aligns it to 2 MiB and copies the loadable segments into it.

The loader calls [`GetMemoryMap` and `ExitBootServices`](https://uefi.org/specs/UEFI/2.11/07_Services_Boot_Services.html). If firmware rejects the key, the loader refreshes the map in the same buffer and tries once more. After success it disables interrupts and switches to the kernel’s page tables. The block starts at virtual address zero. The kernel switches to its own stack, drops the temporary loader mappings and joins the direct boot path. It reads requests through QEMU’s `fw_cfg` device and needs no filesystem or further firmware calls.

These tests use one x86-64 CPU, four-level paging and a 384 MiB VM to hold OVMF, the embedded image and the kernel allocation. The small kernel still gets 16 MiB. The larger kernel gets the amount specified at build time. Tested sizes include 96 and 128 MiB. The loader needs a single free block plus space for alignment. Use direct boot to test the minimum VM size.

## Supplying source at boot

After `sh compiler/check-minimal.sh`, try a function of your own. By default the guest exports `apply`, with one `U32` argument and a `U32` result. This example adds seven with wraparound.

```sh
printf '.machine.wrapAdd 7\n' | sh compiler/run-guest.sh ir
```

Look for `define i32 @apply(i32 %arg0)` and `add i32 7, %arg0`. Change the number and run the command again. The kernel image stays the same.

To choose the export name and number of `U32` arguments, put them after the format. For example, `sh compiler/run-guest.sh ir answer 0 < book/src/examples/answer.sigmal` emits a function with no arguments. The kernels and `sigmalc` share the same [export options and restrictions](#what-the-prototype-accepts). If you supply a kernel image path, put it after the format and any export name and signature, before the options.

By default, `ir`, `x86_64-ir` and `wasm32-ir` boot the small kernel in 16 MiB. To inspect IR with a larger kernel, give its image path and set `SIGMAL_GUEST_RAM_MIB` to the size used at build time. For example, after building the default 128 MiB image, run the following command.

```sh
image=target/x86_64-unknown-none/release/sigmal-kernel
SIGMAL_GUEST_RAM_MIB=128 sh compiler/run-guest.sh wasm32-ir crcUpdate bytes/1 "$image" \
    < book/src/examples/crc32-update.sigmal
```

To get a linked binary, first build the [kernel with LLVM and LLD](#booting-a-rust-kernel-in-qemu) with `sh compiler/check-guest.sh`. If you selected a target or RAM size, keep the same `SIGMAL_GUEST_TARGET` and `SIGMAL_GUEST_RAM_MIB` settings when you run it. With both targets enabled, try the [record example](../examples/inspected-field.sigmal).

```sh
src=book/src/examples/inspected-field.sigmal
sh compiler/run-guest.sh wasm32 < "$src" > apply.wasm
wasm-interp apply.wasm -r apply -a i32:40
sh compiler/run-guest.sh x86_64 < "$src" > libapply.so
```

The Wasm call returns `42`. The ELF shared library exports the same function with the C signature `uint32_t apply(uint32_t)`. The test script compares both images byte for byte with the static CLI’s output and calls the function on each target.

The [host script](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/run-guest.sh) reads standard input and supplies the bytes through [QEMU’s firmware configuration device](https://www.qemu.org/docs/master/specs/fw_cfg.html#externally-provided-items). The [guest](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/input.rs) reads the unit into memory and sends the result over a separate output port. Only the host uses temporary files. A failed compile writes a diagnostic to standard error and leaves standard output empty.

Use small, trusted examples. Each boot accepts one entry and optional [compile units](#supplying-compile-units-at-boot). The 1 MiB source limit applies separately to the entry and each requested dependency. The export settings must fit in 4,096 bytes. A short program can still exhaust the guest’s memory. The guest returns the generated bytes to the host. Inside the kernel, the only generated functions that run are the trusted examples from the built-in tests.

To test the limit in the small kernel, put 1,048,550 spaces inside a [byte string](#reading-a-byte-string-as-a-vector). The rest of the expression takes 26 bytes. The closing quote is the last byte of the 1 MiB entry. Compare the package for its computed length with the package for the expected number.

```sh
printf '.std.core.bytes.length b"%1048550s"' '' | sh compiler/run-guest.sh prove > length.cbor
printf '1048550' | sh compiler/run-guest.sh prove | cmp - length.cbor
```

### Checking a proof across boots

After building the [small kernel](#booting-the-compiler-without-a-c-runtime), run these commands from the repository root. Each invocation starts a fresh guest.

```sh
examples=book/src/examples
sh compiler/run-guest.sh check < "$examples/closed-identity.sigmal"
sh compiler/run-guest.sh prove < "$examples/closed-identity.sigmal" |
    sh compiler/run-guest.sh replay "$examples/identity-claim.sigmal"
```

`check` verifies the source. `prove` checks it and writes a binary proof package. The last guest receives that package on standard input and a [claim](../examples/identity-claim.sigmal) chosen by the caller. It has no access to the producer’s source or memory. Both `check` and `replay` finish silently on success. Try changing the last `Unary.Zero` in a copy of the claim to `(Unary.Next Unary.Zero)`. The same evidence then fails the final comparison.

Three fresh boots can [publish a definition](#publishing-a-definition-by-digest), check a reference to it and compile a client. Only the first guest reads `twice.sigmal`. The others read the checked definition from the library. Look for two additions in the final guest’s output.

```sh
src=book/src/examples
sh compiler/run-guest.sh prove-library < "$src/twice.sigmal" > twice.lib.cbor
sh compiler/run-guest.sh proof-reference "$src/twice-claim.sigmal" < twice.lib.cbor > twice.ref.cbor
digest=2dab2175bff1a4bac440acd006391760a839366394d82ef52455e474f54f87b5
sh compiler/run-guest.sh ir addTwo 1 --unit "twice=$src/twice-claim.sigmal" \
    --evidence twice=twice.ref.cbor --package "$digest=twice.lib.cbor" \
    < "$src/twice-client.sigmal"
```

The boot reader loads all `--evidence` and `--interface` buffers up front. It reads source units and [imports by digest](#using-a-proof-that-imports-a-library) on demand. The [larger kernel](#booting-a-rust-kernel-in-qemu) can also link the client. Its test calls the Wasm export and boots the x86-64 executable in a fresh guest. Both return `42` for input `40`.

Both kernels repeat the [induction test](#checking-a-proof-by-induction) across boots. The consumer has to recover the same standard `Nat` from its own profile. The test also checks that the structural copy fails.

```sh
sh compiler/run-guest.sh prove < book/src/examples/zero-left.sigmal |
    sh compiler/run-guest.sh replay book/src/examples/zero-left-claim.sigmal
```

Both kernels also replay the [wide offset calculation](#checking-a-wide-offset-by-recursion). The producer reads the requested record type from `.claim`. The consumer gets the same type directly. Increasing the requested offset by one makes replay fail. The [page advance test](#advancing-one-page-from-any-starting-offset) checks the result for every starting offset in a single proof.

The [saturating countdown](#resuming-after-a-nested-decision) exercises the 16 MiB guest’s memory limit. The compiler stores terms and their free variables in blocks of 256 entries. When one block fills, it allocates another and keeps the existing term numbers. This avoids copying the whole table to a larger allocation while the old table is still live. The producer can check the countdown, encode its proof and recheck the bytes within the same 8 MiB heap.

```sh
examples=book/src/examples
set -- --unit "countdown=$examples/saturating-countdown.sigmal" \
    --unit "counts=$examples/countdown-proof.sigmal"
sh compiler/run-guest.sh prove "$@" < "$examples/saturating-countdown-proof.sigmal" |
    sh compiler/run-guest.sh replay "$examples/saturating-countdown-claim.sigmal" "$@"
```

The guest also checks the [proof that copying preserves every element](#proving-that-the-copy-preserves-every-element). A caller can bind `.copy` to a different function with the same type. If it drops the tail, the original proof fails because the claim now refers to that different function.

Both kernels can also exchange the [data logger’s proofs](#calling-c-with-different-scalar-types) across boots. Each guest gets its own copy of the implementation. The verifier needs no access to the proof source.

```sh
examples=book/src/examples
logger=$examples/log-sample.sigmal
sh compiler/run-guest.sh prove --unit "logSample=$logger" < "$examples/log-sample-proof.sigmal" |
    sh compiler/run-guest.sh replay "$examples/log-sample-claim.sigmal" --unit "logSample=$logger"
```

The [foreign call example](compilation.md#checking-the-call-and-the-selected-revision) lets the verifier choose the executable. The producer proves the trace for any combining function and any 32-bit reply. Only the second guest reads `.answer`, which selects wrapping addition.

```sh
examples=book/src/examples
printf 'n : .api.U32 = 100; n' > bias.sigmal
set -- --unit "api=$examples/revision-api.sigmal" --unit "entry=$examples/revision-entry.sigmal" \
    --unit "trace=$examples/revision-trace.sigmal" --unit bias=bias.sigmal
sh compiler/run-guest.sh prove "$@" < "$examples/revision-proof.sigmal" > trace.cbor
sh compiler/run-guest.sh replay "$examples/revision-claim.sigmal" "$@" \
    --unit "answer=$examples/revision-answer.sigmal" < trace.cbor
```

Change 100 to 200 in `bias.sigmal` and repeat just the replay command. The proof still describes the original bias. The producer can leave `combine` as a parameter because ordinary function application has a proof term. If `combine` is `wrapAdd`, [version 3](#importing-a-function-that-adds-two) can also carry the specialized function.

A separate test exports a reflexivity proof for the binary64 NaN with bits `7FF8000000000042`. Replay accepts the same bits and rejects a request ending in `0043`.

The [client proof](../examples/identity-client.cbor) also needs a library. This example asks for the claim by its source name and the proof library by its digest.

```sh
examples=book/src/examples
digest=1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
printf '.claim' > request.sigmal
sh compiler/run-guest.sh replay request.sigmal \
    --unit "claim=$examples/identity-claim.sigmal" \
    --package "$digest=$examples/identity-library.cbor" \
    < "$examples/identity-client.cbor"
```

The host supplies the files at boot. The guest reads the keys of `--unit` and `--package` inputs first and requests their contents only when needed. To compile the [source client](#using-a-proof-that-imports-a-library) in the guest, replace `target/release/sigmalc` in that example with `sh compiler/run-guest.sh`. A `--unit` binding cannot satisfy a proof import, even if you use the digest as the unit name. The [two readers](#resolving-the-claim-and-its-proof) share a byte budget.

The claim and each proof package have separate 1 MiB limits. The guest still needs room to decode the package and check its terms. The [boot test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/check-proofs.sh) checks a package larger than 4,096 bytes. It also supplies an oversized dependency that a closed proof never reads.

These commands default to the small kernel. To use the [larger kernel](#booting-a-rust-kernel-in-qemu), supply its image path after `check`, `prove` or `replay EXPECTED.sigmal` and set `SIGMAL_GUEST_RAM_MIB` to the size used when building it. For example, check the [label claim](#checking-an-encoded-label) with the default LLVM build.

```sh
image=target/x86_64-unknown-none/release/sigmal-kernel
SIGMAL_GUEST_RAM_MIB=128 sh compiler/run-guest.sh check "$image" < book/src/examples/label-claim.sigmal
```

On a direct boot, supplying the image path alone leaves QEMU at 16 MiB. If QEMU exits with status 0 and the kernel produced neither a reply nor a log, the runner reports how much memory it requested.

### Choosing an export at boot

The small kernel can emit IR for a [signed conversion](#converting-between-integer-types), a [reader with a callback](#reading-a-word-in-either-byte-order) or a [byte fold with a starting value](#passing-words-to-a-byte-fold). The shell needs quotes around a scalar signature because it treats `>` as redirection.

```sh
sh compiler/run-guest.sh ir checkedByte 'I64->U16' < book/src/examples/checked-byte.sigmal
sh compiler/run-guest.sh ir logSample 'U32,I8,U16->I16' --call 'readSample=I8,U16->Float64' \
    --call 'lastSample=I8->Float64' --callback 'record=U16,Float64->I16' \
    < book/src/examples/log-sample.sigmal
sh compiler/run-guest.sh ir readWord 4 --load-u8 load --callback-u32 fail/1 \
    < book/src/examples/read-word.sigmal
sh compiler/run-guest.sh wasm32-ir crcUpdate bytes/1 < book/src/examples/crc32-update.sigmal
```

`checkedByte` returns a byte or a range error encoded in a 16-bit word. For `readWord`, the load adds a base pointer and the callback adds a function pointer and a state pointer. The four word arguments follow those pointers. Keep the options in the order the caller expects.

`crcUpdate` takes a data pointer, a length and one extra word for the previous CRC. Change `wasm32-ir` to `x86_64-ir` and the length changes from `i32` to `i64`. To link either version with the larger kernel, drop the `-ir` suffix and redirect the output to a file. Use [`--max-link-bytes N`](#limiting-the-linked-image) to cap a linked image. The test accepts the exact size and checks that a limit one byte lower produces no output.

One boot can also compile [several fields](#exporting-several-functions-together) of the entry record. The small kernel can return their IR.

```sh
sh compiler/run-guest.sh ir --export add=2 --export 'echo=I8->I8' \
    < book/src/examples/arithmetic-exports.sigmal
sh compiler/run-guest.sh ir --export peek=1 --load-u8 access --call-u32 report/1 \
    --export 'poke=U32,U8->U32' --call 'report=U32->U32' --store-u8 access \
    < book/src/examples/byte-access.sigmal
```

In the second example, `peek` and `poke` [share a linked function](#sharing-a-linked-function). Look for one declaration of `report` and two calls in the IR.

With the larger kernel, use `wasm32` or `x86_64` to link the selected functions in one image. If you supply a kernel path, put it after the first `--export NAME=SPEC` pair. The [proof commands](#checking-a-proof-across-boots) take no export bindings or object files.

### Supplying compile units at boot

Both kernels accept the CLI’s `--unit KEY=PATH` option. Pass the entry on standard input. The [counted addition example](#computing-a-bound-before-code-generation) reads `.naturals` and `.gcd`. The implementation of `.gcd` also reads `.naturals`.

```sh
examples=book/src/examples
sh compiler/run-guest.sh ir \
    --unit "naturals=$examples/naturals.sigmal" \
    --unit "gcd=$examples/bounded-euclid.sigmal" \
    < "$examples/counted-add.sigmal"
```

The checker computes `.gcd 6 4` and the generated function adds one twice. Leave out the `gcd` binding and the guest reports a missing compile unit. With the larger kernel you can replace `ir` with `wasm32` or `x86_64` and redirect the binary output as above.

The host reads each path before boot. It gives QEMU a numbered item containing the UTF-8 key, a zero byte and the source. Paths stay on the host. Each `--unit`, `--evidence`, `--package` or `--object` takes one entry in the firmware directory. The launcher uses QEMU’s `fw_cfg_io.x-file-slots` property to reserve those entries. Check for it with `qemu-system-x86_64 -device fw_cfg_io,help`. Keys can contain commas or non-ASCII characters. Each key must occupy 1 to 4,096 bytes. The launcher splits the argument at the first `=`. Duplicate keys and the built-in names `std` and `machine` are errors.

The boot test supplies 21 claims and 21 proof packages. It takes the low byte of 384, reads the byte as −128 and sign-extends it to 32 bits. The resulting bit pattern is `0xffffff80`. Replacing just the last package with another copy of the `lowByte` package must fail because its type differs from the signature of `widenI8`.

The [guest](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/input.rs) indexes the keys, then uses [`Compiler::check_with`](#reading-source-on-demand) to supply source on demand. The key doubles as the logical unit ID. The compiler checks `.naturals` once and reuses the result. An unused unit can contain invalid or oversized source. If a dependency leads back to a unit still being checked, the diagnostic shows the cycle in terms of these IDs.

The guest checks a dependency’s size before fetching its source, then supplies up to 4,096 bytes at a time. The compiler joins the chunks before decoding UTF-8. A name such as `七` can start in the last byte of one chunk and end in the next.

After parsing a dependency, the checker releases its source buffer before following its imports. The [small kernel test](#booting-the-compiler-without-a-c-runtime) follows a chain of 16 units in an 8 MiB arena. Each of the first 15 sources occupies 1 MiB, mostly spaces. The last source leaves 48 bytes for the 16 three-byte IDs. Together they fill the 16 MiB resolver budget. One more byte in the last source causes a limit error even though that source still fits the per-unit limit.

The parsed expressions stay live while the checker follows imports. The next test puts a byte string close to 1 MiB in each of the first 15 units, then repeats the check with a long decimal numeral in its place. Both chains fit the input budget and [exhaust the arena](implementation-gaps.md#b5-embedding-in-a-freestanding-host). The small guest identifies the failing unit and returns no artifact. The [128 MiB musl guest](#booting-with-musl) checked both chains successfully. To run `check` on that guest, supply [its image path and RAM size](#checking-a-proof-across-boots).

For a quoted token, the lexer reports `cannot allocate quoted token` and marks the bytes from the opening prefix through the last character read. It stops there, so a later invalid escape can go undetected. For a bare name or numeral, the lexer already knows the whole token’s extent when it reports `cannot allocate token spelling`. Both diagnostics mean the check is incomplete.

For a larger input, supply the [integer conversion library](../examples/integer-conversions.sigmal) as a compile unit. The block below gives it the same `distance` function that the compiler supplies when checking the standard library. The caller uses `.convert` to select the boot input.

```sh
ex=book/src/examples
{
    echo 'core = .std.core; distance = { &{ Nat; Bool; } = core;'
    cat compiler/src/check/cases/coverage.sigmal
    echo '}.distance;'
    cat "$ex/integer-conversions.sigmal"
} > convert.sigmal
sed 's/\.std\.low\.convert/.convert/' "$ex/checked-byte.sigmal" > checked-byte.sigmal
sh compiler/run-guest.sh ir checkedByte 'I64->U16' --unit convert=convert.sigmal \
    < checked-byte.sigmal > supplied.ll
sh compiler/run-guest.sh ir checkedByte 'I64->U16' < "$ex/checked-byte.sigmal" > standard.ll
cmp supplied.ll standard.ll
```

The two functions [preserve every byte and return a distinct code for each range error](#converting-between-integer-types). The kernel with LLVM and LLD also compares the linked Wasm modules and ELF libraries byte for byte.

### Linking objects across boots

With [LLVM and LLD in the kernel](#booting-a-rust-kernel-in-qemu), you can build the [external call example](#linking-a-separately-compiled-function) in two boots. The first emits a relocatable object that defines `other()`. The second compiles a caller, then links the two objects into a Wasm module.

```sh
sh compiler/run-guest.sh wasm32-object other 0 \
    < book/src/examples/answer.sigmal > other.o
sh compiler/run-guest.sh wasm32 answer 0 --import-u32 other --object provider=other.o \
    < book/src/examples/return-word.sigmal > answer.wasm
wasm-interp answer.wasm -r answer
```

The call returns `42`. For an ELF shared library use `x86_64-object` and `x86_64` in the two commands. Rebuild the provider for that target. You can also inspect the call with the small kernel by running `sh compiler/run-guest.sh ir answer 0 --import-u32 other < book/src/examples/return-word.sigmal`.

Use only link inputs from trusted toolchains. LLVM and LLD parse them in the guest. The host stages the files before boot. After LLVM emits the entry object, the [link request](#reading-objects-on-demand) reads each supplemental input in chunks of at most 4,096 bytes before calling LLD. An archive can span several chunks. Pass `--object KEY=PATH` once per occurrence, in link order. Two occurrences with the same key can supply different inputs. A single function or [several fields](#sharing-a-linked-function) can use the same input list. A standalone byte fold or a Wasm record that includes a byte fold takes no extra inputs in a library build. A [static executable](#linking-a-static-executable) with several exports or a byte fold needs a caller-supplied startup object. For `run 0`, you can instead [select a built-in adapter](#running-one-program-on-linux-and-qemu).

### Relinking a saved entry

Use `--link-objects` when you already have the entry object. The CLI and the kernel skip source checking and object emission. Supply the names of the functions to export, then the entry object and any supplemental inputs in link order. The entry object must define all the named functions. For example, `--link-objects add,answer` selects two exports from the same entry. A definition of `answer` in a later input cannot satisfy that request.

The [revision example](compilation.md#one-snapshot-from-resolution-through-linking) calls `other()` once and adds a bias of 100. Compile the caller once and change the implementation of `other` between links.

```sh
cli=target/release/sigmalc
ex=book/src/examples
printf 'n : .api.U32 = 100; n' > bias.sigmal
"$cli" wasm32-object answer 0 --call-u32 other/0 \
    --unit "api=$ex/revision-api.sigmal" --unit "entry=$ex/revision-entry.sigmal" \
    --unit bias=bias.sigmal < "$ex/revision-answer.sigmal" > entry.o
for n in 7 9; do
    printf 'v : .machine.U32 = %s; v' "$n" | "$cli" wasm32-object other 0 > member.o
    "$cli" wasm32 --link-objects answer --object entry=entry.o \
        --object member=member.o > answer.wasm
    wasm-interp answer.wasm -r answer
done
```

The first call returns 107 and the second returns 109. Each link reads the object bytes supplied for that request. The [provider](#reading-objects-on-demand) decides whether those bytes belong to the requested snapshot. An object’s file name and ABI alone cannot distinguish the two versions of `other`.

To repeat the last link in the [compiler kernel](#booting-a-rust-kernel-in-qemu), supply just the two objects. The launcher sends an empty entry and puts the export names in the binding header. Neither command reads standard input for a saved link.

```sh
sh compiler/run-guest.sh wasm32 --link-objects answer \
    --object entry=entry.o --object member=member.o > guest.wasm
cmp answer.wasm guest.wasm
```

The x86-64 test also boots two saved links. It reuses the caller with bias 100 and links it to providers that return 7 and `4294967295`. A [PVH startup object](#booting-an-executable-built-by-the-guest) calls `answer()` in each image. The two QEMU exit statuses, 215 and 199, agree with the [trace calculations](compilation.md#checking-the-call-and-the-selected-revision) of 107 and 99. The exit channel preserves only the low seven result bits. The C and Wasm callers compare the full 32-bit results.

Use `wasm32`, `x86_64` or `x86_64-exe` and trusted link inputs for the selected target. An executable needs an object defining [`_start`](#linking-a-static-executable). A saved link accepts `--object` and [`--max-link-bytes`](#limiting-the-linked-image). Specify operation bindings, signatures and source units when emitting the entry object. Keep the ABI with that object so the eventual caller knows how to use it.

In Rust, pass the names to `LinkOptions::link_object_exports` or `LinkOptions::link_executable_objects`. In C, request `SIGMAL_LINK_OBJECTS`. The [record example](#selecting-fields-from-rust-and-c) shows how to list several names. If you select any [Wasm byte folds](#folding-a-borrowed-byte-slice), supply just the entry object. It can also define scalar exports.

## Booting a Rust kernel in QEMU

By default the [test kernel](https://github.com/metastable-void/sigmal-docs/tree/main/compiler/tests/guest) boots directly from a static ELF image on one virtual CPU with 128 MiB of RAM. It has no disk, network device or underlying OS. Build it on x86-64 Linux with the backend tools above, the Rust `x86_64-unknown-none` and `wasm32-unknown-unknown` targets, `readelf`, `timeout`, QEMU with x86 system emulation, a wasm32-capable Clang and WABT. The bare backend build needs the musl development archive and `libquadmath.a`; the default guest also needs static glibc development files for its other C runtime services. For a [musl build](#booting-with-musl), use `--musl` and the matching toolchain.

For pure checking and evaluation from C without LLVM, build and prepare the bare archive with binutils:

```sh
cargo build --locked --offline --release --target x86_64-unknown-none -p sigmal-c-api
sh compiler/prepare-bare-c-api.sh \
    target/x86_64-unknown-none/release/libsigmal_c_api.a
```

With the [embedded backend toolchain](#building-the-embedded-backends) configured, build the `no_std` compiler and C API with LLVM and LLD for a bare x86-64 target:

```sh
cargo build --locked --offline --release --target x86_64-unknown-none \
    -p sigmal-c-api --features llvm
sh compiler/prepare-bare-c-api.sh \
    target/x86_64-unknown-none/release/libsigmal_c_api.a
```

Cargo produces `libsigmal.rlib`, `libsigmal_c_api.rlib`, and `libsigmal_c_api.a` under `target/x86_64-unknown-none/release/`. The preparation command creates `libsigmal_c_api-prepared.a` for direct C linking: it combines reachable Rust sections into one member and exposes only the C API. In a backend-enabled build, LLVM remains in a separate member. Link C callers with the prepared archive. The raw Cargo archive exposes Rust's soft-float `ldexp` and `__floatuntidf`, which use the wrong calling convention for C callers. A freestanding C host must supply `memcpy`, `memmove`, `memset`, or `memcmp` if its C compiler emits calls to them; the prepared archive does not export Rust's copies. Run the preparation command after each bare Cargo build. Use separate `CARGO_TARGET_DIR` values if you need to retain archives built with different backend features. The pure [bare C guest](../../../compiler/check-minimal-c-api.sh) prepares and boots the archive without LLVM. The backend guest check links the rlibs into a Rust kernel and boots it. It also links the prepared C archive into a static client that compiles source held in memory to a Wasm or ELF object without `-lm`. A second static client calls its own `ldexp` and converts a wide integer to a double. Both clients supply the allocation and abort hooks declared in `sigmal.h`.

```sh
sh compiler/check-guest.sh
```

To run the same checks with a smaller guest, set the RAM size at build time. For example, this command gives the glibc build and QEMU 96 MiB. Start with the default 128 MiB when switching toolchains.

```sh
SIGMAL_GUEST_RAM_MIB=96 sh compiler/check-guest.sh
```

The boot code maps memory in 2 MiB units up to 1 GiB. Choose an even number of MiB. The [runtime](#what-the-kernel-supplies) reserves the top 32 MiB. The kernel image and its heap must fit below that reservation. The space they need depends on the linked backend and the input programs.

The kernel exports the [identity proof](#exporting-a-proof-from-source), the [predecessor proof](#checking-predecessor-without-a-recursive-call) and the [list copy function](#exporting-a-local-family) through both Rust and C. It exports the [function that carries a vector of length `f m`](#carrying-a-vector-with-a-computed-length) and the [header and payload function](#when-the-second-length-depends-on-the-first-vector) before the caller supplies either length calculation. It also exports the [record function](#carrying-a-record-through-a-match) while the index type and both field types are still abstract. For each example it compares the bytes and replays the package against a separate claim. It also evaluates the [payload sum](../examples/dependent-lengths-client.sigmal) on `17` and `25` and checks that its object bytes match direct addition on each enabled target.

The kernel also embeds the [195-byte package and request](#replaying-a-proof-from-bytes) in its image. Both the Rust and C callers replay the proof from memory. For six source examples the kernel also compares the [library and reference](#publishing-a-definition-by-digest) produced through each interface byte for byte. Each then requests a different type, `$ { 0 }`, and checks that the same bytes fail. Both also stream the [separate library](#supplying-a-proof-import) from memory. Supplying the original 195-byte proof in its place must fail the digest check.

For each enabled target, the kernel compiles [a direct computation of 42](../examples/answer.sigmal). It compares that object file byte for byte with the versions that use [explicit conversions](#converting-copies-of-standard-types), [the vector head](#inferring-a-type-across-a-constructor-binding), [the vector tail](#reading-a-vector-before-its-element-type-and-length-are-known) and [the sum of two vector heads](#carrying-two-vectors-through-a-match). It also checks that a value of the copied natural-number type fails as a universe level.

The kernel checks the [vector reversal proof](#reversing-a-vector-onto-another-vector) and compares the linked bytes for the reversed and direct digit examples on each enabled target. It also [infers the starting offset](#inferring-a-starting-offset) after 4,096 steps and checks that it is `42`.

With the x86-64 backend enabled, the guest builds the [digit writer](#printing-the-digits-without-reversing-the-vector) twice. The test runs one executable on Linux and boots the other in a fresh VM. Both must print `427` followed by a newline and return 42. The test also checks both executables byte for byte against the host compiler’s output.

The kernel checks the [proof about defaults](#checking-a-choice-after-an-index-changes) and evaluates the [vector fold](#folding-a-vector-of-runtime-arguments) on `4` and `2`. It then evaluates the [map and fold example](#checking-lengths-and-universe-levels) at `40`. Both computations return `42`. It checks the [lookup equations](#looking-up-a-vector-element), [recovers position 2,047 at bound 2,048](#checking-a-position-before-lookup) and selects each of the two words `17` and `42` in turn. The kernel also checks the [short-write proof](effects.md#sending-the-remaining-bytes-after-a-short-write), which identifies the remaining suffix as `[42]`. It then computes `gcd 21 15` and checks the [proof that the answer is 3](#using-a-decrease-proof). The resolver reads every input from the boot image.

The kernel [proves that the indices differ](#proving-a-lower-bound-from-an-open-expression) for an unknown starting offset and for the two literal indices 4,096 and 4,097. It [compares two vectors of 4,096 words](../examples/deep-vector.sigmal). The caller supplies the last element of the first vector after the checker has built the rest. The kernel also [compares two function types](#checking-a-shared-function-type) built in 4,096 steps, [proves equality of two trees](#comparing-shared-records-by-key) of the same depth and [counts 4,096 requests](#resuming-a-match-after-a-reply) by applying the function in each request.

It then checks [the block hash](#combining-hashes-of-fixed-size-blocks) and compiles `joinBlock` for both targets. It compares the native function with the checker on two input words and with a direct scan of bytes 0 through 255 from four starting values.

The Rust caller then requests a missing unit. It registers the [generic addition example](#selecting-a-local-addition-function) from the boot image under the key `加算`, checks `⊕ = .加算; ⊕` and exports the function as `addTwo`. For each target, Rust compares the linked bytes with versions using [map and fold](#checking-lengths-and-universe-levels), a [list converted to a vector and back](#converting-between-lists-and-vectors), an [imported list copy function](#exporting-a-local-family), a [pure handler for two requests](#interpreting-two-requests), a [computed name](#computing-a-local-name), a [tree edit](#checking-a-tree-edit) and a [typed stack](#a-stack-whose-type-records-each-element). The guest also compares the versions that [select a field type](#when-the-selector-inspects-its-argument) and [extract a low byte](#extracting-the-low-bits-of-an-integer). It checks both conversion proofs, the fold law and the [symbol search](collections.md#searching-a-list-by-a-symbol-value). A C caller uses `sigmal_compile` to check a missing dependency and retry with the generic addition source under the key `addTwo`. It compares its Wasm module and ELF shared object with Rust’s output.

Both callers also [fetch the addition source on demand](#reading-source-on-demand) using the byte key `b"add\x00two"`. On the first request the provider offers `42` and reports a read failure. Both callers must receive a provider error. On a fresh request the provider supplies the whole unit in chunks of up to seven bytes. The C provider reuses one buffer for every chunk. Both builds must reproduce the same Wasm and ELF bytes as the table lookup.

The kernel calls 28 x86-64 functions it compiles during the run. It checks the proofs for the [wrapping](#resuming-after-different-numbers-of-calls) and [saturating](#resuming-after-a-nested-decision) countdowns. For each countdown and every starting value from 0 through 255, it compares the native result and both callback counts with a Rust loop. It tests [`cStringStatus`](#checking-the-terminator-in-a-borrowed-slice) on all 65,536 byte pairs. The kernel checks [the text proof](../examples/text-proof.sigmal) and rejects a surrogate passed to `Scalar.Make`. For each enabled target, the kernel compares the linked `chooseByte` images from [symbol indices](#checking-string-and-symbol-values), [text scalars](#reading-the-scalars-of-a-text), [a C string](#reading-a-terminated-c-string) and [a byte vector](#reading-a-byte-string-as-a-vector). All four must agree byte for byte. The guest calls the native export with three flags. Zero must give 255, and both `1` and `0xffff_ffff` must give 42.

The kernel runs [the checked table reader](#checking-a-position-before-lookup) at indices `0`, `1`, `2` and `0xffff_ffff` and checks that both out-of-bounds calls return the fallback. It checks the stack equations, the `Entry` proofs and [two indexed readers](#checking-several-indices-together). The guest requires `readNext` to return `42` and checks that the compiler reports the missing `Same` arm for independent positions. It checks that `addTwo(40)` returns `42` and that adding two to the largest unsigned 32-bit word wraps to `1`. It calls the [indexed version of `readPacket`](#choosing-a-value-and-its-reader-together) at five inputs, including 511 and 512 on opposite sides of the branch. The [guest code](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/guest/native.rs) looks up the exports in each ELF image’s dynamic symbol table. It copies the whole code section to one page and removes write access before the first call.

The kernel checks the [rounding proofs](#rounding-a-literal-to-a-floating-point-format) and reads the binary64 bits of `3e-324`. It calls the generated `absBits` on both signs of zero, the smallest subnormal, one, infinity, a signaling NaN and a quiet NaN. Only the sign bit may change. The kernel also checks the [binary32 addition dictionary](#adding-binary32-values-in-sigmal) against an integer reference on the guest CPU.

Rust and C each compile [`sampleOr`](#passing-a-floating-point-value-across-a-call) inside the kernel and compare the resulting bytes. Rust gives the guest’s C caller a pointer to the generated native function. C passes a `double` and checks the returned `double` bit for bit, including signed zeros and signaling and quiet NaNs. This lets the test exercise the native floating-point calling convention while Rust uses only integers and pointers across the C boundary.

The kernel calls [`addPair`](#adding-a-network-byte-pair-to-a-checksum) on every byte pair with starting sums of `0`, `0x8000` and `0xffff`. It compares the result with a 32-bit sum folded back to 16 bits.

The guest checks the [low-bit identities](#extracting-the-low-bits-of-an-integer), including the 257-bit case. It uses the low byte of −255 to rebuild `addTwo` and compares the linked images before calling the native function.

The guest checks the [integer conversion proofs](#converting-between-integer-types) and compiles `checkedByte` for each enabled target. The native test calls it on every byte, −1, 256 and both `I64` endpoints. The host compares each linked image with the static CLI’s output and runs the Wasm export on both sides of the byte range.

The kernel checks the [64-bit product proofs and buffer sizes](#choosing-an-overflow-policy). It [exports two fields together](#exporting-several-functions-together) from the [byte arithmetic example](../examples/byte-arithmetic.sigmal). The [export record](../examples/byte-exports.sigmal) names them `signed_byte` and `unsigned_byte`. Both report all three overflow policies. In the guest, C builds the same pair and compares its output with the Rust API’s bytes for each enabled target. For each signedness, it calls the native code on every pair of bytes for addition, subtraction and multiplication and on all 256 inputs for negation. The host runs the [same Rust caller](../examples/check-byte-arithmetic.rs) on each enabled target, including the single-target builds.

The kernel checks [`satAddI8`](#adding-signed-bytes) against Rust’s `i8::saturating_add` on all 65,536 signed byte pairs. It repeats the test for [`satAdd8`](#passing-bytes-across-a-call) and `u8::saturating_add` on all unsigned byte pairs. It calls [`satAdd64`](#saturating-a-64-bit-counter) on 64 pairs of words. It compares each result with Rust’s `u64::saturating_add`, including sums that cross the 32-bit boundary and sums that overflow 64 bits.

For the [RAM and callback examples](#passing-ram-and-callbacks-to-a-function), the kernel checks the pure model and supplies the actual memory and function pointers. It calls `store_delta` on adjacent and overlapping views and observes differences of 0 and 25. It then passes a Rust callback and cursor to `read_second`. The function returns 42 and leaves the cursor at 2. The guest’s C interface also relinks the saved callback entry on both targets.

Rust and C compile [`patchDelta`](#folding-a-range-before-and-after-a-store) for both targets. The kernel checks the proof, calls the native function on a 67-byte window and on overlapping and adjacent views, then passes two null pointers for an empty window. It checks the resulting bytes as well as the differences.

The [word decoder](#reading-a-word-in-either-byte-order) reads the same four bytes in both orders. The kernel records the two failure codes when it asks for an aligned read at offset 1 and a read at offset `0xffff_ffff`.

The kernel calls `shiftWord` at counts 0, 31, 32, 33 and `0xffff_ffff`. It compares both logical shifts, the signed right shift and both rotations with Rust.

For the [eight-byte CRC-32](#computing-crc-32-over-eight-bytes), the kernel calls the generated function on the digits `12345678` and on eight zero bytes. It checks the results against `0x9ae0_daaf` and `0x6522_df69`.

The [incremental CRC-32](#updating-a-crc-32-across-buffers) takes a byte slice and a starting checksum. Rust and C compile it for both targets. The kernel splits `123456789` at each of the ten possible positions and checks that the result is always `0xcbf4_3926`.

The kernel also runs [`byteDigest`](#choosing-a-fold-before-reading-the-slice) with factors 0, 1 and 256. It checks all six results in the table, including the empty slice in each mode. The Rust and C interfaces must produce identical bytes for each target.

The kernel builds [`logSample`](#calling-c-with-different-scalar-types) with three callbacks through both the Rust and C interfaces. It compares their linked images and runs the native code with separate counters for the live reader, the cached reader and the writer. On another boot, the host asks the kernel to link two C functions and use a callback for the writer. It checks the guest’s bytes against the CLI and runs the result on each enabled target.

The kernel calls all four [flag exports](#passing-a-boolean-or-checking-a-word) from Rust. It checks every byte and five larger words. For 256, it gets 1 from `from_bool` after testing for nonzero, 0 from `decode_byte` after narrowing, and 2 from `decode_word` with all bits intact.

The kernel runs these 32 functions from 28 code pages. The two byte arithmetic functions share one page, and the four flag functions share another. For each group, the kernel checks that the symbols occupy disjoint ranges of one code section. It calls each function at its offset from the start of the copy. In the other images, the one function must fill the section.

All these functions use the C calling convention and receive any data or callbacks through parameters. The test rejects relocations and unexpected code or data sections. These checks alone cannot establish that arbitrary code is safe to move. The read-only pages guard the copies against accidental writes. The kernel has no general ELF loader or policy against executing writable memory. The host runs the Wasm modules and the separately linked native examples.

The kernel then builds the [external call example](#linking-a-separately-compiled-function). It emits the entry and provider separately. For each target the kernel compiles the [wide natural example](#using-a-natural-larger-than-a-machine-word) as the provider and compares its object bytes with those of [the direct definition](../examples/answer.sigmal). Both interfaces try an object defining only `unrelated`, report a missing provider, restore the correct definition and relink the saved entry. For the [checksum](#folding-a-borrowed-byte-slice), both callers supply the same resolver unit and compare the linked bytes. The guest invokes the native function on three bytes and on an empty input. The results are 314 and 0. The kernel sends each Wasm module and ELF library to a separate QEMU debug port. The host passes the guest’s checksum outputs to the book’s C and Wasm callers. Both must return `314` for the bytes `17, 42, 255`.

The kernel deliberately places byte vectors at odd addresses. The C caller [takes ownership](#keeping-or-borrowing-an-artifact) of the entry object and reuses it in several links. It checks the object's odd address and the linked image's alignment. A missing provider leaves a null handle. After a retry the caller releases the new result. While borrowing another image it starts two builds. The first returns the same bytes at a different address. The second reports a missing provider. The caller checks the original bytes again, then declines delivery with all further Rust allocations disabled. The first image and the entry must remain readable at their original addresses.

The guest reads the [provider object](#reading-objects-on-demand) in 11-byte chunks from Rust and 17-byte chunks from C. The C provider first reports failure after sending the last byte. The caller gets a diagnostic and a null handle. With the output limit one byte below the image size, the Rust caller checks that the allocator never sees the image request. Both callers retry with exactly enough space and compare the result with the original image.

The kernel also tests three allocation failures. It refuses a C handle, the Rust copy of an LLVM object and the buffer LLD needs for its image. Each failure must give the caller a diagnostic and a null handle. A later build must reproduce the original bytes. The kernel counts live allocations through the Rust allocator and checks that the count returns to its starting value. This count excludes storage the native runtimes allocate directly. The object and link tests refuse a single allocation so the compiler can still allocate a diagnostic. Sustained memory exhaustion can abort the kernel.

The kernel checks the [port-transfer proofs](#checking-the-program-with-a-model). The Rust and C callers each compile the [conditional calls](#calling-foreign-functions-in-sequence) and link the device provider from the boot image. The host runs the resulting Wasm module and ELF library and checks that the write happens only on a nonzero sample.

The kernel also checks the [round-trip proof for the two-byte codec](option-wire.md#running-the-reference-compiler). In a second copy, changing the tag for `Some` to 2 must fail at that constructor’s proof arm. The kernel compiles the original encoder and decoder from Sigmal and links them with C objects supplied in the boot image. The host compiles those objects before starting QEMU. Both the native and Wasm callers exercise the guest’s linked code on every pair of bytes.

The guest checks the [signed division examples](#checking-signed-division-in-sigmal). It compiles the [quotient projected from a dependent record](#returning-a-result-with-its-proof), remainder and left shift separately, then links the three objects with the C caller from its boot image. The host runs the resulting `checkSigned` export on both targets.

The [test script](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/check-guest.sh) checks that the kernel and the static CLI have no ELF interpreter or shared dependencies. The host runs the 62 artifacts from the built-in suite and both versions of `apply` compiled from the [source supplied at boot](#supplying-source-at-boot). It also [links objects across boots](#linking-objects-across-boots) and runs `bootAnswer()` on both targets. Two objects supplied under the same key define `other()` and `leaf()`. The first calls the second. The script compares each artifact byte for byte with the static CLI output.

For `addTwo`, the guest checks that the [computed name](#computing-a-local-name) and [stack](#a-stack-whose-type-records-each-element) versions produce identical bytes. It sends the stack version to the host for comparison with the original `wrapAdd` example. Both targets must return `42` for `addTwo(40)`, `readPacket(298)` and `answer()`.

### Booting an executable built by the guest

For a self-contained example that prints to the debug console, see [Running one program on Linux and QEMU](#running-one-program-on-linux-and-qemu). This example supplies a custom entry point for `addTwo`.

Build the [Rust compiler kernel](#booting-a-rust-kernel-in-qemu) with the x86-64 backend. The first boot runs the compiler. It reads the Sigmal source and a startup object built from `compiler/tests/guest/program.S`, compiles the function and links an executable in memory. The host saves the returned bytes for QEMU. The second boot runs that executable on its own in 16 MiB.

```sh
cc -c compiler/tests/guest/program.S -o boot.o
sh compiler/run-guest.sh x86_64-exe addTwo 1 --object entry=boot.o \
    < book/src/examples/add-two.sigmal > program.elf
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel program.elf \
    -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
test "$status" -eq 85
```

The startup object points the Xen PVH note and the ELF entry at the same 32-bit code. It sets up long mode, calls `addTwo(40)` and writes the result to the debug exit device. QEMU returns 85 for a result of 42. The test repeats the build with the [grid example](#exchanging-fields-in-a-branded-record) and gets 42 again. With `.machine.wrapAdd 3` as the entire source, the same adapter receives 43 and QEMU returns 87. The test compares all three executable images byte for byte with the static CLI’s output.

The guest also [publishes `addTwo`](#importing-a-function-that-adds-two) with both additions still in its body. A fresh boot imports the library and links the function with the same startup code. The resulting kernel returns 42 when the startup code passes 40.

In another test one boot publishes [`lowByte`](#importing-a-conversion). A second boot imports the function and links a program that adds 258 to the startup argument 40, then extracts the low byte. A third boot runs the program. It compares the full result with 42 before signaling success because the host exit status alone cannot distinguish 298 from 42.

The guest can also link a freestanding Rust caller with [several Sigmal functions](#exporting-checksums-together). The test compiles `compiler/tests/guest/checksums.rs` for `x86_64-unknown-none` on the host. The compiler kernel reads that object and the PVH startup object, compiles the Sigmal record and links all three objects in memory. A fresh VM boots the result. Its Rust entry sums `[17, 42, 255]` in one call, resumes a sum after the first byte and combines the sums of the two parts. It returns `42` only if all three calculations give `314`. QEMU reports 85 again.

### Booting with musl

Use the [musl toolchain](#building-the-compiler-for-musl) for the C and C++ runtimes, LLVM and LLD. Install the Rust `x86_64-unknown-linux-musl` target for the static CLI that the test uses for comparison. The kernel and the Rust compiler library still target `x86_64-unknown-none`.

Choose a separate target directory to keep the glibc image. Leave it set when you run the guest. This example sends a function to the kernel, saves the linked Wasm module and calls it with 40. The result should be 42.

```sh
export CARGO_TARGET_DIR=target/musl-guest
sh compiler/check-guest.sh --musl
printf '.machine.wrapAdd 2\n' | sh compiler/run-guest.sh wasm32 > add.wasm
wasm-interp add.wasm -r apply -a i32:40
```

If you ran [the small kernel test](#booting-the-compiler-without-a-c-runtime) in the default target directory, the musl guest can also compile its [4 KiB packet reader](#reading-a-byte-string-as-a-vector). Keep `CARGO_TARGET_DIR` set as above. The compiler guest reads the four trailer bytes at compile time and links a bootable program. The next boot runs that program in 16 MiB. Its result is 32, so QEMU exits with status 65.

```sh
image=target/minimal/x86_64-unknown-none/release/sigmal-kernel
sh compiler/run-guest.sh x86_64-exe run 0 --startup qemu-pvh \
    < "$image.reader" > "$CARGO_TARGET_DIR/trailer.elf"
status=0
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 16M -smp 1 \
    -nodefaults -nic none -display none -no-reboot -kernel "$CARGO_TARGET_DIR/trailer.elf" \
    -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
test "$status" -eq 65
```

To boot the compiler kernel through firmware, set up [OVMF and the Rust loader](#booting-the-compiler-through-uefi) and run the following command.

```sh
sh compiler/check-loader.sh "$CARGO_TARGET_DIR/x86_64-unknown-none/release/sigmal-kernel"
```

To have the guest *build* EFI applications, include the musl build of LLD’s COFF driver and use a separate directory for the EFI compiler and its CLI.

```sh
export CARGO_TARGET_DIR=target/musl-efi
SIGMAL_GUEST_TARGET=uefi sh compiler/check-guest.sh --musl
sh compiler/check-uefi.sh --musl
SIGMAL_GUEST_BOOT=ovmf sh compiler/check-uefi.sh --musl
```

The first EFI check starts the compiler directly. The second starts it through OVMF. Both run the resulting EFI applications in fresh VMs. Keep the `.host` file next to the EFI compiler kernel. The test reads it to verify that the selected CLI targets the same C runtime. Rebuild the kernel if the file is missing or records another target.

### Booting with one output target

Set `SIGMAL_GUEST_TARGET` to select the output format. The guest CPU is x86-64 in both runs.

```sh
SIGMAL_GUEST_TARGET=wasm32 SIGMAL_GUEST_RAM_MIB=80 sh compiler/check-guest.sh
SIGMAL_GUEST_TARGET=x86_64 SIGMAL_GUEST_RAM_MIB=92 sh compiler/check-guest.sh
```

The script builds a static CLI and kernel for the selected target. The kernel checks the proofs and compiles the examples for that target. Rust and C also request the omitted target. Both must report that it is unavailable, and the C source provider must receive no calls. The script compares the guest’s `apply`, `addTwo`, `answer`, `checkedByte`, `crcUpdate`, `signed_byte` and `unsigned_byte` images with the CLI output. It also compares the relocatable `crcUpdate` object before linking. The guest checks the requested backend before reading the source. A missing compile unit cannot mask an unavailable backend. The host runs the Wasm functions in WABT. The x86-64 guest executes the native `addTwo` and `checkedByte` itself.

The two commands save `sigmal-kernel-wasm32-80M` and `sigmal-kernel-x86_64-92M` in the bare target’s release directory. These RAM sizes worked for the glibc test builds. The required memory depends on the LLVM and runtime archives. Leave `SIGMAL_GUEST_TARGET` unset to run the full comparison of both targets.

### Booting the verified image again

After the checks pass, the script saves the kernel in the bare target’s release directory. With Cargo’s default target directory, run this command to see the guest log again.

```sh
qemu-system-x86_64 -accel tcg -cpu max -m 128M -smp 1 \
    -nodefaults -nic none -display none -no-reboot \
    -kernel target/x86_64-unknown-none/release/sigmal-kernel \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio
```

For the 96 MiB build, use `-m 96M` and `-kernel target/x86_64-unknown-none/release/sigmal-kernel-96M`. Always match the RAM size compiled into the image.

The kernel signals success with the value `42`. QEMU’s debug exit device returns twice that value plus one, so the expected process exit status is `85`. This command shows the guest checks only. Use `sh compiler/check-guest.sh` to collect and run the guest’s output files on the host as well.

To try a smaller machine, build and boot a kernel with both backends and 92 MiB of guest RAM. The second command boots that image again on QEMU’s `microvm` machine. The kernel writes to the debug console even with the serial port disabled. Both boots should print the same guest log.

```sh
SIGMAL_GUEST_TARGET=both SIGMAL_GUEST_RAM_MIB=92 sh compiler/check-guest.sh
qemu-system-x86_64 -accel tcg -cpu qemu64 -m 92M -smp 1 \
    -machine microvm,acpi=off,pic=off,pit=off,rtc=off,isa-serial=off,pcie=off \
    -nodefaults -nic none -display none -no-reboot \
    -kernel target/x86_64-unknown-none/release/sigmal-kernel-92M \
    -device isa-debug-exit,iobase=0xf4,iosize=4 -debugcon stdio
```

### What the kernel supplies

For direct boot the build script supplies the same RAM size to QEMU and the guest. The [UEFI loader](#booting-the-compiler-through-uefi) gives the kernel that much memory within a larger VM. In both cases the kernel reserves a 28 MiB window for anonymous mappings and leaves 4 MiB above it. The heap grows from the end of the image up to the window. The linker rejects an image that leaves no room for the heap. The test reports the image size, peak heap and mapping use, and stack use for the actual run.

The compiler’s Rust code and its Rust caller use `core` and `alloc`. LLVM and LLD still use native runtime services. This image includes the matching static C and C++ runtimes. A short assembly entry sets up long mode and the system call entry point. Rust supplies heap space, anonymous mappings, thread-local storage and the single-threaded operations the runtime uses. The guest rejects startup probes for paths and file descriptors. Once compilation begins, any such request fails the test.

The musl build probes the standard file descriptors at startup. The kernel reports them closed. When the heap can grow by two pages, musl protects the first page and uses the second for allocator metadata. The kernel accepts a fixed mapping only for that guard page during startup.

If the heap cannot grow, [musl’s allocator](https://github.com/ifduyue/musl/blob/v1.2.5/src/malloc/mallocng/malloc.c) can reserve inaccessible pages in the anonymous mapping window. The kernel keeps those pages out of the free pool. When the allocator requests read and write access to one of them, the kernel maps and clears that page. Each boot tests this sequence before starting the runtime. The kernel also verifies that a request to make the null page read-only leaves it unmapped. At shutdown the runtime can save and restore the thread’s signal mask. The kernel delivers no signals.

When the EFI linker asks for real time, the guest returns the Unix epoch. This keeps the test independent of the host clock and gives the runtime a valid time on every call. Reporting an unavailable clock would trigger [a fallback in musl](https://github.com/ifduyue/musl/blob/v1.2.5/src/time/clock_gettime.c#L92-L100) that assumes `gettimeofday` succeeds.

When linking glibc, GNU ld can warn that LLVM code calls `dlopen`, `getpwnam_r` or `getpwuid_r`. The guest has no shared libraries or user database. The test covers the compilation and linking paths above. It does not exercise plugin loading or user lookups.

This is a test environment for trusted inputs. The generated x86-64 code can use the [128-byte red zone](https://gcc.gnu.org/onlinedocs/gcc-15.1.0/gcc/x86-Options.html) below the stack pointer. The kernel keeps interrupts disabled while that code runs. It uses fixed startup bytes and has no process isolation. The service list depends on the runtime build. The [OVMF test](#booting-the-compiler-through-uefi) uses the same runtime after leaving boot services. Other firmware environments need their own startup and runtime checks. The Rust bare target and the native backend exchange only integer and pointer arguments. The script keeps Rust’s soft-float helpers private so the backend can use the hard-float ABI of its C runtime.

The script reports image size, peak combined heap growth and anonymous mappings, and an estimate of application stack use from a fill pattern. The peak includes reserved pages even before the allocator uses them. Both memory measurements exclude page tables, boot and service stacks, and the loaded image.

## What the prototype accepts

These limits describe this implementation. The [language specification](index.md) covers a wider set of programs. The prototype evaluates machine arithmetic directly. [Proof replay](implementation-gaps.md#k1-a-checkable-core) covers machine types, closed values, [21 scalar conversions](#importing-a-conversion) and [80 word operations](#importing-a-function-that-adds-two). The checker also replays these operations using ordinary Sigmal definitions. Their cost counts against the same request limits.

| Area | Current support |
| --- | --- |
| Proofs | [Export a checked result](#exporting-a-proof-from-source) as a closed package or [publish a definition by digest](#publishing-a-definition-by-digest). [Check a saved interface](#checking-an-interface-against-source) against its producer. [Replay a proof](#replaying-a-proof-from-bytes) against a caller-supplied type. The checker supports computed universe levels and [imports by digest](#using-a-proof-that-imports-a-library) in both source checks and standalone replay. |
| Source | [Unicode 17.0.0](#checking-the-unicode-tables) bare names, symbolic operators and whitespace. Quoted names, comments, blocks, declarations and explicit type annotations. |
| Functions | [Groups of typed parameters](#checking-two-spellings-of-the-same-function), partial application, higher-order functions, dependent products and finite universe expressions. The checker can forward a level parameter and specialize it at a call. Successive `Nat` parameters can share an inferred symbolic level; a generic two-argument function exports and replays as a proof package, while a claim that exchanges its arguments fails. |
| Defaults | `_ (T) = value;` registers a value within a block or unit. Calls can infer `_` arguments from later operands, the expected result, or local registrations. Numerals with a common unknown type share a fallback. |
| Ownership | Check [moves and borrows](#checking-a-handle-transfer), [generic contracts](#using-one-ownership-contract-at-several-types), [exclusive reborrows](#borrowing-a-handle-exclusively), [byte ranges](#borrowing-disjoint-bytes-of-a-vector), [reborrows through byte views](#reborrowing-bytes-through-a-view), [byte views in records](#moving-a-byte-view-out-of-a-record), [narrower returned views](#returning-a-smaller-byte-range), [byte views in saved results](#saving-a-result-that-holds-a-byte-view), [lexical defaults](#moving-a-default-handle), [partial applications](#passing-a-handle-before-the-last-argument), [local lambdas](#capturing-a-handle-in-a-local-lambda), [record fields and destructuring](#capturing-a-record-field), [several returned owners](#returning-several-owners), [constructor bindings](#destructuring-an-owned-pair), [owned enum payloads](#moving-handles-through-an-enum), [shared](#matching-a-saved-result) and [exclusive loans in a saved result](#returning-an-exclusive-view-on-success), [optional views](#borrowing-through-an-optional-lookup), [fallible transfers](#recovering-a-handle-after-failure) of [individual fields](#recovering-a-field-after-failure), [matches and structural recursion](#transferring-a-handle-through-a-match) and [views with several possible sources](#checking-a-view-with-two-possible-sources). Recheck each producer from source. |
| Records | Structural and nominal record types, record literals, projection, wildcard and selective bindings. Labels and initializers see earlier fields. A later literal, alias or [call that inspects an earlier field](#when-the-selector-inspects-its-argument) can determine the earlier field’s type. You can select one field under two distinct names. [Independent fields can exchange places](#exchanging-fields-in-a-branded-record) even when their values determine a branded record’s universe. |
| Families | Structural and nominal declarations, uniform parameters, indices, constructor fields and qualified constructors. Recursive occurrences can appear directly, in structural record fields or in function results. |
| Matches | Exhaustive flat arms with a [common result type](#inferring-one-type-for-a-match) or an explicit dependent motive. Every arm must type-check, even for a known constructor. A [constructor binding](../examples/destructuring-bindings.sigmal) works when only its constructor remains possible. |
| Recursion | A named function can match on a parameter and call itself on children, including those reached by [projections and applications](#recursing-through-fields-and-functions). Variable indices must be distinct parameters before the matched value; closed indices are also accepted. [Other parameters before it](#keeping-a-fixed-argument-after-the-length) stay fixed and their types must be independent of the indices. [Later parameters](#reversing-a-vector-onto-another-vector) become arguments of the recursive answer with either an inferred or [explicit motive](#proving-the-order-of-a-reversed-fold). The resulting function type must live in a fixed universe. A [decrease clause](#using-a-decrease-proof) supports computed arguments with an explicit proof. |
| Keys | [Explicit lexical names](#computing-a-local-name), record and constructor labels, projections, selectors and patterns accept symbols computed from text, natural numbers, bytes and local sites. An arm can resolve an index variable to a concrete symbol. |
| Resolver | A text-keyed table or a [storage callback](#reading-source-on-demand) that handles all four symbol constructors, aliases and dependency cycles. The built-in `.std.core` supplies `Acc`, `wfRec`, the [vector and result definitions](#looking-up-a-vector-element), [list operations](#converting-between-lists-and-vectors), [scalar constructors](#reading-the-scalars-of-a-text), [byte string operations](#reading-a-byte-string-as-a-vector) and [the thirteen prelude names](compile-units.md#which-names-a-prelude-version-exports). A direct reference to `.std.core` skips the arithmetic, conversion and low-bit libraries. Reading `.std.core.Nat` or `.std.core.prelude` can also skip the collection algorithms and recursion library. |
| Strings | [Text, byte and C strings](core/source-literals.md#literal-contents) have distinct types. [`Text`](#reading-the-scalars-of-a-text) exposes `scalars` and `ByteString` exposes `octets`. Both have a `Wrap` constructor. A [`CString`](#reading-a-terminated-c-string) exposes `End` and `More`. The checker preserves raw line endings, rejects interior NULs in C strings and appends one terminator. |
| Numbers | Whole numbers default to `Nat`. A point or exponent selects `Rat` by default. The [complex division example](#dividing-complex-numbers-exactly) uses exact rational operations written in Sigmal. Integral decimals also work at an expected `Nat`, `Int` or fixed-width integer type if the value fits. [Large naturals](#using-a-natural-larger-than-a-machine-word), signed constructor payloads and exact fractions use the checking budget. An expected [`Float32` or `Float64`](#rounding-a-literal-to-a-floating-point-format) selects one rounding step with ties to even. |
| Low bits | [`.std.low.bits`](#extracting-the-low-bits-of-an-integer) extracts a positive number of bits from an `Int`, returns a bounded position and provides a byte adapter at width eight. |
| Integer conversions | [Explicit conversions](#converting-between-integer-types) between machine integers, `Nat` and `Int` preserve the value or report a range error. |
| Integer arithmetic | A [dictionary under `.std.low`](#selecting-the-operations) supplies checked, wrapping and saturating addition, subtraction, multiplication and negation for each machine integer type. |
| Machine operations | The `.machine` record supplies [wrapping arithmetic, bit operations, shifts and comparisons](#saturating-a-64-bit-counter) on [signed](#adding-signed-bytes) and unsigned integers of 8, 16, 32 and 64 bits. It also supplies [bit conversions](#passing-a-floating-point-value-across-a-call) for `Float32` and `Float64`. `widen` converts a `U8` to `U32` and `lowByte` [extracts the low eight bits](core/numbers.md#extracting-a-chosen-number-of-bits) of a `U32`. [`widen16` and `low16`](#adding-a-network-byte-pair-to-a-checksum) convert between `U16` and `U32`. `widenWord` and `lowWord` convert between `U32` and `U64`. Runtime matches on standard `Bool` can return any supported scalar, including [`Bool`](#passing-a-boolean-or-checking-a-word), even through a [selected function, record or constructor](#choosing-a-function-while-reading-bytes). The [slice adapter](#folding-a-borrowed-byte-slice) uses `Bytes`, `M` and `foldBytes` from the same record. |
| Foreign calls | A [single binding](#linking-a-separately-compiled-function) calls a nullary function once. A [record of operations](#calling-foreign-functions-in-sequence) supports ordered and conditional calls with [scalar arguments and replies](#calling-c-with-different-scalar-types), including [calls that return `void`](#calling-a-writer-that-returns-void). [RAM and callback bindings](#passing-ram-and-callbacks-to-a-function) accept byte views and stateful function pointers. A [byte fold](#folding-a-range-before-and-after-a-store) can read a range between calls or stores. A [repeat binding](#repeating-a-server-step) starts another step with new scalar inputs. Both backends support ordered input objects. |
| Linked outputs | A bare Wasm module, an x86-64 ELF shared library, a [static x86-64 executable](#linking-a-static-executable) with built-in or caller-supplied startup code, an [x86-64 EFI application](#building-an-x86-64-uefi-application) with a signature reader and [optional console output](#writing-to-the-firmware-console), a [Windows x86-64 DLL](#building-a-windows-x86-64-dll), or a [Windows console executable](#building-a-windows-x86-64-console-executable) with a supplied entry and import library. |
| Exports | One function or [several selected record fields](#exporting-several-functions-together). A function with a scalar or `Unit` result can take up to 64 arguments, counting both [scalar parameters](#passing-a-floating-point-value-across-a-call) and pointers from its own [operation bindings](#binding-operations-to-each-export). A pure function can also [cross the x86-64 System V C ABI with flat, full-width records](#passing-full-width-c-records-by-value). A [byte fold](#exporting-checksums-together) takes a slice and up to 62 `U32` arguments and returns `M U32`. A [buffered `Nat` export](#passing-an-arbitrary-runtime-nat) takes one or two arbitrary-width `Nat` arguments and returns another. Use an ASCII identifier beginning with a letter, at most 255 bytes long. The adapter reserves `main` and `memory`. |

The compiler checks its fixed [symbol definitions](core/symbols.md#how-the-rust-compiler-builds-symbols) and [three standard families](core/kernel.md#checking-the-compact-families) before reading the entry unit. This step has a separate allowance of 4,096 additional nodes and 32,768 checking steps. It reads only embedded sources. Loading the rest of the prelude counts against the caller’s budget.

`Compiler::limits` bounds source bytes per unit, bytes from the resolver, arena nodes and checking steps. The checker uses an explicit stack for substitution and [comparison](#returning-a-result-with-its-proof) through successors, lambdas, [function types](#checking-a-shared-function-type), [record types and values](#comparing-shared-records-by-key), applications, binary word operations, universe maxima, projections and matches. A substitution for variables can skip a subtree with no free variables. When the emitter replaces an entire expression, the checker must still look for that expression inside the subtree. Each visit costs a step even when the checker can reuse a result. Testing additional substitution keys to skip a closed subtree costs one step per additional key. An ordinary match on a known constructor visits only the selected arm during substitution. A recursive match prepares every arm because a child may have a different constructor. The checker can still reach its depth limit when comparing nested inductive families or unfolding other computations.

The evaluator [visits recursive children on an explicit stack](#combining-hashes-of-fixed-size-blocks). For a function field, it builds a function of the same arguments. It can [reuse a shared child’s answer](#summing-a-shared-tree) and [skip unused answers within a record](#following-one-child-of-a-record). An arm that passes the whole record to an unknown function still needs every answer. A large input can still exhaust the step or node budget. A [match that waits for a function argument](#resuming-a-match-after-a-reply) resumes on the substitution stack. The reader and checker also bound nesting and token counts. Hitting a limit leaves the check incomplete. The work stacks and caches also use heap space. The limits do not cap total bytes or guarantee recovery from allocation failure.

When embedding the checker, account for temporary allocations as well as the returned bytes. For example, [proof export](#exporting-a-proof-from-source) checks the encoded package while the original checked value is still live. An allocator that reuses freed blocks can reclaim temporary space during the request. An arena that ignores individual frees must hold every allocation until the caller resets it. Keep the arena live as long as any result or borrowed buffer still uses it.

The prototype compares [several indices together](#checking-several-indices-together). It recognizes `Nat`, standard `Bool` and [user-defined inductive types](core/indexed-elimination.md#inspecting-a-constructor-inside-an-index) in `$ { 0 }`. A Boolean match can select the index type. Two positions can force incompatible values for the same field, even under different numbers of successors. To [distinguish two byte strings](core/indexed-elimination.md#comparing-indices-through-a-record-field), the checker can follow a record field inside a constructor payload. It can also detect a repeated expression when both occurrences agree by conversion at the same type. A stuck comparison leaves the arm required unless another comparison rules it out. Deep proofs can reach the checker’s depth limit. [Long successor prefixes](#proving-a-lower-bound-from-an-open-expression) consume steps and nodes. The checker can handle thousands of predecessors without a nested call for each one. For `Nat`, the [induction proof](core/indexed-elimination.md#when-a-number-would-equal-its-own-successor) covers a term and any fixed positive number of successors of that same term. For other small inductive types, the checker can [follow a path through recursive fields](core/indexed-elimination.md#when-a-tree-would-contain-itself) and reduce the contradiction to the same induction. It stops at function fields and still needs help with comparisons that require transporting a field to a different type.

Local symbols keep their identity across calls and imports within one request. A [saved interface](#checking-an-interface-against-source) uses the current producer’s sites. Comparing brands across revisions still needs verified site identities. A [computed `#@` key](#choosing-a-nominal-identity-with-a-parameter) can use uniform parameters. The checker still cannot use a key that depends on a varying index. The prototype [tracks several owners](#returning-several-owners) and [shared arguments](#checking-a-view-with-two-possible-sources). It still lacks the full standard library, general ownership and effect checking, and arbitrary foreign signatures. Inference remains partial. When a match equates two indices, the checker can [detect competing defaults](core/lexical-defaults.md#when-a-match-arm-makes-defaults-ambiguous) at a new hole. It can also [carry a local value across the match](#checking-a-choice-after-an-index-changes) when its type depends on [several variable indices](#carrying-two-vectors-through-a-match) or [a length computed from another vector](#when-the-second-length-depends-on-the-first-vector). A [record can travel as one argument](#carrying-a-record-through-a-match) so its projected fields stay related. The [implementation gaps](implementation-gaps.md) and the [separate backend fixtures](embedded-backend-tests.md) track the work beyond these tests.
