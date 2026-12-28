# Foreign function interface

The foreign function interface (FFI) is the boundary at which Sigmal code and code outside Sigmal exchange calls or data. It can be used by a hosted program calling an OS library, by a freestanding program calling a board vendor's routine, or by foreign code calling an exported Sigmal function.

An effectful foreign call follows the [handler rule](effects.md). For example, a Sigmal wrapper around a foreign device routine that returns a byte can expose a computation of type `M U8`. Constructing that computation is pure. The target invokes the foreign routine when it executes the computation and passes the returned byte to the continuation. The foreign calling convention still governs how the routine returns that byte.

In the [port-transfer example](running-compiler.md#calling-foreign-functions-in-sequence), a record supplies three operations. Each operation accepts its ordinary arguments and a continuation. A pure model passes the result directly to that continuation. The compiled handler passes only the ordinary arguments to C and resumes the continuation with the returned word. This distinction matters for a write whose acknowledgement the caller discards. The target still issues the write whenever execution reaches the request.

An [entry can also receive a callback](running-compiler.md#passing-ram-and-callbacks-to-a-function) and its state pointer from the caller. The state remains live for both reads. The callback can observe that the program consumes two inputs even when only the second result reaches the caller.

## ABI contract

Both sides of a call must agree on the target application binary interface (ABI). It specifies how to identify an external symbol, pass arguments, and return results. For data that crosses the boundary it must also specify the representation, including field offsets, alignment, and constructor tags where applicable. The standard library name `.std.abi` refers to the target's ABI interface.

A source import obtains the value of a [compile unit](compile-units.md) through a resolver. A foreign import refers to an external entity supplied by a linker or host. A compile unit can return a type or proof regardless of what representations a particular ABI can export.

A [C-string literal](core/source-literals.md#literal-contents) supplies a pure `CString` value. To pass `c"foo"` to a C parameter of type `const char *`, the caller explicitly obtains a pointer to its terminated bytes in target memory. All four bytes, including the terminator, must remain readable for as long as the foreign code may use the pointer. If the C API also requires UTF-8 text, the binding must satisfy that requirement separately. For example, `c"\xff"` has a valid terminator but its payload is invalid UTF-8.

### Reading a C string from a bounded buffer

Suppose a foreign routine fills a caller-owned buffer and reports how many octets it initialized, including any terminator it wrote. On success the binding checks that the count fits the granted capacity. The foreign contract must also guarantee that those bytes are readable and stable through the scan. On a foreign error or an out-of-range count the adapter returns an error before reading the buffer. A zero count requires no load.

To read the first C string, scan the reported range up to its first zero. To receive exactly one encoded `CString`, also require that the terminator ends the range. The latter is the rule for a compact literal in a checked interface. For a borrowed result the storage must stay live and stable through the last use. An adapter that needs an independent value can copy the prefix through the terminator into caller-supplied storage while the grant is live. [Checked literal replay](core/kernel-literals.md#the-terminator-in-a-c-string) · [Shared byte ranges](region-borrows.md#shared-and-mutable-byte-ranges)

| Readable bytes (hex) | First string and remaining bytes | Exactly one encoded string |
| --- | --- | --- |
| Empty range, or `41` alone | Missing terminator | Reject |
| `00` | `c""`, empty remainder | Accept |
| `FF 00` | `c"\xff"`, empty remainder | Accept |
| `41 00 42 00` | `c"A"`, followed by `42 00` | Reject |

The [Sigmal example](running-compiler.md#reading-a-terminated-c-string) implements both operations on an immutable byte string. It proves that a successful scan preserves all the input bytes when the caller keeps the suffix. A [separate fold](running-compiler.md#checking-the-terminator-in-a-borrowed-slice) checks the terminator directly in borrowed memory. Its result distinguishes a missing terminator from trailing bytes.

In the [Agda value model](../examples/CStringLiteral.agda), scanning an encoded string followed by any suffix recovers both. Conversely, encoding a successful result and appending its suffix reconstructs the input. The scan fails exactly when the input contains no zero. Requiring an empty suffix gives the same result as checked literal replay for every input.

A binding must interpret the count according to the actual foreign function. For example, C’s `snprintf` returns the payload length it would have written with sufficient capacity. The count excludes the final terminator. A negative return reports failure. To receive the complete output, require a nonnegative return smaller than the capacity, then take that many bytes plus the terminator. Formatting the three octets `41 00 42` into two bytes leaves `41 00` and returns 3. A scan alone would accept `c"A"` and lose the truncation. With capacity four the same call writes all four bytes in the last table row. [C11 draft, §7.21.6.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=343)

The [Rust caller](../examples/c-string-buffer.rs) exercises both buffer sizes, a zero-capacity call, and a complete payload containing `FF`. On x86-64 Linux it passed against both glibc and musl. Run `rustc --edition=2024 c-string-buffer.rs -o check-buffer` and `./check-buffer` in a scratch directory containing the fixture. [Rust’s bounded C-string readers](https://doc.rust-lang.org/core/ffi/struct.CStr.html#method.from_bytes_until_nul)

### Passing a Boolean or decoding a numeric flag

Compare three ways to pass a flag. The native C function `uint32_t from_bool(_Bool flag)` returns 0 for false and 1 for true. The native `uint32_t decode_byte(uint8_t code)` and the bare Wasm `decode_word : (i32) -> i32` each accept a numeric code. Their Sigmal decoders return `Result Bool Unit`. Input 0 gives `Ok` carrying `Bool.False`, input 1 gives `Ok` carrying `Bool.True`, and every other value of the input type gives `Err` carrying `unit`. The two export adapters report these outcomes as the words 0, 1, and 2 respectively.

| Original unsigned value | C call to `from_bool` | C call to `decode_byte` after conversion to `uint8_t` | Direct Wasm call to `decode_word` |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 |
| 2 or 255 | 1 | 2 | 2 |
| 256 | 1 | 0 | 2 |
| 257 | 1 | 1 | 2 |

At a prototyped C call, converting the integer 256 to `_Bool` gives true. Converting it to `uint8_t` gives zero. Each native callee receives the converted value. A Wasm caller passing 256 to the word export supplies all 32 bits, so validating only the low byte would incorrectly accept it. These bindings choose their own encodings for the Sigmal constructors. [C11 draft, Boolean and unsigned conversions](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=69) · [WebAssembly numeric types](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#syntax-numtype)

Sigmal rejects the literal `256` at an expected type of `U8`. If the caller already holds `256` as a `Nat`, a checked conversion to `U8` returns `Err` before the byte export is called. [Integer conversions](core/numbers.md#integer-conversions)

The [Sigmal implementation](../examples/flag-bindings.sigmal) also exports `invert : Bool -> Bool` to exercise a Boolean result. On these targets the compiler uses LLVM `i1` with [`zeroext`](https://llvm.org/docs/LangRef.html#parameter-attributes) on both sides of the call. The [Wasm C ABI](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md) carries a Boolean in an `i32`. The sender must supply 0 or 1, including when a callback returns a Boolean. A host that might send any other value should call `decode_word`. The Wasm function type alone cannot enforce this contract.

[Build the four exports in QEMU](running-compiler.md#passing-a-boolean-or-checking-a-word) or run the same commands with `target/release/sigmalc` in place of `sh compiler/run-guest.sh`. The compiler tests run the [fixture’s C11 caller and Wasm assertions](../examples/flag-bindings.txt) against the Sigmal exports. The C caller tests every byte and five wider values. The Wasm assertions include words with the high bit set.

The fixture also contains an independent Rust implementation. Its `bool` parameters and results admit only the [bit patterns 00 and 01](https://doc.rust-lang.org/reference/types/boolean.html#bit-validity).

To test the native Rust exports, run `split-file flag-bindings.txt inputs` and use the following commands in `inputs`.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -C panic=abort -C opt-level=2 flags.rs -o flags.o
cc -std=c11 -O2 caller.c flags.o -o check-flags
./check-flags
```

For bare Wasm, add `--target wasm32-unknown-unknown` to the Rust command and link the object with `wasm-ld --no-entry --export=from_bool --export=invert --export=decode_byte --export=decode_word flags.o -o flags.wasm`. Disassemble the module with `wasm-dis flags.wasm -o flags.wat`. Append `assertions.wast` to the module text and run the combined script with `wasm-shell`.

### Returning without a payload

In the reference compiler, a binding can give a C `void` function the result type `.std.core.Unit`. When the function returns normally, the handler resumes the Sigmal continuation with `unit`. If Sigmal is the callee, it must produce that type. The binding passes no result bits in either direction. LLVM uses [`ret void`](https://llvm.org/docs/LangRef.html#ret-instruction), and the [Wasm C ABI](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md) gives the function an empty result list.

For example, the [byte writer](running-compiler.md#calling-a-writer-that-returns-void) waits for the selected write to return before it calls `flush`. A handler cannot drop a call because its reply carries no information. A `void` return tells the caller that control came back. Only the device contract can say whether the byte reached its destination.

`Unit` occupies the result position only. The signature `->Unit` describes a nullary `void` function. The compiler rejects `Unit->Unit`, which asks for a parameter, and rejects a separately declared one-case family in place of the standard result.

### Narrow integers in wasm32 C calls

A binding using version 1 of the wasm32 Basic C ABI must record the width and signedness of each integer parameter and result. For an individual 8- or 16-bit integer, the caller extends the argument to `i32`, and the callee extends the result to `i32`. Both use sign extension for a signed type and zero extension for an unsigned type. The following words show what a Wasm host must pass or can expect back. [WebAssembly Basic C ABI, scalar classification](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#classification-of-scalar-types)

| C type | Example C value | Wasm `i32` (hex) |
| --- | ---: | --- |
| `int8_t` | −128 | `FFFFFF80` |
| `uint8_t` | 255 | `000000FF` |
| `int16_t` | −32768 | `FFFF8000` |
| `uint16_t` | 65535 | `0000FFFF` |

For example, an import taking `int8_t` and returning `int` has the same Wasm function type as one taking `uint8_t` and returning `int`. A host that checks only the Wasm type can instantiate either one. When the low byte is `80`, the signed binding supplies `FFFFFF80` and the unsigned binding supplies `00000080`. A C ABI receiver may rely on the sender's extension. To accept arbitrary host words safely, expose a [bare word entry](#passing-a-boolean-or-decoding-a-numeric-flag) and give it a decoding rule. For example, an entry that requires a canonical signed byte checks that sign-extending the low eight bits reproduces the entire input before constructing the value.

A struct containing just one `int8_t` field and having the same size as that field also travels in one `i32`. Its upper 24 bits are unspecified. A function returning that field as C `int` must therefore produce −128 for `0x12345680` and 127 for `0xFFFFFF7F`. [WebAssembly Basic C ABI, aggregate classification](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#classification-of-aggregate-types)

The [reference compiler](running-compiler.md#passing-bytes-across-a-call) supports `I8`, `I16`, `U8` and `U16` parameters and results for exports, [linked calls and callbacks](running-compiler.md#calling-c-with-different-scalar-types). Its [C client](../examples/scalar-client.c) calls both the [signed](running-compiler.md#adding-signed-bytes) and unsigned byte adders on x86-64 and wasm32. The [checksum example](running-compiler.md#adding-a-network-byte-pair-to-a-checksum) uses both widths in one signature.

The [C and Wasm fixture](../examples/wasm-narrow-scalars.txt) checks both directions of the extension rule. A C caller sends four arguments to a hand-written Wasm function that compares all 32 bits of each. The host then checks the words returned by four C exports and passes two structs with nonzero upper bits to a fifth. To replay, split the fixture with `split-file wasm-narrow-scalars.txt inputs` and run these commands in `inputs`.

```sh
clang --target=wasm32-unknown-unknown -std=c11 -ffreestanding -O2 -c narrow.c -o narrow.o
wasm-ld --no-entry --allow-undefined-file=imports --export=send \
  --export=read_s8 --export=read_u8 --export=read_s16 --export=read_u16 \
  --export=widen_member narrow.o -o narrow.wasm
wasm-dis narrow.wasm -o narrow.wat
cat host.wast narrow.wat checks.wast > run.wast
wasm-shell run.wast
```

Clang 20.1.8 passed the checks at `-O0` and `-O2`. Changing only the first parameter in the C declaration of `inspect` to `uint8_t` still produced a module the host could instantiate. The first assertion then failed because the C caller sent 128 where the host expected −128.

## Binding a foreign import

On targets with a C ABI, Sigmal can import and export ordinary C ABI functions whose signatures it can represent. The Sigmal caller describes the external name, target calling convention, argument and result representations, and any borrow or ownership conditions. If the caller requires a published ABI version, the import description states it. Omitting the version uses the target’s ordinary lookup for that name. A library with a matching ABI links unchanged, without a wrapper or Sigmal metadata.

For example, suppose a C library already exports the [checksum function](#exporting-a-checksum) as `uint32_t checksum(const uint8_t *data, size_t len)`. Its Sigmal import names `checksum`, selects the target C ABI, and describes `data` as readable for `len` bytes for the duration of the call. The native linker can resolve that name directly from the library. In the other direction, if Sigmal exports the same name and contract, a C caller can use the same prototype. The corresponding Rust declaration uses the target C ABI.

```rust
unsafe extern "C" {
    fn checksum(data: *const u8, len: usize) -> u32;
}
```

The same contract applies when Rust implements the C ABI export. Rust’s default native ABI has no cross-version stability guarantee. [Rust Reference on calling conventions](https://doc.rust-lang.org/reference/items/external-blocks.html#abi)

The target maps a requested version to a binding it can distinguish, for example a versioned native symbol or a Wasm import module and name. Binding fails before the call if the target cannot satisfy the request. For an unversioned symbol, the author of the import is responsible for matching the provider’s declaration and safety contract. An effectful call still executes through the [effect handler](effects.md#interpretation).

For an output parameter, specify which returns initialize it and which grants the caller receives on each path. Read the output only where the foreign contract defines it. For example, a firmware load can return a policy error alongside an owned image handle. [UEFI load outcomes](operating-systems.md#when-a-failed-load-supplies-an-image-handle)

### Calling a C function with a variable argument list

A fixed Sigmal operation can call a C function declared with `...`. Its binding gives the fixed C prototype and the types and order of the trailing arguments for that call. For example, take this x86-64 System V LP64 import.

```c
int inspect(float fixed, int count, ...);
```

The provider's contract requires two trailing C `int` values followed by `count` values of type `double`. Two Sigmal operations can use the same external symbol. The short operation supplies the two integer samples and fixes `count` at zero. The long one fixes it at eight and supplies eight floating-point samples as well. Each has an ordinary fixed Sigmal type and constructs a request for the foreign handler. The declaration alone does not tell the linker what `inspect` will read. A safe binding must obtain that contract from the provider and establish it at each call.

Map the Sigmal arguments to their declared C types, then apply C’s default argument promotions to the trailing arguments. Here the signed and unsigned byte samples −7 and 250 both promote to 32-bit C `int` with their values preserved. A trailing C `float` promotes to `double`. Passing binary32 `0.1f` therefore delivers the exact widening of the already rounded binary32 value. The named `float fixed` still uses the declared `float` representation. The C callee reads the two integers with `va_arg(args, int)` and each trailing sample with `va_arg(args, double)`. [C11 committee draft, §§6.5.2.2 and 7.16.1.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)

The LLVM call carries the variadic function type `i32 (float, i32, ...)` and the promoted operands. On this ABI, `al` supplies an upper bound, at most eight, on the number of vector registers used for the whole call. With the named float in `xmm0`, the short fixture uses one. The long call also uses `xmm1` through `xmm7` and passes the eighth trailing double on the stack. Disassembling the LLVM 20.1.8 object showed `al` set to one and eight respectively. A callee that saves all its vector argument registers whenever `al` is nonzero can return the expected values even if a caller supplies too small a nonzero bound. [LLVM call instruction](https://releases.llvm.org/20.1.0/docs/LangRef.html#call-instruction) · [x86-64 psABI, variable argument lists](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

To run the [LLVM adapters](../examples/variadic-import.ll) and [C provider and caller](../examples/check-variadic.c), copy them into one directory on the target and run the following commands. The provider returns 17 for the short input and 42 for the long input. Changing a sample while keeping the same ABI types returns −1.

```sh
llc -O2 -relocation-model=pic -filetype=obj variadic-import.ll -o adapter.o
cc -std=c11 -O2 check-variadic.c adapter.o -o check-variadic
./check-variadic
```

### When a foreign binding fails

| Input | Required outcome |
| --- | --- |
| The build description selects a missing field or attempts to pass a proof as a 32-bit word | Reject the adapter when checking the description. There is no callable export with that contract. |
| A native import names `checksum_v1` but the only provider exports `checksum_v2` | The required binding is unresolved. Static linking, loading, or lazy binding may diagnose it, according to the selected linker and loader. A successful call requires a provider for `checksum_v1` or a compatible adapter exported under that name. |
| A Wasm importer requests an external function of type `(i32, i32) -> i32`; the supplied Wasm function has type `(i64, i32) -> i32` | The external function type fails the import check during instantiation. There is no instance in which to call that import. |
| A native provider exports the requested symbol but treats `len` as an element count of four-byte words | Name resolution can succeed. The provider violates the byte-count contract. A native symbol lookup cannot establish the range or lifetime promises of foreign code. |

A recoverable `Result` from a valid foreign call is a value the function returns. Missing bindings prevent that call from returning any value. An adapter that deliberately implements fallible discovery of an optional service must give that operation its own explicit interface. [WebAssembly instantiation](https://webassembly.github.io/spec/core/exec/modules.html#instantiation) · [ELF dynamic linking](https://gabi.xinuos.com/elf/08-dynamic.html)

### Callbacks and captured values

A native callback binding describes the function pointer's calling convention and full signature, how the foreign code receives the callback's context, and when it may call the function. For example, consider this synchronous C interface on the native checksum target.

```c
typedef uint32_t (*map_fn)(uint8_t byte, void *context);
uint32_t map_once(uint8_t byte, map_fn map, void *context);
```

Suppose its published contract requires a non-null `map`, calls it once with the supplied byte and context, and retains neither argument after return. Sigmal can supply the address of an adapter with the declared C signature and a pointer to separately supplied context storage. The adapter's contract determines how to read that storage and whether it is borrowed or owned. If the context holds an initialized `U32` equal to 100 and the adapter adds the widened byte, calling `map_once` with 42 returns 142. Distinct calls can supply different context values to the same adapter. The binding requires no global callback registry.

A capturing Sigmal closure needs a way to recover its captures. An interface accepting only a plain function pointer can receive a compatible adapter with no runtime captures. Any other mechanism for obtaining the environment must be part of the binding. For a retained callback, the code, context storage, and captured grants must remain live throughout every possible invocation. When unregistering it, the caller must account for calls already in progress. The safe interface must also state whether callbacks can overlap or reenter a call holding an exclusive borrow. The normal-return and abort paths follow the declared [foreign boundary contract](errors.md#executing-an-abort-at-a-boundary). [Callbacks in Rust's C FFI](https://doc.rust-lang.org/nomicon/ffi.html#callbacks-from-c-code-to-rust-functions)

#### Unregistering a queued callback

Consider a single-threaded foreign library with space for one queued call. Registering supplies a function pointer and a context address. Enqueuing a byte saves both pointers, then returns to the caller. Unregistering stops new calls from being queued. A call already queued may still run once. This library returns `pending` until that call returns, then acknowledges release when the caller retries. Callbacks in this example cannot reenter the library.

| Call sequence | What the client can observe |
| --- | --- |
| Register a context with bias 100 and queue byte 42 | Queuing succeeds. A second enqueue fails while the slot is occupied. |
| Unregister before dispatch | Get `pending`. A new enqueue and a replacement registration both fail. The context must remain at its address. |
| Dispatch, then retry unregister | The callback reads its bias, increments its count, and returns 142. A second dispatch finds no work. The retry confirms release, and the client observes one invocation. |
| Reinitialize the same storage with bias 200 and register again | A new call with byte 42 returns 242. Unregistering with an empty queue confirms release immediately. |

An interval with no callback on the stack can still leave the address on loan. Freeing the context on the `pending` branch fails the safe usage check. Dropping the pending value can transfer the outstanding duty to a handler only if the handler keeps the context live until release. If the context lies inside a buffer, a safe client must account for this loan before an operation that could relocate its elements. A library can place the context in separate stable storage and allow an owner handle to move when the transfer preserves that address, the loan, and the duty to keep the storage live. The foreign binding establishes when the library has given up its last use. [Buffer growth](buffers.md#reserving-space-without-losing-the-buffer) · [Pending borrows](region-borrows.md#when-a-pending-operation-releases-a-borrow)

The [C caller and queue](../examples/check-queued-callback.c) and [Rust callback](../examples/queued-callback.rs) exercise this protocol through the native C ABI. The caller owns the queue and the context. Run these commands in a directory containing both files.

```sh
rustc --edition=2024 -C panic=abort -C opt-level=2 --emit=obj queued-callback.rs -o callback.o
cc -std=c11 -O2 check-queued-callback.c callback.o -o check-callback
./check-callback
```

## Selecting a foreign export

The build takes an explicit export description. Each entry selects a checked Sigmal function or adapter, gives its external name, and specifies the target calling convention and the representation of its arguments and result. A compile unit can return a function directly or expose it in a record. The build chooses which function to export in either case. The description is a build input and can come from any storage the build uses.

Export entries can use explicitly represented scalars and borrowed buffers. For a scalar, the description gives its target type and how to interpret its bits. For a buffer, it identifies the memory, the start and length representations, the length unit, the permitted accesses, and the duration of the borrow. The build rejects an export whose signature it cannot represent. An adapter can expose a record through scalars or a borrowed buffer. Passing a record directly requires an [explicit foreign record layout](#foreign-record-layout).

### Logical binding description

A build can receive the following information as structured values. A producer can store those values in a database, pass them through an API, or decode them from a file. The same checks apply in each case.

| Part | Meaning |
| --- | --- |
| Direction and endpoint | For an export, identify a checked compile-unit value and any field projections and static arguments selecting the adapter. For an import, identify the checked local declaration the external implementation will supply. |
| Target and external binding | Identify the target ABI, calling convention, external name, and optional version. A Wasm host import also identifies its import module. |
| Ordered signature | Give the external parameter representations in calling order and the result representation. Associate them with the adapter's checked parameter and result types. |
| Grants | For each borrowed range, give its memory identity or source, start argument, length argument and unit, required access, and lifetime. State the empty-range rule. |
| Execution | Identify the checked adapter or supplied handler responsible for converting a target call into the selected computation, and for returning its ABI result. |

A [safe wrapper's usage contract](ownership.md#ownership-at-a-compile-unit-boundary) must cover every access permitted by the foreign binding. For example, a wrapper over a retained-pointer call cannot publish a borrow that ends on return. An external C caller still uses the ordinary ABI signature and must satisfy the documented grant.

Here are three instances. `sum` denotes the checked adapter for the checksum function and its byte-reading handler. For the native import, the local wrapper describes the foreign call as an effect and supplies its result to the continuation when executed. All three bindings use unversioned lookup.

| Part | Native export | Native import | Bare wasm32 export |
| --- | --- | --- | --- |
| Endpoint | Export `sum` | Supply local foreign declaration `foreignSum` | Export `sum` |
| External binding | x86-64 System V C ABI, `checksum` | x86-64 System V C ABI, `checksum` | Wasm function export `checksum` |
| Arguments and result | `const uint8_t *data, size_t len` returning `uint32_t` | Same C declaration | `i32 offset, i32 len` returning `i32`, all interpreted as unsigned bits |
| Memory | Per-call pointer, beginning at `data` | Lend the memory named by `data` for this call | Instance linear memory defined and exported as `memory`, beginning at `offset` |
| Grant | Read `len` bytes until return. Permit null when `len = 0`. | Same grant, with no retention after return | Read `len` bytes until return under the [range rule](#exporting-a-checksum), including an empty range at a representable end offset. |

Resolve the endpoint and check its static arguments before comparing the ABI signature. Check that each grant refers to arguments and a memory present in that binding. Reject a missing selector, incompatible argument or result representation, or two competing definitions of the same external export in the same target namespace. For example, selecting a proof of a byte-range property where the descriptor requires a function returning a 32-bit word fails before linking. A valid unversioned native import still requires its author to match the foreign implementation's actual signature and memory contract.

### Serializing a binding description

A producer can pass one binding to a linker driver or a generator as a byte string. The form follows the table above, in the [deterministic CBOR subset of the proof package](checked-interfaces.md#a-portable-proof-package).

```cddl
binding = ["sigmal-binding", 1, direction: 0 / 1, endpoint: tstr,
           target: tstr, convention: tstr, name: tstr,
           import-module: [? tstr], version: [? tstr],
           [* parameter], result: representation,
           [* grant], handler: tstr]
parameter = representation / [9]

representation = [0, bytes: 1 / 2 / 4 / 8, signed: 0 / 1]
               / [4, bytes: 4 / 8, const: 0 / 1, representation]
               / [3, record]
               / [5, bytes: 4 / 8 / 16]
               / [7, bytes: 4 / 8, [* representation], result: representation]
               / [10, bytes: 16]

grant = [memory, start: uint, length: uint, unit: uint,
         access: 0 / 1, lifetime: 0 / 1, empty: 0 / 1]
memory = [0] / [1, tstr]
```

`direction` is 0 for an export and 1 for an import. `endpoint` and `handler` name checked declarations of the unit. Form 0 is an integer, form 4 a pointer to the given representation, and form 5 an IEEE 754 binary floating-point number, with the numbering of a [layout description](ffi-layout.md#serializing-a-layout). A grant names its start and length parameters by zero-based position and counts `unit` bytes per element. The length parameter must have an integer representation. Memory `[0]` is the storage the start pointer addresses. `[1, name]` is a Wasm linear memory with that export name, and the start parameter is then an integer offset. `access` is 0 to read and 1 to write. `lifetime` is 0 when access ends on return and 1 when the callee retains it. `empty` is 1 when a zero length permits any start value the convention can pass.

A reader rejects a binding that states a [version](#binding-a-version-on-each-target) for a target without symbol versions, or whose grant names a missing parameter, whose length parameter is not an integer, or whose memory form disagrees with the start parameter. Every pointer parameter needs a grant. A Wasm signature holds 32-bit and 64-bit integers and floating-point numbers only. Only a Wasm import names an import module.

The [Rust fixture](../examples/binding-description.rs) serializes the native and Wasm checksum exports. The native binding takes 101 bytes. The [checksum script](../examples/check-checksum.sh) uses the decoded bytes against both linked artifacts. For the shared library, the fixture prints a C caller whose prototype comes from the description. That caller links, runs, and receives 314 for the bytes 17, 42, and 255. For the Wasm module, the fixture finds the export named in the binding in the output of `wasm-objdump -x` and compares its type with `(i32, i32) -> i32`. It also requires a memory export named `memory`. Two changed descriptions fail. The native declaration with its parameters exchanged compiles on its own. Compiling it alongside the published C prototype diagnoses conflicting types for `checksum`. A Wasm binding with a 64-bit result disagrees with the module’s type. The reader also checks the grant before any call.

The checksum grant reads from parameter 0 for the byte count in parameter 1. A reader must check the full positions before converting them to host indices. On a 32-bit host, dropping the high bits would make `2^32` and `2^32 + 1` select those same two parameters. The script runs the binding reader on the host and in Wasm. Both accept the original grant, reject either oversized position and reject a floating-point offset or length even when it has the same width as the integer.

A [second script](../examples/check-scale-binding.sh) checks an import of `double scale(double, float)`. The caller generated from the native binding passes 1.5 and 2 to a C implementation and receives 3. A Wasm module that calls `scale` declares the import `env.scale` with type `(f64, f32) -> f64`, which the fixture compares with the binding. A binding that claims a `float` result fails both checks.

Form 3 passes a record by value, with the record form of a [layout description](ffi-layout.md#serializing-a-layout). The same script checks two imports on x86-64 System V. `area` takes a 16-byte record of two `uint32_t` and a `double`, which travels in [one integer and one vector register](ffi-layout.md#passing-records-by-value-on-x86-64-system-v). `total` takes a 24-byte record of three `uint64_t`, which travels in memory. For each, the fixture prints a struct declaration from the description, asserts its size, alignment, and offsets, and calls a C implementation that declares its own struct. The callers receive 13.5 and 9. A description that declares the second member as a `float` passes other bits in the same register, and its caller gets another result. Exchanging the `double` with the two integers is no control, because both orders use the same two registers.

At a Wasm boundary the wasm32 C convention lowers a record in one of two ways. A record that holds one scalar and nothing else is passed as that scalar. That covers a struct with one member, a struct that wraps such a struct, and an array of one element, provided the record has the size of its scalar. Every other record is passed as the `i32` address of a copy the caller owns. A function whose result is such a record takes that address as a leading parameter and returns nothing. Clang 20 compiles eight C functions that take or return a struct. The script compares each exported type with its binding. `one`, `nest`, and `arr1` take `f64`, `f64`, and `f32`. `two` and `size` take an address. `al` takes a `double` aligned to 16 bytes, so its record has 16 bytes and travels by address. `rone` returns `f64`, and `rsize` has type `(i32, i32) -> nil`. A description of `al` without its padding predicts `f64` and fails. Clang also passes a one-member union and a struct of one bit-field as a scalar, which the fixture does not yet describe. [Basic C ABI for WebAssembly](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md)

A [`long double`, a complex number, and a vector](ffi-layout.md#wide-floats-complex-numbers-and-vectors) cross by value as follows. On x86-64 System V, form 10 is the x87 `long double`, which the caller passes in memory. A complex number crosses as form 3 with the record of its real and imaginary parts. The script generates callers that declare a struct of two `double` and a struct of two `float`, and links them against C functions that take `_Complex double` and `_Complex float`. The callers receive 3 and 4, and the `long double` caller receives 3 for 1.5. A caller that passes two `double` where the function takes a `_Complex float` gets another result. In Wasm a binary128 parameter is two `i64` values, low half first, and a binary128 result returns through a leading address, so `long double ld(long double)` has type `(i32, i64, i64) -> nil`. A complex parameter is the address of its record, like any record of two members. Results follow the same forms. Callers for functions that return a `_Complex double`, a `_Complex float`, and a `long double` read both parts, or the value, as the C functions wrote them, and a caller that reads two `double` from the `_Complex float` result fails. A vector by value stays outside version 1, because its lowering follows the enabled features: Clang passes four `float` as four `f32` values by default and as one `v128` under `-msimd128`. A native target has the same dependence at 32 bytes. A [script](../examples/check-vector-by-value.sh) passes a [vector](../examples/vector-by-value.c) between objects that GCC 15 and Clang 20 build for x86-64, each with and without `-mavx`. All sixteen pairings agree on a 16-byte vector, and ten of the sixteen disagree on a 32-byte one. A binding therefore passes the address of a vector, whose [layout](ffi-layout.md#wide-floats-complex-numbers-and-vectors) is an array, and a later version may add the 16-byte case for the targets where it is tested.

Form 9 marks the start of a [variable argument list](#calling-a-c-function-with-a-variable-argument-list). It can occur only in the outer parameter list, after at least one fixed parameter. A result, pointer target or callback signature cannot contain an ellipsis. The remaining parameters describe the arguments of this one call after the default promotions. Each is a four- or eight-byte integer, a `double` or a pointer. A reader rejects a `float` or a second ellipsis there. The script generates a caller for `int32_t tally(float, int32_t, ...)` with one `int32_t` and one `double` after the ellipsis. Its prototype ends at the ellipsis, and it casts each trailing argument to the described type. The C implementation reads them with `va_arg` and returns the expected 2333. In Wasm the trailing arguments travel in a buffer whose address is the last parameter, so the import has type `(f32, i32, i32) -> i32`. A binding without the ellipsis predicts four value parameters and fails. On x86-64 no runtime control separates the orders of the trailing arguments, because an integer and a `double` use different registers either way.

Form 7 is a [callback](#callbacks-and-captured-values): a code address of eight bytes on the native target, or a table index of four bytes in Wasm, with the parameters and result of the function it names. The generated caller for `uint32_t apply(uint32_t (*)(uint32_t), uint32_t)` defines a callback that adds one, and the C implementation doubles what the callback returns, so the caller receives 8 for 3. A description that gives the callback a `double` parameter reads a register the implementation never set, and its caller gets another result. The Wasm export has type `(i32, i32) -> i32`, which cannot show the signature of the callback. The context a callback receives and the times it may run stay in the [usage contract](ownership.md#writing-and-publishing-a-usage-contract) of the endpoint.

Version 1 covers integer, floating-point, and data-pointer parameters, records by value, callbacks with fixed scalar parameters, and variable argument lists.

The [binding reader](../examples/binding-description.rs) uses the same [4,096-array allowance](checked-interfaces.md#how-deep-a-package-can-the-fixture-read) as the other CBOR fixtures. One test reads 2,047 nested native callback signatures. Each signature adds an array for the callback and another for its parameters. A second test follows a chain of callback results in Wasm, where each callback lowers to a table index. These tests exercise the reader alone. Compiling the generated C can impose additional limits.

### Checking a scalar export before emission

The [reference compiler](running-compiler.md#passing-a-floating-point-value-across-a-call) checks a requested scalar signature against the entry value. For example, `U64` and `Float64` occupy the same number of bits, but Wasm uses `i64` for one and `f64` for the other. A caller can request a bit-preserving conversion explicitly. The signature alone cannot insert one.

Suppose a bare wasm32 build requests a function with Sigmal type `U32 -> U32`. Both words cross the boundary as `i32` with unsigned interpretation. The producer below receives the checked `U32` and equality family `Eq` from `.exportInputs`. The build selects a field from the returned record and supplies any static arguments. [Producer source](../examples/scalar-exports.sigmal)

```sigmal
{{#include ../examples/scalar-exports.sigmal}}
```

| Field and static arguments | Outcome for the requested binding |
| --- | --- |
| `identity` with `U32`, exported as `id32` | Accept. Calling `id32` with 17 returns 17. |
| `zero`, exported as `zero32` | Accept. Calling `zero32` with 17 returns 0. |
| `identty` with `U32` | Reject at selection. The record has no such key. |
| `identity` with no static argument, or with the word value `0` | The first leaves the type parameter unapplied. The second supplies a word where a type is required. Neither entry checks. |
| `identity` with the signed type `I32` | Reject at signature checking. This specialization takes and returns signed words. The Wasm function type alone cannot detect this mismatch. |
| `certify`, or `zeroProof` | The first takes a word and returns equality evidence. The second is a witness of equality at zero. Neither has the requested function type. |

Before publishing the requested module, the build also checks its export names. Giving both accepted entries the name `id32` fails, as does giving one of them the name of an exported memory. Repeating the same entry would still repeat its name. One function can be exported under two different names. Each separately linked module has its own export names. [WebAssembly module validation](https://www.w3.org/TR/wasm-core-1/#valid-module)

The Agda fixture takes the two word types, unsigned zero, and equality and reflexivity at `U32` as checked dependencies. It uses ordinary record projection and application to check each selected term against `U32 -> U32`. If the descriptor supplies a transparent alias for `U32`, the checker must reduce it. A reduction allowance of zero leaves the check unfinished. An allowance of four suffices to accept it. [Scalar export fixture](../examples/ScalarExports.agda)

### Exporting a checksum

This compile unit returns a function that sums the bytes of a borrowed slice modulo 2³².

```sigmal
{{#include ../examples/checksum.sigmal}}
```

For this fixture the resolver supplies exactly seven fields in [`.checksumInputs`](../examples/checksum-inputs.sigmal). `U8` and `U32` are the standard unsigned types. `Bytes` is a shared slice of `U8`, and `M` is the result constructor of the selected memory handler. `widen : U8 -> U32` is exact. `wrapAdd : U32 -> U32 -> U32` adds modulo 2³². The `bytes` dictionary supplies the [ordered fold](collections.md#ordered-folds) with type `(U32 -> U8 -> U32) -> U32 -> Bytes -> M U32`. Here `Bytes` names the borrowed parameter. To pass bytes from a `ByteString` literal, the caller must supply a slice whose storage stays readable for the call. A target can implement them without an allocator.

Both builds select that returned function and give the adapter the external name `checksum`. The adapter lends the caller's region as `input`, runs the resulting computation with the memory handler, and returns the 32-bit result after the borrow ends. The seed is zero at the fold's accumulator type `U32`. An empty slice reaches the result without calling `step`. The [source-to-artifact test](compilation.md#running-the-checksum-from-sigmal-source) runs this unit and a second step whose result depends on the order of the bytes.

| Target | Caller-visible signature | Buffer contract |
| --- | --- | --- |
| Native target using its C ABI | `uint32_t checksum(const uint8_t *data, size_t len)` | `len` counts bytes starting at `data`. For a nonempty input, the caller supplies that many live, readable bytes. |
| Bare wasm32 | `(param i32 i32) (result i32)` | The parameters are an unsigned byte offset and byte count in the instance’s linear memory exported as `memory`. The result bits represent an unsigned 32-bit sum. |

For either export the caller keeps the bytes readable and unmodified until return. The function retains no access afterward. Bytes `17, 42, 255` yield `314`. An empty input yields `0` without a load, so the native example accepts a null pointer with length zero. For the Wasm example with memory size `s` in bytes, a valid range satisfies `offset ≤ s` and `len ≤ s − offset` in mathematical integers. This admits an empty range at a representable end offset and excludes ranges whose end would wrap in 32-bit arithmetic. A nonempty input also requires a grant for those bytes. The [one-page build fixture](compilation.md#a-memory-contract-for-the-checksum-fixture) identifies the caller's exchange buffer.

A Rust adapter for this native signature can return the seed as soon as `len` is zero, including when `data` is null. It can also pass an ordinary empty Rust slice to a shared implementation. Creating a Rust slice with `from_raw_parts` requires a non-null aligned pointer even at length zero. For a nonempty input, an adapter that uses that operation must meet its allocation and size preconditions as well as the C binding’s read grant. [Rust slice construction](https://doc.rust-lang.org/std/slice/fn.from_raw_parts.html)

### Exporting a pure byte list

An export can use the same pointer-and-length ABI for a parameter of the standard nominal type `List U8`. For this binding, the logical list contains the caller's bytes in increasing address order. The caller keeps that region initialized, readable, and unchanged until the call returns. The callee retains no access to it. Length zero supplies `List.Nil U8` without reading memory and permits a null native pointer. The Wasm range and grant rules above apply to the same bytes.

The [pure fold example](../examples/list-byte-fold.sigmal) returns `U32` without an effect handler. Its adapter walks the borrowed region while evaluating the checked list fold, so it need not allocate list nodes. This representation belongs to the selected export; ordinary `List U8` values keep their inductive meaning. The first compiler accepts a whole-input left fold with a `U32` or flat scalar record accumulator, or a direct scalar [right fold](../examples/list-byte-right-fold.sigmal); both return `U32`. Additional caller-supplied `U32` words follow the pointer and length, as in the [chunked example](../examples/list-byte-fold-words.sigmal); they may select the seed or affect the step. [Compiler support and limits](running-compiler.md#folding-a-pure-list-of-caller-bytes)

A function returning `List U8` can use the separate [buffered `list` export](running-compiler.md#writing-a-pure-byte-list-into-a-caller-buffer). The caller supplies a disjoint output range and a length slot. Up to 59 caller-supplied `U32` words may follow the input length and affect emitted bytes, branch conditions, or the initial state. The checked producer may emit zero or more bytes per input byte. On a short output, it reports the needed length without modifying output bytes. This adapter does not require a target allocator.

### Exporting a variant argument

An explicit [variant export](running-compiler.md#exporting-a-checked-variant) maps caller tag numbers to the constructor keys of one checked family. Its C boundary reads caller-owned nodes in child-before-parent order and writes each checked machine-scalar answer to caller-owned scratch storage. The result type is declared at the export boundary; the original entry form defaults to `U32`. Each node holds a tag and 64-bit field slots; a direct child slot names an earlier node. The entry validates tags, fields, and child references, and leaves the result untouched on invalid input or short scratch storage. This mapping is local to the export; it does not give the family a global foreign layout.

## Foreign record layout

A foreign interface that exposes a record directly must select a layout for the target. The layout maps each exposed field by its Sigmal key to a foreign representation and position within the object. The target layout determines the record’s size, alignment, and padding. For a scalar member it gives the byte offset and the placement alignment selected by the C declaration. A bit-field also needs its bit range and the byte order of the group containing it. The interface can name an ABI type that determines these facts, such as a C struct on a specified target. For a by-value parameter or result, the calling convention must also support passing that aggregate. For a borrowed record, the interface still specifies access and lifetime. [Member placement](ffi-layout.md#packing-or-aligning-one-member)

For example, `&{ tag : U8; len : U32; }` and `&{ len : U32; tag : U8; }` are the same [Sigmal record type](core/type-system.md#records-and-dependent-fields). Suppose the foreign interface selects this C layout on the x86-64 System V ABI.

```c
struct Header {
    uint8_t tag;
    uint32_t len;
};
```

The record occupies eight bytes with four-byte alignment. Byte 0 holds `tag`, bytes 1 through 3 are padding with no Sigmal field value, and bytes 4 through 7 hold `len` in little-endian order. Either Sigmal spelling maps `tag` to offset 0 and `len` to offset 4. Reversing the two fields in the C declaration preserves the size and alignment but changes both offsets, so that declaration is incompatible with this interface.

The build rejects a direct record binding if the layout is missing or the field mapping cannot be represented on the target. A new compiler can change the internal representation and convert fields at the boundary to preserve a published layout.

The [C struct and array layouts](ffi-layout.md) chapter derives offsets and array strides for x86-64 and wasm32. It also shows how to check an aggregate against a C declaration.

- <span id="checking-the-layout-of-a-borrowed-c-struct"></span>[Borrowing a C struct](ffi-layout.md#checking-the-layout-of-a-borrowed-c-struct)
- <span id="an-inline-record-inside-another-c-struct"></span>[Nesting one struct inside another](ffi-layout.md#an-inline-record-inside-another-c-struct)
- [Reading and passing a packed scalar struct](ffi-layout.md#reading-and-passing-a-packed-scalar-struct)
- [Borrowing a record with unsigned bit-fields](ffi-layout.md#borrowing-a-c-record-with-unsigned-bit-fields)
- [Borrowing an inline array](ffi-layout.md#a-fixed-length-array-inside-a-c-struct)
- [Reading a flexible array member](ffi-layout.md#reading-a-c-flexible-array-member)
- <span id="passing-records-by-value-on-x86-64-system-v"></span>[Passing records by value on x86-64 System V](ffi-layout.md#passing-records-by-value-on-x86-64-system-v)

### Encoding constructor values at a foreign boundary

For a given ABI, an adapter can map constructor keys to explicitly represented tags and payloads. For example, define a wire format for `Option U8` as exactly two bytes. The first byte is 0 for `None` or 1 for `Some`; the second is zero for `None` and the payload for `Some`. The caller grants read access to both initialized bytes. The decoder checks the range and these encodings before constructing a Sigmal value.

| Input bytes in hexadecimal | Result of this decoder |
| --- | --- |
| `00 00` | `Option.None U8` |
| `01 FF` | `Option.Some U8 255` |
| `02 FF` or `00 FF` | Encoding error under this wire contract. |

The adapter can return either the decoded option or an explicit decoding error. Different ABIs can choose different tags, padding, or failure conventions. A nominal identity carries no external tag assignment by itself. Changing a published tag value requires the same compatibility treatment as changing a published field offset. See the [encoder, decoder, and round-trip proof](option-wire.md) for a complete compile unit and tests of all two-byte inputs.

An unbounded `Nat` also needs an explicit representation. A scalar export that promises a `uint32_t` result must establish the value fits or expose an error path. For example, 4,294,967,295 fits, and 4,294,967,296 does not. Taking the low 32 bits is valid only for an interface promising that conversion. [Integer conversions](core/numbers.md#integer-conversions)

The [checked integer program export](running-compiler.md#running-a-checked-integer-program) uses a tag byte followed by a shortest little-endian `Nat` constructor payload. Tag `0` selects `Int.Nonnegative`; tag `1` selects `Int.NegativeStep`, whose payload is one less than the negative magnitude. For example, `[0]` represents zero and `[1]` represents −1. The generated entry validates this encoding before evaluation and reports malformed input through its status.

## Published ABI versions

For a given target, a published ABI version fixes the mapping from each exposed field key to its foreign representation and position, together with the record’s size and alignment. For a bit-field, this fixes which bits encode its value and which access rights the caller must grant. Every implementation offering that version must honor those mappings for both arguments and results. Reordering independent fields in Sigmal is compatible if the foreign layout stays the same. Moving a field in the published layout requires a distinct ABI version.

For the header above, suppose version 1 puts `len` at offset 4 and version 2 puts it at offset 0. Both records still occupy eight bytes with four-byte alignment. A library can offer both versions. Its version 1 adapter reads the old argument layout, passes the named values to the new implementation, and writes the result in the old layout.

When a caller requires a version, its [foreign import description](#binding-a-foreign-import) selects it. For example, a target can use distinct external names such as `update_header_v1` and `update_header_v2`. An old caller can then link to the adapter under its original name. A successful name lookup alone cannot verify the field offsets of a foreign binary that claims to implement that version.

A published calling contract also protects an existing caller's use of the function. Changing a calling convention, strengthening a precondition, or weakening a promised lifetime guarantee can break a caller even when all the scalar widths stay the same. For example, a provider that used to finish reading a borrowed buffer before returning cannot start retaining its pointer under the old contract. To keep offering that version, use an adapter that meets the original lifetime guarantee. Otherwise publish the incompatible contract under a distinguishable version.

### Binding a version on each target

Only an ELF target can bind a version to a symbol. There the `version` of a [binding description](#serializing-a-binding-description) names a symbol version, and the import refers to `name@version`. A binding without a version takes the default definition. The [scale script](../examples/check-scale-binding.sh) builds a shared library that defines `scale@V1` and the default `scale@@V2`, whose result is larger by one. The caller generated for V1 receives 3, and the callers for V2 and for no version receive 4. A V1 caller that expects 4 fails, and a caller for V3 does not link. The script ran on x86-64 Linux with GCC 15 and GNU ld. Clang 20 assembles the same reference for FreeBSD and for AArch64 Linux, which nothing here linked or ran. [Symbol versioning in the GNU linker](https://sourceware.org/binutils/docs/ld/VERSION.html)

Mach-O, PE, and Wasm have no version on a symbol, and Clang rejects the `.symver` directive for macOS, Windows, and wasm32. A reader rejects a binding that states a version for such a target. There a provider publishes a version through the external name, such as `update_header_v2`, or through the Wasm import module, and the binding names that directly. A library-wide version, such as a Mach-O compatibility version or an ELF soname, selects a file and belongs to the build that links it.
