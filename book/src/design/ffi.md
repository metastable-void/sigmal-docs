# Foreign function interface

The foreign function interface (FFI) is the boundary at which Sigmal code and code outside Sigmal exchange calls or data. It can be used by a hosted program calling an OS library, by a freestanding program calling a board vendor's routine, or by foreign code calling an exported Sigmal function.

An effectful foreign call follows the [handler rule](effects.md). For example, a Sigmal wrapper around a foreign device routine that returns a byte can expose a computation of type `M U8`. Constructing that computation is pure. The target invokes the foreign routine when it executes the computation and passes the returned byte to the continuation. The foreign calling convention still governs how the routine returns that byte.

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

In the [Agda value model](../examples/CStringLiteral.agda), scanning an encoded string followed by any suffix recovers both. Conversely, encoding a successful result and appending its suffix reconstructs the input. The scan fails exactly when the input contains no zero. Requiring an empty suffix gives the same result as checked literal replay for every input.

A binding must interpret the count according to the actual foreign function. For example, C’s `snprintf` returns the payload length it would have written with sufficient capacity. The count excludes the final terminator. A negative return reports failure. To receive the complete output, require a nonnegative return smaller than the capacity, then take that many bytes plus the terminator. Formatting the three octets `41 00 42` into two bytes leaves `41 00` and returns 3. A scan alone would accept `c"A"` and lose the truncation. With capacity four the same call writes all four bytes in the last table row. [C11 draft, §7.21.6.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=343)

The [Rust caller](../examples/c-string-buffer.rs) exercises both buffer sizes, a zero-capacity call, and a complete payload containing `FF`. On x86-64 Linux it passed against both glibc and musl. Run `rustc --edition=2024 c-string-buffer.rs -o check-buffer` and `./check-buffer` in a scratch directory containing the fixture. [Rust’s bounded C-string readers](https://doc.rust-lang.org/core/ffi/struct.CStr.html#method.from_bytes_until_nul)

### Passing a Boolean or decoding a numeric flag

Consider three exports. The native C function `uint32_t from_bool(_Bool flag)` returns 0 for false and 1 for true. The native `uint32_t decode_byte(uint8_t code)` and the bare Wasm `decode_word : (i32) -> i32` each accept a numeric code. Their Sigmal decoders return `Result Bool Unit`. Input 0 gives `Ok` carrying `Bool.False`, input 1 gives `Ok` carrying `Bool.True`, and every other value of the input type gives `Err` carrying `unit`. The two export adapters report these outcomes as the words 0, 1, and 2 respectively.

| Original unsigned value | C call to `from_bool` | C call to `decode_byte` after conversion to `uint8_t` | Direct Wasm call to `decode_word` |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 |
| 2 or 255 | 1 | 2 | 2 |
| 256 | 1 | 0 | 2 |
| 257 | 1 | 1 | 2 |

At a prototyped C call, converting the integer 256 to `_Bool` gives true. Converting it to `uint8_t` gives zero. Each native callee receives the converted value. A Wasm caller passing 256 to the word export supplies all 32 bits, so validating only the low byte would incorrectly accept it. These bindings choose their own encodings for the Sigmal constructors. [C11 draft, Boolean and unsigned conversions](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=69) · [WebAssembly numeric types](https://www.w3.org/TR/2024/CR-wasm-core-2-20241217/#syntax-numtype)

Sigmal rejects the literal `256` at an expected type of `U8`. If the caller already holds `256` as a `Nat`, a checked conversion to `U8` returns `Err` before the byte export is called. [Integer conversions](core/numbers.md#integer-conversions)

The [fixture](../examples/flag-bindings.txt) pairs a C11 caller with Rust exports on x86-64 System V. The `_Bool` binding uses a Rust `bool` parameter. The decoders take `u8` or `u32` and check the code before constructing a Boolean. Only `00` and `01` are valid Rust `bool` bit patterns. The caller tests every byte and five wider values. The Wasm assertions call the word export directly, including with the high bit set. Both targets passed at optimization levels 0 and 2. [Rust Boolean representation](https://doc.rust-lang.org/reference/types/boolean.html#bit-validity)

To replay the native case, run `split-file flag-bindings.txt inputs` and use the following commands in `inputs`.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -C panic=abort -C opt-level=2 flags.rs -o flags.o
cc -std=c11 -O2 caller.c flags.o -o check-flags
./check-flags
```

For bare Wasm, add `--target wasm32-unknown-unknown` to the Rust command and link the object with `wasm-ld --no-entry --export=decode_word flags.o -o flags.wasm`. Disassemble the module with `wasm-dis flags.wasm -o flags.wat`. Append `word-assertions.wast` to the module text and run the combined script with `wasm-shell`.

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

### Checking a scalar export before emission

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
&{ ... } = .checksumInputs;
step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
\ (input : Bytes) -> M U32 = bytes.foldLeft step 0 input
```

For this fixture the resolver supplies exactly seven fields in `.checksumInputs`. `U8` and `U32` are the standard unsigned types. `Bytes` is a shared slice of `U8`, and `M` is the result constructor of the selected memory handler. `widen : U8 -> U32` is exact. `wrapAdd : U32 -> U32 -> U32` adds modulo 2³². The `bytes` dictionary supplies the [ordered fold](collections.md#ordered-folds) with type `(U32 -> U8 -> U32) -> U32 -> Bytes -> M U32`. Here `Bytes` names the borrowed parameter. To pass bytes from a `ByteString` literal, the caller must supply a slice whose storage stays readable for the call. A target can implement them without an allocator.

Both builds select that returned function and give the adapter the external name `checksum`. The adapter lends the caller's region as `input`, runs the resulting computation with the memory handler, and returns the 32-bit result after the borrow ends. The seed is zero at the fold's accumulator type `U32`. An empty slice reaches the result without calling `step`.

| Target | Caller-visible signature | Buffer contract |
| --- | --- | --- |
| Native target using its C ABI | `uint32_t checksum(const uint8_t *data, size_t len)` | `len` counts bytes starting at `data`. For a nonempty input, the caller supplies that many live, readable bytes. |
| Bare wasm32 | `(param i32 i32) (result i32)` | The parameters are an unsigned byte offset and byte count in the instance’s linear memory exported as `memory`. The result bits represent an unsigned 32-bit sum. |

For either export the caller keeps the bytes readable and unmodified until return. The function retains no access afterward. Bytes `17, 42, 255` yield `314`. An empty input yields `0` without a load, so the native example accepts a null pointer with length zero. For the Wasm example with memory size `s` in bytes, a valid range satisfies `offset ≤ s` and `len ≤ s − offset` in mathematical integers. This admits an empty range at a representable end offset and excludes ranges whose end would wrap in 32-bit arithmetic. A nonempty input also requires a grant for those bytes. The [one-page build fixture](compilation.md#a-memory-contract-for-the-checksum-fixture) identifies the caller's exchange buffer.

A Rust adapter for this native signature can return the seed as soon as `len` is zero, including when `data` is null. It can also pass an ordinary empty Rust slice to a shared implementation. Creating a Rust slice with `from_raw_parts` requires a non-null aligned pointer even at length zero. For a nonempty input, an adapter that uses that operation must meet its allocation and size preconditions as well as the C binding’s read grant. [Rust slice construction](https://doc.rust-lang.org/std/slice/fn.from_raw_parts.html)

## Foreign record layout

A foreign interface that exposes a record directly must select a layout for the target. The layout maps each exposed field by its Sigmal key to a foreign representation and byte offset. It determines the record’s size, alignment, and padding. The interface can name an ABI type that determines these facts, such as a C struct on a specified target. For a by-value parameter or result, the calling convention must also support passing that aggregate. For a borrowed record, the interface still specifies access and lifetime.

For example, `&{ tag : U8; len : U32; }` and `&{ len : U32; tag : U8; }` are the same [Sigmal record type](core/type-system.md#records-and-dependent-fields). Suppose the foreign interface selects this C layout on the x86-64 System V ABI.

```c
struct Header {
    uint8_t tag;
    uint32_t len;
};
```

The record occupies eight bytes with four-byte alignment. Byte 0 holds `tag`, bytes 1 through 3 are padding with no Sigmal field value, and bytes 4 through 7 hold `len` in little-endian order. Either Sigmal spelling maps `tag` to offset 0 and `len` to offset 4. Reversing the two fields in the C declaration preserves the size and alignment but changes both offsets, so that declaration is incompatible with this interface.

The build rejects a direct record binding if the layout is missing or the field mapping cannot be represented on the target. A new compiler can change the internal representation and convert fields at the boundary to preserve a published layout.

### Checking the layout of a borrowed C struct

Consider a binding that borrows a whole, read-only C struct. The description identifies the target ABI and lists the C members in declaration order, with a C type and a resolved Sigmal field key for each. A cross-compiler can take those facts from its target profile. For example, the C member `count` below maps to the Sigmal key `length`. Its type is the target’s unsigned carrier for `size_t`, supplied here as `.target.Word`. The other fields map to `tag : U8` and `flags : U16`. The caller keeps a live, aligned object readable throughout the borrow. [Target-sized word types](checked-interfaces.md#replaying-a-proof-about-a-target-sized-word)

```c
struct Row { uint8_t tag; size_t count; uint16_t flags; };
```

This rule covers nonempty structs of unsigned 8-, 16-, 32-, or 64-bit integer members with ordinary alignment. Visit the members in **C declaration order**, using each member’s size and alignment from the target ABI. Start at offset zero. For each member, round the current offset up to a multiple of its alignment, record that offset under its mapped key, and advance by its size. The struct takes the greatest member alignment. Round the final offset up to that alignment to get its size and the stride between successive array elements. Compute exact byte counts and check that the resulting layout fits the target’s object-size limits. These examples use little-endian representations on both targets. [x86-64 System V data layout](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex) · [WebAssembly C ABI data layout](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#data-representation)

| Target for `Row` | `size_t` bytes | `tag` offset | `length` offset | `flags` offset | Struct alignment | Array stride |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| x86-64 System V LP64 | 8 | 0 | 8 | 16 | 8 | 24 |
| Bare wasm32, Basic C ABI | 4 | 0 | 4 | 8 | 4 | 12 |

In the tested wasm32 Clang build, `size_t` is `unsigned long` and `uint32_t` is `unsigned int`. Both store a 32-bit unsigned value. The foreign declaration keeps its C types, and the binding selects `U32` for the Sigmal value of `length`. [WebAssembly C scalar types](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#data-representation)

For this whole-record binding, check that every member and field participates exactly once. Compare the checked carrier and its selected representation for each key. If the description supplies offsets, size, or alignment, compare them with the derived facts. A claimed `tag` offset of 1 fits inside either struct and has the right byte alignment, but the C declaration places it at 0. Reordering the Sigmal fields preserves the mapping. Changing the C order to `count, flags, tag` puts `length` at 0 and changes the stride to 16 or 8 respectively. Only the mapped field bytes determine the Sigmal value.

The C fixture obtains offsets with `offsetof` and checks member types, `sizeof`, and `_Alignof` against the description. A second struct with members of widths 1, 2, 1, and 4 has offsets 0, 2, 4, and 8. Exchanging the keys of the two byte fields keeps all C offsets intact but fails the published mapping. A byte followed by a 64-bit unsigned field puts that field at offset 8 even on wasm32. The examples exercise per-member alignment and trailing padding. Special layout attributes, bit-fields, and unions need their own layout rules. A by-value call also needs [aggregate classification](#passing-records-by-value-on-x86-64-system-v). [C11 conformance fixture](../examples/check-record-layout.c)

Run the native check on x86-64 Linux and the Wasm check with Clang, LLD, and WABT. The Wasm export returns zero. Selecting the other target’s word width makes each check return 1.

```sh
cc -std=c11 -O2 -DPROFILE_WORD=u64 -DNATIVE_CALLER check-record-layout.c -o check-layout
./check-layout
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -DPROFILE_WORD=u32 \
    -c check-record-layout.c -o layout.o
wasm-ld --no-entry --export=check_layout layout.o -o layout.wasm
wasm-interp layout.wasm --run-all-exports
```

### An inline record inside another C struct

Suppose a C caller lends two consecutive values of this type. `Row` has the layout above, with its C member `count` mapped to the Sigmal key `length`.

```c
struct Envelope { uint8_t tag; struct Row row; uint8_t last; };
```

Check an inline member’s layout before placing it in its parent. Use its alignment to place the member and advance by its **complete size**, including trailing padding. Repeat for any finite nesting of the supported structs. Resolve field keys within each record. For example, `e.tag` selects the outer byte, and `e.row.tag` selects a byte inside `Row`. The offset of `e.row.length` is the sum of the offsets of `row` in `Envelope` and `count` in `Row`. [WebAssembly C aggregate layout](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#data-representation) · [x86-64 System V data layout](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

| Byte position from the start of the two-element array | x86-64 LP64 | wasm32 |
| --- | ---: | ---: |
| First envelope’s `row` | 8 | 4 |
| First envelope’s `last` | 32 | 16 |
| Second envelope’s start | 40 | 20 |
| Second envelope’s `row.length` | 56 | 28 |

Putting `last` immediately after `row.flags` would place it at byte 26 or 14, inside the first row’s trailing padding. The fixture rejects both layouts. It also checks a different inner declaration with `flags` first and `tag` last. The replacement has the same size and alignment as the original row. Every outer member stays at its original offset. Checking the inner field mapping detects the change. To read at the computed offset, the caller’s grant must keep the second envelope live, aligned, and readable. [C layout fixture](../examples/check-record-layout.c)

The binding retains the declared C member type and the checked Sigmal field type. For instance, a second C struct tag in the same scope can declare identical members and still designate a distinct type. On the Sigmal side, constructing a branded row uses the brand named by the checked interface. [C11 draft, §6.7.2.3](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=137) · [Nominal records](core/kernel-inductives.md#expansion-of-a-nominal-record)

### Passing records by value on x86-64 System V

For an ordinary, unpacked C struct on the x86-64 System V LP64 target, the call depends on the representations of its fields and the registers available at that point in the signature. Consider two fixed-argument functions.

```c
{{#include ../examples/check-aggregates.c:signatures}}
```

`Sample` occupies 16 bytes with alignment 8. The ABI classifies its first eight bytes as SSE and its next eight as INTEGER. Changing `count` to a second `double` preserves size, alignment, and offsets but changes the second class to SSE. A binding that checks only offsets would miss the incompatible call.

| Function | Arguments at entry | Result on return |
| --- | --- | --- |
| `bump` | `s.value` in `xmm0`, `s.count` in `rdi`, `bias` in `xmm1`. | `value` in `xmm0`, `count` in `rax`. |
| `capture` | The caller supplies the result address in `rdi`. Arguments `a` through `e` take `rsi`, `rdx`, `rcx`, `r8`, and `r9`. The whole `Sample` goes on the stack. The trailing `scale` uses `xmm0`. | The callee writes the 24-byte `Snapshot` to the supplied storage and returns that address in `rax`. |

`Snapshot` has three eight-byte fields and is a MEMORY-class result on this target. In `capture`, the hidden result pointer counts toward the integer argument registers. With no integer register left for `s.count`, the ABI rolls back the tentative assignment of `s.value` to `xmm0`. The next argument, `scale`, can use that register. The C parameter `s` still has by-value semantics. [x86-64 psABI, parameter passing and return values](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

An LLVM adapter can express `capture` with a `void` IR return, an `sret` pointer for the result, and a `byval` pointer for the stack argument. The caller and definition must agree on the ABI-affecting attributes and alignment. Splitting `s` into independent `double` and integer parameters would take `s.value` in `xmm0` and move `scale` to `xmm1`. A C caller using this declaration puts `scale` in `xmm0`. The target backend implements the machine-level return in `rax`. These rules apply to this C ABI. A bare Wasm export needs its own external signature. [LLVM parameter attributes](https://llvm.org/docs/LangRef.html#parameter-attributes)

The conformance caller checks both layouts, then calls both functions. Its `bump` provider adds the bias to the value and increments the count. Its `capture` provider copies the value and scale and adds `10000*a + 1000*b + 100*c + 10*d + e` to the count, using unsigned 64-bit arithmetic. A count above 2³² detects truncation, and the five decimal place values distinguish the integer argument positions. The caller exits zero when both records contain the expected fields. [Complete C11 caller](../examples/check-aggregates.c)

### Encoding constructor values at a foreign boundary

For a given ABI, an adapter can map constructor keys to explicitly represented tags and payloads. For example, define a wire format for `Option U8` as exactly two bytes. The first byte is 0 for `None` or 1 for `Some`; the second is zero for `None` and the payload for `Some`. The caller grants read access to both initialized bytes. The decoder checks the range and these encodings before constructing a Sigmal value.

| Input bytes in hexadecimal | Result of this decoder |
| --- | --- |
| `00 00` | `Option.None U8` |
| `01 FF` | `Option.Some U8 255` |
| `02 FF` or `00 FF` | Encoding error under this wire contract. |

The adapter can return either the decoded option or an explicit decoding error. Different ABIs can choose different tags, padding, or failure conventions. A nominal identity carries no external tag assignment by itself. Changing a published tag value requires the same compatibility treatment as changing a published field offset. See the [encoder, decoder, and round-trip proof](option-wire.md) for a complete compile unit and tests of all two-byte inputs.

An unbounded `Nat` also needs an explicit representation. A scalar export that promises a `uint32_t` result must establish the value fits or expose an error path. For example, 4,294,967,295 fits, and 4,294,967,296 does not. Taking the low 32 bits is valid only for an interface promising that conversion. [Integer conversions](core/numbers.md#integer-conversions)

## Published ABI versions

For a given target, a published ABI version fixes the mapping from each exposed field key to its foreign representation and byte offset, together with the record’s size and alignment. Every implementation offering that version must honor those mappings for both arguments and results. Reordering independent fields in Sigmal is compatible if the foreign layout stays the same. Moving a field in the published layout requires a distinct ABI version.

For the header above, suppose version 1 puts `len` at offset 4 and version 2 puts it at offset 0. Both records still occupy eight bytes with four-byte alignment. A library can offer both versions. Its version 1 adapter reads the old argument layout, passes the named values to the new implementation, and writes the result in the old layout.

When a caller requires a version, its [foreign import description](#binding-a-foreign-import) selects it. For example, a target can use distinct external names such as `update_header_v1` and `update_header_v2`. An old caller can then link to the adapter under its original name. A successful name lookup alone cannot verify the field offsets of a foreign binary that claims to implement that version.

A published calling contract also protects an existing caller's use of the function. Changing a calling convention, strengthening a precondition, or weakening a promised lifetime guarantee can break a caller even when all the scalar widths stay the same. For example, a provider that used to finish reading a borrowed buffer before returning cannot start retaining its pointer under the old contract. To keep offering that version, use an adapter that meets the original lifetime guarantee. Otherwise publish the incompatible contract under a distinguishable version.

The serialized syntax for binding and layout descriptions and the version-binding mechanisms supported on each target remain open.
