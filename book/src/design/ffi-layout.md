# C struct and array layouts

A C binding maps each exposed Sigmal field to a member of a target type. The [header example](ffi.md#foreign-record-layout) gives the mapping for a single struct. The examples below check a borrowed aggregate’s layout and show how an ABI passes records by value.

## Checking the layout of a borrowed C struct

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

The C fixture obtains offsets with `offsetof` and checks member types, `sizeof`, and `_Alignof` against the description. A second struct with members of widths 1, 2, 1, and 4 has offsets 0, 2, 4, and 8. Exchanging the keys of the two byte fields keeps all C offsets intact but fails the published mapping. A byte followed by a 64-bit unsigned field puts that field at offset 8 even on wasm32. The examples exercise per-member alignment and trailing padding. A [packed scalar struct](#reading-and-passing-a-packed-scalar-struct) selects byte placement explicitly. A [borrowed bit-field record](#borrowing-a-c-record-with-unsigned-bit-fields) also needs a mapping from keys to bits. A [union binding](#borrowing-a-c-union) places every alternative at offset zero. A by-value call also needs [aggregate classification](#passing-records-by-value-on-x86-64-system-v). [C11 conformance fixture](../examples/check-record-layout.c)

Run the native check on x86-64 Linux and the Wasm check with Clang, LLD, and WABT. The Wasm export returns zero. Selecting the other target’s word width makes each check return 1.

```sh
cc -std=c11 -O2 -DPROFILE_WORD=u64 -DNATIVE_CALLER check-record-layout.c -o check-layout
./check-layout
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -DPROFILE_WORD=u32 \
    -c check-record-layout.c -o layout.o
wasm-ld --no-entry --export=check_layout layout.o -o layout.wasm
wasm-interp layout.wasm --run-all-exports
```

## Reading and passing a packed scalar struct

A binding can select the GNU C whole-struct `packed` layout on x86-64 System V LP64 and wasm32 Basic C ABI. For nonempty structs of unsigned integer members of 1, 2, 4, or 8 bytes, with ordinary nonvolatile, nonatomic access and no other layout attributes, use the [member mapping](#checking-the-layout-of-a-borrowed-c-struct) above with a placement alignment of one byte. Place the members consecutively in C declaration order. The struct has alignment one and its stride is the sum of the member sizes. Keep each member’s scalar type, natural alignment, and target byte order in the binding. [GCC’s packed attribute](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/Common-Type-Attributes.html) · [Rust type layout](https://doc.rust-lang.org/reference/type-layout.html#the-alignment-modifiers)

| C type | Members in declaration order, with byte offsets | Size and alignment |
| --- | --- | --- |
| `Row` | `uint8_t tag` at 0, `uint32_t count` at 1, `uint16_t flags` at 5 | 7 bytes, alignment 1 |
| `CountFirst` | `uint32_t count` at 0, `uint16_t flags` at 4, `uint8_t tag` at 6 | 7 bytes, alignment 1 |

The [C caller and Rust provider](../examples/packed-row.txt) include a read-only handler for an array of initialized `Row` objects. The caller keeps those objects live and stable and lends a separate, naturally aligned output word. The handler checks `index < extent / 7` before computing an address. It then copies `count` by value using a raw field address and an unaligned read. A borrow of the parent guarantees only byte alignment. Forming a naturally aligned reference to the word requires evidence about its address. [Rust’s unaligned read](https://doc.rust-lang.org/core/ptr/fn.read_unaligned.html#on-packed-structs)

With an eight-byte-aligned base, the first two counts start at offsets 1 and 8. Both reads succeed. With a 13-byte grant, requesting the second row fails and leaves the output unchanged because this handler requires the whole seven-byte row. An index of `SIZE_MAX` also fails before multiplication. The generated LLVM load of `count` uses `align 1` on both targets. Changing the Rust raw address to an ordinary reference produces diagnostic E0793. [Rust diagnostic E0793](https://doc.rust-lang.org/error_codes/E0793.html)

For a by-value call, classify the declared aggregate on the selected ABI. On x86-64 System V, `Row` contains members at offsets that violate their natural alignment, so it has class MEMORY. In `advance(Row, uint32_t)`, the input row goes on the stack. The caller reserves seven writable bytes at alignment one, separate from the input copy, and passes that result address in `rdi` and the step in `esi`. The callee fills the seven result bytes and returns the address in `rax`. For `echo_count_first(CountFirst)`, all three members lie at naturally aligned offsets within the aggregate. Its seven bytes travel in one INTEGER register in each direction. This classification uses the declared offsets even when a particular object happens to start at an aligned address. [System V AMD64 argument and return classification](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

On wasm32 Basic C ABI, both results go to caller-provided storage and both by-value inputs arrive through a pointer to an argument copy. The linked Wasm function `advance` takes three `i32` parameters for result address, argument address, and step. `echo_count_first` takes the first two. Both have an empty Wasm result list. The C caller checks every returned field, including a count that wraps from `UINT32_MAX` to 2. [WebAssembly C calls](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#function-arguments-and-return-values)

To replay the checks, run `split-file packed-row.txt parts` in a scratch directory, then run the following in `parts`. The x86-64 Linux process and the Wasm export both returned zero with rustc 1.100.0. The native caller was tested with GCC 15.2 and Clang 20.1.8, and the Wasm caller with Clang and LLD 20.1.8.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 provider.rs -o provider.o
cc -std=c17 -O2 -DNATIVE_CALLER caller.c provider.o -o check-packed
./check-packed

rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 provider.rs -o provider-wasm.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c17 -O2 -c caller.c -o caller-wasm.o
wasm-ld --no-entry --export=check_packed caller-wasm.o provider-wasm.o -o packed.wasm
wasm-interp packed.wasm --run-all-exports
```

## Packing or aligning one member

For a borrowed C struct, derive placement from each member’s declaration. The rules below cover addressable 8-, 16-, 32-, and 64-bit unsigned members on x86-64 System V LP64 and wasm32 Basic C ABI, with default struct layout options and nonatomic, nonvolatile accesses. A [packing pragma](#a-packing-pragma-around-member-requests) adds one more step. A typedef that changes alignment requires layout facts for that case.

- Start with the member’s ordinary target alignment. A C `_Alignas(0)` has no effect. Each nonzero request must be valid for a member on this target. Use the strictest such request and reject it if it would weaken the ordinary alignment. [WG14 alignment rules, §6.7.5](https://open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=145) · [C17 correction for member declarations](https://www.open-std.org/jtc1/sc22/wg14/issues/c11c17/issue0444.html)
- With GNU member attributes, `packed` alone places the member on a byte boundary. A supported numeric `aligned(N)` alone uses the greater of `N` and the member’s natural alignment. With both `packed` and `aligned(N)` on the member, use the supported power-of-two alignment `N`. For a four-byte word, `packed, aligned(2)` permits placement at offset 2. Writing `_Alignas(2)` alone on the same word fails the C alignment constraint on these targets. [GNU member attributes](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/Common-Variable-Attributes.html)

```c
struct MemberRow {
    uint8_t tag;
    uint32_t small __attribute__((packed));
    uint16_t flags;
    _Alignas(16) uint32_t count;
    uint8_t last;
};
```

Round each member’s start up to its placement alignment and advance by its scalar size. Round the final size up to the strictest member alignment. On both profiles this gives a 16-byte-aligned row and a 32-byte array stride. The four-byte `count` starts at 16, so `last` fits at 20. [x86-64 System V aggregate layout](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex) · [WebAssembly C aggregate layout](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#data-representation)

| Declaration checked by the C caller | `tag` | `small` | `flags` | `count` | `last` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `MemberRow` | 0 | 1 | 6 | 16 | 20 |
| Omit `packed` from `small` | 0 | 4 | 8 | 16 | 20 |
| Give `small` the GNU attributes `packed, aligned(2)` | 0 | 2 | 6 | 16 | 20 |
| Pack the entire struct and keep `_Alignas(16)` on `count` | 0 | 1 | 5 | 16 | 20 |

All four declarations have size 32 and alignment 16 on the tested targets. The caller checks the offsets before invoking the adapter. The last row shows why a checker must validate even the fields a particular operation never accesses. [C declarations and Rust adapter](../examples/packed-row.txt)

The fixture’s `copy_count` copies `small` into `count` in one array element. Its raw entry checks the base alignment and requires `index < extent / 32` before calculating the byte offset. A successful call also requires a live array in one allocation, initialized source bytes, and permission to write the destination. Rust reads the packed word by value and writes the destination at its natural alignment. In the two-byte-aligned variant, offset 2 in a 16-byte-aligned row always misses a four-byte boundary. With `-DCHECK_PACKED_POINTER -Werror=address-of-packed-member`, GCC and Clang reject the fixture function that returns `&row->small` as a `uint32_t *`. The two Rust adapters emit a four-byte LLVM load with `align 1` and a four-byte store with `align 4`. Neither accesses padding.

A base eight bytes past a 16-byte boundary fails the whole-row check even though it could support a four-byte store. A 63-byte grant cannot supply row 1, and an index whose stride multiplication would wrap to zero fails before multiplication. The [packed-struct replay](#reading-and-passing-a-packed-scalar-struct) exercises these cases on both targets.

### A packing pragma around member requests

A binding records the `#pragma pack` value in effect at the struct’s declaration together with each member’s own requests. On the same two profiles, derive a member’s placement alignment in two steps.

1. Combine the member’s requests. Take the greatest of its C `_Alignas` values and GNU `aligned` values. Without `packed`, also include the natural alignment. With `packed` and no request, use 1.
2. With `#pragma pack(N)` in effect, use the smaller of `N` and the result of step 1.

The struct’s alignment is the strictest placement alignment among its members. Its size rounds up to that alignment.

Each row below declares `uint8_t tag`, then `word`, then `uint16_t flags`. The cells give the offset of `word`, the offset of `flags`, and the struct’s size.

| Declaration of the four-byte `word` | No pragma | `pack(1)` | `pack(2)` | `pack(4)` |
| --- | --- | --- | --- | --- |
| `uint32_t word` | 4, 8, 12 | 1, 5, 7 | 2, 6, 8 | 4, 8, 12 |
| `_Alignas(8)` or GNU `aligned(8)` | 8, 12, 16 | 1, 5, 7 | 2, 6, 8 | 4, 8, 12 |
| GNU `packed` | 1, 6, 8 | 1, 5, 7 | 1, 6, 8 | 1, 6, 8 |
| GNU `packed, aligned(2)` | 2, 6, 8 | 1, 5, 7 | 2, 6, 8 | 2, 6, 8 |
| `_Alignas(8)` with GNU `packed, aligned(2)` | 8, 12, 16 | 1, 5, 7 | 2, 6, 8 | 4, 8, 12 |

The pragma differs from the GNU `packed` attribute on the whole struct. In the [member table above](#packing-or-aligning-one-member), the packed struct keeps `count` at offset 16 under `_Alignas(16)`. Under `pack(1)` the same request places `word` at offset 1. Two requests on one member combine by maximum, so `_Alignas(8)` with `aligned(2)` places `word` at 8 and `aligned(2)` alone leaves it at 4. After `#pragma pack(pop)`, a later struct uses step 1 alone. [GCC structure-layout pragmas](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/Structure-Layout-Pragmas.html)

The [C fixture](../examples/pragma-pack.c) checks every cell above with static assertions for all offsets, the struct’s size, and its alignment. GCC 15.2.0 and Clang 20.1.8 accept all of them for x86-64 Linux, and Clang accepts them for wasm32. Run these commands from a copy of the fixture.

```sh
cc -std=c11 -Wall -Wextra -Werror -fsyntax-only pragma-pack.c
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -Wall -Wextra -Werror \
    -fsyntax-only pragma-pack.c
```

### Explicit member alignment on Windows targets

For these integer members, Clang 20.1.8 uses a different order on `x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc`. Apply the [packing pragma](https://learn.microsoft.com/en-us/cpp/preprocessor/pack?view=msvc-170) to the natural alignment first. If the member has the GNU `packed` attribute, reduce that result to one byte. Then take the maximum of that result and the member’s explicit alignment requests. Place the members and round the final size as above. [Clang’s Microsoft record layout](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/clang/lib/AST/RecordLayoutBuilder.cpp#L2468-L2505)

Under `pack(1)`, an ordinary four-byte `word` starts at offset 1. Adding GNU `aligned(2)` moves it to 2, even though the request is weaker than the word’s natural alignment. The same request without the pragma leaves it at 4. With `_Alignas(8)`, GNU `aligned(8)`, or `__declspec(align(8))`, `word` starts at 8, `flags` starts at 12, and the struct has size 16 and alignment 8.

The [target script](../examples/check-layout-targets.sh) selects the Windows expectations with `-DEXPECT_MS_LAYOUT`. It checks the scalar and nested cases together. Substituting the Linux expectations fails fourteen assertions on each Windows target. After `pack(pop)` restores the default, the fixture checks a naturally aligned 64-bit word. It starts at 8. An explicit request for eight-byte alignment would hide a missing pop on these targets.

### Packing an array of records

Two inner records can have the same layout and still require different placement inside another record. For the same four Clang targets, start with the unpacked `tag`, `word`, and `flags` declaration above. In a second declaration, put `_Alignas(4)` on `word`. Both records have offsets 0, 4, and 8, size 12, and alignment 4.

Define a new struct under `#pragma pack(push, 1)` with a one-byte tag, two of these records in an array, and a final byte `end`. Restore the previous packing with `#pragma pack(pop)`. Only the enclosing declaration is packed.

| Target and inner declaration | Array offset | `row[1].word` | `end` | Size | Alignment |
| --- | ---: | ---: | ---: | ---: | ---: |
| x86-64 Linux or wasm32, either declaration | 1 | 17 | 25 | 26 | 1 |
| Windows x64 or Arm64, ordinary `word` | 1 | 17 | 25 | 26 | 1 |
| Windows x64 or Arm64, `_Alignas(4)` on `word` | 4 | 20 | 28 | 32 | 4 |

The [Clang layout code](https://github.com/llvm/llvm-project/blob/llvmorg-20.1.8/clang/lib/AST/RecordLayoutBuilder.cpp#L2488-L2505) for these Windows targets carries the inner record’s required alignment through the array. The stride stays 12. A binding for a new enclosing struct needs its own layout check. The inner description alone cannot tell a layout calculator which placement to choose. A consumer of a [serialized layout](#serializing-a-layout) can use the checked parent offsets directly. The [Rust fixture](../examples/layout-description.rs) decodes both Windows layouts with the same inner description and recovers the two offsets for `row[1].word`. At offset 1 in a byte-aligned struct, neither row is guaranteed to meet the four-byte alignment of a [standalone borrow](#checking-the-layout-of-a-borrowed-c-struct). At offset 4 in a four-byte-aligned struct, both do.

## Borrowing a C record with unsigned bit-fields

A C bit-field has a value but no address of its own. Its binding identifies the declared member by key and describes where its bits lie within the borrowed object. C leaves the order of bit-field allocation within a storage unit to the implementation. For direct access, obtain that mapping from the selected target profile, including the C layout options. An interface can also bind an ordinary C getter or setter. [C11 draft, §6.7.2.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=132)

```c
struct Status {
    unsigned int kind : 3;
    unsigned int code : 9;
    unsigned int stamp : 20;
};
```

For this binding, the three unsigned fields occupy every bit of four initialized bytes at offset zero. The struct has alignment four. Record the byte span and its byte order, then each key’s width and shift from the least significant bit of the decoded word. Check that the field widths match the declaration and that their bit ranges are disjoint and together cover bits 0 through 31. The target layout must also place each named field at the claimed shift. Exchanging two ranges could satisfy the arithmetic checks and still give the wrong value.

| Target and C layout | Byte order | Shifts for `kind`, `code`, `stamp` | Bytes for `{5, 301, 0xabcde}` in address order |
| --- | --- | --- | --- |
| x86-64 System V LP64 and wasm32 Basic C ABI | Little-endian | 0, 3, 12 | `6d e9 cd ab` |
| Big-endian PowerPC64 Linux, Clang 20.1.8 | Big-endian | 29, 20, 0 | `b2 da bc de` |

The caller must initialize all four bytes before lending this group, even for a read of just `code`. The handler copies the bytes into a local value under a readable grant. It never needs an `unsigned int` lvalue at the object’s address. Given the word `w`, extracting `code` takes two pure operations. Shift right by its declared shift and keep the low nine bits. The result fits `Fin 512`. The fixture returns it in a `uint32_t`. Applying the little-endian target’s shift to the correctly byte-decoded PowerPC word would return 411.

The fixture’s checked setter accepts 0 through 511. It rejects a larger input before writing. For a valid value, clear just the nine bits covered by the shifted mask and insert the new value there. The handler needs exclusive read and write access to the group throughout this operation. Disjoint masks do not grant independent mutable loans. C treats these adjacent nonzero-width fields as one memory location, and the adapter reads and writes all four bytes. The caller keeps the object live and excludes conflicting foreign access. [C11 memory locations, §3.14](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=23) · [Checked byte-range borrows](region-borrows.md#shared-and-mutable-byte-ranges)

The C memory location and the byte span accessed by the handler are separate facts. Consider `Tagged` in the same fixture. It has fields of widths 3, 9, and 4 followed by an ordinary `unsigned char guard`. The fields occupy bytes 0 and 1. The guard starts at byte 2 and the four-byte struct has trailing padding. The caller can lend the first two initialized bytes exclusively and keep using the guard. Clearing `code` uses a two-byte load and store on both tested targets. A four-byte update would exceed the grant even if it wrote the original guard value back. A group access must fit the granted range and respect the C memory locations that other code can still use.

The [C caller and Rust adapter](../examples/unsigned-bit-fields.txt) exchange the middle field in both directions for all 512 values. The caller checks both neighboring fields after each successful or rejected update. Split the fixture with `split-file unsigned-bit-fields.txt parts` and run these commands in `parts`. The native process and the bare Wasm export both returned zero.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 adapter.rs -o adapter.o
cc -std=c11 -O2 -DNATIVE_CALLER caller.c adapter.o -o check-bits
./check-bits

rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 adapter.rs -o adapter-wasm.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -c caller.c -o caller-wasm.o
wasm-ld --no-entry --export=check_bits caller-wasm.o adapter-wasm.o -o bits.wasm
wasm-interp bits.wasm --run-all-exports
```

For PowerPC, Clang emits seven C initializers. The first four set one field bit each. The last three keep the same neighbors and give `code` the values 301, 0, and 511. The Rust test runs on the build host. It decodes all seven words using the measured big-endian mapping and checks that clearing or setting the middle field reproduces the bytes from C. Native PowerPC execution remains open.

```sh
clang --target=powerpc64-unknown-linux-gnu -ffreestanding -std=c11 -DLAYOUT_PROBE -c caller.c -o bits-ppc64.o
llvm-objcopy --dump-section .sigmal_bits=ppc-bits.bin bits-ppc64.o copy.o
rustc --edition=2024 --test adapter.rs -o decode-ppc
./decode-ppc
```

### Placing bit-fields in storage units

On x86-64 System V and the wasm32 Basic C ABI, derive each field’s first bit from its declaration. Count bits from the least significant bit of the struct’s first byte, so bit `8k + j` is bit `j` of byte `k`. The rule covers declared types of 8, 16, 32, and 64 bits, signed or unsigned, with default layout options. Call the bit count of a field’s declared type its unit. Keep a running position that starts at zero.

- An ordinary member rounds the position up to its alignment, starts there, and advances by its size.
- A field of width zero rounds the position up to a multiple of its unit and occupies nothing.
- A field of positive width starts at the position when its first and last bits lie in the same unit, counting units from bit zero. Otherwise it starts at the next multiple of its unit. The position then advances by the width.

Only an ordinary member or a named field raises the struct’s alignment to that of its declared type. The size rounds the final position up to that alignment. A field can therefore cross a boundary of a narrower type while it stays inside one unit of its own. [x86-64 System V bit-fields](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

```c
struct Crossing {
    uint32_t a : 30;
    uint64_t wide : 30;
    uint16_t b : 10;
    uint32_t c : 20;
    uint8_t : 0;
    uint8_t d : 3;
    int8_t e : 3;
};
```

| Field | `a` | `wide` | `b` | `c` | `d` | `e` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First bit | 0 | 30 | 64 | 74 | 96 | 99 |
| Width | 30 | 30 | 10 | 20 | 3 | 3 |

`wide` occupies bits 30 through 59, across the 32-bit boundary and inside the first 64-bit unit. `b` would cover bits 60 through 69 and cross a 16-bit boundary, so it starts at 64. The zero-width field moves `d` from bit 94 to the byte boundary at 96. The struct has alignment 8 and size 16. An adapter that reads `wide` needs bytes 3 through 7. Any contiguous span inside the grant that covers a field’s bits can serve the access.

A signed field holds a two’s-complement value in its bits. For width `w`, its values run from −2ʷ⁻¹ through 2ʷ⁻¹ − 1, and the field’s highest bit alone encodes the least value. With byte 12 equal to `28` in hexadecimal, `d` reads 0 and `e` reads −3. A binding states the signedness of each field. C leaves the signedness of a field declared with plain `int` to the implementation, so the binding takes it from the target profile’s layout options. [C11 draft, §6.7.2.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=132)

The [Rust generator](../examples/bit-field-layout.rs) implements the three placement rules. It draws 600 structs of one to seven members from a fixed sequence, mixing ordinary members, named fields, unnamed fields, and zero widths. For each struct it prints the C declaration, a static assertion of the derived size and alignment, and one check per named member. Storing −1 in a zeroed struct must set exactly the derived bits. For a signed field, the top bit alone must read as the least value, and storing that value must write that bit alone. Run these commands in a scratch directory containing the generator.

```sh
rustc --edition=2024 bit-field-layout.rs -o bit-field-layout
./bit-field-layout > check-bit-fields.c
cc -std=c11 -O2 -Wall -Wextra -Werror -DNATIVE_CALLER check-bit-fields.c -o check-bits
./check-bits

clang --target=wasm32-unknown-unknown -ffreestanding -fno-builtin -std=c11 -O2 \
    -Wall -Wextra -Werror -c check-bit-fields.c -o bits-wasm.o
wasm-ld --no-entry --export=check_bit_fields bits-wasm.o -o bit-fields.wasm
wasm-interp bit-fields.wasm --run-all-exports
```

GCC 15.2.0 and Clang 20.1.8 both returned zero on x86-64 Linux, and the Wasm export returned zero. Two changed rules fail the size assertions. Letting a field cross its own unit boundary breaks 57 of the 600 structs. Counting unnamed fields toward the struct’s alignment breaks 70. Later sections cover [packed structs](#bit-fields-in-a-packed-struct), [big-endian targets and Windows x64](#bit-fields-on-big-endian-targets-and-windows-x64), and [volatile fields](#a-volatile-bit-field).

### Bit-fields on big-endian targets and Windows x64

On a big-endian target the unpacked and packed rules stay as written, with every bit counted from the high bit of the struct’s first byte. A field of width *w* placed at bit *b* occupies the *w* bits from there toward the low end, and a signed field has its sign at bit *b*.

Windows x64 and Windows on AArch64 use the Microsoft rule, which keeps a current storage unit.

- A field of positive width joins the open unit when its declared type has the unit’s size and the field fits in the bits left. Otherwise it closes that unit and opens a new one of its own type, aligned to that type.
- An ordinary member closes the open unit and starts after the whole unit.
- A zero-width field after an open unit closes it and aligns the next member, and the struct, to the zero-width field’s type. A zero-width field anywhere else has no effect.
- Every field of positive width contributes its type’s alignment to the struct, whether or not it has a name.
- In C, a struct whose members are all zero-width fields has four bytes and alignment one. A binding has nothing to map in it.

```c
struct Mixed {
    uint8_t low : 4;
    uint32_t wide : 4;
    uint8_t next;
};
```

On x86-64 System V, `low` and `wide` share byte 0, `next` is byte 1, and the struct has four bytes. Under the Microsoft rule `low` has a one-byte unit, `wide` opens a four-byte unit at byte 4, `next` is byte 8, and the struct has twelve bytes.

With the arguments `big`, `packed-big`, and `ms`, the generator derives the layout of its 600 structs from these rules. The [target script](../examples/check-layout-targets.sh) lets Clang 20 evaluate each check, as it does for [serialized layouts](#checking-a-big-endian-description). The big-endian checks reduce to zero for PowerPC64, s390x, and MIPS64. The unpacked and packed checks reduce to zero for macOS. The Microsoft check reduces to zero for both Windows targets. GCC 15 and Clang 20 also apply the Microsoft rule on x86-64 Linux under `-mms-bitfields`, and both programs run the 600 checks and return zero. GCC gives a struct without storage no bytes, so only a Windows target checks that size. A rule that ignores the type size of the open unit fails 145 structs under Clang for Windows x64, and one that omits the zero-width alignment fails 14. No Windows, macOS, or big-endian machine ran these checks, and MSVC did not compile them.

A packed struct on Windows keeps the Microsoft rule with one change: every unit and every ordinary member has alignment one. A unit still has the whole size of its declared type, and a field still joins the open unit only when its type has that size. With the argument `packed-ms` the generator applies this rule. The check reduces to zero for both Windows targets, whether the struct carries `__attribute__((packed))` or follows `#pragma pack(push, 1)`. The packed rule of the other targets fails 455 of the 600 structs there, and the unpacked Microsoft rule fails 557. On x86-64 Linux, GCC 15 under `-mms-bitfields` agrees when the pragma packs the structs, and that program runs and returns zero. With the attribute, GCC fails 108 structs and Clang 19, so a binding takes this rule for a Windows target only.

### Bit-fields in a packed struct

GNU C’s `__attribute__((packed))` on a struct changes two of the placement rules on both profiles. [GCC type attributes](https://gcc.gnu.org/onlinedocs/gcc/Common-Type-Attributes.html)

- A field starts at the next free bit, even when it then crosses a boundary of its declared type. An ordinary member starts at the next free byte.
- A zero-width field still moves the next member to a boundary of its declared type, counted from the start of the struct.
- The struct has alignment one. Its size is the number of bytes that hold the last occupied bit.

```c
struct __attribute__((packed)) Tight {
    uint8_t tag : 5;
    uint32_t len : 30;
    uint16_t : 0;
    uint8_t last;
};
```

`tag` occupies bits 0 through 4 and `len` bits 5 through 34, across the 32-bit boundary. The zero-width field moves `last` from byte 5 to byte 6, the next multiple of two. The size is seven bytes. A handler reads `len` from the five bytes that hold it. The [serialized description](#serializing-a-layout) records such a field with offset 0, a five-byte span, first bit 5, and width 30.

With the argument `packed`, the generator declares each of its 600 structs with the attribute and derives the layout from these rules.

```sh
./bit-field-layout 600 packed > check-packed-fields.c
cc -std=c11 -O1 -DNATIVE_CALLER check-packed-fields.c -o check-packed-fields
./check-packed-fields
```

GCC 15 and Clang 20 accept every static assertion on x86-64, and both programs return zero. Clang accepts the file for wasm32, where the export returns zero. Three changed rules fail under GCC. Ignoring a zero width fails 131 structs. Keeping the boundary rule of an unpacked struct fails 205. Aligning ordinary members to their size fails 154. A packed struct on Windows follows [another rule](#bit-fields-on-big-endian-targets-and-windows-x64).

### Padding bits beside a bit-field

A group’s byte span can contain bits that belong to no field. An unnamed field of positive width leaves such bits, and so does a span that ends past the last field.

```c
struct Sparse {
    unsigned int kind : 3;
    unsigned int : 4;
    unsigned int code : 9;
    unsigned char guard;
};
```

`kind` occupies bits 0 through 2 and `code` bits 7 through 15. Bits 3 through 6 are padding inside the two-byte group. `guard` is byte 2, and byte 3 is trailing padding. Three rules cover the padding bits.

- A lender must have written every byte of the span at least once, with any value. C leaves the padding bits unspecified after a store to a member, so the bytes need no particular contents. [C11 draft, §6.2.6.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=62)
- A read masks the padding bits away. Its result depends only on the bits of the selected field.
- A write may store any value in the padding bits of the span. It preserves every bit of the other fields and touches no byte outside the span.

The first rule lets a handler load the span as an ordinary integer. A target profile whose load freezes uninitialized bits can drop that requirement for its own handler. The trailing byte lies outside the group, so a handler with a two-byte grant never accesses it.

The [C caller and Rust adapter](../examples/padded-bit-fields.txt) fill the struct with `00`, `ff`, or `a5` before C stores the three members. For all 512 codes under each fill, the adapter reads the code C stored, and C reads back the code the adapter stores. `kind`, `guard`, and byte 3 keep their values. Split the fixture with `split-file padded-bit-fields.txt parts` and run these commands in `parts`.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 adapter.rs -o adapter.o
cc -std=c11 -O2 -Wall -Wextra -Werror -DNATIVE_CALLER caller.c adapter.o -o check-padding
./check-padding

rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 adapter.rs -o adapter-wasm.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -c caller.c -o caller-wasm.o
wasm-ld --no-entry --export=check_padding caller-wasm.o adapter-wasm.o -o padding.wasm
wasm-interp padding.wasm --run-all-exports
```

The native process and the Wasm export both returned zero. An adapter with shift 3 in place of 7 mixes padding into its result and fails. An adapter that loads and stores four bytes changes byte 3 and fails the caller’s last check.

### A volatile bit-field

C does not fix how many bytes an access to a volatile bit-field touches, and the two tested compilers differ.

```c
struct Reg {
    volatile uint32_t ready : 1;
    volatile uint32_t mode : 3;
    volatile uint32_t count : 12;
    uint8_t tail;
};
```

The three fields share a two-byte group, and `tail` is byte 2. On x86-64 at `-O2`, Clang 20 reads `mode` with a two-byte load. GCC 15 reads it with a four-byte load, which also reads `tail` and the padding byte. Both compilers write `mode` with a two-byte load followed by a two-byte store. Compile the [source](../examples/volatile-bit-fields.c) with `cc -O2 -S volatile-bit-fields.c -o -` under each compiler and compare the instructions that address `(%rdi)`.

A Sigmal handler therefore takes the access width from the binding. For a volatile bit-field it performs exactly these accesses.

- A read is one load of the group’s span.
- A write is one load of the span followed by one store of the span.
- No access touches a byte outside the span.

A write is a read followed by a write of every field in the group. A binding may mark a bit-field volatile only when the device tolerates that. A register with a field that clears on read, or one that acts on a rewritten value, needs a whole-word scalar and explicit masks in Sigmal code. A C caller compiled by GCC may read more bytes than the Sigmal handler, so the device contract must also cover the C side’s wider read.

The [serialized description](#serializing-a-layout) wraps a volatile scalar in form 6. The wrapper leaves placement unchanged.

### Borrowing a C union

Every member of a C union starts at offset zero. The union takes the strictest alignment among its members, and its size is the largest member size rounded up to that alignment. The same fixture declares this union.

```c
union Cell {
    uint8_t bytes[6];
    uint32_t word;
    struct { uint16_t low; uint64_t wide; } pair;
};
```

On both profiles `Cell` has size 16 and alignment 8, and `pair.wide` starts at byte 8. A union of only the first two members has size 8, because six bytes round up to the word’s alignment. The fixture checks these facts with static assertions on each target.

A binding lists each alternative with its own layout at offset zero. The union’s bytes do not record which member was stored last. An interface that reads an alternative therefore takes the selection from its caller or from a tag stored beside the union, as the [tagged-value decoder](ffi.md#encoding-constructor-values-at-a-foreign-boundary) does. A read needs a grant over that alternative’s bytes only, and every byte it reads must have been written. The adapter validates any representation with excluded bit patterns before returning a Sigmal value. A store to one alternative leaves the union’s remaining bytes unspecified, so a later read of a wider alternative needs those bytes written first.

## An inline record inside another C struct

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

## A fixed-length array inside a C struct

A C array member stores its elements inline. Its binding gives the complete element type and a positive, statically known count *N*. For the ordinary members covered here, use the element’s target alignment and its complete size as the stride. The array occupies exactly *N* strides. Check that the product and the enclosing layout fit the target’s object-size limits before narrowing either to a machine word. For example, an array of 2³⁰ four-byte words occupies 2³² bytes, which exceeds wasm32’s `size_t` range. [WebAssembly C aggregate layout](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#data-representation) · [x86-64 System V data layout](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex)

```c
struct Batch { uint8_t tag; struct Row rows[2]; uint8_t last; };
```

| From the start of `Batch` | x86-64 LP64 | wasm32 |
| --- | ---: | ---: |
| Bytes occupied by `rows` | `[8, 56)` | `[4, 28)` |
| Offset of `rows[1].count` | 40 | 20 |
| Offset of `last` | 56 | 28 |
| Size of `Batch` | 64 | 32 |

For several dimensions, apply the rule inside out and retain each count in the binding. `struct Row rows[1][2]` puts two rows at the same offsets as the example, but the outer array has one element, itself an array of two. A parameter declared `struct Row rows[2]` in a C function has an adjusted pointer type. Its binding needs a separate grant for the promised element count. A flexible array member takes its extent from the actual allocation and the API contract. [C11 draft, array declarators and parameter adjustment](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=150)

A read-only adapter can lend a view of the two rows under the parent’s grant. A request for the Sigmal field `length` at position `i : Fin 2` reads `count` at that row’s checked offset when the handler runs. A caller starting with a `Nat` checks the index before computing an element address. Position 2 is a valid cut. The empty suffix starts at the address of `last` and grants zero bytes there. Reading `last` requires the parent’s grant for that field. A caller that needs an immutable `Vec Row 2` can copy the two rows’ field values while the grant is live. [Checked indices and cuts](collections.md#checking-an-element-index-or-a-split-point) · [Reborrowing](region-borrows.md#reborrowing-a-range) · [Reading into a vector](collections.md#reading-once-into-an-immutable-vector)

The C caller lends an initialized `Batch` to the Rust reader and keeps its rows stable through the call. A valid index returns status 1 and writes the count to a separate output word. An out-of-range index returns status 0 and leaves that word untouched. The caller checks a successful zero count, a count near `SIZE_MAX`, and indices 2 and `SIZE_MAX`. On x86-64 it also passes 2³² + 1. Narrowing that index to 32 bits would wrongly select the second row. Its C11 type check takes the address of the array member to preserve its declared bound. [C caller and Rust reader](../examples/inline-array.txt)

From a scratch directory containing the fixture, run `split-file inline-array.txt parts`, then run these commands in `parts`. The native caller exits with status zero. The bare Wasm export returns zero.

```sh
rustc --edition=2024 --crate-type=lib --emit=obj -Cpanic=abort -Copt-level=2 reader.rs -o reader.o
cc -std=c11 -O2 -DNATIVE_CALLER caller.c reader.o -o check-rows
./check-rows

rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=lib --emit=obj \
    -Cpanic=abort -Copt-level=2 reader.rs -o reader-wasm.o
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -c caller.c -o caller-wasm.o
wasm-ld --no-entry --export=check_rows caller-wasm.o reader-wasm.o -o rows.wasm
wasm-interp rows.wasm --run-all-exports
```

## Reading a C flexible array member

```c
struct Frame { size_t used; uint8_t tag; uint8_t data[]; };
```

The target layout determines where `data` begins. The caller determines how much of it the handler may read. Record both `sizeof(struct Frame)` and `offsetof(struct Frame, data)` in the binding. On x86-64 System V LP64 these are 16 and 9 bytes. On bare wasm32 they are 8 and 5. Reading the first byte at `base + sizeof(struct Frame)` would skip seven or three elements. C11 permits this trailing padding. It also excludes a struct with a flexible array member from use as an array element or an inline struct member. [C11 draft, §6.7.2.1 ¶¶3, 18](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=130) · [WG14 clarification on trailing padding](https://www.open-std.org/jtc1/sc22/wg14/issues/c99/issue0282.html)

This read-only binding takes a borrow of a live, aligned C `Frame` with initialized fixed fields. The grant supplies a byte extent from the struct’s address and an initialized, readable prefix of actual C array elements. The caller keeps the object and those values stable through the borrow. It may lend part of a larger allocation. Padding and spare capacity convey no permission to read an element.

1. Require the byte extent to cover the complete `sizeof(struct Frame)`. Each element here occupies one byte, so the granted element count must fit in `extent - offsetof(struct Frame, data)`. For a wider element, use its checked target layout and divide the remaining byte count by its stride before comparing counts.
2. Read `used` once. If it exceeds the granted prefix, reject the frame, even for a request to read element zero. Otherwise the handler can lend a view of `used` bytes for the rest of the borrow.
3. Use the ordinary [bounded element read](collections.md#checking-an-element-index-or-a-split-point). For an input index, check `index < used` before deriving the address of `data[index]`. An empty view needs no element address. To keep an owned copy, copy the validated elements during the borrow. A C struct assignment can leave flexible elements uncopied or overwrite elements that overlap the header’s trailing padding. [C11 draft, §6.7.2.1 example 2](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=135)

The [C caller and reader](../examples/flexible-array.c) allocate space for 16 elements and write distinct values. With `used = 2`, a grant covering just `sizeof(struct Frame)` can expose the first two initialized bytes on both targets. A grant for only one element makes that same frame fail validation. Every rejected read leaves the caller’s separate output byte untouched. The native caller uses `malloc`. The bare Wasm caller obtains aligned storage on its stack. [Clang stack allocation](https://clang.llvm.org/docs/LanguageExtensions.html#builtin-alloca-with-align)

Run these commands from a directory containing the fixture. Both checks return zero.

```sh
cc -std=c11 -O2 -fno-inline flexible-array.c -o check-frame
./check-frame
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -fno-inline \
    -c flexible-array.c -o frame.o
wasm-ld --no-entry --export=check_frame frame.o -o frame.wasm
wasm-interp frame.wasm --run-all-exports
```

## Passing records by value on x86-64 System V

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

A record containing exactly two `uint32_t` or `int32_t` fields occupies one eight-byte INTEGER class. The compiler passes and returns it as one `i64` in LLVM IR, including when that argument falls on the stack after the integer registers are exhausted. Each field keeps its low or high 32 bits; signed fields use the same bits. The [C caller](../examples/c-word-pair-caller.c) checks the two positions and a linked call in both directions.

A record containing one 32-bit integer field uses one INTEGER argument register or stack slot. A record containing one `float` field uses one SSE argument register or stack slot. The two register classes are counted independently. The [float after six integer arguments](../examples/c-one-float-after-words.sigmal) remains in an XMM register, while the [float after eight float arguments](../examples/c-one-float-stack.sigmal) goes on the stack with the following scalar in its next slot. The C caller checks both.

## Passing records by value on wasm32

The wasm32 Basic C ABI passes a nonempty struct containing one scalar directly as that scalar. It passes a struct with two or more scalars through an address in linear memory. For a result, that address is an extra first parameter supplied by the caller. An indirect argument still has C value semantics: the caller makes a copy if it needs to keep its original object unchanged, because the callee may write through the address. [WebAssembly Basic C ABI, function arguments and return values](https://github.com/WebAssembly/tool-conventions/blob/main/BasicCABI.md#function-arguments-and-return-values)

The compiler's record adapter accepts `U64`, `I64`, and `Float64` fields, each at an eight-byte offset, one `U32`/`I32`/`Float32` field, or exactly two `U32`/`I32` fields with alignment four. For `struct Sample { double value; uint64_t count; }`, `bump(Sample, double) -> Sample` has the Wasm parameter and result shape `(out: i32, sample: i32, bias: f64) -> void`. The generated LLVM IR uses `sret` on `out` and `byval` on `sample`. The two-word record uses those same indirect parameters with alignment four. A one-field record takes and returns its scalar directly on wasm32, whether the field is full-width or 32-bit.

## Serializing a layout

A binding can hand a layout to another tool as one byte string. The description gives the facts a handler needs to place each access. It carries no C declaration, so a reader needs no C parser and no knowledge of the target’s layout algorithm. The bytes use the [deterministic CBOR subset of the proof package](checked-interfaces.md#a-portable-proof-package).

```cddl
layout = ["sigmal-layout", 1, target: tstr, order: 0 / 1, record]
record = [kind: 0 / 1, size: uint, align: uint, [* member]]
member = [key: tstr, offset: uint, representation]

representation = [0, bytes: 1 / 2 / 4 / 8, signed: 0 / 1]
               / [1, span: uint, first: uint, width: uint, signed: 0 / 1]
               / [2, count: uint, stride: uint, representation]
               / [3, record]
               / [4, bytes: 4 / 8]
               / [5, bytes: 4 / 8 / 16]
               / [6, representation]
               / [7, bytes: 4 / 8]
               / [8, stride: uint, representation]
               / [10, bytes: 12 / 16]
```

`order` is 0 for a little-endian target and 1 for a big-endian one. `kind` is 0 for a struct and 1 for a union. Sizes, offsets, spans, and strides count bytes. An offset is relative to the enclosing record. Form 0 is an integer scalar. Form 1 is a bit-field. It lies in a group of `span` bytes that starts at the member’s offset, begins at bit `first` of that group, and has `width` bits. Form 2 is a fixed array, and form 3 an inline record. Form 4 is a data pointer and form 5 an IEEE 754 binary floating-point number, each of the given size. Form 10 is the x87 extended format: ten bytes of value followed by padding up to the given size, on a little-endian target only. Form 7 is a function pointer. Form 8 is a [flexible array](#reading-a-c-flexible-array-member) with the given element stride. It adds no bytes to its record, and its offset can lie in the trailing padding. Form 6 marks a [volatile](#a-volatile-bit-field) integer, bit-field, pointer, or floating-point member. Unnamed bit-fields and padding have no member. A packed or over-aligned member needs no flag for reading the object. Its offset records the outcome. A description of an inner record alone can leave its [placement in a new parent](#packing-an-array-of-records) undetermined.

A reader rejects a description that cannot describe an object.

- The alignment is a power of two and divides the size.
- Every member ends inside its record. An array element fits its stride. A bit-field stays inside its span and has a positive width.
- Member keys are distinct within a record.
- A flexible array is the last member of a top-level struct and starts at or after the end of every earlier member.
- The members of a struct occupy disjoint bits. Two bit-fields can share a byte. The members of a union may overlap.

Check sizes and offsets as exact counts. In an eight-byte record, an array with two elements of stride 2⁶³ cannot fit. Wrapping the product to zero would hide the error. Check the member offset against the record size first, then compare the full array size with the remaining space. For a bit-field, check that its width fits the span before subtracting the width to find the last possible starting bit.

A flexible array contributes no bytes to the fixed size. Its starting position still matters. If a byte member sits at offset 3, a final flexible array at offset 1 fails even though its fixed extent is empty. An offset of 4 passes that check. Form 8 can only appear as the final direct member of the top-level struct.

The [fixture reader](../examples/layout-description.rs) stores bit positions in 64 bits. It leaves a check incomplete if the top-level byte size or a separately checked array stride exceeds ⌊(2⁶⁴ − 1) / 8⌋. It also allows 4,096 array elements per check, counting each level of nesting. A flat array of 4,096 bytes fits this allowance. Two arrays of 2,048 bytes each need two more entries for the outer array. These are limits of the fixture.

The [CBOR nesting allowance](checked-interfaces.md#how-deep-a-package-can-the-fixture-read) counts arrays along a path in the encoding. It is independent of the number of elements the reader visits. For example, a record containing a byte inside 4,091 one-element arrays reaches the nesting limit. The envelope, record, member list, member and byte representation account for the other five arrays. Replacing all the counts with zero still requires the reader to check the element type at every level. It reports no byte fields for the empty array.

The [Rust fixture](../examples/layout-description.rs) serializes ten C types, among them [`struct Sparse`](#padding-bits-beside-a-bit-field) and [`union Cell`](#borrowing-a-c-union). `struct Wide` holds an `unsigned long`, an array of three `int16_t`, and an inline `struct Header`. Its description gives size 32 on x86-64 System V and size 24 on wasm32. `struct Node` holds two pointers, a `double`, and a `float`. The description of `struct Header` takes 49 bytes. From the decoded bytes alone, the fixture prints a C file. Static assertions compare each size, alignment, scalar offset, and scalar size with the compiler. For each leaf member, the run-time check starts with a zeroed object. It sets every bit of an integer or pointer member and compares the resulting bytes with the described bits, ignoring padding. For a floating-point member, it stores −1 and checks the sign and the [bytes that distinguish the formats](#wide-floats-complex-numbers-and-vectors). For a struct, it also checks that the other named members stay zero.

Copy [layout-description.rs](../examples/layout-description.rs) and [cbor-items.rs](../examples/cbor-items.rs) into the same scratch directory and run these commands there.

```sh
rustc --edition=2021 --test layout-description.rs -o check-layout && ./check-layout
rustc --edition=2021 layout-description.rs -o layout-description
./layout-description x86_64 > native.c
cc -std=c11 -O2 -Wall -Wextra -Werror -DNATIVE_CALLER native.c -o check-native && ./check-native

./layout-description wasm32 > wasm.c
clang --target=wasm32-unknown-unknown -ffreestanding -std=c11 -O2 -Wall -Wextra -Werror -c wasm.c -o wasm.o
wasm-ld --no-entry --export=check_layouts wasm.o -o layouts.wasm
wasm-interp layouts.wasm --run-all-exports
```

GCC 15 and Clang 20 accept the x86-64 file, and both programs return zero. The Wasm export returns zero. Compiling the x86-64 file for wasm32 fails 17 static assertions, in the four types that hold a `long`, a `size_t`, or a pointer. With the argument `shifted`, the description places `code` at bit 6 in place of bit 7. That description is well formed and passes every static assertion, and the run-time check returns a nonzero result on both targets. The reader rejects fifteen malformed descriptions. They include two overlapping scalars, two overlapping bit-fields, a member past the end of its record, a size the alignment does not divide, and a repeated key. The two overlapping scalars are accepted as a union.

### Checking a big-endian description

Bit `first` of a group counts from the least significant bit of the span read as one integer in the target’s byte order. On a little-endian target bit 0 is the low bit of the first byte. On a big-endian target it is the low bit of the last byte. A big-endian C compiler fills a group from its high bit, so the same declaration gets mirrored positions. In `struct Sparse`, `kind` is bits 0 through 2 of the two-byte span on x86-64 and bits 13 through 15 on 64-bit PowerPC. `code` is bits 7 through 15 on x86-64 and bits 0 through 8 on PowerPC.

The Rust fixture generates checks for the same ten C types on big-endian targets. The [target script](../examples/check-layout-targets.sh) asks Clang to unroll the loops and reads the constant left in `check_layouts`. It passes `-Dvolatile=` so Clang can fold the stores. Member placement stays the same.

With the `ppc64` description, Clang 20 reduces `check_layouts` to `ret i32 0` for `powerpc64-unknown-linux-gnu`, `mips64-unknown-linux-gnuabi64` and `aarch64_be-unknown-linux-gnu`. The `s390x-unknown-linux-gnu` target needs the `s390x` description to get zero because its `long double` has alignment 8. The shifted description reduces to `ret i32 2004` on each target, and the x86-64 description reduces to `ret i32 2002` on PowerPC, where `kind` lies at the other end of its group. The result shows what Clang computes for these targets. No big-endian machine or second compiler ran the check.

### Checking other targets through the compiler

The [target script](../examples/check-layout-targets.sh) pairs each Clang target with the description for its data layout. The first nine types have the same layout on x86-64 Linux and AArch64 Linux. The tenth, `struct Precise`, stores a [`long double`](#wide-floats-complex-numbers-and-vectors). Giving Clang the x86-64 description for AArch64 Linux makes the check return `10004` when it examines that member.

| Argument to `layout-description` | Little-endian targets where Clang reduces the check to zero |
| --- | --- |
| `x86_64` | x86-64 Linux, FreeBSD and macOS |
| `arm64-macos` | arm64 macOS |
| `aarch64` | AArch64 Linux and RV64 Linux |
| `wasm32` | wasm32 without an OS |
| `win64` | x86-64 and AArch64 Windows with the Microsoft ABI |

The native x86-64 Linux and wasm32 runs agree with these results.

Windows x64 needs its own description, which the fixture prints for the argument `win64`. `long` has four bytes there, so `struct Wide` has size 24 with pointers of eight bytes. The Microsoft layout also gives a bit-field group the whole size of its declared type. `guard` in `struct Sparse` and `tail` in `struct Reg` therefore move from byte 2 to byte 4, and both structs grow from four bytes to eight. Clang folds that description to zero for `x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc`. The x86-64 description fails static assertions on Windows, and the Windows description fails them on Linux. These results come from Clang alone. MSVC and Apple’s toolchain did not compile the file, and no Windows or macOS program ran.

Version 1 describes integer, pointer, and floating-point scalars, bit-fields, arrays, and inline records.

### Wide floats, complex numbers, and vectors

C `long double` has no single form. It is form 10 on x86-64 System V, form 5 with eight bytes on Windows and on arm64 macOS, and form 5 with sixteen bytes on AArch64 Linux, RISC-V, and wasm32. Its alignment is 16 wherever it has sixteen bytes, except on s390x, where it is 8. `struct Precise` holds a `signed char` and a `long double`, and the fixture has one description for each of these cases. The run-time check stores −1 and reads the sign and exponent bytes, which differ between the formats: `bf ff 80` at the top of the ten x87 bytes, `bf ff` for binary128, and `bf f0` for binary64. The [target script](../examples/check-layout-targets.sh) lets Clang 20 evaluate the check for the thirteen targets, and GCC 15 and Clang 20 run it on x86-64 Linux. The x87 description fails on AArch64 Linux and the binary128 description fails on x86-64, both at those bytes. This Clang gives `powerpc64-unknown-linux-gnu` a binary128 `long double`. A toolchain that selects the IBM pair of doubles there is outside these forms.

A complex member needs no form of its own. C gives a complex type the representation of an array of two elements of its real type, the real part first, so a description uses form 2. A vector member is likewise an array of its elements, and the offsets and the record alignment carry the alignment of the vector. A [C fixture](../examples/complex-vector-layout.c) compares a struct that holds a `_Complex double` and a 16-byte vector of four `float` with a struct that holds the two arrays. Sizes, offsets, and stored bytes agree on eleven targets under Clang and on x86-64 Linux under both compilers. The vector has alignment 16 on ten of them and 8 on s390x, and the other value fails the assertions on each. [C11 committee draft, §6.2.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)

The alignment of a wider vector depends on the compiler and its flags. For a 32-byte vector of `double` on x86-64 Linux, GCC 15 gives alignment 16 by default and 32 under `-mavx`, and Clang 20 gives 32 in both cases. A producer measures such a member with the compiler and flags that built the foreign code. A layout describes a member in memory. The [binding description](ffi.md#serializing-a-binding-description) specifies how to pass `long double` and complex arguments by value on x86-64 System V and wasm32. Version 1 passes vectors by address.
