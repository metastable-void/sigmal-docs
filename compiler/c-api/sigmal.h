/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#ifndef SIGMAL_H
#define SIGMAL_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
/* Bare-metal and UEFI builds require these hooks from the C host.
   Return fresh, disjoint storage aligned to alignment (a power of two),
   or null on failure.
   Deallocation receives the original pointer, size and alignment. These
   hooks can run under the backend lock. They must never reenter the compiler
   or unwind.
   sigmal_abort must not return. */
#ifdef SIGMAL_FREESTANDING
void *sigmal_alloc(size_t size, size_t alignment);
void sigmal_free(void *ptr, size_t size, size_t alignment);
#ifdef __cplusplus
[[noreturn]]
#else
_Noreturn
#endif
void sigmal_abort(void);
#endif
typedef struct { const uint8_t *ptr; size_t len; } sigmal_bytes;
typedef struct { sigmal_bytes name, source; } sigmal_unit;
typedef int32_t sigmal_status;
enum {
    SIGMAL_OK = 0,
    SIGMAL_REJECTED = 1,
    SIGMAL_CHECK_INCOMPLETE = 2,
    SIGMAL_INPUT_MISSING = 3,
    SIGMAL_PROVIDER_FAILED = 4,
    SIGMAL_REQUEST_FAILED = 5
};
enum { SIGMAL_CHECK = 0, SIGMAL_IR = 1, SIGMAL_OBJECT = 2, SIGMAL_LINK = 3 };
/* Export a function taking Bytes, standard List U8, or standard ByteString,
   followed by arity U32 arguments (0 to 62). Bytes returns M U32; the pure
   types return U32 through a checked whole-input fold. ByteString uses the
   checked standard bytes.toList view. Each path folds the supplied bytes once.
   Leave import_u32 empty. Only an executable takes extra objects. Native callers
   pass a const uint8_t *, size_t and then arity uint32_t values. Wasm takes
   an i32 offset and count followed by arity i32 values. The result is a
   uint32_t or i32. Keep the input readable and unchanged until return.
   The linked module grants the caller bytes [32768, 65536).
   Empty input permits a null native pointer or the Wasm end offset. */
enum { SIGMAL_BYTES_IR = 5, SIGMAL_BYTES_OBJECT = 6, SIGMAL_BYTES_LINK = 7 };
/* Check the source and return a closed proof. The writer uses version 1
   unless its terms need a later format, up to version 8 for the unit's own
   local nominal sites and version 9 for portable producer sites.
   Versions 2 through 9 are experimental.
   Leave import_u32 and objects empty. No LLVM backend is needed. */
/* PROVE_LIBRARY also exports the result as the last transparent definition. */
/* INTERFACE saves a judgment up to renaming of local sites. The original
   source must reproduce it. Closed proof readers reject this format. */
enum { SIGMAL_PROVE = 8, SIGMAL_PROVE_LIBRARY = 9, SIGMAL_INTERFACE = 10 };
/* Return the final value of the checked unit when it is a closed Nat.
   Output is its shortest unsigned little-endian encoding; zero has no bytes.
   A checked result of another type or an open Nat returns SIGMAL_REJECTED.
   This operation needs no LLVM backend. */
enum { SIGMAL_NAT_BYTES = 11 };
/* Experimental buffered export for a checked Nat function. The one-argument
   form accepts a closed constant, affine fixed-stride folds, the standard
   predecessor, or a checked square. The two-argument form also accepts a
   checked product of its two parameters or saturating subtraction. An affine
   expression may combine one checked product, square, or subtraction with
   uses of the original inputs. A checked operation plan also combines several
   products, saturating subtractions, predecessors, and fixed-stride folds,
   using separate regions of caller-owned scratch. Fixed successors may follow
   these results.
   A field-independent uniform match can surround these results. Set arity to 1
   or 2.
   Choose WASM32, X86_64 or WINDOWS_X86_64; leave import_u32, objects and
   binding tables empty.
   A Windows plan with more than 64 computed operations is unsupported.
   IR needs no LLVM backend; OBJECT needs the selected embedded backend.
   A source type or body outside this lowering returns REQUEST_FAILED.
   The generated C entry takes:
     const uint8_t *input, size_t input_len,
     [const uint8_t *second, size_t second_len,] (only at arity 2)
     uint8_t *output, size_t output_cap, size_t *output_len,
     uint8_t *scratch, size_t scratch_cap
   and returns uint32_t. Size widths follow the target, not the compiler host.
   Input and output use shortest little-endian bytes, with zero empty.
   Scratch and output_len must be disjoint from both inputs, the output, and
   each other.
   Writable buffers must not overlap linked object data, including constants.
   Entry return codes 0 success, 1 noncanonical input, 2 scratch exhausted,
   3 output too small are separate from sigmal_status. On 1 and 2 the entry
   leaves output and *output_len unchanged; on 3 it writes only the required
   length to *output_len. Bare Wasm modules linked by the reference compiler
   expose growable memory. An external host can use pages added by memory.grow
   for disjoint buffers; other grants must avoid linked data and the stack.
   See the buffered Nat section of the book for the complete buffer contract. */
enum { SIGMAL_NAT_IR = 12, SIGMAL_NAT_OBJECT = 13 };
/* Experimental pure List U8 or ByteString input to List U8 buffered export.
   ByteString uses the checked standard bytes.toList view. Up to 59 U32 words
   follow the input length and precede the output pointer. Use WASM32, X86_64
   or WINDOWS_X86_64 with the requested arity, no bindings, imports
   or objects.
   IR needs no LLVM backend; OBJECT needs the selected embedded backend.
   Windows OBJECT also verifies that the generated entry links without imports.
   At arity zero the entry signature is:
     uint32_t entry(const uint8_t *input, size_t input_len,
                    uint8_t *output, size_t output_cap, size_t *output_len);
   Size widths follow the target. Each nonempty range is valid and initialized;
   zero lengths allow null pointers. Input and output are disjoint, and input
   stays unchanged until return. output_len is writable and disjoint from both.
   Status 0 writes the result and its length. Status 2 means the required
   length exceeds size_t and leaves output and *output_len unchanged. Status 3
   writes only the required length to *output_len and leaves output unchanged.
   Bare Wasm modules linked by the reference compiler expose growable memory.
   An external host can use pages added by memory.grow for disjoint buffers;
   other grants must avoid linked data and the stack.
   A source whose body neither reduces to its checked input view nor matches
   the checked forward-producer shape fails the request. */
enum { SIGMAL_LIST_IR = 14, SIGMAL_LIST_OBJECT = 15 };
/* Checked pure List U8 program export. The result is List U8, Nat,
   Result (List U8) (List U8), or Result Nat (List U8). A Nat payload uses
   shortest unsigned little-endian bytes, with zero encoded as empty. Unsupported
   runtime terms return REQUEST_FAILED.
   An emitter resource limit returns CHECK_INCOMPLETE. Use arity 0 through 57,
   WASM32, X86_64 or WINDOWS_X86_64, and no bindings, imports or objects.
   IR needs no LLVM backend; OBJECT needs the selected embedded backend.
   The generated entry takes:
     uint32_t entry(const uint8_t *input, size_t input_len,
                    uint32_t arg0, ...,
                    uint8_t *output, size_t output_cap, size_t *output_len,
                    uint64_t *scratch, size_t scratch_words);
   The arg0, ... sequence has exactly arity words and is absent at arity zero.
   All nonempty ranges must be valid. Scratch is writable and disjoint from
   input, output, and output_len. Input and output may overlap. output_len is
   writable and disjoint from input and output. The entry retains no pointers.
   Status 0 writes a List, Nat, or Ok payload and its length. Status 4 writes
   a List U8 Err payload and its length. Status 2 means scratch exhausted or
   out-of-range wasm32 scratch; an entry with literal data also reports
   overlapping writable ranges. Output and *output_len stay unchanged.
   Status 3 writes only the required length to *output_len, for either payload.
   Grow a short buffer or move an overlapping one before retrying. In linked
   Wasm, writable ranges must avoid linked data and the stack. */
enum { SIGMAL_PROGRAM_IR = 16, SIGMAL_PROGRAM_OBJECT = 17 };
/* Checked pure Nat -> Nat or Nat -> Nat -> Nat program export through the
   scratch-backed VM.
   Unlike SIGMAL_NAT_IR, this accepts some checked recursive programs, but
   scratch use can grow with the numeric value. Set arity to 1 or 2 and use no
   imports, objects or bindings. The generated entry takes the buffered Nat
   arguments documented for SIGMAL_NAT_IR, including the second input pointer
   and length at arity 2, except scratch is a uint64_t array and its capacity
   counts words, not bytes. A caller must update that argument when replacing
   a SIGMAL_NAT object with this one under the same export name.
   Inputs and output are shortest little-endian bytes. Both inputs are checked
   for canonical encoding before scratch is used. The inputs may overlap.
   Status 0 succeeds; 1 rejects either noncanonical input; 2 reports exhausted
   scratch, a Wasm scratch range above 4 GiB, or writable storage overlapping
   linked literal data; 3 writes the required output length without changing
   output bytes. On status 1 or 2, output and its
   length remain unchanged. Either input and output may overlap; scratch and
   output_len must be disjoint from both inputs, output, and each other. */
enum { SIGMAL_NAT_PROGRAM_IR = 18, SIGMAL_NAT_PROGRAM_OBJECT = 19 };
/* Checked pure Int -> Int or Int -> Int -> Int program through the
   scratch-backed VM. Set arity to 1 or 2 and use no imports, objects or
   bindings. The entry has the same arguments as SIGMAL_NAT_PROGRAM at the
   selected arity. Each integer is a sign
   byte (0 for Nonnegative, 1 for NegativeStep) followed by the shortest
   little-endian bytes of that constructor's Nat payload. Zero is {0},
   positive one {0,1}, negative one {1}, and negative two {1,1}.
   Either input may overlap the other and the output. Empty input, other tags,
   and noncanonical payloads return status 1 before
   scratch use. Status 2 covers scratch exhaustion, a Wasm scratch range
   above 4 GiB, or writable storage overlapping linked literal data.
   Status 3 is a short output buffer. On 1 or 2, output and *output_len
   remain unchanged; on 3, only the required output length is written.
   Recursive source functions can exhaust scratch for a large numeric value.
   Scratch and output_len must be disjoint from both inputs, output, and each
   other. */
enum { SIGMAL_INT_PROGRAM_IR = 22, SIGMAL_INT_PROGRAM_OBJECT = 23 };
/* Checked retained pure program. The source result is a structural record
   with exactly start : S and step : S -> List U8 ->
   &{ state : S; output : Result (List U8) (List U8); }. S is inferred from
   start. Ownership contracts are unsupported. Use arity 0, no imports,
   objects or binding tables; IR and OBJECT have the same backend rules as
   SIGMAL_PROGRAM_IR and SIGMAL_PROGRAM_OBJECT.
   The entry has the SIGMAL_PROGRAM entry parameters with a leading uint32_t
   resume_mode. Zero begins a fresh run and ignores old scratch. Nonzero
   resumes the last committed state from scratch. The first successful call
   processes its input with start; later calls process their input with the
   saved state. The returned payload is output; status 0 means Ok, 4 Err.
   Both statuses commit the new state. Status 2 covers scratch exhaustion,
   out-of-range Wasm scratch, or overlap with linked literal data; it leaves
   output and *output_len unchanged. Status 3 reports the required
   length and leaves output unchanged. A failed resume preserves the last
   committed state. A mode-0 call starts a new run and may discard an older
   state even if it fails; a failed fresh call has no new state to resume.
   Correct the buffer and retry with the same mode and input. A caller may copy
   scratch words [0, scratch[5]) to a larger buffer before a resume or retry;
   the first successful call makes scratch[5] at least 8. Never shrink below
   scratch[5]. Preserve the saved prefix exactly, keep it private to one
   execution, and resume only with the same compiled object and target.
   Scratch is writable, disjoint from input, output and output_len, and must
   not overlap linked object data. Input and output may overlap. A resumed
   state may contain compiler VM references, so it is not a serialized format
   and must not be modified by the caller. This interface retains pure values,
   not borrowed memory or OS grants. A failed resume can change transient
   header words 0 through 4 and 7; it preserves words 5 and 6 and the data
   cells from 8 up to the committed boundary. The next call resets word 7.
   A resumed call returning the exact saved state keeps scratch[5] unchanged
   after copying its output. Rebuilding an equal state can still append cells.
   Committed data cells are append-only and are not reclaimed during a run;
   long sessions can exhaust scratch. */
enum { SIGMAL_RETAINED_PROGRAM_IR = 20, SIGMAL_RETAINED_PROGRAM_OBJECT = 21 };
enum { SIGMAL_WASM32 = 0, SIGMAL_X86_64 = 1, SIGMAL_X86_64_EXE = 2 };
/* Built-in startup for SIGMAL_LINK only. Use export_name "run", arity 0,
   result U32, no objects and no import_u32. An optional linked operation
   emitByte(U32) writes the low byte and returns U32. Linux returns 1 on
   a one-byte write to stdout and 0 otherwise. QEMU PVH uses debugcon
   at 0xe9 and returns 1. The result of run goes to exit or port 0xf4. */
enum { SIGMAL_X86_64_LINUX = 3, SIGMAL_X86_64_QEMU_PVH = 4 };
/* With llvm-uefi, SIGMAL_LINK accepts a single scalar export named run,
   U64 -> U64, with no objects or import_u32. EFI startup reads the system
   table signature and returns the status from run. For console output,
   use sigmal_build_typed_into with one SIGMAL_CALLBACK named outputChar.
   Its signature is {SIGMAL_U32, SIGMAL_U64}. Startup supplies the callback
   and its state. Each call writes one nonzero, nonsurrogate BMP character
   and returns the full EFI status. */
enum { SIGMAL_X86_64_UEFI = 5 };
/* With llvm-coff, LINK emits a PE32+ DLL with named exports and no entry
   point, import library, manifest or implicit runtime. OBJECT emits COFF. */
enum { SIGMAL_WINDOWS_X86_64 = 6 };
/* With llvm-coff, LINK and LINK_OBJECTS use a caller-supplied sigmal_entry
   and explicit COFF objects or import libraries to build a console EXE. */
enum { SIGMAL_WINDOWS_X86_64_EXE = 7 };
/* With llvm-aarch64, OBJECT emits an OS-neutral AArch64 ELF object.
   LINK emits a shared ELF image with named exports and no implicit runtime.
   The caller supplies OS facilities when it runs under Linux or another OS.
   The execution environment must enable AArch64 FP/SIMD for the standard ABI. */
enum { SIGMAL_AARCH64 = 8 };
/* LINK and LINK_OBJECTS create a static ELF image with a caller-supplied
   strong _start and LLD's default load layout. A bare machine may need a
   different layout; this format alone does not make the image bootable. */
enum { SIGMAL_AARCH64_EXE = 9 };
/* SIGMAL_X86_64_EXE is for LINK, LINK_OBJECTS and BYTES_LINK only.
   Supply trusted objects defining one strong _start in executable code.
   The linker adds no startup code, loader or libraries. The caller supplies
   the matching ABI and memory layout. SIGMAL_X86_64 still links a shared object. */
typedef void (*sigmal_receiver)(void *ctx, int32_t status, sigmal_bytes output,
                                sigmal_bytes message, sigmal_bytes unit,
                                size_t start, size_t end);
/* All inputs remain readable and unchanged until return. Nonempty ranges must
   be initialized, within one allocation and at most PTRDIFF_MAX bytes. A null
   pointer is allowed for an empty range. Names and exports must be UTF-8.
   Units must point to count properly aligned, initialized entries. The receiver
   must return normally; its byte ranges expire on return from the callback.
   Empty callback ranges always have a null pointer and zero length.
   SIGMAL_CHECK, SIGMAL_PROVE, SIGMAL_PROVE_LIBRARY, SIGMAL_INTERFACE and
   SIGMAL_NAT_BYTES
   ignore export_name, arity and target.
   SIGMAL_IR uses target for target-dependent adapters, including record
   byte folds and variant exports. Other operations use target as specified
   below. The compiler validates the operation,
   target and export request before checking source. Object and link requests for a
   backend omitted at build time return SIGMAL_REQUEST_FAILED before any
   source or object provider runs. IR-only byte-fold, Nat, list, and program requests work
   on their supported targets even without a backend. Duplicate or reserved unit
   keys fail the request and identify the key in unit with range [0, 0).
   A missing receiver causes failure without a callback. */
sigmal_status sigmal_compile(sigmal_bytes source, const sigmal_unit *units, size_t count,
                       int32_t operation, sigmal_bytes export_name, size_t arity,
                       int32_t target, sigmal_receiver receiver, void *ctx);

/* Replay a closed proof (version 1 or experimental versions 2 through 7) against a
   Sigmal type supplied as source. Versions 8 and 9 carry local sites and need
   a selected owner or portable producer evidence; they are not accepted here.
   Only that type uses the unit table. Follow the
   borrowing and receiver rules of sigmal_compile. Success has empty output.
   Proof diagnostics name <proof> and span the package. */
sigmal_status sigmal_replay(sigmal_bytes package, sigmal_bytes expected,
                            const sigmal_unit *units, size_t count,
                            sigmal_receiver receiver, void *ctx);

/* Use the same input and receiver rules as sigmal_replay. On success
   output is a proof that imports the last definition of the supplied
   SIGMAL_PROVE_LIBRARY package by its SHA-256 digest. */
sigmal_status sigmal_proof_reference(sigmal_bytes library, sigmal_bytes expected,
                                     const sigmal_unit *units, size_t count,
                                     sigmal_receiver receiver, void *ctx);

/* For build requests. Zero-initialize the request. Each key names one
   required object. A null contents pointer means missing unless sigmal_link_into
   supplies an object provider. A non-null pointer to a zero-length range means
   present but empty. Use trusted objects only.
   Keep every descriptor and byte range readable and unchanged until return.
   Nonempty tables and individual descriptors must be correctly aligned. */
typedef struct { sigmal_bytes key; const sigmal_bytes *contents; } sigmal_object;
enum { SIGMAL_LINK_OBJECTS = 4 };
typedef struct {
    sigmal_bytes source;
    const sigmal_unit *units;
    size_t unit_count;
    int32_t operation;
    sigmal_bytes export_name;
    size_t arity;
    int32_t target;
    sigmal_bytes import_u32;
    const sigmal_object *objects;
    size_t object_count;
    size_t check_nodes;
    size_t check_steps;
} sigmal_request;
/* Nonzero check_nodes and check_steps replace the corresponding default
   allowances for source-backed build requests, including later checked
   artifact production. Zero keeps the default. Node or step exhaustion
   returns SIGMAL_CHECK_INCOMPLETE; retry with a larger value. An INTERFACE
   request can need more work than CHECK on the same source. Other fixed
   limits may also return that status and do not respond to these fields.
   These fields do not bound bytes or make allocation failure recoverable.
   Legacy sigmal_compile and separate replay, evaluation, program, and
   session calls use default allowances. */
/* For IR, OBJECT or LINK, a nonempty import_u32 binds the first parameter to
   the result of one uint32_t f(void) call. arity counts remaining parameters.
   LINK appends objects after the compiled entry. LINK_OBJECTS takes the entry
   as objects[0] and leaves source, units, import_u32 and arity empty.
   Receiver and byte range rules are the same as for sigmal_compile. */
sigmal_status sigmal_build(const sigmal_request *request, sigmal_receiver receiver, void *ctx);

/* For a continuation-based entry, supply the exact, nonempty operation
   record as names and U32 argument counts. Each function returns U32.
   Use SIGMAL_IR, SIGMAL_OBJECT or SIGMAL_LINK and leave import_u32 empty.
   The same pointer, alignment, lifetime, trust and receiver contracts as
   sigmal_build apply to this request and the imports table. */
typedef struct { sigmal_bytes name; size_t arity; } sigmal_word_import;
sigmal_status sigmal_build_calls(const sigmal_request *request,
                                 const sigmal_word_import *imports, size_t count,
                                 sigmal_receiver receiver, void *ctx);

/* Supply the exact nonempty operation record. Use the same requests and
   input lifetimes as sigmal_build_calls. To relink a saved object use
   sigmal_build with SIGMAL_LINK_OBJECTS and arity zero. The entry object
   records whether it needs a growable Wasm function table. A Wasm byte
   fold also records its one-page memory requirement. If selecting a fold,
   supply only the original unmodified object. Use the same compiler build
   for both steps. Older linkers can miss lists of multiple fold names.
   Each LOAD_U8, STORE_U8, FOLD_U8, READ_REGISTER_U32 or WRITE_REGISTER_U32
   adds a base pointer. Each CALLBACK_U32 adds a
   function pointer followed by a state pointer. Pointers are passed in
   table order before the request's arity ordinary uint32_t arguments.
   Set each memory binding's arity to zero. For each reached byte RAM access,
   supply a non-null base and grant the byte at its unsigned offset without
   address wrap. Loads need initialized readable RAM; stores need writable RAM.
   FOLD_U8 takes a U32 offset, U32 byte count, pure step, seed and continuation.
   Each byte offset must fit in U32. Grant initialized ordinary RAM, readable
   and unchanged for the duration of the fold. Count zero permits a null
   pointer at any offset. Views may overlap.
   READ_REGISTER_U32 and WRITE_REGISTER_U32 require an x86-64 target and take
   a U32 byte offset. The caller grants a mapped register address at base plus
   offset, aligned to four bytes, without address wrap. Its mapping attributes
   must preserve one 32-bit access per request and order register accesses;
   an uncached x86 mapping is one way to satisfy this. LLVM emits one volatile
   access per request. No ordering against ordinary RAM is promised.
   REPEAT has descriptor arity zero and adds no ABI argument. It takes
   every ordinary scalar in export order and starts the next step with
   those values. The field takes no continuation. Bind it at most once.
   Pointers and their grants must remain valid through all iterations.
   For calls, arity counts uint32_t arguments. Callbacks take the state
   before those arguments. Both kinds of call return uint32_t. */
enum { SIGMAL_CALL_U32, SIGMAL_CALLBACK_U32, SIGMAL_LOAD_U8, SIGMAL_STORE_U8, SIGMAL_FOLD_U8,
       SIGMAL_REPEAT = 7, SIGMAL_READ_REGISTER_U32 = 9, SIGMAL_WRITE_REGISTER_U32 = 10 };
typedef struct { sigmal_bytes name; int32_t kind; size_t arity; } sigmal_binding;
sigmal_status sigmal_build_operations(const sigmal_request *request,
                                      const sigmal_binding *bindings, size_t count,
                                      sigmal_receiver receiver, void *ctx);
/* A resolver supplies one pinned snapshot. TEXT, NAT, BYTES and LOCAL
   select a UTF-8 unit ID (1 to 4096 bytes). READ takes that ID as the key
   and supplies source bytes. TEXT uses UTF-8. NAT uses minimal unsigned
   little-endian bytes, empty for zero. BYTES preserves every byte. For
   LOCAL the key is the original producer ID (empty for an anonymous entry)
   and site is an opaque, stable path to the introduction. Use both as the
   mapping key: distinct producers may have identical site bytes. Rebuild
   persisted mappings when its encoding version changes. The site is empty
   for all other queries. Treat both byte spans as borrowed until return.

   The compiler supplies the text keys std and machine. Keep answers stable
   throughout the build. Call offer(sink, chunk) in order on the calling thread
   during lookup, with no overlap. Stop on a nonzero return and propagate it.
   Keep each chunk readable and unchanged until offer returns. Its pointer
   and length follow the rules for sigmal_compile. Return SIGMAL_OK for
   a complete answer (an empty source may use zero offers), SIGMAL_INPUT_MISSING
   for a confirmed absent key before any offer, or SIGMAL_PROVIDER_FAILED
   for an incomplete lookup or read. A selected unit must be readable.
   A refused offer fails the build even if the provider returns SIGMAL_OK. */
enum { SIGMAL_LOOKUP_TEXT, SIGMAL_LOOKUP_NAT, SIGMAL_LOOKUP_BYTES,
       SIGMAL_LOOKUP_LOCAL, SIGMAL_LOOKUP_READ };
typedef sigmal_status (*sigmal_offer)(void *sink, sigmal_bytes chunk);
/* Follow sigmal_replay's borrowing and receiver rules. The provider gets
   a borrowed 32-byte SHA-256 digest and offers the matching package bytes
   under the chunk and return rules above. Its context must remain valid
   until replay returns. A null provider gives the behavior of sigmal_replay.
   A missing import gives SIGMAL_INPUT_MISSING. A digest mismatch or a
   partial read gives SIGMAL_PROVIDER_FAILED. */
typedef sigmal_status (*sigmal_read_package)(void *ctx, sigmal_bytes digest,
                                             sigmal_offer offer, void *sink);
sigmal_status sigmal_replay_with(sigmal_bytes package, sigmal_bytes expected,
                                 const sigmal_unit *units, size_t count,
                                 sigmal_read_package read_package, void *provider_ctx,
                                 sigmal_receiver receiver, void *ctx);

typedef sigmal_status (*sigmal_lookup)(void *ctx, int32_t kind, sigmal_bytes key,
                                       sigmal_bytes site, sigmal_offer offer, void *sink);
typedef struct { sigmal_bytes entry_id; sigmal_lookup lookup; void *ctx; } sigmal_resolver;

/* Keep the resolver descriptor and entry ID readable and unchanged until
   return. An empty entry ID selects an anonymous entry. Leave units empty.
   With zero bindings use sigmal_build rules, excluding LINK_OBJECTS.
   Otherwise use sigmal_build_operations rules. The lookup must return
   normally. Its context must be valid for the duration of the build. */
sigmal_status sigmal_build_resolved(const sigmal_request *request,
                                    const sigmal_resolver *resolver,
                                    const sigmal_binding *bindings, size_t count,
                                    sigmal_receiver receiver, void *ctx);

/* Resolve the requested type with a required source resolver under the
   sigmal_build_resolved lifetime and lookup rules. The entry ID names the
   request. Follow sigmal_replay_with for the independent package reader and
   the receiver. Bytes offered by both providers share one input budget. */
sigmal_status sigmal_replay_resolved(sigmal_bytes package, sigmal_bytes expected,
                                     const sigmal_resolver *resolver,
                                     sigmal_read_package read_package, void *provider_ctx,
                                     sigmal_receiver receiver, void *ctx);

/* Keep the older sigmal_build entry points for a combined result callback.
   sigmal_build_into separates error reporting from artifact delivery. */
typedef struct sigmal_artifact sigmal_artifact;
typedef struct {
    sigmal_artifact **out;
    sigmal_offer accept;
    sigmal_receiver diagnostic;
    void *ctx;
} sigmal_delivery;

/* Use the request and lifetime rules of sigmal_build. A non-null resolver
   selects sigmal_build_resolved rules. A positive binding count selects
   sigmal_build_operations rules. The resolver and bindings can be combined.
   For proof, IR, object or link output, set exactly one of out and accept. For
   SIGMAL_CHECK set neither. The diagnostic receiver is required. It runs
   once on failure with empty output, and never on success. A missing
   diagnostic receiver returns SIGMAL_REQUEST_FAILED without callbacks.

   accept gets the complete bytes once after a successful build and may
   use them until it returns. Return SIGMAL_OK to accept. Any other value
   causes SIGMAL_REQUEST_FAILED. Both callbacks receive ctx and must return
   normally. Both run outside the linker lock.

   out must be a fresh, aligned, exclusively writable slot disjoint from
   the request and its inputs through return. The library overwrites the
   slot without reading or releasing an old handle. On failure the slot
   holds NULL. Success transfers one handle and its release obligation. */
sigmal_status sigmal_build_into(const sigmal_request *request,
                                const sigmal_resolver *resolver,
                                const sigmal_binding *bindings, size_t count,
                                sigmal_delivery delivery);

/* Evaluate a checked List U8 function returning List U8, Nat,
   Result (List U8) (List U8), or Result Nat (List U8), without LLVM or a
   target runtime. A Nat payload uses shortest unsigned little-endian bytes;
   zero yields an empty artifact with is_err set to zero. The kernel reduces
   the checked function
   without running SIGMAL_PROGRAM_IR's target-lowering check. Checked ownership
   contracts may accompany pure evaluation. This entry takes no proof packages.
   The source and input are borrowed through return. A non-null resolver
   supplies imports; with a null resolver the source must be self-contained.
   Follow the resolver and delivery rules of sigmal_build_into. Select exactly
   one of delivery.out and delivery.accept. is_err must point to a writable, aligned int32_t
   disjoint from every other argument and callback-owned range.
   On SIGMAL_OK, *is_err is 0 for a bare List, Nat or Result.Ok and 1 for Result.Err.
   The artifact or accept callback receives the payload bytes. The accept
   callback runs before *is_err is written; use an owned artifact if the result
   tag is needed while consuming it. On failure, *is_err is unchanged and an
   owned output slot is NULL. Unsupported program shapes return
   SIGMAL_REQUEST_FAILED; checking or evaluation limits return
   SIGMAL_CHECK_INCOMPLETE. Missing or failed resolver inputs return
   SIGMAL_INPUT_MISSING or SIGMAL_PROVIDER_FAILED. Each call rechecks source
   and uses the checker's remaining node and step budget. Allocation
   exhaustion can abort the process;
   on freestanding targets it invokes the host's sigmal_abort hook. */
sigmal_status sigmal_eval_program_into(sigmal_bytes source,
                                       const sigmal_resolver *resolver,
                                       sigmal_bytes input, int32_t *is_err,
                                       sigmal_delivery delivery);

/* As above, with word_count trailing U32 values after the input list.
   words may be NULL when word_count is zero; otherwise it points to an aligned,
   readable range disjoint from writable outputs through return. The count must
   match the checked function's trailing parameters. Pure evaluation has no
   target ABI limit of 57 words. */
sigmal_status sigmal_eval_program_words_into(sigmal_bytes source,
                                             const sigmal_resolver *resolver,
                                             sigmal_bytes input,
                                             const uint32_t *words,
                                             size_t word_count, int32_t *is_err,
                                             sigmal_delivery delivery);

/* Check one pure byte-list program for repeated evaluation. Open accepts the
   same source and resolver as sigmal_eval_program_into and rejects other
   function signatures before returning a handle. Source and resolver bytes
   need only remain live through open; the handle owns the checked result and
   pins that resolved snapshot. out must be a fresh, aligned, writable slot disjoint
   from the source and resolver. It becomes NULL on failure. The diagnostic
   receiver follows sigmal_build_into and is required. */
typedef struct sigmal_program sigmal_program;
sigmal_status sigmal_program_open(sigmal_bytes source,
                                  const sigmal_resolver *resolver,
                                  sigmal_program **out,
                                  sigmal_receiver diagnostic, void *ctx);
/* Check the same program with word_count trailing U32 parameters. */
sigmal_status sigmal_program_open_words(sigmal_bytes source,
                                        const sigmal_resolver *resolver,
                                        size_t word_count, sigmal_program **out,
                                        sigmal_receiver diagnostic, void *ctx);

/* Evaluate with the sigmal_eval_program_into delivery and result rules.
   Each call has the kernel budget left after checking; it does not consume
   the budget of later calls. Each call also allocates temporary checking
   state, so an allocator that never reclaims frees can exhaust memory under
   repeated calls. Allocation exhaustion can abort; on a freestanding target
   it invokes sigmal_abort. The host must bound total work across calls.
   Keep the handle on the thread that opened it. Keep delivery.out and is_err
   disjoint from each other, the handle, and input, which must remain readable
   through return. Do not call the handle concurrently or nest a call on it
   from a callback. Do not release it from an accept or diagnostic callback.
   An artifact can outlive the program. A null or misaligned handle reports
   a request failure; passing any other non-live handle is invalid. */
sigmal_status sigmal_program_eval_into(const sigmal_program *program,
                                       sigmal_bytes input, int32_t *is_err,
                                       sigmal_delivery delivery);
/* Evaluate with caller words. The count must match the checked signature;
   words follows the readable-range rule of sigmal_eval_program_words_into. */
sigmal_status sigmal_program_eval_words_into(const sigmal_program *program,
                                             sigmal_bytes input,
                                             const uint32_t *words,
                                             size_t word_count, int32_t *is_err,
                                             sigmal_delivery delivery);

/* Release a live handle once on its opening thread, after all evaluations
   and callbacks finish. NULL is allowed. */
void sigmal_program_release(sigmal_program *program);

/* Open a checked retained pure program with start : S and
   step : S -> List U8 -> &{ state : S;
   output : Result (List U8) (List U8); }. The handle owns the checked state;
   source and resolver are needed only during open. Ownership contracts are
   unsupported. No LLVM backend or filesystem is required.
   out must be a fresh, aligned, writable slot disjoint from source and
   resolver. It becomes NULL on failure. The diagnostic receiver is required. */
typedef struct sigmal_session sigmal_session;
sigmal_status sigmal_session_open(sigmal_bytes source,
                                  const sigmal_resolver *resolver,
                                  sigmal_session **out,
                                  sigmal_receiver diagnostic, void *ctx);

/* Run one pure step with an owned output artifact. SIGMAL_OK publishes the
   artifact and writes is_err: zero for Result.Ok, one for Result.Err. Both
   outcomes commit the returned state. On any other status, a valid *out is
   NULL, is_err is unchanged, and the last state remains available for retry.
   The output slot and is_err must be aligned, writable, and disjoint from
   each other, the handle and input. Keep input readable through return.
   Pass only a live handle on its opening thread. Do not call it concurrently,
   reenter it, or release it from a callback. Release each returned artifact
   separately. Each step gets a fresh node and step budget, but copies its
   checked arena before evaluation; committed nodes are not reclaimed during
   a session. A host must bound total work. A nonreclaiming allocator needs
   space for every copied arena. Allocation exhaustion can abort; on a
   freestanding target it invokes sigmal_abort. */
sigmal_status sigmal_session_step(sigmal_session *session, sigmal_bytes input,
                                  int32_t *is_err, sigmal_artifact **out,
                                  sigmal_receiver diagnostic, void *ctx);
/* Release a live session once on its opening thread. NULL is allowed. */
void sigmal_session_release(sigmal_session *session);

/* As for sigmal_build_into, with closed packages or raw byte values for selected dependencies.
   CLAIM uses the unit's source as its expected type, from the table or the
   resolver. PORTABLE uses the package's checked claim as its type, in table
   or resolver mode. Its ID takes precedence over resolver source lookup;
   it cannot also have a source-table entry. The built-in text roots std and
   machine cannot be table keys. Evidence and interfaces with either ID are
   rejected in table mode; in resolver mode another text or nontext key may
   select those IDs. A version 8 PORTABLE package can introduce its own local
   sites under the selected ID. It supplies no foreign local-site identity or
   ownership contract. Leave the entry ID out.
   RAW supplies an immutable ByteString value without parsing its bytes as
   source. Its ID also takes precedence over resolver source lookup. An empty
   RAW value differs from a missing unit. RAW can be supplied from memory and
   is currently bounded by the resolver byte allowance.
   Keep the table and byte ranges readable and unchanged through return.
   Use 1 to 4096 UTF-8 bytes per ID. Package diagnostics append " (evidence)"
   to the ID. Treat the result as a display label and use the supplied length.
   This call takes no operation table or custom scalar signatures. Pin the
   package bytes to specify which implementation the caller is using. */
enum { SIGMAL_EVIDENCE_CLAIM, SIGMAL_EVIDENCE_PORTABLE, SIGMAL_EVIDENCE_RAW };
typedef struct { sigmal_bytes unit_id, package; uint32_t kind; } sigmal_evidence;
sigmal_status sigmal_build_with_evidence_into(const sigmal_request *request,
                                              const sigmal_resolver *resolver,
                                              const sigmal_evidence *evidence,
                                              size_t count, sigmal_delivery delivery);

/* As for sigmal_build_with_evidence_into, with a reader for imports of
   each package. Follow sigmal_replay_with for the reader and context.
   The source and package callbacks may alternate. Neither calls the other.
   Each unit starts a separate graph. Supply the same bytes if two graphs
   request the same digest. A null reader makes all imports missing. */
sigmal_status sigmal_build_with_packages_into(const sigmal_request *request,
                                              const sigmal_resolver *resolver,
                                              const sigmal_evidence *evidence,
                                              size_t count, sigmal_read_package read_package,
                                              void *provider_ctx, sigmal_delivery delivery);

/* As above, with an additional table of SIGMAL_INTERFACE results. Supply
   the original source for each such ID. The checker compares its output on
   first use. Diagnostics append " (interface)" to the ID. Each ID can occur
   only once across both tables. Interfaces use kind CLAIM. Both follow the
   lifetime rules above. */
sigmal_status sigmal_build_with_interfaces_into(const sigmal_request *request,
                                                const sigmal_resolver *resolver,
                                                const sigmal_evidence *evidence, size_t count,
                                                const sigmal_evidence *interfaces, size_t interface_count,
                                                sigmal_read_package read_package,
                                                void *provider_ctx, sigmal_delivery delivery);

/* A range-readable raw ByteString unit. read_at receives a nonempty writable
   buffer and an aligned writable count slot, both valid only during the call.
   Return SIGMAL_OK and set *written to 1..capacity for a read before length;
   short reads are allowed. At offset == length, return SIGMAL_OK with zero
   bytes, including for an empty unit. The checker probes this offset to catch
   an overlong value. Set *written on every successful call. A zero count
   before length, an unset or excessive count, or any nonzero status is a
   provider failure. The bytes and declared length
   must describe one pinned revision throughout the build. Reads in one build
   are sequential on its calling thread and may repeat. Synchronize a context
   shared by concurrent builds.
   Do not unwind, longjmp, or reenter the compiler from a callback. */
typedef sigmal_status (*sigmal_read_raw)(void *ctx, uint64_t offset,
                                        uint8_t *out, size_t capacity, size_t *written);
typedef struct {
    sigmal_bytes unit_id;
    uint64_t length;
    sigmal_read_raw read_at;
    void *ctx;
} sigmal_raw_store;

/* Read the pinned entry and selected source units in successive byte ranges.
   unit_id is resolver.entry_id for a named entry, empty for an anonymous
   entry, or the nonempty selected ID for an import. The ID range expires when
   the callback returns. Supply 1..capacity bytes with SIGMAL_OK, or set
   *written to zero with SIGMAL_OK to confirm end. Always set *written on
   success and initialize out[0..*written) before return. The output and
   count slots expire when the callback returns. A failed read or an
   unset/excessive count is a provider failure;
   SIGMAL_INPUT_MISSING does not undo a selected ID. Do not report end before
   the selected revision is complete. The compiler reads each unit forward
   from offset zero on the build's calling thread, reaching confirmed end for
   a successful check; errors may stop a read early. Source reads do not
   overlap. Synchronize a context shared by concurrent builds. The callback
   and context remain valid until the build returns. Do not unwind, longjmp,
   or reenter the compiler. */
typedef sigmal_status (*sigmal_read_source)(void *ctx, sigmal_bytes unit_id,
                                           uint64_t offset, uint8_t *out,
                                           size_t capacity, size_t *written);

/* Zero-initialize this descriptor. Evidence, interfaces, and raw stores share
   the same logical ID space. resolver_bytes is the total allowance for
   selected unit IDs and dependencies, including raw units; zero keeps the
   16 MiB default. Unused raw stores are not charged. source_bytes is the
   allowance for each source or produced proof/interface package; zero keeps
   the 1 MiB default. Neither field lifts the 16 MiB materialization limit
   for a stored raw value. The tables, callback code, and contexts remain
   valid until return. The build owns its result; it retains no callback.
   When read_source is set, leave request.source and its unit table empty.
   The resolver selects IDs; read_source supplies their bytes instead of
   resolver LOOKUP_READ. source_bytes caps the entry and each source import;
   resolver_bytes also charges selected IDs and imports, but not the entry.
   The 65,536-token and 16 MiB token-spelling limits remain. A false end can
   make a truncated source appear valid, so the host must pin the revision.
   Use the link API for a LINK_OBJECTS request. */
typedef struct {
    const sigmal_evidence *evidence;
    size_t evidence_count;
    const sigmal_evidence *interfaces;
    size_t interface_count;
    const sigmal_raw_store *raw_stores;
    size_t raw_count;
    sigmal_read_package read_package;
    void *package_ctx;
    size_t resolver_bytes;
    size_t source_bytes;
    sigmal_read_source read_source;
    void *source_ctx;
} sigmal_build_inputs;
sigmal_status sigmal_build_with_inputs_into(const sigmal_request *request,
                                            const sigmal_resolver *resolver,
                                            sigmal_build_inputs inputs,
                                            sigmal_delivery delivery);

/* For a pure scalar entry, pass arity + 1 bytes. Each byte is one tag
   below, in argument order followed by the result. Use SIGMAL_IR,
   SIGMAL_OBJECT or SIGMAL_LINK and leave import_u32 empty. The resolver,
   inputs, object trust and delivery follow the sigmal_build_into rules.
   C integer slots use the corresponding uintN_t or intN_t. Wasm uses i64
   for 64-bit integers and i32 for narrower integers. Below 32 bits the
   caller extends arguments and the callee extends results to i32, using
   sign extension for signed types and zero extension for unsigned types.
   C float and double correspond to Wasm f32 and f64.
   SIGMAL_BOOL uses C _Bool and Wasm i32 (0 or 1). Use SIGMAL_U32 to
   receive and validate an arbitrary word before constructing a Bool.
   SIGMAL_UNIT is valid only in the final result position. It means C void
   or no Wasm result. A nullary void function uses just this one tag. */
enum {
    SIGMAL_U32, SIGMAL_U64, SIGMAL_FLOAT32, SIGMAL_FLOAT64, SIGMAL_U8, SIGMAL_U16,
    SIGMAL_I8, SIGMAL_I16, SIGMAL_I32, SIGMAL_I64, SIGMAL_BOOL, SIGMAL_UNIT
};
sigmal_status sigmal_build_scalars_into(const sigmal_request *request,
                                       const sigmal_resolver *resolver,
                                       sigmal_bytes signature,
                                       sigmal_delivery delivery);

/* A pure x86-64 System V or wasm32 C entry with flat records. Supply arity + 1 types
   in argument order followed by the result. A scalar type uses any scalar
   tag except UNIT in an argument, with null fields and zero field_count;
   UNIT is valid as a result. A record type has scalar zero and 1 to 64
   fields in C declaration order. Each field key must match exactly one Sigmal
   field; each record uses U64/I64/FLOAT64 fields, one U32/I32/FLOAT32
   field, or exactly two U32/I32 fields. No nested or padded fields.
   Use IR or OBJECT and SIGMAL_X86_64 or SIGMAL_WASM32; link
   returned object bytes with LINK_OBJECTS or another compatible linker.
   Keep all tables and keys readable and unchanged until return. Resolver and
   delivery follow sigmal_build_into. */
enum { SIGMAL_C_SCALAR = 1, SIGMAL_C_RECORD = 2 };
typedef struct { sigmal_bytes key; uint8_t scalar; } sigmal_c_field;
typedef struct {
    int32_t kind;
    uint8_t scalar;
    const sigmal_c_field *fields;
    size_t field_count;
} sigmal_c_type;
sigmal_status sigmal_build_c_records_into(const sigmal_request *request,
                                          const sigmal_resolver *resolver,
                                          const sigmal_c_type *types, size_t count,
                                          sigmal_delivery delivery);

/* Export a checked U32 fold over one closed, unindexed variant family.
   Use SIGMAL_IR or SIGMAL_OBJECT with WASM32, X86_64 or WINDOWS_X86_64.
   Set arity to zero or one and leave import_u32 and objects empty. Arity one
   describes one U32 parameter after the family parameter in checked source.
   Supply 1 to 64
   constructor cases in tag order, covering every constructor exactly once.
   A tag word is the zero-based index of its case. Each UTF-8 key names one
   constructor. Field bytes follow the constructor's declaration order;
   each is a scalar tag above except UNIT, or VARIANT_CHILD for a direct
   child of the same family. A constructor has at most 64 fields;
   an empty fields range denotes a nullary constructor.
   The checked function must directly match its input and return U32, or
   apply one machine-scalar seed to a tail-recursive match that follows
   one direct child per step, including a Bool choice of child or an early
   scalar result. A structural recursive match may use U32 child answers.
   The seed and arms may use the extra U32 parameter when arity is one.
   Checked units with ownership contracts or proof-package evidence need an explicit grant
   boundary and are rejected here.

   The generated entry has this C signature, with the target's size_t and
   calling convention:
     uint32_t entry(const uint64_t *nodes, size_t word_count,
                    uint64_t *scratch, size_t scratch_cap, uint32_t *out);
   With arity one, add uint32_t key between word_count and scratch. The
   described result type replaces uint32_t at out for the scalar API below.
   Nodes are consecutive words: a tag, then one word per constructor field.
   A child word is the zero-based ordinal of an earlier node. The last node
   is the root; earlier nodes may be shared. Narrow scalars occupy the low
   bits with all high bits zero, including signed two's-complement values.
   Bool accepts zero or one; floats carry their exact IEEE bits.
   The caller supplies valid disjoint ranges for nodes, scratch and out and
   leaves nodes unchanged and scratch exclusively writable until return.
   Empty nodes may use a null pointer. Scratch needs one word per node;
   word_count words always suffice. The entry returns 0 and writes *out on
   success, 1 for invalid input, or 2 for short scratch. On failure *out is
   unchanged; scratch may contain answers or node offsets. These entry
   codes are separate from sigmal_status. The compiler allocates no nodes.
   Keep the case table, keys and field byte ranges readable and unchanged
   until return. Resolver and delivery follow sigmal_build_into. */
enum { SIGMAL_VARIANT_CHILD = 13 };
typedef struct { sigmal_bytes key, fields; } sigmal_variant_case;
sigmal_status sigmal_build_variants_into(const sigmal_request *request,
                                        const sigmal_resolver *resolver,
                                        const sigmal_variant_case *cases, size_t count,
                                        sigmal_delivery delivery);

/* Export the same checked fold with an explicit machine-scalar result.
   result is one SIGMAL_* scalar tag except SIGMAL_UNIT. The generated entry
   has the same arguments and statuses as above; out points to the selected
   scalar's C type (_Bool for SIGMAL_BOOL, float/double for floating types).
   A bottom-up fold keeps each answer's exact bits in a scratch word; a
   tail-recursive accumulator keeps node offsets there. The caller
   must describe the actual checked result type and supply a writable out
   object of that type. Invalid tags are rejected before source checking. */
sigmal_status sigmal_build_variant_scalars_into(const sigmal_request *request,
                                               const sigmal_resolver *resolver,
                                               const sigmal_variant_case *cases, size_t count,
                                               uint8_t result, sigmal_delivery delivery);

/* Export a checked function from the described family back to that family.
   Use the same case table and request rules as sigmal_build_variants_into.
   The entry has this C signature, with the target's size_t and calling
   convention:
     uint32_t entry(const uint64_t *nodes, size_t word_count,
                    uint64_t *scratch, size_t scratch_cap,
                    uint64_t *output, size_t output_cap, size_t *output_len);
   Capacities count uint64_t words. Scratch needs two words per input node;
   2 * word_count words always suffice when that product is representable.
   Output nodes use the same tag and field format as input. The successful
   output is the prefix of output_len words, with its root as the final node.
   The prefix can contain nodes that are not reachable from its root.
   Processing can also write unused nodes beyond that prefix, so output_cap
   must cover all writes. A caller can retry with a larger buffer after status 3.
   The entry returns 0 on success, 1 for invalid input, 2 for short scratch,
   or 3 for short output. The first failure encountered wins, so short output
   can precede malformed input later in the stream. On failure output_len is
   unchanged, but output and scratch may be partly written. Nodes, scratch,
   output, and output_len must
   occupy pairwise disjoint valid ranges. No allocation occurs in the entry.
   The first lowering accepts constructor results, nested constructors,
   recursive child answers, Boolean choices, and direct matches on transformed
   child answers. It rejects a raw input child returned as an answer. */
sigmal_status sigmal_build_variant_results_into(const sigmal_request *request,
                                                const sigmal_resolver *resolver,
                                                const sigmal_variant_case *cases, size_t count,
                                                sigmal_delivery delivery);

/* Export a checked function from one closed variant family to another.
   Each table has 1 to 64 cases and describes all constructors of its own
   family. SIGMAL_VARIANT_CHILD means that table's family. The generated
   entry uses the same buffers, statuses, and postorder node format as
   sigmal_build_variant_results_into. Output tags use output_cases order.
   The root is the final node, located by walking the output prefix from
   its start; output_len alone is not its offset. A bound Bool field or
   direct machine Bool test can select a standard Bool output constructor. */
sigmal_status sigmal_build_variant_maps_into(const sigmal_request *request,
                                             const sigmal_resolver *resolver,
                                             const sigmal_variant_case *input_cases,
                                             size_t input_count,
                                             const sigmal_variant_case *output_cases,
                                             size_t output_count,
                                             sigmal_delivery delivery);

/* Bind the exact nonempty operation record of a continuation-based entry.
   Use the entry signature, arity, resolver and delivery rules of
   sigmal_build_scalars_into. Each SIGMAL_CALL or SIGMAL_CALLBACK field
   has a signature of its own, with the result last. A linked function
   uses the field name as its external symbol. A callback receives a state
   pointer before its scalar arguments. Omit that pointer from its signature.
   Use an empty signature for SIGMAL_LOAD_U8, SIGMAL_STORE_U8, SIGMAL_FOLD_U8,
   SIGMAL_READ_REGISTER_U32, SIGMAL_WRITE_REGISTER_U32 and SIGMAL_REPEAT.
   REPEAT uses all scalar inputs of this export.
   Pointers precede scalar arguments in table order as for sigmal_build_operations.
   SIGMAL_RECORD_CALL binds a linked x86-64 System V or wasm32 C function returning a flat
   structural record. Source code can use a nominal type's public Wrap
   constructor to convert it. Set signature empty and types to its parameter
   types followed by one record result type, using sigmal_c_type above. Scalar parameters may
   use any scalar tag except UNIT. Record fields use U64/I64/FLOAT64,
   one U32/I32/FLOAT32 field, or exactly two U32/I32 fields.
   Use SIGMAL_X86_64 or SIGMAL_WASM32 for IR and objects. An x86-64 executable
   with caller-supplied startup may use SIGMAL_X86_64_EXE. For all other kinds,
   set types to NULL and type_count to zero. The 64-argument limit includes
   pointers on each side of scalar calls; record calls limit flattened scalar
   inputs to 64.
   Keep all descriptors and their byte ranges readable and unchanged until
   return. The caller must supply functions matching the full C signatures. */
enum { SIGMAL_CALL = 5, SIGMAL_CALLBACK = 6, SIGMAL_RECORD_CALL = 8 };
typedef struct {
    sigmal_bytes name;
    int32_t kind;
    sigmal_bytes signature;
    const sigmal_c_type *types;
    size_t type_count;
} sigmal_typed_binding;
sigmal_status sigmal_build_typed_into(const sigmal_request *request,
                                     const sigmal_resolver *resolver,
                                     sigmal_bytes signature,
                                     const sigmal_typed_binding *bindings, size_t count,
                                     sigmal_delivery delivery);

/* Only in a record field signature, SIGMAL_BYTES as the first tag
   denotes the byte-range ABI described under SIGMAL_BYTES_IR. The source
   parameter may be Bytes, standard List U8, or standard ByteString. Follow it
   with 0 to 62 SIGMAL_U32 parameters and one SIGMAL_U32 result. Select
   SIGMAL_WASM32 or SIGMAL_X86_64 even for IR when any field is a fold. */
/* SIGMAL_NAT marks every argument and the result of a buffered Nat field.
   Use two or three tags. Each call uses the caller-owned byte-buffer ABI
   described under SIGMAL_NAT_IR. Select a target even for IR. */
enum { SIGMAL_BYTES = 12, SIGMAL_NAT = 14 };

/* Select scalar functions, byte folds or buffered Nat functions from one record. Each name is
   both a text field key and the public function name and must be distinct.
   Names start with an ASCII letter, contain only ASCII letters, digits and
   underscores, and may occupy up to 255 bytes. The adapter reserves main and memory.
   Use IR, OBJECT or LINK. Each signature has one tag per argument followed
   by the result, as for sigmal_build_scalars_into. Leave export_name, arity,
   import_u32 and (except for executable links) objects empty. Only selected fields are emitted.
   To relink saved objects with LINK_OBJECTS, supply the objects as for
   sigmal_build, leave each signature empty and pass a null resolver. The
   first object must define every named function. All objects must be trusted.
   Follow sigmal_build_into for resolver, lifetime and delivery requirements.
   Keep the table, names and signatures readable and unchanged until return. */
typedef struct { sigmal_bytes name, signature; } sigmal_field_export;
sigmal_status sigmal_build_exports_into(const sigmal_request *request,
                                       const sigmal_resolver *resolver,
                                       const sigmal_field_export *fields, size_t count,
                                       sigmal_delivery delivery);

/* As for sigmal_build_exports_into, with a separate operation record per
   field. Use IR, OBJECT or LINK. Each scalar field accepts the same bindings
   as sigmal_build_typed_into. Set binding_count to zero for a pure field
   a byte fold or a buffered Nat field. Pointers start at slot zero for each field in table order.
   The caller keeps each nested table and its byte ranges live through return.
   All uses of the same linked name must agree on the physical C signature.
   Link requests may supply trusted objects, except when a Wasm fold is
   selected. Relink saved objects by name using sigmal_build_exports_into. */
typedef struct {
    sigmal_field_export field;
    const sigmal_typed_binding *bindings;
    size_t binding_count;
} sigmal_bound_field_export;
sigmal_status sigmal_build_bound_exports_into(const sigmal_request *request,
                                             const sigmal_resolver *resolver,
                                             const sigmal_bound_field_export *fields,
                                             size_t count, sigmal_delivery delivery);

/* Link with per-request limits and an optional provider of trusted inputs.
   Zero-initialize options. Set each byte limit to SIZE_MAX for no limit.
   provider_bytes counts all chunks from read_object. output_bytes counts
   the linked image alone. Exceeding either returns SIGMAL_REQUEST_FAILED.

   Before entering LLD, the library reads inputs in plan order. Each NULL
   contents pointer requests one call to read_object. An earlier error can
   stop the build. A missing callback means missing input.
   The key is borrowed UTF-8 and may contain zero bytes. Use the same pinned
   snapshot throughout the build. Offer chunks and return status as for
   sigmal_lookup. A successful empty stream denotes a present empty input.
   The first input must be a relocatable object. Later inputs may also be
   indexed, self-contained target archives. All inputs must come from trusted
   toolchains. */
typedef sigmal_status (*sigmal_read_object)(void *ctx, sigmal_bytes key,
                                            sigmal_offer offer, void *sink);
typedef struct {
    sigmal_read_object read_object;
    void *ctx;
    size_t provider_bytes, output_bytes;
    const sigmal_binding *bindings;
    size_t binding_count;
    sigmal_bytes signature;
} sigmal_link_options;

/* Use SIGMAL_LINK, SIGMAL_LINK_OBJECTS or SIGMAL_BYTES_LINK. Only SIGMAL_LINK
   accepts bindings or a scalar signature. Set at most one of binding_count
   and signature.len to a nonzero value.
   Apply the source, resolver, binding and delivery rules of sigmal_build_into
   or sigmal_build_scalars_into. LINK_OBJECTS takes no source resolver. */
sigmal_status sigmal_link_into(const sigmal_request *request,
                               const sigmal_resolver *resolver,
                               sigmal_link_options options, sigmal_delivery delivery);

/* Supply a live handle and a writable length. The view remains immutable at
   the same address across requests until release. A null handle or empty
   artifact returns NULL and writes length zero.
   Copying a handle adds no owner. After all readers finish, release exactly
   once on the calling thread through this library. Keep the allocator and
   library available through release. Releasing NULL does nothing. */
const unsigned char *sigmal_artifact_view(const sigmal_artifact *artifact, size_t *length);
void sigmal_artifact_release(sigmal_artifact *artifact);
#ifdef __cplusplus
}
#endif
#endif
