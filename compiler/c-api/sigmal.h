/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#ifndef SIGMAL_H
#define SIGMAL_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
/* A freestanding C host supplies these functions. Return fresh, disjoint
   storage aligned to alignment (a power of two), or null on failure.
   Deallocation receives the original pointer, size and alignment. None of
   these functions may unwind. sigmal_abort must not return. */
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
    SIGMAL_PROVIDER_FAILED = 4, /* Reserved for provider callbacks. */
    SIGMAL_REQUEST_FAILED = 5
};
enum { SIGMAL_CHECK = 0, SIGMAL_IR = 1, SIGMAL_OBJECT = 2, SIGMAL_LINK = 3 };
enum { SIGMAL_WASM32 = 0, SIGMAL_X86_64 = 1 };
typedef void (*sigmal_receiver)(void *ctx, int32_t status, sigmal_bytes output,
                                sigmal_bytes message, sigmal_bytes unit,
                                size_t start, size_t end);
/* All inputs remain readable and unchanged until return. Nonempty ranges must
   be initialized, within one allocation and at most PTRDIFF_MAX bytes. A null
   pointer is allowed for an empty range. Names and exports must be UTF-8.
   Units must point to count properly aligned, initialized entries. The receiver
   must return normally; its byte ranges expire on return from the callback.
   Empty callback ranges always have a null pointer and zero length.
   SIGMAL_CHECK ignores export_name and arity. Only SIGMAL_OBJECT and
   SIGMAL_LINK use target. The compiler validates the operation, target and
   export request before checking source. Duplicate or reserved unit
   keys fail the request and identify the key in unit with range [0, 0).
   A missing receiver causes failure without a callback. */
sigmal_status sigmal_compile(sigmal_bytes source, const sigmal_unit *units, size_t count,
                       int32_t operation, sigmal_bytes export_name, size_t arity,
                       int32_t target, sigmal_receiver receiver, void *ctx);
#ifdef __cplusplus
}
#endif
#endif
