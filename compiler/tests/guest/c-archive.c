/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* Link the bare C archive directly, without a target libm or a filesystem input. */
#define _POSIX_C_SOURCE 200112L
#define SIGMAL_FREESTANDING
#include "sigmal.h"
#include <stdlib.h>
#ifdef SIGMAL_TEST_HOST_MATH
#include <math.h>
#endif

#if defined(SIGMAL_TEST_X86) == defined(SIGMAL_TEST_WASM)
#error "select exactly one guest target"
#endif
#ifdef SIGMAL_TEST_X86
#define TEST_TARGET SIGMAL_X86_64
static const uint8_t magic[4] = {0x7f, 'E', 'L', 'F'};
#else
#define TEST_TARGET SIGMAL_WASM32
static const uint8_t magic[4] = {0, 'a', 's', 'm'};
#endif

void *sigmal_alloc(size_t size, size_t alignment) {
    void *ptr = NULL;
    if (alignment < sizeof(void *)) alignment = sizeof(void *);
    return posix_memalign(&ptr, alignment, size ? size : 1) ? NULL : ptr;
}

void sigmal_free(void *ptr, size_t size, size_t alignment) {
    (void)size;
    (void)alignment;
    free(ptr);
}

_Noreturn void sigmal_abort(void) { abort(); }

static int received;
static void receive(void *ctx, int32_t status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit,
                    size_t start, size_t end) {
    (void)ctx;
    (void)message;
    (void)unit;
    (void)start;
    (void)end;
    received = status == SIGMAL_OK && output.len > 4 &&
               output.ptr[0] == magic[0] && output.ptr[1] == magic[1] &&
               output.ptr[2] == magic[2] && output.ptr[3] == magic[3];
}

int main(void) {
    static const uint8_t source[] =
        "\\ (x : .machine.U32) -> .machine.U32 = .machine.wrapAdd x 2";
    static const uint8_t name[] = "addTwo";
    sigmal_status status = sigmal_compile(
        (sigmal_bytes){source, sizeof source - 1}, NULL, 0,
        SIGMAL_OBJECT, (sigmal_bytes){name, sizeof name - 1}, 1,
        TEST_TARGET, receive, NULL);
    if (status != SIGMAL_OK || !received) return 1;
#ifdef SIGMAL_TEST_HOST_MATH
    volatile double x = 0.5;
    double (*volatile scale)(double, int) = ldexp;
    volatile unsigned __int128 wide = 1;
    volatile double converted = (double)wide;
    return scale(x, 1) == 1.0 && converted == 1.0 ? 0 : 2;
#else
    return 0;
#endif
}
