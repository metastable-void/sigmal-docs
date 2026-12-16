/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#define SIGMAL_FREESTANDING
#include "sigmal.h"
#include <string.h>

struct comparison {
    sigmal_bytes expected;
    int calls, equal;
};

static void receive(void *ctx, sigmal_status status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct comparison *test = ctx;
    test->calls++;
    if (status == SIGMAL_INPUT_MISSING) {
        test->equal = output.ptr == NULL && output.len == 0 && message.len != 0 &&
                      unit.len == 6 && !memcmp(unit.ptr, "addTwo", 6) && start < end && end <= 8;
        return;
    }
    test->equal = status == SIGMAL_OK && output.len == test->expected.len &&
                  !memcmp(output.ptr, test->expected.ptr, output.len);
}

int check_c(const uint8_t *source, size_t size, int32_t target, const uint8_t *expected, size_t len) {
    const sigmal_bytes name = {(const uint8_t *)"addTwo", 6};
    struct comparison test = {{expected, len}, 0, 0};
    const sigmal_bytes entry = {(const uint8_t *)".addTwo", 7};
    sigmal_unit input = {name, {(const uint8_t *)".missing", 8}};
    sigmal_status status = sigmal_compile(entry, &input, 1, SIGMAL_CHECK, name, 1,
                                          target, receive, &test);
    if (status != SIGMAL_INPUT_MISSING || test.calls != 1 || !test.equal)
        return 0;
    input.source = (sigmal_bytes){source, size};
    test.calls = test.equal = 0;
    status = sigmal_compile(entry, &input, 1, SIGMAL_LINK, name, 1, target, receive, &test);
    return status == SIGMAL_OK && test.calls == 1 && test.equal;
}
