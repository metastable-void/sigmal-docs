// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int simpleCheck(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

static uint64_t scratch[524289];

static int gives(const uint8_t *input, size_t input_len, uint32_t allowance,
                 int status, const uint8_t *expected, size_t expected_len) {
    uint8_t output[32];
    size_t output_len = 0;
    int result = simpleCheck(input, input_len, allowance, output,
                             sizeof(output), &output_len, scratch, 524288);
    if (result != status || output_len != expected_len)
        return 0;
    for (size_t i = 0; i < expected_len; ++i)
        if (output[i] != expected[i])
            return 0;
    return 1;
}

int check_simple(void) {
    static const uint8_t small_type[] = {0, 1, 0, 0};
    static const uint8_t zero[] = {0, 2, 0, 0};
    static const uint8_t identity[] = {
        0, 1, 0, 0, 3, 0, 0, 5, 0, 1
    };
    static const uint8_t application[] = {
        0, 1, 0, 0, 3, 0, 0, 5, 0, 1, 2, 0, 0, 6, 2, 3
    };
    static const uint8_t wrong_argument[] = {
        0, 1, 0, 0, 3, 0, 0, 5, 0, 1, 1, 0, 0, 6, 2, 3
    };
    static const uint8_t wrong_value_argument[] = {
        0, 1, 0, 0, 3, 0, 0, 5, 0, 1, 6, 2, 2
    };
    static const uint8_t nested_capture[] = {
        0, 1, 0, 0, 3, 1, 0, 5, 0, 1, 5, 0, 2
    };
    static const uint8_t distinct_capture[] = {
        0, 1, 0, 0, 4, 0, 0, 3, 1, 0, 5, 0, 2, 5, 1, 3
    };
    static const uint8_t codomain_after_call[] = {
        0, 1, 0, 0, 3, 1, 0, 5, 0, 1, 5, 0, 2,
        2, 0, 0, 6, 3, 4
    };
    static const uint8_t let_value[] = {
        0, 2, 0, 0, 3, 0, 0, 7, 0, 1
    };
    static const uint8_t arrow_type[] = {
        0, 1, 0, 0, 1, 0, 0, 4, 0, 1
    };
    static const uint8_t reused_variable[] = {
        0, 1, 0, 0, 4, 0, 0, 3, 0, 0, 5, 0, 2,
        5, 1, 2, 6, 4, 3
    };
    static const uint8_t unbound[] = {0, 3, 0, 0};
    static const uint8_t forward[] = {0, 5, 1, 1};
    static const uint8_t self_reference[] = {0, 5, 0, 0};
    static const uint8_t unused_bad_row[] = {0, 99, 0, 0, 2, 0, 0};
    static const uint8_t dirty_leaf[] = {0, 2, 7, 9};
    static const uint8_t truncated[] = {0, 1, 0};
    static const uint8_t failed_read[] = {2};
    static const uint8_t universe[] = {0};
    static const uint8_t nat[] = {1};
    static const uint8_t function[] = {4, 1, 1};
    static const uint8_t nested_function[] = {4, 1, 4, 1, 1};
    static const uint8_t captured_function[] = {4, 4, 1, 1, 4, 1, 4, 1, 1};
    static const uint8_t invalid[] = {1};
    static const uint8_t malformed[] = {2};
    static const uint8_t exhausted[] = {3};
    static const uint8_t failed[] = {251};

    scratch[524288] = UINT64_C(0x123456789abcdef0);
    if (!gives(small_type, sizeof(small_type), 20, 0, universe, 1))
        return 1;
    if (!gives(zero, sizeof(zero), 20, 0, nat, 1))
        return 2;
    if (!gives(identity, sizeof(identity), 20, 0, function, 3))
        return 3;
    if (!gives(application, sizeof(application), 20, 0, nat, 1))
        return 4;
    if (!gives(wrong_argument, sizeof(wrong_argument), 20, 4, invalid, 1))
        return 5;
    if (!gives(wrong_value_argument, sizeof(wrong_value_argument),
               20, 4, invalid, 1))
        return 21;
    if (!gives(nested_capture, sizeof(nested_capture), 20, 0,
               nested_function, 5))
        return 6;
    if (!gives(distinct_capture, sizeof(distinct_capture), 20, 0,
               captured_function, sizeof(captured_function)))
        return 22;
    if (!gives(codomain_after_call, sizeof(codomain_after_call),
               20, 0, function, 3))
        return 23;
    if (!gives(let_value, sizeof(let_value), 20, 0, nat, 1))
        return 7;
    if (!gives(arrow_type, sizeof(arrow_type), 20, 0, universe, 1))
        return 8;
    if (!gives(reused_variable, sizeof(reused_variable), 20, 0, function, 3))
        return 14;
    if (!gives(unbound, sizeof(unbound), 20, 4, invalid, 1))
        return 9;
    if (!gives(forward, sizeof(forward), 20, 4, malformed, 1))
        return 10;
    if (!gives(self_reference, sizeof(self_reference), 20, 4, malformed, 1))
        return 15;
    if (!gives(unused_bad_row, sizeof(unused_bad_row), 20, 4, malformed, 1))
        return 16;
    if (!gives(dirty_leaf, sizeof(dirty_leaf), 20, 4, malformed, 1))
        return 17;
    if (!gives(truncated, sizeof(truncated), 20, 4, malformed, 1))
        return 11;
    if (!gives(failed_read, sizeof(failed_read), 20, 4, failed, 1))
        return 12;
    if (!gives(identity, sizeof(identity), 0, 4, exhausted, 1))
        return 13;
    if (!gives(identity, sizeof(identity), 1, 4, exhausted, 1))
        return 18;
    if (!gives(identity, sizeof(identity), 2, 0, function, 3))
        return 19;
    uint8_t too_many[1 + 17 * 3] = {0};
    for (size_t i = 0; i < 17; ++i)
        too_many[1 + 3 * i] = 2;
    if (!gives(too_many, sizeof(too_many), 20, 4, exhausted, 1))
        return 20;
    if (scratch[524288] != UINT64_C(0x123456789abcdef0))
        return 24;
    return 0;
}

#ifndef SIGMAL_WASM
int main(void) { return check_simple(); }
#endif
