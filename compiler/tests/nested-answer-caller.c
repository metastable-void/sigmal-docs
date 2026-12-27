// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#include <stddef.h>
#include <stdint.h>

extern uint32_t nestedSelectedAnswer(const uint64_t *nodes, size_t word_count,
                                     uint64_t *scratch, size_t scratch_cap,
                                     uint64_t *output, size_t output_cap,
                                     size_t *output_len);
extern uint32_t nestedSelectedResult(const uint64_t *nodes, size_t word_count,
                                     uint64_t *scratch, size_t scratch_cap,
                                     uint64_t *output, size_t output_cap,
                                     size_t *output_len);
extern uint32_t nestedSelectedReturn(const uint64_t *nodes, size_t word_count,
                                     uint64_t *scratch, size_t scratch_cap,
                                     uint64_t *output, size_t output_cap,
                                     size_t *output_len);

int check_nested_answer(void) {
    for (uint64_t flag = 0; flag < 2; ++flag) {
        for (uint64_t next = 0; next < 2; ++next) {
            const uint64_t nodes[] = {0, 7, 0, 11, 0, 13, 1, flag, next, 0, 1, 2};
            uint64_t scratch[8] = {0};
            uint64_t output[8] = {0};
            size_t length = 99;
            if (nestedSelectedAnswer(nodes, 12, scratch, 8, output, 8, &length) != 0 ||
                length != 8 || output[6] != 0 ||
                output[7] != (flag ? 7 : next ? 11 : 13))
                return 1;
            length = 99;
            if (nestedSelectedResult(nodes, 12, scratch, 8, output, 8, &length) != 0 ||
                length != 8 || output[6] != 0 ||
                output[7] != (flag ? 7 : next ? 11 : 13))
                return 2;
            length = 99;
            if (nestedSelectedReturn(nodes, 12, scratch, 8, output, 8, &length) != 0 ||
                length != (flag ? 2 : next ? 4 : 6) || output[length - 2] != 0 ||
                output[length - 1] != (flag ? 7 : next ? 11 : 13))
                return 3;
        }
    }
    return 0;
}

#ifndef __wasm__
int main(void) { return check_nested_answer(); }
#endif
