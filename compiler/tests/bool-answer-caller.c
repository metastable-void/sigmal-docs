// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#include <stddef.h>
#include <stdint.h>

extern uint32_t treeNand(const uint64_t *nodes, size_t word_count,
                         uint64_t *scratch, size_t scratch_cap,
                         uint64_t *output, size_t output_cap,
                         size_t *output_len);

int check_bool_answer(void) {
    for (uint64_t left = 0; left < 2; ++left) {
        for (uint64_t right = 0; right < 2; ++right) {
            const uint64_t nodes[] = {0, left, 0, right, 1, 0, 1};
            uint64_t scratch[6] = {0};
            uint64_t output[3] = {9, 9, 9};
            size_t length = 99;
            if (treeNand(nodes, 7, scratch, 6, output, 3, &length) != 0 ||
                length != 3 || output[0] != (left ? 0 : 1) ||
                output[1] != (right ? 0 : 1) ||
                output[2] != (left && right ? 1 : 0))
                return 1;
        }
    }
    return 0;
}

#ifndef __wasm__
int main(void) { return check_bool_answer(); }
#endif
