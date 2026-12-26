/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

extern uint32_t wordPower(uint32_t base, uint32_t count);
extern uint32_t wordConstant(uint64_t count);

int check_word_nat(void) {
    const uint32_t bases[] = {0, 1, 2, 257, UINT32_MAX};
    const uint32_t counts[] = {0, 1, 2, 10, 255, 256, 257, 65536};
    for (unsigned i = 0; i < sizeof bases / sizeof bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof counts / sizeof counts[0]; ++j) {
            uint32_t expected = 1;
            for (uint32_t k = 0; k < counts[j]; ++k) expected *= bases[i];
            if (wordPower(bases[i], counts[j]) != expected) return 1 + i * 8 + j;
        }
    }
    if (wordConstant(0) != 1 || wordConstant(1) != 2 ||
        wordConstant(UINT64_MAX) != 2) return 41;
    return 0;
}

#ifndef TEST_WASM
int main(void) { return check_word_nat(); }
#endif
