/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

extern uint32_t wordPower(uint32_t base, uint32_t count);
extern uint64_t wordPower64(uint64_t base, uint64_t count);
extern uint64_t wordConstant64(uint64_t count);
extern uint64_t wordWalk64(uint64_t base, uint64_t count);
extern uint64_t choicePower64(uint64_t base, uint64_t count);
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
    const uint64_t wide_bases[] = {0, 1, 2, 257, UINT64_MAX};
    const uint64_t wide_counts[] = {0, 1, 2, 10, 64, 255, 256, 257, 65536};
    for (unsigned i = 0; i < sizeof wide_bases / sizeof wide_bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof wide_counts / sizeof wide_counts[0]; ++j) {
            uint64_t expected = 1;
            for (uint64_t k = 0; k < wide_counts[j]; ++k) expected *= wide_bases[i];
            if (wordPower64(wide_bases[i], wide_counts[j]) != expected) return 50 + i * 9 + j;
            expected = 1;
            const uint64_t chosen = wide_bases[i] == 0 ? 3 : wide_bases[i];
            for (uint64_t k = 0; k < wide_counts[j]; ++k) expected *= chosen;
            if (choicePower64(wide_bases[i], wide_counts[j]) != expected) return 150 + i * 9 + j;
        }
    }
    if (wordConstant64(0) != 1 || wordConstant64(1) != 2 ||
        wordConstant64(UINT64_MAX) != 2) return 42;
    const uint64_t walk_counts[] = {0, 1, 2, 10, 64, 257};
    for (unsigned i = 0; i < sizeof wide_bases / sizeof wide_bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof walk_counts / sizeof walk_counts[0]; ++j) {
            uint64_t expected = wide_bases[i] + 1;
            for (uint64_t k = 0; k < walk_counts[j]; ++k)
                expected = expected == 0 ? wide_bases[i] : expected * 3;
            if (wordWalk64(wide_bases[i], walk_counts[j]) != expected) return 100 + i * 6 + j;
        }
    }
    if (wordConstant(0) != 1 || wordConstant(1) != 2 ||
        wordConstant(UINT64_MAX) != 2) return 41;
    return 0;
}

#ifndef TEST_WASM
int main(void) { return check_word_nat(); }
#endif
