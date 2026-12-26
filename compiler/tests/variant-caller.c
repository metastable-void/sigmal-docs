// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#include <stddef.h>
#include <stdint.h>

#ifdef TEST_WIN64_ABI
#define VARIANT_ABI __attribute__((ms_abi))
#else
#define VARIANT_ABI
#endif

extern uint32_t VARIANT_ABI variantScore(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);
extern uint32_t VARIANT_ABI evalExpr(
    const uint64_t *nodes, size_t word_count, uint64_t *scratch,
    size_t scratch_cap, uint32_t *out);

int main(void) {
    uint64_t scratch[3] = {0};
    uint32_t out = 99;
    const uint64_t blue[] = {2, 41, 1};
    const uint64_t float_bits[] = {3, UINT64_C(0x7fc01234)};
    const uint64_t tree[] = {0, 50, 0, 8, 1, 0, 1};
    const uint64_t picked[] = {0, 5, 0, 9, 2, 1, 0, 37, 1};
    const uint64_t bad_child[] = {0, 50, 1, 1, 0};

    if (variantScore(blue, 3, scratch, 3, &out) != 0 || out != 42)
        return 1;
    if (variantScore(float_bits, 2, scratch, 3, &out) != 0 ||
        out != UINT32_C(0x7fc01234))
        return 2;
    if (evalExpr(tree, 7, scratch, 3, &out) != 0 || out != 42 ||
        scratch[0] != 50 || scratch[1] != 8 || scratch[2] != 42)
        return 3;
    if (evalExpr(picked, 9, scratch, 3, &out) != 0 || out != 42)
        return 6;
    out = 99;
    if (evalExpr(bad_child, 5, scratch, 3, &out) != 1 || out != 99)
        return 4;
    if (evalExpr(tree, 7, scratch, 2, &out) != 2 || out != 99)
        return 5;
    return 0;
}
