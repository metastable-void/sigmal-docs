// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                          size_t *, uint64_t *, size_t);

static uint64_t scratch[1048577];

static int outcome(uint8_t mode, uint32_t allowance) {
    uint8_t output[8] = {0};
    size_t length = 0;
    scratch[1048576] = UINT64_C(0x1423b6e50ac9d778);
    int actual = dependentProof(&mode, 1, allowance, output, sizeof(output),
                                &length, scratch, 1048576);
    if (length != 1 || scratch[1048576] != UINT64_C(0x1423b6e50ac9d778))
        return -1;
    if (actual == 0)
        return 256 + output[0];
    return actual == 4 ? output[0] : -1;
}

int main(void) {
    static const struct {
        uint8_t mode;
        int expected;
    } cases[] = {{0, 257}, {1, 1},   {3, 257}, {4, 1},
                 {6, 257}, {7, 1},   {8, 257}, {9, 257},
                 {10, 1},  {11, 1},  {12, 257}, {13, 257},
                 {14, 257}, {15, 1}, {16, 1}};
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        int settled = 0;
        for (uint32_t allowance = 0; allowance <= 64; ++allowance) {
            int result = outcome(cases[i].mode, allowance);
            if (result == 3 && !settled)
                continue;
            if (result != cases[i].expected)
                return 1 + (int)i;
            settled = 1;
        }
        if (!settled)
            return 5 + (int)i;
    }
    if (outcome(2, 64) != 251 || outcome(5, 64) != 2)
        return 20;
    return 0;
}
