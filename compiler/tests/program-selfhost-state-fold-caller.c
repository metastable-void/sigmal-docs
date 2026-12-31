// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int selfhostStateFold(const uint8_t *, size_t, uint8_t *, size_t,
                             size_t *, uint64_t *, size_t);

int main(void) {
    uint64_t scratch[16385];
    uint8_t output[16];
    size_t written = 0;
    const uint8_t input[] = {0, 7, 9, 5};
    const uint8_t expected[] = {0, 0, 7, 9};
    scratch[16384] = UINT64_C(0x123456789abcdef0);
    if (selfhostStateFold(input, sizeof(input), output, sizeof(output),
                          &written, scratch, 16384) != 0 ||
        written != sizeof(expected) ||
        memcmp(output, expected, sizeof(expected)) != 0)
        return 1;
    if (selfhostStateFold(input, 0, output, sizeof(output), &written,
                          scratch, 16384) != 0 || written != 1 || output[0] != 0)
        return 2;
    return scratch[16384] == UINT64_C(0x123456789abcdef0) ? 0 : 3;
}
