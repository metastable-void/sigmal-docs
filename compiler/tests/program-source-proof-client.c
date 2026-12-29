// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int selfhostId(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                      uint64_t *, size_t);

int check_selfhost_id(void) {
    uint64_t scratch[4096];
    uint8_t input[] = {42};
    uint8_t output[] = {99, 99};
    size_t length = 0;
    if (selfhostId(input, sizeof(input), output, sizeof(output), &length,
                   scratch, 4096) != 0 ||
        length != 1 || output[0] != 42)
        return 1;
    if (selfhostId(input, 0, output, sizeof(output), &length,
                   scratch, 4096) != 0 ||
        length != 0)
        return 2;
    return 0;
}

#ifndef SIGMAL_WASM
int main(void) { return check_selfhost_id(); }
#endif
