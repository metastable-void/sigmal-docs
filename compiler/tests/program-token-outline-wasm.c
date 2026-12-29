// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int scanOutline(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);

static uint64_t scratch[131073];

static uint64_t word(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static int run(uint8_t state[37], uint8_t tag, const uint8_t *bytes,
               size_t count, uint8_t event[17]) {
    uint8_t input[51], output[256];
    size_t length = 0;
    for (size_t i = 0; i < 37; ++i)
        input[i] = state[i];
    input[37] = tag;
    for (size_t i = 0; i < count; ++i)
        input[38 + i] = bytes[i];
    int status = scanOutline(input, 38 + count, output, sizeof output,
                             &length, scratch, 131072);
    if ((status != 0 && status != 4) || length != 37 + 17)
        return -1;
    for (size_t i = 0; i < 37; ++i)
        state[i] = output[i];
    for (size_t i = 0; i < 17; ++i)
        event[i] = output[37 + i];
    return status;
}

int check_scan_outline(void) {
    uint8_t state[37] = {0}, event[17];
    scratch[131072] = UINT64_C(0x123456789abcdef0);
    const uint8_t source[] = {'a', '=', '1', ';'};
    if (run(state, 1, source, sizeof source, event) != 0 ||
        event[0] != 59 || word(event + 1) != 0 || word(event + 9) != 4)
        return 1;
    if (run(state, 0, 0, 0, event) != 0 ||
        event[0] != 5 || word(event + 1) != 4 || word(event + 9) != 4 ||
        state[36] != 254)
        return 2;
    for (size_t i = 0; i < 37; ++i)
        state[i] = 0;
    const uint8_t bad[] = {'(', '}'};
    if (run(state, 1, bad, sizeof bad, event) != 4 ||
        event[0] != 245 || word(event + 1) != 1 || word(event + 9) != 1)
        return 3;
    uint8_t input[42] = {0}, output[54];
    input[37] = 1;
    for (size_t i = 0; i < sizeof source; ++i)
        input[38 + i] = source[i];
    for (size_t i = 0; i < sizeof output; ++i)
        output[i] = 0xa5;
    size_t length = 99;
    if (scanOutline(input, sizeof input, output, sizeof output,
                    &length, scratch, 1) != 2)
        return 4;
    for (size_t i = 0; i < sizeof output; ++i)
        if (output[i] != 0xa5)
            return 5;
    for (size_t n = 0; n < 37; ++n) {
        length = 99;
        if (scanOutline(input, n, output, sizeof output,
                        &length, scratch, 131072) != 4 || length != 0)
            return 6;
    }
    length = 99;
    if (scanOutline(input, 37, output, sizeof output,
                    &length, scratch, 131072) != 4 || length != 54 ||
        output[37] != 253 || word(output + 38) != 0 ||
        word(output + 46) != 0)
        return 7;
    return scratch[131072] == UINT64_C(0x123456789abcdef0) ? 0 : 8;
}
