// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int kernelProbe(const uint8_t *, size_t, uint32_t,
                       uint8_t *, size_t, size_t *, uint64_t *, size_t);

static uint64_t scratch[1048577];

int main(void) {
    uint8_t output[2] = {0};
    size_t length = 0;
    scratch[1048576] = UINT64_C(0x847d31a64b829ce5);
    if (kernelProbe(NULL, 0, 8192, output, sizeof(output), &length,
                    scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1 ||
        scratch[1048576] != UINT64_C(0x847d31a64b829ce5))
        return 1;
    if (kernelProbe(NULL, 0, 0, output, sizeof(output), &length,
                    scratch, 1048576) != 4 ||
        length != 1 || output[0] != 3)
        return 2;
    const uint8_t pred = 1;
    if (kernelProbe(&pred, 1, 8192, output, sizeof(output), &length,
                    scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 3;
    const uint8_t list = 2;
    if (kernelProbe(&list, 1, 8192, output, sizeof(output), &length,
                    scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 4;
    const uint8_t append = 3;
    if (kernelProbe(&append, 1, 8192, output, sizeof(output), &length,
                    scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 5;
    const uint8_t wrong_rec_family = 4;
    if (kernelProbe(&wrong_rec_family, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 6;
    const uint8_t alias_list = 5;
    if (kernelProbe(&alias_list, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 7;
    const uint8_t fields = 6;
    if (kernelProbe(&fields, 1, 8192, output, sizeof(output), &length,
                    scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 8;
    const uint8_t unbound_pair = 7;
    if (kernelProbe(&unbound_pair, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 9;
    for (uint8_t tree = 8; tree <= 9; ++tree)
        if (kernelProbe(&tree, 1, 8192, output, sizeof(output),
                        &length, scratch, 1048576) != 0 ||
            length != 1 || output[0] != 1)
            return 10 + tree;
    const uint8_t record = 10;
    if (kernelProbe(&record, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 20;
    const uint8_t nominal_bool = 11;
    if (kernelProbe(&nominal_bool, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 21;
    const uint8_t invalid_word_field = 12;
    if (kernelProbe(&invalid_word_field, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 22;
    const uint8_t wide_row = 13;
    if (kernelProbe(&wide_row, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 23;
    const uint8_t wide_reordered = 14;
    if (kernelProbe(&wide_reordered, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 24;
    const uint8_t byte_ops = 15;
    if (kernelProbe(&byte_ops, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 25;
    const uint8_t nested_self_field = 18;
    if (kernelProbe(&nested_self_field, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 31;
    const uint8_t result_rec = 19;
    if (kernelProbe(&result_rec, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 32;
    const uint8_t result_dependent = 20;
    if (kernelProbe(&result_dependent, 1, 8192, output, sizeof(output),
                    &length, scratch, 1048576) != 0 ||
        length != 1 || output[0] != 1)
        return 33;
    uint8_t request[5] = {16, 0, 0, 0, 0};
    scratch[4096] = UINT64_C(0x847d31a64b829ce5);
    for (unsigned op = 0; op < 2; ++op)
        for (unsigned a = 0; a < 256; ++a)
            for (unsigned b = 0; b < 256; ++b) {
                request[1] = (uint8_t)op;
                request[2] = (uint8_t)a;
                request[3] = (uint8_t)b;
                if (kernelProbe(request, 4, 512, output,
                                sizeof(output), &length, scratch, 4096) != 0 ||
                    length != 1 ||
                    output[0] != ((op == 0 ? a == b : a < b) ? 2 : 1))
                    return 26;
            }
    for (size_t bytes = 1; bytes <= 5; ++bytes) {
        if (bytes == 4) continue;
        if (kernelProbe(request, bytes, 512, output, sizeof(output), &length,
                        scratch, 4096) != 4 ||
            length != 1 || output[0] != 2)
            return 27;
    }
    request[1] = 2;
    if (kernelProbe(request, 4, 512, output, sizeof(output),
                    &length, scratch, 4096) != 4 ||
        length != 1 || output[0] != 2)
        return 28;
    request[0] = 17;
    if (kernelProbe(request, 1, 512, output, sizeof(output),
                    &length, scratch, 4096) != 4 ||
        length != 1 || output[0] != 2)
        return 29;
    if (scratch[4096] != UINT64_C(0x847d31a64b829ce5) ||
        scratch[1048576] != UINT64_C(0x847d31a64b829ce5))
        return 30;
    return 0;
}
