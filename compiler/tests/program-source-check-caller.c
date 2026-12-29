// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int sourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

static uint64_t scratch[262145];

static int call(const char *name, const char *source, uint32_t allowance,
                uint8_t *output, size_t capacity, size_t *length) {
    uint8_t input[512];
    size_t name_size = 0, source_size = 0;
    while (name[name_size] != '\0')
        ++name_size;
    while (source[source_size] != '\0')
        ++source_size;
    if (name_size > 255 || name_size + source_size + 2 > sizeof(input))
        return -1;
    input[0] = 0;
    input[1] = (uint8_t)name_size;
    for (size_t i = 0; i < name_size; ++i)
        input[2 + i] = (uint8_t)name[i];
    for (size_t i = 0; i < source_size; ++i)
        input[2 + name_size + i] = (uint8_t)source[i];
    return sourceCheck(input, 2 + name_size + source_size, allowance, output,
                       capacity, length, scratch, 262144);
}

static int succeeds(const char *source, const uint8_t *expected,
                    size_t expected_size) {
    uint8_t output[32];
    size_t length = 0;
    if (call("Nat", source, 100, output, sizeof(output), &length) != 0 ||
        length != expected_size)
        return 0;
    for (size_t i = 0; i < expected_size; ++i)
        if (output[i] != expected[i])
            return 0;
    return 1;
}

static int fails(const char *source, uint8_t code) {
    uint8_t output[32];
    size_t length = 0;
    return call("Nat", source, 100, output, sizeof(output), &length) == 4 &&
           length == 1 && output[0] == code;
}

int check_source_check(void) {
    static const uint8_t function[] = {4, 1, 1};
    static const uint8_t higher[] = {4, 4, 1, 1, 1};
    static const uint8_t nested[] = {4, 4, 1, 1, 4, 1, 1};
    static const uint8_t captured[] = {4, 1, 4, 1, 1};
    static const uint8_t base[] = {1};
    static const uint8_t type[] = {0};
    uint8_t output[32];
    size_t length = 0;
    scratch[262144] = UINT64_C(0x123456789abcdef0);
    if (!succeeds("\\ (x : Nat) -> Nat = x", function, sizeof(function)))
        return 1;
    if (!succeeds("Nat", type, sizeof(type)) ||
        !succeeds("Nat -> Nat", type, sizeof(type)) ||
        !succeeds("0", base, sizeof(base)))
        return 12;
    if (!succeeds("\\ (f : Nat -> Nat) -> Nat = f 0",
                  higher, sizeof(higher)))
        return 2;
    if (!succeeds("(\\ (x : Nat) -> Nat = x) 0", base, sizeof(base)))
        return 3;
    if (!succeeds("\\ (x : Nat -> Nat) -> Nat -> Nat = "
                  "\\ (y : Nat) -> Nat = y", nested, sizeof(nested)))
        return 4;
    if (!succeeds("\\ (x : Nat -> Nat) -> Nat -> Nat = "
                  "\\ (x : Nat) -> Nat = x", nested, sizeof(nested)) ||
        !succeeds("\\ (x : Nat) -> Nat -> Nat = "
                  "\\ (y : Nat) -> Nat = x", captured, sizeof(captured)))
        return 15;
    if (!fails("\\ (x : Nat) -> Nat -> Nat = x", 7))
        return 5;
    if (!fails("\\ (Nat : Nat) -> Nat = 0", 7))
        return 13;
    if (!fails("Nat 0", 7) || !fails("0 Nat", 7) ||
        !fails("(\\ (x : Nat) -> Nat = x) Nat", 7) ||
        !fails("\\ (x : \\ (y : Nat) -> Nat = y) -> Nat = 0", 7))
        return 16;
    if (!fails("\\ (x : Nat) -> Nat)", 1))
        return 17;
    if (!fails("\\ (_ : Nat) -> Nat = 0", 2)) {
        int status = call("Nat", "\\ (_ : Nat) -> Nat = 0", 100,
                          output, sizeof(output), &length);
        return status == 4 && length == 1 ? 100 + output[0] : 14;
    }
    if (!fails("\\ (x : x) -> Nat = 0", 5) ||
        !fails("(\\ (x : Nat) -> Nat = x) x", 5))
        return 6;
    if (call("N", "\\ (x : Nat) -> Nat = x", 100, output,
             sizeof(output), &length) != 4 ||
        length != 1 || output[0] != 5)
        return 7;
    if (call("Nat", "\\ (x : Nat) -> Nat = x", 10, output,
             sizeof(output), &length) != 4 ||
        length != 1 || output[0] != 3)
        return 8;
    output[0] = 99;
    output[1] = 88;
    if (call("Nat", "\\ (x : Nat) -> Nat = x", 100, output, 2,
             &length) != 3 || length != 3 ||
        output[0] != 99 || output[1] != 88)
        return 9;
    {
        const uint8_t failed[] = {2};
        if (sourceCheck(failed, sizeof(failed), 100, output, sizeof(output),
                        &length, scratch, 262144) != 4 ||
            length != 1 || output[0] != 251)
            return 10;
    }
    {
        const uint8_t short_name[] = {0, 2, 'N'};
        if (sourceCheck(short_name, sizeof(short_name), 100, output,
                        sizeof(output), &length, scratch, 262144) != 4 ||
            length != 1 || output[0] != 253)
            return 18;
    }
    return scratch[262144] == UINT64_C(0x123456789abcdef0) ? 0 : 11;
}

#ifndef SIGMAL_WASM
int main(void) { return check_source_check(); }
#endif
