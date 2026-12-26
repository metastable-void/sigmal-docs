// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

typedef uint32_t (*entry)(const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeAdd(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeWeighted(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeLeft(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, size_t *, uint8_t *, size_t);

static size_t encode(uint32_t n, uint8_t *out) {
    size_t length = 0;
    while (n) {
        out[length++] = (uint8_t)n;
        n >>= 8;
    }
    return length;
}

static int check(entry f, const uint8_t *a, size_t a_len,
                 const uint8_t *b, size_t b_len,
                 const uint8_t *expected, size_t expected_len) {
    uint8_t out[304], scratch[304];
    size_t length = 999;
    for (size_t i = 0; i < sizeof out; ++i) out[i] = 0xa5;
    CHECK(f(a, a_len, b, b_len, out, sizeof out, &length,
            scratch, sizeof scratch) == 0);
    CHECK(length == expected_len && out[expected_len] == 0xa5);
    for (size_t i = 0; i < length; ++i) CHECK(out[i] == expected[i]);
    return 0;
}

int check_runtime_nat_two(void) {
    uint8_t a_bytes[4], b_bytes[4], expected[304];
    for (uint32_t a = 0; a <= 255; ++a) {
        for (uint32_t b = 0; b <= 255; ++b) {
            size_t alen = encode(a, a_bytes), blen = encode(b, b_bytes);
            CHECK(check(runtimeAdd, a_bytes, alen, b_bytes, blen,
                        expected, encode(a + b, expected)) == 0);
            CHECK(check(runtimeWeighted, a_bytes, alen, b_bytes, blen,
                        expected, encode(2 * a + b + 1, expected)) == 0);
        }
    }
    uint8_t wide[300], one = 1;
    for (size_t i = 0; i < sizeof wide; ++i) wide[i] = 255;
    for (size_t i = 0; i < sizeof wide; ++i) expected[i] = 0;
    expected[300] = 1;
    CHECK(check(runtimeAdd, wide, sizeof wide, &one, 1,
                expected, 301) == 0);
    CHECK(check(runtimeAdd, &one, 1, wide, sizeof wide,
                expected, 301) == 0);
    for (size_t i = 0; i < sizeof wide; ++i) expected[i] = 255;
    CHECK(check(runtimeWeighted, wide, sizeof wide, NULL, 0,
                expected, 301) == 0);
    CHECK(check(runtimeLeft, &one, 1, wide, sizeof wide, &one, 1) == 0);

    uint8_t out[304], scratch[304], invalid[2] = {1, 0};
    size_t length = 777;
    out[0] = 0xa5;
    CHECK(runtimeLeft(&one, 1, invalid, 2, out, 1, &length,
                      scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAdd(invalid, 2, &one, 1, out, 1, &length,
                     scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAdd(wide, sizeof wide, &one, 1, out, 0, &length,
                     scratch, 300) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAdd(wide, sizeof wide, &one, 1, out, 300, &length,
                     scratch, 301) == 3);
    CHECK(length == 301 && out[0] == 0xa5);
    CHECK(runtimeAdd(NULL, 0, NULL, 0, NULL, 0, &length,
                     NULL, 0) == 0 && length == 0);

    uint8_t overlap[4] = {1, 2, 0xa5, 0xa5};
    CHECK(runtimeAdd(overlap, 1, overlap, 1, overlap, 2, &length,
                     scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[0] == 2);
    overlap[0] = 1;
    CHECK(runtimeAdd(overlap, 1, overlap + 1, 1, overlap + 1, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[1] == 3);
    return 0;
}

#ifndef __wasm32__
int main(void) { return check_runtime_nat_two(); }
#endif
