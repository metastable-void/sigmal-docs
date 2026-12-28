// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

typedef uint32_t (*entry)(const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeAdd(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeAddFirst(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeFirstStride2(const uint8_t *, size_t, const uint8_t *, size_t,
                                    uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubjectZero(const uint8_t *, size_t, const uint8_t *, size_t,
                                   uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeWideAdd(const uint8_t *, size_t, const uint8_t *, size_t,
                               uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeWeighted(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeLeft(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeMul(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSub(const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubSwap(const uint8_t *, size_t, const uint8_t *, size_t,
                               uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubPlus1(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeMulPlus1(const uint8_t *, size_t, const uint8_t *, size_t,
                                uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeMulPlus511(const uint8_t *, size_t, const uint8_t *, size_t,
                                  uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeProductAffine(const uint8_t *, size_t, const uint8_t *, size_t,
                                     uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubAffine(const uint8_t *, size_t, const uint8_t *, size_t,
                                 uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubSwapAffine(const uint8_t *, size_t, const uint8_t *, size_t,
                                     uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeAbsDifference(const uint8_t *, size_t, const uint8_t *, size_t,
                                     uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeNestedProduct(const uint8_t *, size_t, const uint8_t *, size_t,
                                     uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeNestedPred(const uint8_t *, size_t, const uint8_t *, size_t,
                                  uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeProductsSub(const uint8_t *, size_t, const uint8_t *, size_t,
                                   uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeSubSwapPlus1(const uint8_t *, size_t, const uint8_t *, size_t,
                                    uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeConstantTwo(const uint8_t *, size_t, const uint8_t *, size_t,
                                   uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeUniformTwo(const uint8_t *, size_t, const uint8_t *, size_t,
                                  uint8_t *, size_t, size_t *, uint8_t *, size_t);
extern uint32_t runtimeChooseTwo(const uint8_t *, size_t, const uint8_t *, size_t,
                                 uint8_t *, size_t, size_t *, uint8_t *, size_t);

static size_t encode(uint64_t n, uint8_t *out) {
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
    uint8_t out[604], scratch[1904];
    size_t length = 999;
    for (size_t i = 0; i < sizeof out; ++i) out[i] = 0xa5;
    CHECK(f(a, a_len, b, b_len, out, sizeof out, &length,
            scratch, sizeof scratch) == 0);
    CHECK(length == expected_len && out[expected_len] == 0xa5);
    for (size_t i = 0; i < length; ++i) CHECK(out[i] == expected[i]);
    return 0;
}

int check_runtime_nat_two(void) {
    uint8_t a_bytes[8], b_bytes[8], expected[604];
    for (uint32_t a = 0; a <= 255; ++a) {
        for (uint32_t b = 0; b <= 255; ++b) {
            size_t alen = encode(a, a_bytes), blen = encode(b, b_bytes);
            CHECK(check(runtimeAdd, a_bytes, alen, b_bytes, blen,
                        expected, encode(a + b, expected)) == 0);
            CHECK(check(runtimeAddFirst, a_bytes, alen, b_bytes, blen,
                        expected, encode(a + b, expected)) == 0);
            CHECK(check(runtimeFirstStride2, a_bytes, alen, b_bytes, blen,
                        expected, encode(2 * a + b, expected)) == 0);
            CHECK(check(runtimeWeighted, a_bytes, alen, b_bytes, blen,
                        expected, encode(2 * a + b + 1, expected)) == 0);
            CHECK(check(runtimeMul, a_bytes, alen, b_bytes, blen,
                        expected, encode((uint64_t)a * b, expected)) == 0);
            CHECK(check(runtimeSub, a_bytes, alen, b_bytes, blen,
                        expected, encode(a > b ? a - b : 0, expected)) == 0);
            CHECK(check(runtimeChooseTwo, a_bytes, alen, b_bytes, blen,
                        expected, encode(a ? a - 1 : b, expected)) == 0);
            CHECK(check(runtimeSubPlus1, a_bytes, alen, b_bytes, blen,
                        expected, encode((a > b ? a - b : 0) + 1, expected)) == 0);
            CHECK(check(runtimeMulPlus1, a_bytes, alen, b_bytes, blen,
                        expected, encode((uint64_t)a * b + 1, expected)) == 0);
            CHECK(check(runtimeProductAffine, a_bytes, alen, b_bytes, blen,
                        expected, encode(2 * (uint64_t)a * b + 3 * a + b + 511,
                                         expected)) == 0);
            CHECK(check(runtimeSubAffine, a_bytes, alen, b_bytes, blen,
                        expected, encode(a > b ? a : b, expected)) == 0);
            CHECK(check(runtimeSubSwapAffine, a_bytes, alen, b_bytes, blen,
                        expected, encode(a > b ? a : b, expected)) == 0);
            CHECK(check(runtimeAbsDifference, a_bytes, alen, b_bytes, blen,
                        expected, encode(a > b ? a - b : b - a, expected)) == 0);
            CHECK(check(runtimeNestedProduct, a_bytes, alen, b_bytes, blen,
                        expected, encode((uint64_t)(a + b) * b, expected)) == 0);
            CHECK(check(runtimeNestedPred, a_bytes, alen, b_bytes, blen,
                        expected, encode((uint64_t)(a ? a - 1 : 0) * b, expected)) == 0);
            CHECK(check(runtimeProductsSub, a_bytes, alen, b_bytes, blen,
                        expected, encode(a > b ? (uint64_t)a * a - (uint64_t)b * b : 0,
                                         expected)) == 0);
        }
    }
    uint32_t samples[] = {0, 1, 255, 256, 65535, 65536, 0xffffffffu};
    for (size_t i = 0; i < sizeof samples / sizeof samples[0]; ++i)
        for (size_t j = 0; j < sizeof samples / sizeof samples[0]; ++j)
            CHECK(check(runtimeMul, a_bytes, encode(samples[i], a_bytes),
                        b_bytes, encode(samples[j], b_bytes), expected,
                        encode((uint64_t)samples[i] * samples[j], expected)) == 0);
    for (size_t i = 0; i < sizeof samples / sizeof samples[0]; ++i)
        for (size_t j = 0; j < sizeof samples / sizeof samples[0]; ++j)
            CHECK(check(runtimeNestedPred, a_bytes, encode(samples[i], a_bytes),
                        b_bytes, encode(samples[j], b_bytes), expected,
                        encode((uint64_t)(samples[i] ? samples[i] - 1 : 0) * samples[j],
                               expected)) == 0);
    uint8_t wide[300], one = 1;
    const uint8_t wide_sum[] = {1, 0, 0, 0, 0, 0, 0, 0, 1};
    CHECK(check(runtimeWideAdd, &one, 1, &one, 1,
                wide_sum, sizeof wide_sum) == 0);
    uint8_t limited_out[10] = {0xa5}, limited_scratch[8];
    size_t limited_length = 777;
    CHECK(runtimeWideAdd(&one, 1, &one, 1, limited_out,
                         sizeof limited_out, &limited_length,
                         limited_scratch, sizeof limited_scratch) == 2);
    CHECK(limited_length == 777 && limited_out[0] == 0xa5);
    for (size_t i = 0; i < sizeof wide; ++i) wide[i] = 255;
    for (size_t i = 0; i < 8; ++i) expected[i] = 255;
    for (size_t i = 8; i < sizeof wide; ++i) expected[i] = 0;
    expected[sizeof wide] = 1;
    CHECK(check(runtimeWideAdd, NULL, 0, wide, sizeof wide,
                expected, sizeof wide + 1) == 0);
    for (size_t i = 0; i < sizeof wide; ++i) expected[i] = 0;
    expected[300] = 1;
    CHECK(check(runtimeAdd, wide, sizeof wide, &one, 1,
                expected, 301) == 0);
    CHECK(check(runtimeAdd, &one, 1, wide, sizeof wide,
                expected, 301) == 0);
    CHECK(check(runtimeAddFirst, wide, sizeof wide, &one, 1,
                expected, 301) == 0);
    CHECK(check(runtimeAddFirst, &one, 1, wide, sizeof wide,
                expected, 301) == 0);
    expected[0] = 1;
    CHECK(check(runtimeFirstStride2, &one, 1, wide, sizeof wide,
                expected, 301) == 0);
    for (size_t i = 0; i < sizeof wide; ++i) expected[i] = 255;
    CHECK(check(runtimeFirstStride2, wide, sizeof wide, &one, 1,
                expected, 301) == 0);
    CHECK(check(runtimeSubjectZero, wide, sizeof wide, &one, 1,
                wide, sizeof wide) == 0);
    CHECK(check(runtimeSubjectZero, &one, 1, wide, sizeof wide,
                &one, 1) == 0);
    for (size_t i = 0; i < sizeof wide; ++i) expected[i] = 255;
    CHECK(check(runtimeWeighted, wide, sizeof wide, NULL, 0,
                expected, 301) == 0);
    CHECK(check(runtimeLeft, &one, 1, wide, sizeof wide, &one, 1) == 0);
    CHECK(check(runtimeUniformTwo, wide, sizeof wide, &one, 1,
                wide, sizeof wide) == 0);
    CHECK(check(runtimeMul, wide, sizeof wide, &one, 1,
                wide, sizeof wide) == 0);
    CHECK(check(runtimeMul, &one, 1, wide, sizeof wide,
                wide, sizeof wide) == 0);
    expected[0] = 254;
    for (size_t i = 1; i < sizeof wide; ++i) expected[i] = 255;
    CHECK(check(runtimeSub, wide, sizeof wide, &one, 1,
                expected, sizeof wide) == 0);
    CHECK(check(runtimeSub, &one, 1, wide, sizeof wide,
                NULL, 0) == 0);
    uint8_t power[33] = {0};
    power[32] = 1;
    for (size_t i = 0; i < 32; ++i) expected[i] = 255;
    CHECK(check(runtimeSub, power, sizeof power, &one, 1,
                expected, 32) == 0);
    CHECK(check(runtimeSubSwap, &one, 1, power, sizeof power,
                expected, 32) == 0);
    CHECK(check(runtimeSub, power, sizeof power, power, sizeof power,
                NULL, 0) == 0);
    uint8_t lower[3] = {0, 0, 1}, subtract[2] = {255, 255};
    CHECK(check(runtimeSub, lower, 3, subtract, 2, &one, 1) == 0);
    uint8_t a_three[3] = {5, 2, 1}, b_three[3] = {2, 2, 1}, three = 3;
    CHECK(check(runtimeSub, a_three, 3, b_three, 3, &three, 1) == 0);
    uint8_t a_under[2] = {0, 1}, b_under[2] = {1, 1};
    CHECK(check(runtimeSub, a_under, 2, b_under, 2, NULL, 0) == 0);
    CHECK(check(runtimeSubAffine, a_under, 2, b_under, 2,
                b_under, 2) == 0);
    CHECK(check(runtimeSubAffine, &one, 1, wide, sizeof wide,
                wide, sizeof wide) == 0);
    uint8_t two = 2, five = 5, two_fifty_six[2] = {0, 1};
    CHECK(check(runtimeSubSwapAffine, &one, 1, two_fifty_six, 2,
                two_fifty_six, 2) == 0);
    uint8_t product_plus_one[2] = {2, 254};
    CHECK(check(runtimeSubPlus1, NULL, 0, NULL, 0, &one, 1) == 0);
    CHECK(check(runtimeSubPlus1, &five, 1, &five, 1, &one, 1) == 0);
    CHECK(check(runtimeSubPlus1, &one, 1, &two, 1, &one, 1) == 0);
    CHECK(check(runtimeSubPlus1, &one, 1, a_under, 2, &one, 1) == 0);
    CHECK(check(runtimeSubPlus1, wide, 1, NULL, 0,
                two_fifty_six, 2) == 0);
    uint8_t five_twelve[2] = {0, 2}, two_fifty_seven[2] = {1, 1};
    CHECK(check(runtimeSubPlus1, five_twelve, 2, two_fifty_seven, 2,
                two_fifty_six, 2) == 0);
    CHECK(check(runtimeSubPlus1, power, sizeof power, &one, 1,
                power, sizeof power) == 0);
    CHECK(check(runtimeMulPlus1, NULL, 0, wide, sizeof wide, &one, 1) == 0);
    CHECK(check(runtimeMulPlus1, wide, 1, wide, 1,
                product_plus_one, 2) == 0);
    CHECK(check(runtimeSubSwapPlus1, &one, 1, &five, 1,
                &five, 1) == 0);
    uint8_t one_at_65536[3] = {0, 0, 1};
    CHECK(check(runtimeMulPlus511, wide, 1, wide, 1,
                one_at_65536, 3) == 0);
    const uint8_t huge_constant[17] = {
        0x11, 0x00, 0xff, 0xee, 0xdd, 0xcc, 0xbb, 0xaa, 0x00,
        0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11
    };
    CHECK(check(runtimeConstantTwo, NULL, 0, NULL, 0,
                huge_constant, sizeof huge_constant) == 0);
    size_t zero_length = 777;
    CHECK(runtimeMul(NULL, 0, wide, sizeof wide, NULL, 0,
                     &zero_length, NULL, 0) == 0 && zero_length == 0);
    expected[0] = 1;
    for (size_t i = 1; i < 300; ++i) expected[i] = 0;
    expected[300] = 254;
    for (size_t i = 301; i < 600; ++i) expected[i] = 255;
    CHECK(check(runtimeMul, wide, sizeof wide, wide, sizeof wide,
                expected, 600) == 0);
    expected[0] = 253;
    expected[1] = 1;
    for (size_t i = 2; i < 600; ++i) expected[i] = 0;
    expected[600] = 2;
    CHECK(check(runtimeProductAffine, wide, sizeof wide, wide, sizeof wide,
                expected, 601) == 0);
    expected[0] = 252;
    expected[1] = 1;
    for (size_t i = 2; i < 300; ++i) expected[i] = 0;
    expected[300] = 3;
    CHECK(check(runtimeProductAffine, wide, sizeof wide, NULL, 0,
                expected, 301) == 0);
    expected[0] = 254;
    for (size_t i = 1; i < 300; ++i) expected[i] = 255;
    CHECK(check(runtimeAbsDifference, wide, sizeof wide, &one, 1,
                expected, 300) == 0);
    for (size_t i = 0; i < 300; ++i) expected[i] = 0;
    expected[300] = 1;
    CHECK(check(runtimeNestedProduct, wide, sizeof wide, &one, 1,
                expected, 301) == 0);
    expected[300] = 254;
    for (size_t i = 301; i < 600; ++i) expected[i] = 255;
    CHECK(check(runtimeProductsSub, wide, sizeof wide, &one, 1,
                expected, 600) == 0);

    uint8_t out[604], scratch[1904], invalid[2] = {1, 0};
    size_t length = 777;
    out[0] = 0xa5;
    CHECK(runtimeLeft(&one, 1, invalid, 2, out, 1, &length,
                      scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAdd(invalid, 2, &one, 1, out, 1, &length,
                     scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeMul(&one, 1, invalid, 2, out, 1, &length,
                     scratch, sizeof scratch) == 1);
    CHECK(runtimeProductAffine(&one, 1, invalid, 2, out, 1, &length,
                               scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeSub(&one, 1, invalid, 2, out, 1, &length,
                     scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeConstantTwo(invalid, 2, NULL, 0, out, 0, &length,
                             scratch, 0) == 1);
    CHECK(runtimeConstantTwo(NULL, 0, invalid, 2, out, 0, &length,
                             scratch, 0) == 1);
    CHECK(runtimeUniformTwo(&one, 1, invalid, 2, out, 0, &length,
                            scratch, 0) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeConstantTwo(NULL, 0, NULL, 0, out, 0, &length,
                             scratch, 16) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeConstantTwo(NULL, 0, NULL, 0, out, 16, &length,
                             scratch, 17) == 3);
    CHECK(length == 17 && out[0] == 0xa5);
    out[17] = 0xa5;
    CHECK(runtimeConstantTwo(NULL, 0, NULL, 0, out, 17, &length,
                             scratch, 17) == 0);
    CHECK(length == 17 && out[17] == 0xa5);
    for (size_t i = 0; i < 17; ++i) CHECK(out[i] == huge_constant[i]);
    length = 777;
    out[0] = 0xa5;
    CHECK(runtimeMul(NULL, 0, invalid, 2, NULL, 0, &length,
                     NULL, 0) == 1);
    CHECK(length == 777);
    CHECK(runtimeMul(&one, 1, &one, 1, out, 1, &length,
                     scratch, 1) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeMul(&one, 1, &one, 1, out, 1, &length,
                     scratch, 2) == 0);
    CHECK(length == 1 && out[0] == 1);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeSub(power, sizeof power, &one, 1, out, 0, &length,
                     scratch, 32) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeSub(power, sizeof power, &one, 1, out, 0, &length,
                     scratch, 33) == 3);
    CHECK(length == 32 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeSub(&one, 1, power, sizeof power, out, 0, &length,
                     NULL, 0) == 0 && length == 0);
    length = 777;
    CHECK(runtimeSub(&one, 1, &three, 1, out, 0, &length,
                     NULL, 0) == 2 && length == 777);
    CHECK(runtimeSub(&one, 1, a_under, sizeof a_under, out, 0, &length,
                     NULL, 0) == 0 && length == 0);
    length = 777;
    CHECK(runtimeSubSwap(&one, 1, power, sizeof power, out, 0, &length,
                         scratch, 32) == 2 && length == 777);
    CHECK(runtimeSubSwap(&one, 1, power, sizeof power, out, 0, &length,
                         scratch, 33) == 3 && length == 32);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeSubPlus1(invalid, 2, &one, 1, out, 0, &length,
                          NULL, 0) == 1);
    CHECK(runtimeSubPlus1(&one, 1, a_under, 2, out, 0, &length,
                          NULL, 0) == 2);
    CHECK(runtimeMulPlus1(NULL, 0, wide, sizeof wide, out, 0, &length,
                          NULL, 0) == 2);
    CHECK(runtimeSubPlus1(wide, 1, NULL, 0, out, 1, &length,
                          scratch, 1) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeSubPlus1(wide, 1, NULL, 0, out, 1, &length,
                          scratch, 2) == 3);
    CHECK(length == 2 && out[0] == 0xa5);
    CHECK(runtimeSubPlus1(power, sizeof power, &one, 1, out, 0,
                          &length, scratch, 33) == 3);
    CHECK(length == 33 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeMulPlus511(wide, 1, wide, 1, out, 3, &length,
                            scratch, 2) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeMulPlus511(wide, 1, wide, 1, out, 2, &length,
                            scratch, 3) == 3);
    CHECK(length == 3 && out[0] == 0xa5);
    out[0] = 0xa5;
    length = 777;
    CHECK(runtimeAdd(wide, sizeof wide, &one, 1, out, 0, &length,
                     scratch, 300) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAdd(wide, sizeof wide, &one, 1, out, 300, &length,
                     scratch, 301) == 3);
    CHECK(length == 301 && out[0] == 0xa5);
    CHECK(runtimeAdd(NULL, 0, NULL, 0, NULL, 0, &length,
                     NULL, 0) == 0 && length == 0);
    length = 777;
    CHECK(runtimeMul(wide, sizeof wide, wide, sizeof wide, out, sizeof out,
                     &length, scratch, 599) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeMul(wide, sizeof wide, wide, sizeof wide, out, 599,
                     &length, scratch, 600) == 3);
    CHECK(length == 600 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeMul(wide, sizeof wide, &one, 1, out, 299,
                     &length, scratch, 301) == 3);
    CHECK(length == 300 && out[0] == 0xa5);
    scratch[600] = 0xa5;
    CHECK(runtimeMul(wide, sizeof wide, wide, sizeof wide, out, 600,
                     &length, scratch, 600) == 0);
    CHECK(length == 600 && scratch[600] == 0xa5);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeSubAffine(&one, 1, wide, sizeof wide, out, sizeof out,
                           &length, scratch, 299) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeSubAffine(&one, 1, wide, sizeof wide, out, 299,
                           &length, scratch, 300) == 3);
    CHECK(length == 300 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeProductAffine(wide, 1, wide, 1, out, 3,
                               &length, scratch, 2) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeProductAffine(wide, 1, wide, 1, out, 2,
                               &length, scratch, 3) == 3);
    CHECK(length == 3 && out[0] == 0xa5);
    CHECK(runtimeProductAffine(wide, 1, wide, 1, out, 3,
                               &length, scratch, 3) == 0);
    CHECK(length == 3 && out[0] == 253 && out[1] == 1 && out[2] == 2);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeProductAffine(wide, sizeof wide, wide, sizeof wide,
                               out, sizeof out, &length, scratch, 600) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeProductAffine(wide, sizeof wide, wide, sizeof wide,
                               out, 600, &length, scratch, 601) == 3);
    CHECK(length == 601 && out[0] == 0xa5);

    uint8_t overlap[4] = {1, 2, 0xa5, 0xa5};
    CHECK(runtimeAdd(overlap, 1, overlap, 1, overlap, 2, &length,
                     scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[0] == 2);
    overlap[0] = 1;
    CHECK(runtimeAdd(overlap, 1, overlap + 1, 1, overlap + 1, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[1] == 3);
    overlap[0] = 2; overlap[1] = 3;
    CHECK(runtimeMul(overlap, 1, overlap + 1, 1, overlap, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[0] == 6);
    overlap[0] = 2; overlap[1] = 3;
    CHECK(runtimeMul(overlap, 1, overlap + 1, 1, overlap + 1, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[1] == 6);
    overlap[0] = 3;
    CHECK(runtimeMul(overlap, 1, overlap, 1, overlap, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[0] == 9);
    overlap[0] = 3; overlap[1] = 2;
    CHECK(runtimeSub(overlap, 1, overlap + 1, 1, overlap + 1, 2,
                     &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[1] == 1);
    overlap[0] = 2; overlap[1] = 3;
    CHECK(runtimeProductAffine(overlap, 1, overlap + 1, 1, overlap, 4,
                               &length, scratch, sizeof scratch) == 0);
    CHECK(length == 2 && overlap[0] == 20 && overlap[1] == 2);
    overlap[0] = 255; overlap[1] = 0xa5;
    CHECK(runtimeSubPlus1(overlap, 1, NULL, 0, overlap, 2, &length,
                          scratch, sizeof scratch) == 0);
    CHECK(length == 2 && overlap[0] == 0 && overlap[1] == 1);
    overlap[1] = 1;
    CHECK(runtimeSubPlus1(wide, 1, overlap + 1, 1, overlap + 1, 2,
                          &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[1] == 255);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeAbsDifference(invalid, 2, &one, 1, out, 1,
                               &length, scratch, sizeof scratch) == 1);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAbsDifference(&five, 1, &three, 1, out, 1,
                               &length, scratch, 1) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAbsDifference(&five, 1, &three, 1, out, 0,
                               &length, scratch, 2) == 3);
    CHECK(length == 1 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeAbsDifference(&five, 1, &five, 1, out, 1,
                               &length, scratch, 0) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeAbsDifference(&five, 1, &five, 1, out, 1,
                               &length, scratch, 1) == 0);
    CHECK(length == 0 && out[0] == 0xa5);
    length = 777;
    CHECK(runtimeNestedProduct(wide, 1, &one, 1, out, 2,
                               &length, scratch, 4) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeNestedProduct(wide, 1, &one, 1, out, 1,
                               &length, scratch, 5) == 3);
    CHECK(length == 2 && out[0] == 0xa5);
    CHECK(runtimeNestedProduct(wide, 1, &one, 1, out, 2,
                               &length, scratch, 5) == 0);
    CHECK(length == 2 && out[0] == 0 && out[1] == 1);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeNestedPred(two_fifty_six, 2, &two, 1, out, 2,
                            &length, scratch, 2) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeNestedPred(two_fifty_six, 2, &two, 1, out, 2,
                            &length, scratch, 3) == 0);
    CHECK(length == 2 && out[0] == 254 && out[1] == 1);
    length = 777; out[0] = 0xa5;
    CHECK(runtimeProductsSub(&five, 1, &three, 1, out, 1,
                             &length, scratch, 2) == 2);
    CHECK(length == 777 && out[0] == 0xa5);
    CHECK(runtimeProductsSub(&five, 1, &three, 1, out, 1,
                             &length, scratch, 3) == 0);
    CHECK(length == 1 && out[0] == 16);
    overlap[0] = 5; overlap[1] = 3;
    CHECK(runtimeProductsSub(overlap, 1, overlap + 1, 1, overlap, 1,
                             &length, scratch, sizeof scratch) == 0);
    CHECK(length == 1 && overlap[0] == 16);
    return 0;
}

#ifndef __wasm32__
int main(void) { return check_runtime_nat_two(); }
#endif
