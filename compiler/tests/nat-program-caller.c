// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

extern int parity(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                  uint64_t *, size_t);
extern int nextNat(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                   uint64_t *, size_t);
extern int previousNat(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int add2048(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                   uint64_t *, size_t);
extern int powerTwo(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                    uint64_t *, size_t);
extern int wideSum(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                   uint64_t *, size_t);
extern int twiceStride(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                       uint64_t *, size_t);
extern int stride257(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                     uint64_t *, size_t);
extern int carried257(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                      uint64_t *, size_t);
extern int carriedRepeat(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                         uint64_t *, size_t);
extern int powerFirst(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                      uint64_t *, size_t);
extern int partialAdd(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                      uint64_t *, size_t);
extern int skewAdd(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                   uint64_t *, size_t);
extern int weightedPair(const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, size_t *, uint64_t *, size_t);
extern int negate(const uint8_t *, size_t, uint8_t *, size_t, size_t *,
                  uint64_t *, size_t);
extern int subtract(const uint8_t *, size_t, const uint8_t *, size_t,
                    uint8_t *, size_t, size_t *, uint64_t *, size_t);

#define CHECK(condition)                                                        \
    do {                                                                        \
        if (!(condition))                                                        \
            return __LINE__;                                                    \
    } while (0)

int check_nat_program(void) {
    uint64_t scratch[2049];
    scratch[2048] = UINT64_C(0x71a6d839e4c20b5f);
    uint8_t output[40] = {0};
    size_t length = 99;
    uint8_t even[] = {4};
    uint8_t odd[] = {5};
    uint8_t full[16];
    for (size_t i = 0; i < sizeof full; ++i)
        full[i] = 0xff;

    uint8_t zero_int[] = {0}, negative_one[] = {1}, positive_one[] = {0, 1};
    uint8_t negative_two[] = {1, 1}, positive_two[] = {0, 2};
    CHECK(negate(zero_int, 1, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 0);
    CHECK(negate(negative_one, 1, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 0 && output[1] == 1);
    CHECK(negate(positive_one, 2, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 1);
    CHECK(negate(negative_two, 2, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 0 && output[1] == 2);
    CHECK(negate(positive_two, 2, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 1 && output[1] == 1);
    uint8_t big_int[18] = {0};
    for (size_t i = 1; i < sizeof big_int; ++i) big_int[i] = 0xff;
    CHECK(negate(big_int, sizeof big_int, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == sizeof big_int && output[0] == 1 && output[1] == 0xfe);
    for (size_t i = 2; i < sizeof big_int; ++i) CHECK(output[i] == 0xff);
    uint8_t bad_tag[] = {2}, bad_payload[] = {0, 1, 0}, bad_zero[] = {1, 0};
    output[0] = 0xaa;
    length = 99;
    CHECK(negate(0, 0, output, sizeof output, &length, scratch, 0) == 1);
    CHECK(negate(bad_tag, 1, output, sizeof output, &length, scratch, 0) == 1);
    CHECK(negate(bad_payload, 3, output, sizeof output, &length, scratch, 0) == 1);
    CHECK(negate(bad_zero, 2, output, sizeof output, &length, scratch, 0) == 1);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(negate(positive_one, 2, output, sizeof output, &length, scratch, 0) == 2);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(negate(negative_one, 1, output, 1, &length, scratch, 2048) == 3);
    CHECK(length == 2 && output[0] == 0xaa);
    uint8_t shared_int[] = {1, 0xaa};
    CHECK(negate(shared_int, 1, shared_int, sizeof shared_int, &length, scratch, 2048) == 0);
    CHECK(length == 2 && shared_int[0] == 0 && shared_int[1] == 1);
    int int_succeeded = 0;
    for (size_t words = 0; words <= 256; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = negate(big_int, sizeof big_int, output, sizeof output,
                            &length, scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0) {
            int_succeeded = 1;
            CHECK(length == sizeof big_int && output[0] == 1 && output[1] == 0xfe);
        } else CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    CHECK(int_succeeded);

    uint8_t five_int[] = {0, 5}, three_int[] = {0, 3};
    CHECK(subtract(five_int, 2, three_int, 2, output, sizeof output,
                   &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 0 && output[1] == 2);
    CHECK(subtract(three_int, 2, five_int, 2, output, sizeof output,
                   &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 1 && output[1] == 1);
    CHECK(subtract(negative_one, 1, negative_one, 1, output, sizeof output,
                   &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 0);
    CHECK(subtract(five_int, 2, negative_one, 1, output, sizeof output,
                   &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 0 && output[1] == 6);
    CHECK(subtract(negative_one, 1, five_int, 2, output, sizeof output,
                   &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 1 && output[1] == 5);
    uint8_t wide_negative[17] = {1};
    for (size_t i = 1; i < sizeof wide_negative; ++i)
        wide_negative[i] = 0xff;
    CHECK(subtract(zero_int, 1, wide_negative, sizeof wide_negative,
                   output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 18 && output[0] == 0 && output[17] == 1);
    for (size_t i = 1; i < 17; ++i) CHECK(output[i] == 0);
    output[0] = 0xaa;
    length = 99;
    CHECK(subtract(five_int, 2, 0, 0, output, sizeof output,
                   &length, scratch, 0) == 1);
    CHECK(subtract(five_int, 2, bad_tag, 1, output, sizeof output,
                   &length, scratch, 0) == 1);
    CHECK(subtract(five_int, 2, bad_payload, 3, output, sizeof output,
                   &length, scratch, 0) == 1);
    CHECK(subtract(five_int, 2, bad_zero, 2, output, sizeof output,
                   &length, scratch, 0) == 1);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(subtract(five_int, 2, three_int, 2, output, sizeof output,
                   &length, scratch, 0) == 2);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(subtract(five_int, 2, three_int, 2, output, 1,
                   &length, scratch, 2048) == 3);
    CHECK(length == 2 && output[0] == 0xaa);
    uint8_t second_alias[] = {0, 3, 0xaa};
    CHECK(subtract(five_int, 2, second_alias, 2, second_alias,
                   sizeof second_alias, &length, scratch, 2048) == 0);
    CHECK(length == 2 && second_alias[0] == 0 && second_alias[1] == 2);
    int subtract_succeeded = 0;
    for (size_t words = 0; words <= 256; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = subtract(zero_int, 1, wide_negative,
                              sizeof wide_negative, output, sizeof output,
                              &length, scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0) {
            subtract_succeeded = 1;
            CHECK(length == 18 && output[0] == 0 && output[17] == 1);
        } else CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    CHECK(subtract_succeeded);

    CHECK(weightedPair(0, 0, 0, 0, output, sizeof output, &length,
                       scratch, 2048) == 0);
    CHECK(length == 0);
    uint8_t five_nat[] = {5};
    CHECK(weightedPair(five_nat, 1, 0, 0, output, sizeof output, &length,
                       scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 10);
    CHECK(weightedPair(0, 0, five_nat, 1, output, sizeof output, &length,
                       scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 5);
    CHECK(weightedPair(five_nat, 1, five_nat, 1, output, sizeof output,
                       &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 15);
    uint8_t pair_shared[] = {7, 0xaa};
    CHECK(weightedPair(pair_shared, 1, five_nat, 1, pair_shared,
                       sizeof pair_shared, &length, scratch, 2048) == 0);
    CHECK(length == 1 && pair_shared[0] == 19 && pair_shared[1] == 0xaa);
    uint8_t one_nat[] = {1};
    CHECK(weightedPair(full, sizeof full, one_nat, 1, output,
                       sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 17 && output[16] == 1);
    for (size_t i = 0; i < 16; ++i)
        CHECK(output[i] == 0xff);
    CHECK(weightedPair(one_nat, 1, full, sizeof full, output,
                       sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 17 && output[0] == 1 && output[16] == 1);
    for (size_t i = 1; i < 16; ++i)
        CHECK(output[i] == 0);
    output[0] = 0xaa;
    length = 99;
    uint8_t bad_pair[] = {1, 0};
    CHECK(weightedPair(one_nat, 1, bad_pair, 2, output, sizeof output,
                       &length, scratch, 0) == 1);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(weightedPair(bad_pair, 2, one_nat, 1, output, sizeof output,
                       &length, scratch, 0) == 1);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(weightedPair(one_nat, 1, one_nat, 1, output, sizeof output,
                       &length, scratch, 0) == 2);
    CHECK(length == 99 && output[0] == 0xaa);
    CHECK(weightedPair(full, sizeof full, one_nat, 1, output, 16,
                       &length, scratch, 2048) == 3);
    CHECK(length == 17 && output[0] == 0xaa);
    int pair_succeeded = 0;
    for (size_t words = 0; words < 256; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = weightedPair(one_nat, 1, full, sizeof full, output,
                                  sizeof output, &length, scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0) {
            pair_succeeded = 1;
            CHECK(length == 17 && output[0] == 1 && output[16] == 1);
        } else {
            CHECK(length == 99 && output[0] == 0xaa);
        }
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    CHECK(pair_succeeded);

    CHECK(parity(0, 0, 0, 0, &length, scratch, 2048) == 0);
    CHECK(length == 0);
    CHECK(add2048(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 2 && output[0] == 0 && output[1] == 8);
    CHECK(add2048(full, 16, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 17 && output[0] == 0xff && output[1] == 7 &&
          output[16] == 1);
    for (size_t i = 2; i < 16; ++i)
        CHECK(output[i] == 0);
    CHECK(powerTwo(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 1);
    uint8_t sixty_four[] = {64};
    CHECK(powerTwo(sixty_four, 1, output, sizeof output, &length, scratch,
                   2048) == 0);
    CHECK(length == 9 && output[8] == 1);
    for (size_t i = 0; i < 8; ++i)
        CHECK(output[i] == 0);
    CHECK(powerFirst(sixty_four, 1, output, sizeof output, &length, scratch,
                     2048) == 0);
    CHECK(length == 9 && output[8] == 1);
    for (size_t i = 0; i < 8; ++i)
        CHECK(output[i] == 0);
    uint8_t hundred[] = {100};
    CHECK(powerTwo(hundred, 1, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 13 && output[12] == 16);
    for (size_t i = 0; i < 12; ++i)
        CHECK(output[i] == 0);
    CHECK(wideSum(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 16);
    for (size_t i = 0; i < 16; ++i)
        CHECK(output[i] == 0xff);
    CHECK(wideSum(one_nat, 1, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 17 && output[16] == 1);
    for (size_t i = 0; i < 16; ++i)
        CHECK(output[i] == 0);
    uint8_t full32[32];
    for (size_t i = 0; i < sizeof full32; ++i)
        full32[i] = 0xff;
    CHECK(wideSum(full32, sizeof full32, output, sizeof output, &length,
                  scratch, 2048) == 0);
    CHECK(length == 33 && output[0] == 0xfe && output[32] == 1);
    for (size_t i = 1; i < 16; ++i)
        CHECK(output[i] == 0xff);
    for (size_t i = 16; i < 32; ++i)
        CHECK(output[i] == 0);
    CHECK(partialAdd(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 3);
    uint8_t five[] = {5};
    CHECK(partialAdd(five, 1, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 1 && output[0] == 11);
    CHECK(partialAdd(full32, sizeof full32, output, sizeof output, &length,
                     scratch, 2048) == 0);
    CHECK(length == 33 && output[32] == 1);
    for (size_t i = 0; i < 32; ++i)
        CHECK(output[i] == 0xff);
    CHECK(twiceStride(five, 1, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 1 && output[0] == 10);
    CHECK(twiceStride(full32, sizeof full32, output, sizeof output, &length,
                      scratch, 2048) == 0);
    CHECK(length == 33 && output[0] == 0xfe && output[32] == 1);
    for (size_t i = 1; i < 32; ++i)
        CHECK(output[i] == 0xff);
    CHECK(stride257(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 0);
    CHECK(stride257(full32, sizeof full32, output, sizeof output, &length,
                    scratch, 2048) == 0);
    CHECK(length == 34 && output[0] == 0xff && output[1] == 0xfe &&
          output[32] == 0 && output[33] == 1);
    for (size_t i = 2; i < 32; ++i)
        CHECK(output[i] == 0xff);
    CHECK(carried257(0, 0, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 2 && output[0] == 1 && output[1] == 1);
    CHECK(carried257(full32, sizeof full32, output, sizeof output, &length,
                     scratch, 2048) == 0);
    CHECK(length == 34 && output[32] == 1 && output[33] == 1);
    for (size_t i = 0; i < 32; ++i)
        CHECK(output[i] == 0);
    CHECK(carriedRepeat(0, 0, output, sizeof output, &length, scratch, 2048) ==
          0);
    CHECK(length == 2 && output[0] == 3 && output[1] == 1);
    CHECK(carriedRepeat(one_nat, 1, output, sizeof output, &length, scratch,
                        2048) == 0);
    CHECK(length == 3 && output[0] == 5 && output[1] == 4 && output[2] == 1);
    CHECK(skewAdd(five, 1, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 15);
    CHECK(parity(even, 1, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 0);
    CHECK(parity(odd, 1, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 1);

    CHECK(nextNat(0, 0, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 1 && output[0] == 1);
    CHECK(nextNat(full, 16, output, sizeof output, &length, scratch, 2048) == 0);
    CHECK(length == 17 && output[16] == 1);
    for (size_t i = 0; i < 16; ++i)
        CHECK(output[i] == 0);
    uint8_t power[9] = {0};
    power[8] = 1;
    CHECK(previousNat(power, 9, output, sizeof output, &length, scratch,
                      2048) == 0);
    CHECK(length == 8);
    for (size_t i = 0; i < 8; ++i)
        CHECK(output[i] == 0xff);
    uint8_t one[] = {1};
    CHECK(previousNat(one, 1, output, sizeof output, &length, scratch,
                      2048) == 0);
    CHECK(length == 0);

    output[0] = 0xaa;
    length = 99;
    CHECK(nextNat(full, 16, output, 16, &length, scratch, 2048) == 3);
    CHECK(length == 17 && output[0] == 0xaa);
    length = 99;
    CHECK(nextNat(full, 16, output, sizeof output, &length, scratch, 4) == 2);
    CHECK(length == 99 && output[0] == 0xaa);
    uint8_t bad[] = {1, 0};
    CHECK(nextNat(bad, 2, output, sizeof output, &length, scratch, 0) == 1);
    CHECK(length == 99 && output[0] == 0xaa);

    uint8_t shared[] = {7, 0xaa};
    CHECK(nextNat(shared, 1, shared, 2, &length, scratch, 2048) == 0);
    CHECK(length == 1 && shared[0] == 8 && shared[1] == 0xaa);
    for (size_t words = 0; words <= 32; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = nextNat(odd, 1, output, sizeof output, &length, scratch,
                             words);
        CHECK(status == 0 || status == 2);
        if (status == 0)
            CHECK(length == 1 && output[0] == 6);
        else
            CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    for (size_t words = 0; words <= 32; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = add2048(full, 16, output, sizeof output, &length, scratch,
                             words);
        CHECK(status == 0 || status == 2);
        if (status == 0)
            CHECK(length == 17 && output[0] == 0xff && output[16] == 1);
        else
            CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    for (size_t words = 0; words <= 64; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = wideSum(full32, sizeof full32, output, sizeof output,
                             &length, scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0)
            CHECK(length == 33 && output[0] == 0xfe && output[32] == 1);
        else
            CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    int stride_succeeded = 0;
    for (size_t words = 0; words <= 40; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = stride257(full32, sizeof full32, output, sizeof output,
                               &length, scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0) {
            stride_succeeded = 1;
            CHECK(length == 34 && output[0] == 0xff && output[1] == 0xfe &&
                  output[33] == 1);
        } else
            CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    CHECK(stride_succeeded);
    output[0] = 0xaa;
    length = 99;
    CHECK(carried257(one_nat, 1, output, sizeof output, &length, scratch, 0) ==
          2);
    CHECK(length == 99 && output[0] == 0xaa);
    for (size_t words = 0; words <= 2048; words += 128) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = powerTwo(sixty_four, 1, output, sizeof output, &length,
                              scratch, words);
        CHECK(status == 0 || status == 2);
        if (status == 0)
            CHECK(length == 9 && output[0] == 0 && output[8] == 1);
        else
            CHECK(length == 99 && output[0] == 0xaa);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    for (size_t words = 17; words <= 19; ++words) {
        scratch[words] = UINT64_C(0x71a6d839e4c20b5f);
        output[0] = 0xaa;
        length = 99;
        int status = add2048(full32, 32, output, sizeof output, &length,
                             scratch, words);
        if (words < 19)
            CHECK(status == 2 && length == 99 && output[0] == 0xaa);
        else
            CHECK(status == 0 && length == 33 && output[0] == 0xff &&
                  output[1] == 7 && output[32] == 1);
        CHECK(scratch[words] == UINT64_C(0x71a6d839e4c20b5f));
    }
    CHECK(scratch[2048] == UINT64_C(0x71a6d839e4c20b5f));
#ifdef __wasm__
    length = 99;
    CHECK(parity(odd, 1, output, sizeof output, &length, scratch, 0x20000000U) ==
          2);
    CHECK(length == 99);
#endif
    return 0;
}

#ifndef __wasm__
int main(void) { return check_nat_program() != 0; }
#endif
