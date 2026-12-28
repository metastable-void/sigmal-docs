/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>
#include <stddef.h>

extern uint32_t wordPower(uint32_t base, uint32_t count);
extern uint32_t wordAcc(uint32_t count, uint32_t seed);
extern uint32_t fixedPair(uint32_t count, uint32_t a, uint32_t b);
extern uint32_t wordIndex(uint32_t count, uint32_t seed);
extern uint32_t wordLast(uint32_t count, uint32_t seed);
extern _Bool wordParity(uint32_t count);
extern uint8_t wordByte(uint32_t count);
extern uint32_t wordAfter(uint32_t base, uint32_t count);
extern uint32_t wordNested(uint32_t count);
extern uint32_t wordTest(uint32_t base, uint32_t count);
extern _Bool wordBool(uint32_t base, uint32_t count);
extern uint64_t wordPower64(uint64_t base, uint64_t count);
extern uint64_t wordConstant64(uint64_t count);
extern uint64_t wordWalk64(uint64_t base, uint64_t count);
extern uint64_t choicePower64(uint64_t base, uint64_t count);
extern uint64_t choiceAfter64(uint64_t base, uint64_t count);
extern uint64_t matchOperand(uint64_t outer, uint64_t inner, uint64_t count);
extern uint32_t wordConstant(uint64_t count);
extern uint32_t foldArg(uint32_t count);
extern uint32_t foldChoiceArg(uint32_t flag, uint64_t count);
extern uint32_t projectedCall(uint32_t flag, uint32_t count);
extern uint32_t projectedEnum(uint32_t flag, uint32_t count);
extern uint32_t sharedProjected(uint32_t flag, uint32_t count);
extern uint32_t inactiveZeroFold(uint64_t count, uint64_t other);
extern uint64_t fibRecord(uint32_t count);
extern uint64_t tailFib(uint32_t count, uint64_t a, uint64_t b);
extern uint64_t tailConstant(uint32_t count, uint64_t a, uint64_t b);
extern uint64_t tailIndex(uint32_t count, uint64_t a, uint64_t b);
extern uint64_t swapRecord(uint32_t count);
extern uint64_t nestedRecord(uint32_t count);
extern uint64_t mixedRecord(uint32_t count);
extern uint64_t constantRecord(uint64_t count);
extern uint64_t trailingRecord(uint32_t count, uint64_t seed);
extern uint64_t recordAcc(uint32_t count, uint64_t seed);
extern uint64_t scalarNestedStep(uint32_t count, uint32_t inner);
extern uint32_t repeatFold(uint32_t current, uint32_t count);
extern uint32_t ramFoldBounds(const uint8_t *data, uint32_t start,
                              uint32_t len, uint32_t seed);
extern uint32_t byteSeedFold(const uint8_t *data, size_t len, uint32_t seed);
extern uint32_t byteStepFold(const uint8_t *data, size_t len);
extern uint32_t byteStepSelected(const uint8_t *data, size_t len,
                                 uint32_t flag, uint32_t count);
extern uint32_t listWordFold(const uint8_t *data, size_t len,
                             uint32_t base, uint32_t seed);
extern uint32_t listRecord(const uint8_t *data, size_t len);
extern uint32_t listRight(const uint8_t *data, size_t len);
extern uint32_t variantScore(const uint64_t *nodes, size_t word_count,
                             uint64_t *scratch, size_t scratch_cap, uint32_t *out);
extern uint32_t evalExpr(const uint64_t *nodes, size_t word_count,
                         uint64_t *scratch, size_t scratch_cap, uint32_t *out);

static uint32_t sent;
uint32_t sendWord(uint32_t value) {
    ++sent;
    return value + 5;
}

int check_word_nat(void) {
    uint64_t a = 0, b = 1;
    for (uint32_t n = 0; n <= 94; ++n) {
        if (fibRecord(n) != a) return 126;
        if (tailFib(n, 0, 1) != a) return 148;
        uint64_t next = a + b;
        a = b;
        b = next;
    }
    if (tailFib(0, 7, 9) != 7 || tailFib(1, 7, 9) != 9 ||
        tailFib(2, 7, 9) != 16) return 149;
    if (tailConstant(0, 7, 9) != 16 || tailConstant(1, 7, 9) != 7 ||
        tailConstant(UINT32_MAX, 7, 9) != 7) return 150;
    if (tailIndex(0, 7, 9) != 79 || tailIndex(1, 7, 9) != 97 ||
        tailIndex(2, 7, 9) != 89) return 151;
    for (uint32_t n = 0; n <= 257; ++n) {
        if (swapRecord(n) != (n & 1 ? 40u : 32u)) return 127;
    }
    for (uint32_t n = 0; n <= 16; ++n) {
        if (nestedRecord(n) != ((uint64_t)n * (n + 1) / 2)) return 128;
    }
    if (mixedRecord(0) != 0 || mixedRecord(1) != 2 ||
        mixedRecord(2) != 2 || mixedRecord(10) != 2) return 130;
    if (constantRecord(0) != 1 || constantRecord(1) != 3 ||
        constantRecord(UINT64_MAX) != 3) return 129;
    const uint64_t record_seeds[] = {0, 1, 3, UINT64_MAX};
    for (unsigned i = 0; i < sizeof record_seeds / sizeof record_seeds[0]; ++i) {
        uint64_t x = record_seeds[i], y = 1;
        for (uint32_t n = 0; n <= 20; ++n) {
            if (recordAcc(n, record_seeds[i]) != x) return 143;
            if (trailingRecord(n, record_seeds[i]) != x + y) return 132;
            uint64_t next = x + y;
            x = y;
            y = next;
        }
    }
    uint64_t fib_a = 0, fib_b = 1;
    for (uint32_t inner = 0; inner <= 8; ++inner) {
        uint64_t expected = 0;
        for (uint32_t count = 0; count <= 8; ++count) {
            if (scalarNestedStep(count, inner) != expected) return 131;
            expected = expected == 0 ? fib_a + inner : 2 * expected;
        }
        uint64_t next = fib_a + fib_b;
        fib_a = fib_b;
        fib_b = next;
    }
    const uint32_t bases[] = {0, 1, 2, 257, UINT32_MAX};
    const uint32_t counts[] = {0, 1, 2, 10, 255, 256, 257, 65536};
    for (unsigned i = 0; i < sizeof bases / sizeof bases[0]; ++i) {
        uint32_t expected = bases[i] * 3u + 9u;
        for (uint32_t n = 0; n <= 5; ++n) {
            if (fixedPair(n, bases[i], 9) != expected) return 47;
            expected = expected * 10u + 9u + n;
        }
    }
    for (unsigned j = 0; j < sizeof counts / sizeof counts[0]; ++j) {
        if (wordParity(counts[j]) != (counts[j] & 1u)) return 146;
        if (wordByte(counts[j]) != (uint8_t)counts[j]) return 147;
    }
    for (uint32_t n = 0; n <= 8; ++n) {
        for (unsigned i = 0; i < sizeof bases / sizeof bases[0]; ++i) {
            uint32_t up = 0, down = bases[i];
            for (uint32_t k = 0; k < n; ++k) {
                up = up * 10u + k;
                down = down * 10u + (n - 1u - k);
            }
            if (wordIndex(n, bases[i]) != up * 1000u + down) return 144;
            uint32_t prev = n ? n - 1u : bases[i];
            uint32_t last = n ? 0 : bases[i];
            if (wordLast(n, bases[i]) != prev * 1000u + last) return 145;
        }
    }
    for (unsigned i = 0; i < sizeof bases / sizeof bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof counts / sizeof counts[0]; ++j) {
            uint32_t expected = 1;
            for (uint32_t k = 0; k < counts[j]; ++k) expected *= bases[i];
            if (wordPower(bases[i], counts[j]) != expected) return 1 + i * 8 + j;
            uint32_t tail_expected = bases[i];
            for (uint32_t k = 0; k < counts[j]; ++k)
                tail_expected = tail_expected * 3u + 1u;
            if (wordAcc(counts[j], bases[i]) != tail_expected) return 142;
            if (wordAfter(bases[i], counts[j]) != expected * 3u + 1u)
                return 200 + i * 8 + j;
            uint32_t power3 = 1;
            for (uint32_t k = 0; k < counts[j]; ++k) power3 *= 3;
            if (wordTest(bases[i], counts[j]) != (expected == 0 ? power3 : 1))
                return 300 + i * 8 + j;
            if (wordBool(bases[i], counts[j]) !=
                (bases[i] == 0 ? power3 == 1 : 1)) return 350 + i * 8 + j;
        }
    }
    const uint64_t wide_bases[] = {0, 1, 2, 257, UINT64_MAX};
    const uint64_t wide_counts[] = {0, 1, 2, 10, 64, 255, 256, 257, 65536};
    for (unsigned i = 0; i < sizeof wide_bases / sizeof wide_bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof wide_counts / sizeof wide_counts[0]; ++j) {
            uint64_t expected = 1;
            for (uint64_t k = 0; k < wide_counts[j]; ++k) expected *= wide_bases[i];
            if (wordPower64(wide_bases[i], wide_counts[j]) != expected) return 50 + i * 9 + j;
            expected = 1;
            const uint64_t chosen = wide_bases[i] == 0 ? 3 : wide_bases[i];
            for (uint64_t k = 0; k < wide_counts[j]; ++k) expected *= chosen;
            if (choicePower64(wide_bases[i], wide_counts[j]) != expected) return 150 + i * 9 + j;
            if (choiceAfter64(wide_bases[i], wide_counts[j]) != expected + 1u)
                return 250 + i * 9 + j;
        }
    }
    if (wordConstant64(0) != 1 || wordConstant64(1) != 2 ||
        wordConstant64(UINT64_MAX) != 2) return 42;
    const uint64_t walk_counts[] = {0, 1, 2, 10, 64, 257};
    for (unsigned i = 0; i < sizeof wide_bases / sizeof wide_bases[0]; ++i) {
        for (unsigned j = 0; j < sizeof walk_counts / sizeof walk_counts[0]; ++j) {
            uint64_t expected = wide_bases[i] + 1;
            for (uint64_t k = 0; k < walk_counts[j]; ++k)
                expected = expected == 0 ? wide_bases[i] : expected * 3;
            if (wordWalk64(wide_bases[i], walk_counts[j]) != expected) return 100 + i * 6 + j;
        }
    }
    if (wordConstant(0) != 1 || wordConstant(1) != 2 ||
        wordConstant(UINT64_MAX) != 2) return 41;
    if (matchOperand(0, 0, UINT64_MAX) != 9 ||
        matchOperand(1, 1, UINT64_MAX) != 8 ||
        matchOperand(1, 0, 0) != 2 ||
        matchOperand(1, 0, 5) != 244) return 43;
    if (foldArg(0) != 6 || foldArg(3) != 32 || sent != 2) return 44;
    if (foldChoiceArg(0, UINT64_MAX) != 12 ||
        foldChoiceArg(1, 5) != 248 || sent != 4) return 45;
    if (projectedCall(0, 3) != 11 ||
        projectedCall(1, UINT32_MAX) != 12 || sent != 6) return 124;
    if (projectedEnum(0, 3) != 6 ||
        projectedEnum(1, UINT32_MAX) != 7 ||
        projectedEnum(0, 0) != 0) return 140;
    if (sharedProjected(0, UINT32_MAX) != 15 ||
        sharedProjected(1, 0) != 0 ||
        sharedProjected(1, 5) != 20) return 125;
    if (inactiveZeroFold(1, UINT64_MAX) != 7 ||
        inactiveZeroFold(0, 5) != 243) return 46;
    if (repeatFold(0, 5) != 10 || repeatFold(0, 0) != 8 ||
        repeatFold(8, UINT32_MAX) != 8) return 47;
    const uint8_t fold_data[] = {9, 9, 1, 2, 3, 4, 9};
    if (ramFoldBounds(fold_data, 1, 2, 3) != 26 ||
        ramFoldBounds(fold_data, 1, 0, 3) != 6) return 48;
    if (byteSeedFold(fold_data + 2, 4, 0) != 16 ||
        byteSeedFold(fold_data + 2, 4, 5) != 22 ||
        byteSeedFold(fold_data, 0, 5) != 12) return 49;
    if (byteStepFold(fold_data + 2, 4) != 86 ||
        byteStepFold(fold_data, 2) != 11 ||
        byteStepFold(fold_data, 0) != 0 ||
        byteStepFold(fold_data + 2, 2) != 4) return 120;
    const uint8_t reverse_bytes[] = {2, 1};
    if (byteStepFold(reverse_bytes, 2) != 3) return 121;
    const uint8_t edge_bytes[] = {0, 1, 255};
    if (byteStepFold(edge_bytes, 3) != 257) return 122;
    if (byteStepSelected(fold_data + 2, 4, 0, 2) != 58 ||
        byteStepSelected(fold_data + 2, 4, 1, UINT32_MAX) != 10 ||
        byteStepSelected(fold_data, 0, 0, UINT32_MAX) != 0 ||
        byteStepSelected(fold_data + 2, 4, 0, 0) != 10) return 123;
    if (listWordFold(fold_data + 2, 4, 2, 1) != 42 ||
        listWordFold(fold_data + 4, 2, 2,
                     listWordFold(fold_data + 2, 2, 2, 1)) != 42 ||
        listWordFold(NULL, 0, 2, UINT32_MAX) != UINT32_MAX ||
        listWordFold(fold_data + 2, 4, 2, UINT32_C(0x80000000)) != 26)
        return 133;
    const uint8_t record_data[] = {17, 42, 255};
    if (listRecord(record_data, sizeof record_data) != 25755963 ||
        listRecord(record_data, 1) != 1179666 ||
        listRecord(record_data + 1, 2) != 22348074 ||
        listRecord(NULL, 0) != 1) return 134;
    const uint8_t right_data[] = {1, 2};
    if (listRight(right_data, 2) != 5859976 ||
        listRight(right_data, 1) != 177574 ||
        listRight(NULL, 0) != 5381) return 135;
    uint32_t variant_out = 999;
    uint64_t variant_scratch[8];
    const uint64_t red[] = {0};
    const uint64_t green[] = {1, 7};
    const uint64_t blue[] = {2, 41, 1};
    const uint64_t float_bits[] = {3, UINT64_C(0x7fc01234)};
    const uint64_t bad_tag[] = {3};
    const uint64_t bad_green[] = {1, 256};
    const uint64_t bad_blue_flag[] = {2, 41, 2};
    const uint64_t bad_blue_word[] = {2, UINT64_C(0x100000000), 1};
    const uint64_t bad_float[] = {3, UINT64_C(0x100000000)};
    if (variantScore(red, 1, variant_scratch, 8, &variant_out) != 0 || variant_out != 11 ||
        variantScore(green, 2, variant_scratch, 8, &variant_out) != 0 || variant_out != 27 ||
        variantScore(blue, 3, variant_scratch, 8, &variant_out) != 0 || variant_out != 42 ||
        variantScore(float_bits, 2, variant_scratch, 8, &variant_out) != 0 || variant_out != UINT32_C(0x7fc01234))
        return 136;
    variant_out = 999;
    if (variantScore(bad_tag, 1, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(bad_green, 2, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(bad_blue_flag, 3, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(bad_blue_word, 3, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(bad_float, 2, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(green, 1, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(NULL, 0, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        variantScore(green, 2, variant_scratch, 0, &variant_out) != 2 || variant_out != 999)
        return 137;
    const uint64_t subtraction[] = {0, 50, 0, 8, 1, 0, 1};
    const uint64_t reversed[] = {0, 50, 0, 8, 1, 1, 0};
    const uint64_t selected[] = {0, 5, 0, 9, 2, 1, 0, 37, 1};
    const uint64_t other[] = {0, 5, 0, 9, 2, 0, 0, 37, 1};
    const uint64_t shared[] = {0, 5, 1, 0, 0};
    if (evalExpr(subtraction, 7, variant_scratch, 8, &variant_out) != 0 || variant_out != 42 ||
        evalExpr(reversed, 7, variant_scratch, 8, &variant_out) != 0 || variant_out != UINT32_C(4294967254) ||
        evalExpr(selected, 9, variant_scratch, 8, &variant_out) != 0 || variant_out != 42 ||
        evalExpr(other, 9, variant_scratch, 8, &variant_out) != 0 || variant_out != 9 ||
        evalExpr(shared, 5, variant_scratch, 8, &variant_out) != 0 || variant_out != 0)
        return 138;
    const uint64_t forward[] = {0, 50, 0, 8, 1, 0, 2};
    const uint64_t bad_child[] = {0, 50, 1, UINT64_C(0x100000000), 0};
    const uint64_t bad_bool[] = {0, 5, 0, 9, 2, 2, 0, 37, 1};
    const uint64_t large_tag[] = {UINT64_C(0x100000000)};
    variant_out = 999;
    if (evalExpr(forward, 7, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        evalExpr(bad_child, 5, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        evalExpr(bad_bool, 9, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        evalExpr(large_tag, 1, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        evalExpr(subtraction, 6, variant_scratch, 8, &variant_out) != 1 || variant_out != 999 ||
        evalExpr(subtraction, 7, variant_scratch, 2, &variant_out) != 2 || variant_out != 999)
        return 139;
    for (uint32_t n = 0; n <= 5; ++n) {
        uint32_t expected = 1;
        for (uint32_t k = 0; k < (1u << n); ++k) expected *= 3;
        if (wordNested(n) != expected) return 90 + n;
    }
    return 0;
}

#ifndef TEST_WASM
int main(void) { return check_word_nat() != 0; }
#endif
