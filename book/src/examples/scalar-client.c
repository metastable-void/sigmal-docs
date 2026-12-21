#include <stdint.h>

extern uint32_t binary32_bits(float);
extern float binary32_from_bits(uint32_t);
extern uint64_t binary64_bits(double);
extern double binary64_from_bits(uint64_t);
extern uint64_t swapBits(_Bool, _Bool, double, double);

extern int8_t satAddI8(int8_t, int8_t);
extern int32_t widenI8(int8_t);
extern int32_t widenI16(int16_t);
extern int64_t widenI32(int32_t);
extern int16_t shiftRightI16(int16_t, int16_t);
extern int32_t wrapMulI32(int32_t, int32_t);
extern int64_t wrapMulI64(int64_t, int64_t);

extern uint8_t satAdd8(uint8_t, uint8_t);
extern uint8_t wrapAdd8(uint8_t, uint8_t);
extern uint8_t shiftLeft8(uint8_t, uint8_t);
extern uint8_t shiftRight8(uint8_t, uint8_t);
extern uint16_t addPair(uint16_t, uint8_t, uint8_t);
extern uint16_t wrapMul16(uint16_t, uint16_t);
extern uint16_t shiftLeft16(uint16_t, uint16_t);
extern uint16_t shiftRight16(uint16_t, uint16_t);
extern uint16_t low16(uint32_t);
extern uint32_t widen16(uint16_t);
extern uint64_t wrapAdd64(uint64_t, uint64_t);
extern uint64_t wrapSub64(uint64_t, uint64_t);
extern uint64_t wrapMul64(uint64_t, uint64_t);
extern uint64_t bitAnd64(uint64_t, uint64_t);
extern uint64_t bitOr64(uint64_t, uint64_t);
extern uint64_t bitXor64(uint64_t, uint64_t);
extern uint64_t shiftLeft64(uint64_t, uint64_t);
extern uint64_t shiftRight64(uint64_t, uint64_t);
extern uint32_t compare64(uint64_t, uint64_t);
extern uint64_t widenWord(uint32_t);
extern uint32_t lowWord(uint64_t);

uint32_t checkScalars(void) {
    _Static_assert(sizeof(float) == 4 && sizeof(double) == 8, "unexpected float format");
    const uint32_t small[] = {
        0, 0x80000000, 1, 0x7f800000, 0xff800000, 0x7f800001, 0xffc00042
    };
    const uint64_t large[] = {
        0, 0x8000000000000000ULL, 1, 0x7ff0000000000000ULL,
        0xfff0000000000000ULL, 0x7ff0000000000001ULL, 0xfff8000000000042ULL
    };
    for (unsigned i = 0; i < sizeof small / sizeof *small; ++i) {
        float input, output = binary32_from_bits(small[i]);
        uint32_t word;
        __builtin_memcpy(&word, &output, sizeof word);
        if (word != small[i]) return 1;
        __builtin_memcpy(&input, &small[i], sizeof input);
        if (binary32_bits(input) != small[i]) return 2;
    }
    for (unsigned i = 0; i < sizeof large / sizeof *large; ++i) {
        double input, output = binary64_from_bits(large[i]);
        uint64_t word;
        __builtin_memcpy(&word, &output, sizeof word);
        if (word != large[i]) return 3;
        __builtin_memcpy(&input, &large[i], sizeof input);
        if (binary64_bits(input) != large[i]) return 4;
        if (swapBits(1, 1, input, 0.0) != large[i] || swapBits(1, 0, 0.0, input) != large[i])
            return 43;
    }
    const uint64_t words[] = {
        0, 1, 31, 32, 63, 64, 65, UINT32_MAX, UINT64_C(1) << 32,
        INT64_MAX, UINT64_C(1) << 63, 0xabcdeffedcba0123ULL, UINT64_MAX
    };
    for (unsigned i = 0; i < sizeof words / sizeof *words; ++i) {
        uint64_t a = words[i];
        if (lowWord(a) != (uint32_t)a || widenWord((uint32_t)a) != (uint32_t)a) return 5;
        for (unsigned j = 0; j < sizeof words / sizeof *words; ++j) {
            uint64_t b = words[j];
            if (wrapAdd64(a, b) != a + b || wrapSub64(a, b) != a - b ||
                wrapMul64(a, b) != a * b) return 6;
            if (bitAnd64(a, b) != (a & b) || bitOr64(a, b) != (a | b) ||
                bitXor64(a, b) != (a ^ b)) return 7;
            if (shiftLeft64(a, b) != (a << (b & 63)) ||
                shiftRight64(a, b) != (a >> (b & 63))) return 8;
            if (compare64(a, b) != (a < b ? 0u : a == b ? 1u : 2u)) return 9;
        }
    }
    for (unsigned a = 0; a <= UINT8_MAX; ++a) {
        for (unsigned b = 0; b <= UINT8_MAX; ++b) {
            unsigned sum = a + b;
            if (satAdd8(a, b) != (sum > UINT8_MAX ? UINT8_MAX : sum)) return 10;
            if (wrapAdd8(a, b) != (uint8_t)sum ||
                shiftLeft8(a, b) != (uint8_t)(a << (b & 7)) ||
                shiftRight8(a, b) != (a >> (b & 7))) return 11;

            uint32_t pair = (a << 8) | b;
            uint32_t acc = UINT16_MAX - ((b << 8) | a);
            uint32_t total = pair + acc;
            if (addPair(acc, a, b) != ((total & UINT16_MAX) + (total >> 16))) return 12;
            if (widen16(pair) != pair || low16(0xabcd0000u | pair) != pair) return 13;
            if (wrapMul16(pair, acc) != (uint16_t)(pair * acc) ||
                shiftLeft16(pair, acc) != (uint16_t)(pair << (acc & 15)) ||
                shiftRight16(pair, acc) != (pair >> (acc & 15))) return 14;
        }
    }
    for (int a = INT8_MIN; a <= INT8_MAX; ++a) {
        if (widenI8(a) != a) return 15;
        for (int b = INT8_MIN; b <= INT8_MAX; ++b) {
            int sum = a + b;
            int expected = sum < INT8_MIN ? INT8_MIN : sum > INT8_MAX ? INT8_MAX : sum;
            if (satAddI8(a, b) != expected) return 16;
        }
    }
    if (widenI16(INT16_MIN) != INT16_MIN || widenI32(INT32_MIN) != INT32_MIN) return 17;
    if (shiftRightI16(-32767, 17) != -16384 || shiftRightI16(-1, -1) != -1) return 18;
    if (wrapMulI32(INT32_MIN, -1) != INT32_MIN || wrapMulI64(INT64_MAX, 2) != -2) return 19;
    return 42;
}
