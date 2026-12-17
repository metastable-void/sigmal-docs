#include <stdint.h>

extern uint32_t binary32_bits(float);
extern float binary32_from_bits(uint32_t);
extern uint64_t binary64_bits(double);
extern double binary64_from_bits(uint64_t);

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
    }
    return 42;
}
