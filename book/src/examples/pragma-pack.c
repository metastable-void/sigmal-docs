/* Compile-only layout checks for x86-64 System V and the wasm32 Basic C ABI. */
#include <stddef.h>
#include <stdint.h>

#define ROW(name, decl) \
    struct name { uint8_t tag; decl; uint16_t flags; };
#define CHECK(name, word_at, flags_at, size, align) \
    _Static_assert(offsetof(struct name, word) == word_at \
        && offsetof(struct name, flags) == flags_at \
        && sizeof(struct name) == size && _Alignof(struct name) == align, #name);

/* Each row gives the offsets of word and flags, then the size and alignment. */
#define ROWS(P) \
    ROW(plain##P, uint32_t word) \
    ROW(gnu8##P, uint32_t word __attribute__((aligned(8)))) \
    ROW(c8##P, _Alignas(8) uint32_t word) \
    ROW(packed##P, uint32_t word __attribute__((packed))) \
    ROW(packed2##P, uint32_t word __attribute__((packed, aligned(2)))) \
    ROW(c8packed2##P, _Alignas(8) uint32_t word __attribute__((packed, aligned(2)))) \
    ROW(wide##P, uint64_t word)

/* No pragma. Requests combine by maximum. `packed` removes only the natural floor. */
ROWS(0)
ROW(c8gnu2, _Alignas(8) uint32_t word __attribute__((aligned(2))))
ROW(c8gnu16, _Alignas(8) uint32_t word __attribute__((aligned(16))))
ROW(c4packed, _Alignas(4) uint32_t word __attribute__((packed)))
ROW(gnu2, uint32_t word __attribute__((aligned(2))))
ROW(gnu2gnu8, uint32_t word __attribute__((aligned(2), aligned(8))))
CHECK(plain0, 4, 8, 12, 4)
CHECK(gnu80, 8, 12, 16, 8)
CHECK(c80, 8, 12, 16, 8)
CHECK(packed0, 1, 6, 8, 2)
CHECK(packed20, 2, 6, 8, 2)
CHECK(c8packed20, 8, 12, 16, 8)
CHECK(wide0, 8, 16, 24, 8)
CHECK(c8gnu2, 8, 12, 16, 8)
CHECK(c8gnu16, 16, 20, 32, 16)
CHECK(c4packed, 4, 8, 12, 4)
CHECK(gnu2, 4, 8, 12, 4)
CHECK(gnu2gnu8, 8, 12, 16, 8)

/* The pragma caps every member, including one with an explicit request. */
#pragma pack(push, 1)
ROWS(1)
#pragma pack(pop)
CHECK(plain1, 1, 5, 7, 1)
CHECK(gnu81, 1, 5, 7, 1)
CHECK(c81, 1, 5, 7, 1)
CHECK(packed1, 1, 5, 7, 1)
CHECK(packed21, 1, 5, 7, 1)
CHECK(c8packed21, 1, 5, 7, 1)
CHECK(wide1, 1, 9, 11, 1)

#pragma pack(push, 2)
ROWS(2)
#pragma pack(pop)
CHECK(plain2, 2, 6, 8, 2)
CHECK(gnu82, 2, 6, 8, 2)
CHECK(c82, 2, 6, 8, 2)
CHECK(packed2, 1, 6, 8, 2)
CHECK(packed22, 2, 6, 8, 2)
CHECK(c8packed22, 2, 6, 8, 2)
CHECK(wide2, 2, 10, 12, 2)

#pragma pack(push, 4)
ROWS(4)
#pragma pack(pop)
CHECK(plain4, 4, 8, 12, 4)
CHECK(gnu84, 4, 8, 12, 4)
CHECK(c84, 4, 8, 12, 4)
CHECK(packed4, 1, 6, 8, 2)
CHECK(packed24, 2, 6, 8, 2)
CHECK(c8packed24, 4, 8, 12, 4)
CHECK(wide4, 4, 12, 16, 4)

/* After the pop, the default rules apply again. */
ROW(after, _Alignas(8) uint32_t word)
CHECK(after, 8, 12, 16, 8)
