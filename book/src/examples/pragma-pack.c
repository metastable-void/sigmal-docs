/* Compile-only checks for integer members under #pragma pack. */
#include <stddef.h>
#include <stdint.h>

#define ROW(name, decl) \
    struct name { uint8_t tag; decl; uint16_t flags; };
#define CHECK(name, ...) LAYOUT(name, word, flags, __VA_ARGS__)
#define LAYOUT(name, middle, last, middle_at, last_at, size, align) \
    _Static_assert(offsetof(struct name, tag) == 0 \
        && offsetof(struct name, middle) == middle_at \
        && offsetof(struct name, last) == last_at \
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

/* Three spellings request alignment eight on the same member. */
#define CHECK8(P, off, flags, size, align) \
    CHECK(gnu8##P, off, flags, size, align) \
    CHECK(c8##P, off, flags, size, align) \
    CHECK(c8packed2##P, off, flags, size, align)

#pragma pack(push, 1)
ROWS(1)
ROW(weak, uint32_t word __attribute__((aligned(2))))
#if defined(EXPECT_MS_LAYOUT)
ROW(ms8, __declspec(align(8)) uint32_t word)
#endif
#pragma pack(pop)
CHECK(plain1, 1, 5, 7, 1)
CHECK(packed1, 1, 5, 7, 1)
CHECK(wide1, 1, 9, 11, 1)

#pragma pack(push, 2)
ROWS(2)
#pragma pack(pop)
CHECK(plain2, 2, 6, 8, 2)
CHECK(packed2, 1, 6, 8, 2)
CHECK(packed22, 2, 6, 8, 2)
CHECK(wide2, 2, 10, 12, 2)

#pragma pack(push, 4)
ROWS(4)
#pragma pack(pop)
CHECK(plain4, 4, 8, 12, 4)
CHECK(packed4, 1, 6, 8, 2)
CHECK(packed24, 2, 6, 8, 2)
CHECK(wide4, 4, 12, 16, 4)

#if defined(EXPECT_MS_LAYOUT)
CHECK8(1, 8, 12, 16, 8)
CHECK8(2, 8, 12, 16, 8)
CHECK8(4, 8, 12, 16, 8)
CHECK(packed21, 2, 6, 8, 2)
CHECK(weak, 2, 6, 8, 2)
CHECK(ms8, 8, 12, 16, 8)
#else
CHECK8(1, 1, 5, 7, 1)
CHECK8(2, 2, 6, 8, 2)
CHECK8(4, 4, 8, 12, 4)
CHECK(packed21, 1, 5, 7, 1)
CHECK(weak, 1, 5, 7, 1)
#endif

/* An explicit alignment can hide a missing pop under the Microsoft layout. */
ROW(after_wide, uint64_t word)
CHECK(after_wide, 8, 16, 24, 8)
ROW(after, _Alignas(8) uint32_t word)
CHECK(after, 8, 12, 16, 8)

/* Both inner types have the same offsets, size and alignment in isolation. */
ROW(explicit4, _Alignas(4) uint32_t word)
CHECK(explicit4, 4, 8, 12, 4)

#pragma pack(push, 1)
struct PlainOuter { uint8_t tag; struct plain0 row; uint8_t end; };
struct AlignedOuter { uint8_t tag; struct explicit4 row; uint8_t end; };
struct PlainArray { uint8_t tag; struct plain0 row[2]; uint8_t end; };
struct AlignedArray { uint8_t tag; struct explicit4 row[2]; uint8_t end; };
#pragma pack(pop)

#define OUTER(name, ...) LAYOUT(name, row, end, __VA_ARGS__)
OUTER(PlainOuter, 1, 13, 14, 1)
OUTER(PlainArray, 1, 25, 26, 1)
_Static_assert(offsetof(struct PlainArray, row[1].word) == 17, "plain stride");
#if defined(EXPECT_MS_LAYOUT)
OUTER(AlignedOuter, 4, 16, 20, 4)
OUTER(AlignedArray, 4, 28, 32, 4)
_Static_assert(offsetof(struct AlignedArray, row[1].word) == 20, "required alignment");
#else
OUTER(AlignedOuter, 1, 13, 14, 1)
OUTER(AlignedArray, 1, 25, 26, 1)
_Static_assert(offsetof(struct AlignedArray, row[1].word) == 17, "packing cap");
#endif
