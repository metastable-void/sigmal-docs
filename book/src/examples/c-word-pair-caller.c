/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint32_t code; uint32_t len; };
extern struct Pair swap(struct Pair);
extern uint32_t run(uint32_t);
struct Mixed { uint32_t code; int32_t len; };
extern struct Mixed mixed(struct Mixed);
struct FloatOne { float value; };
extern uint32_t six_then_float(uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, struct FloatOne);
extern uint32_t eight_then_float(float, float, float, float, float, float,
                                 float, float, struct FloatOne, uint32_t);
extern float runFloat(float);
static unsigned calls;

struct Pair echo(struct Pair pair) {
    ++calls;
    return (struct Pair){pair.code - pair.len, pair.len};
}

struct FloatOne bounce(struct FloatOne input) {
    return (struct FloatOne){input.value + 1.0f};
}

int main(void) {
    struct Pair a = swap((struct Pair){UINT32_MAX, 5});
    struct Pair b = swap((struct Pair){7, UINT32_C(0x80000000)});
    struct Mixed c = mixed((struct Mixed){UINT32_C(0x80000000), -1});
    return a.code != 6 || a.len != UINT32_MAX ||
           b.code != UINT32_C(0x7ffffff9) || b.len != 7 ||
           c.code != UINT32_C(0x80000000) || c.len != -1 ||
           six_then_float(1, 2, 3, 4, 5, 6, (struct FloatOne){1.5f}) != UINT32_C(0x3fc00000) ||
           eight_then_float(1, 2, 3, 4, 5, 6, 7, 8,
                            (struct FloatOne){1.5f}, 7) != UINT32_C(0x3fc00007) ||
           runFloat(1.5f) != 2.5f ||
           run(UINT32_MAX) != UINT32_MAX - 10 || run(20) != 10 || calls != 2;
}
