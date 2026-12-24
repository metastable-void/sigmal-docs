/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint64_t left; double right; };
struct Words { uint64_t left, right; };
struct Triple { uint64_t left, middle, right; };
static unsigned swap_calls, roll_calls, triple_calls;

struct Pair swapPair(struct Pair pair) {
    ++swap_calls;
    if (pair.right != 1.5)
        return (struct Pair){0, 0.0};
    return (struct Pair){pair.left + 22, 0.0};
}

struct Words rollPair(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                      uint64_t e, struct Words pair, uint64_t tail) {
    ++roll_calls;
    if (a != 1 || b != 2 || c != 3 || d != 4 || e != 5 ||
        pair.right != 8 || tail != 14)
        return (struct Words){0, 0};
    return (struct Words){pair.left + tail, pair.right};
}

struct Triple makeTripleFromPair(uint64_t a, uint64_t b, uint64_t c,
                                 uint64_t d, uint64_t e, struct Words pair) {
    ++triple_calls;
    if (a != 1 || b != 2 || c != 3 || d != 4 || e != 5 || pair.right != 8)
        return (struct Triple){0, 0, 0};
    return (struct Triple){pair.left + 14, pair.right, 0};
}

extern uint64_t runSwap(uint64_t);
extern uint64_t runRoll(uint64_t);
extern uint64_t runTriplePair(uint64_t);

int main(void) {
    return runSwap(20) != 42 || swap_calls != 1 ||
           runRoll(20) != 42 || roll_calls != 1 ||
           runTriplePair(20) != 42 || triple_calls != 1;
}
