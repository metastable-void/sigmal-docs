/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint64_t left; double right; };
static unsigned calls;

struct Pair swapPair(struct Pair pair) {
    ++calls;
    return (struct Pair){pair.left + 22, pair.right == 1.5 ? 0.0 : 1.0};
}

extern uint64_t runPair(uint64_t);

int check_record_call(void) {
    return runPair(20) != 42 || calls != 1;
}
