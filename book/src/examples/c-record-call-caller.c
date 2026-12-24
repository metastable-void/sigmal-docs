/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint64_t left; double right; };
struct Triple { uint64_t left, middle, right; };
static unsigned pair_calls, triple_calls;

struct Pair makePair(uint64_t x) {
    ++pair_calls;
    return (struct Pair){x + 22, 0.0};
}

struct Triple makeTriple(uint64_t x) {
    ++triple_calls;
    return (struct Triple){x, x + 1, x + 2};
}

extern uint64_t runPair(uint64_t);
extern uint64_t runTriple(uint64_t);

#ifndef SIGMAL_PROVIDER_ONLY
int main(void) {
    return runPair(20) != 42 || pair_calls != 1
        || runTriple(13) != 42 || triple_calls != 1;
}
#endif
