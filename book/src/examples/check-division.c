/* Use the same oracle as the hand-written LLVM model. */
#include "check.c"

typedef uint32_t (*failure)(void *, uint32_t);
typedef uint32_t (*operation)(failure, void *, uint32_t, uint32_t);
extern uint32_t wordQuotient(failure, void *, uint32_t, uint32_t);
extern uint32_t wordRemainder(failure, void *, uint32_t, uint32_t);
extern uint32_t shiftLeft(uint32_t, uint32_t);

struct outcome { uint32_t calls, code; };
static uint32_t record(void *state, uint32_t code) {
    struct outcome *s = state;
    s->calls++;
    s->code = code;
    return UINT32_C(0x5349474d);
}

static uint64_t run(operation f, int32_t a, int32_t b, uint32_t expected) {
    struct outcome status = {0, 0};
    uint32_t word = f(record, &status, (uint32_t)a, (uint32_t)b);
    const uint64_t trap = UINT64_C(1) << 32;
    /* A second out-of-range value fails every comparison in check_pair. */
    if (status.calls != (expected != 0) || status.code != expected) return trap + 1;
    if (expected == 0) return word;
    return word == UINT32_C(0x5349474d) ? trap : trap + 1;
}

uint64_t model_quot(int32_t a, int32_t b) {
    uint32_t fault = b == 0 ? 1 : (a == INT32_MIN && b == -1 ? 2 : 0);
    return run(wordQuotient, a, b, fault);
}
uint64_t model_rem(int32_t a, int32_t b) {
    return run(wordRemainder, a, b, b == 0);
}
uint64_t model_shl(int32_t a, int32_t b) {
    return shiftLeft((uint32_t)a, (uint32_t)b);
}

uint32_t runWords(void) { return (uint32_t)check_words(); }
