#include <stdint.h>

typedef uint32_t (*read_fn)(void *);
extern uint64_t countLines(read_fn, void *, const uint8_t *, uint64_t);

static uint32_t too_many(void *state) {
    (void)state;
    return 4097;
}

static uint32_t read_error(void *state) {
    (void)state;
    return UINT32_MAX;
}

static uint32_t once(void *state) {
    unsigned *calls = state;
    return (*calls)++ == 0 ? 1 : 0;
}

static uint32_t twice(void *state) {
    unsigned *calls = state;
    return (*calls)++ == 0 ? 2 : 0;
}

int main(void) {
    const uint8_t newline = 10;
    const uint8_t newlines[] = {10, 10};
    unsigned calls = 0;
    if (countLines(too_many, 0, 0, 0) != UINT64_MAX) return 1;
    if (countLines(read_error, 0, 0, 0) != UINT64_MAX) return 2;
    if (countLines(once, &calls, &newline, UINT64_MAX - 1) != UINT64_MAX) return 3;
    if (calls != 1) return 4;
    calls = 0;
    if (countLines(twice, &calls, newlines, UINT64_MAX - 1) != UINT64_MAX || calls != 1) return 6;
    calls = 0;
    if (countLines(once, &calls, &newline, 40) != 41 || calls != 2) return 5;
    return 0;
}
