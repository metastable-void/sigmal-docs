#include <stdint.h>

typedef void (*fill_fn)(void *, uint8_t);
extern uint32_t collectBytes(fill_fn, void *, const uint8_t *, uint8_t *,
                             const uint8_t *, uint8_t, uint32_t);

struct buffer {
    uint8_t bytes[2];
    unsigned calls;
};

static void fill(void *context, uint8_t value) {
    struct buffer *b = context;
    b->bytes[0] = value;
    ++b->calls;
}

uint32_t run_case(void) {
    struct buffer b = {0};
    uint32_t expected = UINT32_MAX;
    for (unsigned n = 255; n; --n) expected += 2 * (n == 1 ? 42 : n);
    uint32_t got = collectBytes(fill, &b, b.bytes, b.bytes, b.bytes, 255, UINT32_MAX);
    return got != expected || b.calls != 255 || b.bytes[0] != 42 || b.bytes[1] != 42;
}

#ifndef __wasm__
int main(void) { return (int)run_case(); }
#endif
