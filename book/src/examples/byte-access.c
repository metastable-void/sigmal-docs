#include <stdint.h>
#include <stddef.h>

extern uint32_t sum(const uint8_t *, size_t);

#ifdef LINKED_REPORT
extern uint32_t peek(const uint8_t *, uint32_t);
extern uint32_t poke(uint8_t *, uint32_t, uint8_t);

int main(void) {
    uint8_t bytes[] = {17, 0};
    return poke(bytes, 1, 255) != 256 || peek(bytes, 1) != 256 ||
           sum(bytes, 2) != 272;
}
#else
typedef uint32_t (*report_fn)(void *, uint32_t);
extern uint32_t peek(const uint8_t *, report_fn, void *, uint32_t);
extern uint32_t poke(report_fn, void *, uint8_t *, uint32_t, uint8_t);

static uint32_t report(void *state, uint32_t value) {
    return *(const uint8_t *)state + value;
}

int main(void) {
    uint8_t bytes[] = {17, 0};
    uint8_t bias = 25;
    return peek(bytes, report, &bias, 0) != 42 ||
           poke(report, bytes + 1, bytes, 1, 255) != 510 ||
           sum(bytes, 2) != 272;
}
#endif
