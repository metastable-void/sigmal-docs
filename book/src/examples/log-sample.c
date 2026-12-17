#include <stdint.h>

typedef int16_t (*writer)(void *, uint16_t, double);
extern int16_t logSample(writer, void *, uint32_t, int8_t, uint16_t);

struct log {
    unsigned calls;
    uint64_t bits;
};

static int16_t record(void *context, uint16_t slot, double value) {
    struct log *log = context;
    union { double value; uint64_t bits; } sample = {value};
    log->calls++;
    log->bits = sample.bits;
    return slot == UINT16_MAX ? -32768 : 0;
}

int main(void) {
    struct log log = {0};
    if (logSample(record, &log, 0, -128, 65535) != -32768 ||
        log.calls != 1 || log.bits != UINT64_C(0x7ff8000000000042)) return 1;
    if (logSample(record, &log, 1, -128, 65535) != -32768 ||
        log.calls != 2 || log.bits != UINT64_C(0x8000000000000000)) return 2;
    return 0;
}
