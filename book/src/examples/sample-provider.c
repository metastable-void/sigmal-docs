#include <stdint.h>

/* The two paths supply distinct binary64 payloads for the caller to inspect. */
double readSample(int8_t channel, uint16_t slot) {
    return channel == -128 && slot == 65535 ? -0.0 : 1.0;
}

double lastSample(int8_t channel) {
    union { uint64_t bits; double value; } cached = {UINT64_C(0x7ff8000000000042)};
    return channel == -128 ? cached.value : 2.0;
}
