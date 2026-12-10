#include <stddef.h>
#include <stdint.h>

// ANCHOR: signatures
struct Sample { double value; uint64_t count; };
struct Snapshot { double value; uint64_t count; double scale; };

struct Sample bump(struct Sample s, double bias);
struct Snapshot capture(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                        uint64_t e, struct Sample s, double scale);
// ANCHOR_END: signatures

_Static_assert(sizeof(struct Sample) == 16 && _Alignof(struct Sample) == 8,
               "Sample size or alignment");
_Static_assert(offsetof(struct Sample, value) == 0 && offsetof(struct Sample, count) == 8,
               "Sample field offsets");
_Static_assert(sizeof(struct Snapshot) == 24 && _Alignof(struct Snapshot) == 8,
               "Snapshot size or alignment");
_Static_assert(offsetof(struct Snapshot, value) == 0 && offsetof(struct Snapshot, count) == 8
               && offsetof(struct Snapshot, scale) == 16, "Snapshot field offsets");

int main(void)
{
    const struct Sample s = {2.5, UINT64_C(0x100000028)};
    const struct Sample bumped = bump(s, 0.5);
    const struct Snapshot snap = capture(1, 2, 3, 4, 5, s, 0.25);

    return bumped.value != 3.0 || bumped.count != s.count + 1
        || snap.value != 2.5 || snap.count != s.count + 12345 || snap.scale != 0.25;
}
