// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>

struct Sample { double value; uint64_t count; };
struct Snapshot { double value; uint64_t count; double scale; };
struct Pair { uint64_t left; uint64_t right; };
struct Floats { double left; double right; };
struct Reversed { uint64_t count; double value; };
struct One { double value; };
struct Branded { uint64_t value; };
struct BrandedPair { int64_t right; uint64_t left; };

struct Sample bump(struct Sample s, double bias);
struct Snapshot capture(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                        uint64_t e, struct Sample s, double scale);
uint64_t rollover(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                  uint64_t e, struct Pair pair, uint64_t last);
struct Reversed reverse(struct Sample s, double bias);
struct One single(struct One x);
struct Pair words(uint64_t x, uint64_t y);
struct Floats floats(double x, double y);
struct Branded branded(uint64_t x);
uint64_t read_branded(struct Branded x);
struct BrandedPair roundtrip_branded_pair(struct BrandedPair x);
int8_t echo_signed(int8_t n, struct Branded r);

_Static_assert(sizeof(struct Sample) == 16 && offsetof(struct Sample, count) == 8,
               "Sample layout");
_Static_assert(sizeof(struct Snapshot) == 24 && offsetof(struct Snapshot, scale) == 16,
               "Snapshot layout");
_Static_assert(sizeof(struct Pair) == 16, "Pair layout");
_Static_assert(sizeof(struct Reversed) == 16 && offsetof(struct Reversed, value) == 8,
               "Reversed layout");

int main(void)
{
    const struct Sample s = {2.5, UINT64_C(0x100000028)};
    const struct Sample b = bump(s, 0.5);
    const struct Snapshot c = capture(1, 2, 3, 4, 5, s, 0.25);
    const uint64_t r = rollover(1, 2, 3, 4, 5, (struct Pair){7, 9}, 42);
    const struct Reversed rev = reverse(s, 0.5);
    const struct One one = single((struct One){1.25});
    const struct Pair pair = words(7, 9);
    const struct Floats fs = floats(1.25, 2.5);
    const struct Branded wrapped = branded(33);
    const uint64_t unwrapped = read_branded((struct Branded){34});
    const struct BrandedPair reordered = roundtrip_branded_pair((struct BrandedPair){-17, 35});
    return b.value != 0.5 || b.count != s.count + 1
        || c.value != s.value || c.count != s.count + 5 || c.scale != 0.25
        || r != 58 || rev.count != s.count + 1 || rev.value != 0.5
        || one.value != 1.25 || pair.left != 9 || pair.right != 7
        || fs.left != 2.5 || fs.right != 1.25 || wrapped.value != 33
        || unwrapped != 34 || reordered.right != -17 || reordered.left != 35
        || echo_signed(-17, (struct Branded){99}) != -17;
}
