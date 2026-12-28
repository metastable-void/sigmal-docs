/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint32_t code; uint32_t len; };
extern struct Pair swap(struct Pair);
extern uint32_t run(uint32_t);
struct Mixed { uint32_t code; int32_t len; };
extern struct Mixed mixed(struct Mixed);
static unsigned calls;

struct Pair echo(struct Pair pair) {
    ++calls;
    return (struct Pair){pair.code - pair.len, pair.len};
}

int main(void) {
    struct Pair a = swap((struct Pair){UINT32_MAX, 5});
    struct Pair b = swap((struct Pair){7, UINT32_C(0x80000000)});
    struct Mixed c = mixed((struct Mixed){UINT32_C(0x80000000), -1});
    return a.code != 6 || a.len != UINT32_MAX ||
           b.code != UINT32_C(0x7ffffff9) || b.len != 7 ||
           c.code != UINT32_C(0x80000000) || c.len != -1 ||
           run(UINT32_MAX) != UINT32_MAX - 10 || run(20) != 10 || calls != 2;
}
