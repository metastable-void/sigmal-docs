/* SPDX-License-Identifier: CC0-1.0 */
#include <stdint.h>

struct Pair { uint64_t left; double right; };

struct Pair swapPair(struct Pair pair) {
    if (pair.right != 1.5)
        return (struct Pair){0, 0.0};
    return (struct Pair){pair.left + 22, 0x0.0000000000005p-1022};
}
