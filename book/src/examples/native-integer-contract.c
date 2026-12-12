/* The wasm32 integer contract written in C without undefined behavior, so a native
   target can give each operation the same result or the same refusal.
   Build with -fsanitize=undefined -fno-sanitize-recover=all to confirm that no case
   relies on an undefined operation. */
#include <stdint.h>

enum outcome { OK, DIVIDE_BY_ZERO, OVERFLOW, INVALID };

#define OPERATIONS(W, U, S, MIN)                                                          \
    static U shl##W(U a, U n) { return a << (n % W); }                                    \
    static U shr_u##W(U a, U n) { return a >> (n % W); }                                  \
    /* An arithmetic shift from logical shifts: fill the vacated bits from the sign. */   \
    static U shr_s##W(U a, U n) {                                                         \
        n %= W;                                                                           \
        return (a >> n) | ((a >> (W - 1)) && n ? ~(U)0 << (W - n) : 0);                   \
    }                                                                                     \
    static U rotl##W(U a, U n) { n %= W; return n ? (a << n) | (a >> (W - n)) : a; }      \
    /* Unsigned arithmetic wraps. Signed division works on magnitudes. */                 \
    static enum outcome div_u##W(U a, U b, U *q) {                                        \
        if (b == 0) return DIVIDE_BY_ZERO;                                                \
        *q = a / b;                                                                       \
        return OK;                                                                        \
    }                                                                                     \
    static enum outcome div_s##W(U a, U b, U *q, U *r) {                                  \
        U na = a >> (W - 1), nb = b >> (W - 1);                                           \
        U ma = na ? -a : a, mb = nb ? -b : b;                                             \
        if (b == 0) return DIVIDE_BY_ZERO;                                                \
        *r = na ? -(ma % mb) : ma % mb;                                                   \
        if (a == MIN && b == ~(U)0) return OVERFLOW;                                      \
        *q = na != nb ? -(ma / mb) : ma / mb;                                             \
        return OK;                                                                        \
    }                                                                                     \
    static U clz##W(U a) { U n = 0; while (n < W && !(a >> (W - 1 - n))) n++; return n; } \
    static int lt_s##W(U a, U b) { return (a ^ MIN) < (b ^ MIN); }                        \
    /* Truncation keeps a value above the least integer minus one. At 64 bits that bound \
       rounds to the least integer itself, which is in range, so both tests are needed. */ \
    static enum outcome trunc_s##W(double x, U *out) {                                    \
        if (x != x) return INVALID;                                                       \
        if (!((x >= -(double)MIN || x > -(double)MIN - 1) && x < (double)MIN)) return OVERFLOW; \
        *out = x < 0 ? -(U)-x : (U)x;                                                     \
        return OK;                                                                        \
    }                                                                                     \
    static int check##W(void) {                                                           \
        U q = 0, r = 0;                                                                   \
        if (shl##W(1, W) != 1 || shr_u##W(MIN, W - 1) != 1) return 1;                     \
        if (shr_s##W(MIN, W + 1) != (MIN | MIN >> 1) || shr_s##W(MIN, W) != MIN) return 2; \
        if (rotl##W(MIN, 1) != 1 || rotl##W(1, W) != 1) return 3;                         \
        if (div_u##W(1, 0, &q) != DIVIDE_BY_ZERO) return 4;                               \
        if (div_u##W(~(U)0, 2, &q) != OK || q != MIN - 1) return 5;                       \
        if (div_s##W(1, 0, &q, &r) != DIVIDE_BY_ZERO) return 6;                           \
        if (div_s##W(MIN, ~(U)0, &q, &r) != OVERFLOW || r != 0) return 7;                 \
        if (div_s##W(-(U)7, 3, &q, &r) != OK || q != -(U)2 || r != -(U)1) return 8;       \
        if (div_s##W(7, -(U)3, &q, &r) != OK || q != -(U)2 || r != 1) return 9;           \
        if (clz##W(0) != W || clz##W(1) != W - 1 || clz##W(MIN) != 0) return 10;          \
        if (!lt_s##W(MIN, 0) || lt_s##W(0, MIN) || MIN < 0) return 11;                    \
        if (trunc_s##W(0.0 / 0.0 * 0, &q) == OK) return 12;                               \
        if (trunc_s##W(-1.5, &q) != OK || q != ~(U)0) return 13;                          \
        if (trunc_s##W((double)MIN, &q) != OVERFLOW) return 14;                           \
        if (trunc_s##W(-(double)MIN, &q) != OK || q != MIN) return 15;                    \
        if (trunc_s##W(-(double)MIN - 0.5, &q) != OK || q != MIN) return 16;              \
        return 0;                                                                         \
    }

OPERATIONS(32, uint32_t, int32_t, UINT32_C(0x80000000))
OPERATIONS(64, uint64_t, int64_t, UINT64_C(0x8000000000000000))

int check_integers(void)
{
    int r = check32();
    return r ? r : 100 * check64();
}

#ifdef NATIVE_CALLER
int main(void) { return check_integers() != 0; }
#endif
