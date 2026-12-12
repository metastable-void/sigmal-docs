/* The wasm32 atomic contract on a native target with C11 atomics.
   A native atomic access to a misaligned address is undefined, so the caller of
   these operations tests the address first, as `aligned` does. */
#include <stdatomic.h>
#include <stdint.h>

_Static_assert(ATOMIC_INT_LOCK_FREE == 2 && ATOMIC_CHAR_LOCK_FREE == 2, "lock-free 8-bit and 32-bit accesses");
#ifndef NARROW_ATOMICS
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2, "lock-free 64-bit accesses");
#endif

static int aligned(uintptr_t address, unsigned size) { return address % size == 0; }

int check_atomics(void)
{
    _Atomic uint32_t word = UINT32_MAX;
    _Atomic uint64_t wide = 0;
    _Atomic uint8_t byte = 0xff;
    uint32_t expected = 8;
    /* A read-modify-write returns the value it replaced and wraps at the width. */
    if (atomic_fetch_add(&word, 2) != UINT32_MAX || atomic_load(&word) != 1) return 1;
    if (atomic_fetch_sub(&word, 2) != 1 || atomic_fetch_and(&word, 0xff) != UINT32_MAX) return 2;
    if (atomic_fetch_or(&word, 0x100) != 0xff || atomic_fetch_xor(&word, 0x1ff) != 0x1ff) return 3;
    if (atomic_exchange(&word, 7) != 0) return 4;
    /* A failed compare-exchange stores nothing and reports the value it found. */
    if (atomic_compare_exchange_strong(&word, &expected, 9) || expected != 7 || atomic_load(&word) != 7) return 5;
    if (!atomic_compare_exchange_strong(&word, &expected, 9) || atomic_load(&word) != 9) return 6;
    if (atomic_fetch_add(&byte, 1) != 0xff || atomic_load(&byte) != 0) return 7;
    if (atomic_fetch_add(&wide, UINT64_MAX) != 0 || atomic_load(&wide) != UINT64_MAX) return 8;
    if (!aligned((uintptr_t)&word, 4) || aligned((uintptr_t)&word + 2, 4) || !aligned(9, 1)) return 9;
    return 0;
}

#ifdef NATIVE_CALLER
int main(void) { return check_atomics(); }
#endif
