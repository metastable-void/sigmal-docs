/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* One x86-64 EFI application, no Rust startup or firmware services. */
#define SIGMAL_FREESTANDING
#include "sigmal.h"

#define BYTES(s) ((sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1})
#define EQ "&{ Nat; } = .std.core; Eq = \\ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; }; "

static _Noreturn void finish(uint32_t code) {
    __asm__ volatile("outl %0, %w1" : : "a"(code), "d"(0xf4));
    __builtin_trap();
}

static void put_byte(uint8_t byte) {
    __asm__ volatile("outb %0, %w1" : : "a"(byte), "d"(0xe9));
}

static void log_text(const char *s) {
    while (*s)
        put_byte((uint8_t)*s++);
}

_Noreturn void sigmal_abort(void) {
    log_text("Sigmal firmware test failed\n");
    finish(1);
}

/* Reuse this storage only after all allocations from one request are freed. */
static unsigned char arena[4 * 1024 * 1024];
static size_t used, live;

void *sigmal_alloc(size_t size, size_t alignment) {
    unsigned char *p = arena + used;
    size_t pad = (-(uintptr_t)p) & (alignment - 1);
    if (pad > sizeof(arena) - used || size > sizeof(arena) - used - pad)
        return NULL;
    live++;
    used += pad + size;
    return p + pad;
}

void sigmal_free(void *p, size_t size, size_t alignment) {
    (void)p;
    (void)size;
    (void)alignment;
    if (!live)
        sigmal_abort();
    live--;
}

static uint8_t proof[4096];
static size_t length;
static unsigned calls;

static void receive(void *ctx, sigmal_status status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    (void)ctx;
    (void)unit;
    (void)start;
    (void)end;
    calls++;
    if (calls == 1) {
        if (status != SIGMAL_OK || !output.len || output.len > sizeof(proof))
            sigmal_abort();
        length = output.len;
        for (size_t i = 0; i < length; ++i)
            proof[i] = output.ptr[i];
    } else if (calls == 4) {
        if (status != SIGMAL_OK || !output.len)
            sigmal_abort();
        for (size_t i = 0; i < output.len; ++i)
            put_byte(output.ptr[i]);
    } else if (output.len || (calls == 2 && status != SIGMAL_OK) ||
               (calls == 3 && (status != SIGMAL_REJECTED || !message.len))) {
        sigmal_abort();
    }
}

static void check_call(sigmal_status status, sigmal_status expected, unsigned call) {
    if (status != expected || calls != call || !used || live)
        sigmal_abort();
    used = 0;
}

uintptr_t efi_main(void *image, void *system_table) {
    (void)image;
    (void)system_table;
    log_text("Sigmal C firmware client\n");
    check_call(sigmal_compile(BYTES(EQ "Eq.Refl (Nat.S 41)"), NULL, 0, SIGMAL_PROVE,
                              (sigmal_bytes){0}, 0, -1, receive, NULL), SIGMAL_OK, 1);
    sigmal_bytes package = {proof, length};
    check_call(sigmal_replay(package, BYTES(EQ "Eq 42 42"), NULL, 0, receive, NULL),
               SIGMAL_OK, 2);
    check_call(sigmal_replay(package, BYTES(EQ "Eq 42 43"), NULL, 0, receive, NULL),
               SIGMAL_REJECTED, 3);
    log_text("Firmware accepted Eq 42 42 and rejected Eq 42 43\n");
    check_call(sigmal_compile(BYTES(".machine.wrapAdd 2"), NULL, 0, SIGMAL_IR,
                              BYTES("plusTwo"), 1, SIGMAL_X86_64, receive, NULL), SIGMAL_OK, 4);
    finish(42);
}
