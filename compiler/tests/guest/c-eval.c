/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
/* One no-OS C host for the bare compiler archive. */
#define SIGMAL_FREESTANDING
#include "sigmal.h"

static _Alignas(4096) uint8_t heap[32 << 20];
static size_t used, live;
static int poison_frees;
static _Noreturn void leave(unsigned code);

void *sigmal_alloc(size_t size, size_t alignment) {
    if (!alignment || (alignment & (alignment - 1))) return NULL;
    if (!size) size = 1;
    uintptr_t base = (uintptr_t)heap;
    uintptr_t next = (base + used + alignment - 1) & ~(uintptr_t)(alignment - 1);
    size_t offset = next - base;
    if (offset > sizeof heap || size > sizeof heap - offset) return NULL;
    used = offset + size;
    live++;
    return (void *)next;
}

/* This guest reserves space for one check and evaluation at a time. */
void sigmal_free(void *ptr, size_t size, size_t alignment) {
    (void)alignment;
    uintptr_t offset = (uintptr_t)ptr - (uintptr_t)heap;
    if (!live || offset > sizeof heap || size > sizeof heap - offset) leave(1);
    if (poison_frees) {
        volatile uint8_t *bytes = ptr;
        for (size_t i = 0; i < size; ++i) bytes[i] = 0xa5;
    }
    live--;
}

static _Noreturn void leave(unsigned code) {
    __asm__ volatile("outl %0, %1" : : "a"(code), "Nd"((uint16_t)0xf4));
    for (;;) __asm__ volatile("hlt");
}

_Noreturn void sigmal_abort(void) { leave(1); }
_Noreturn void host_call(void) { leave(1); }

static void log_text(const char *text) {
    while (*text) {
        __asm__ volatile("outb %0, %1" : : "a"(*text++), "Nd"((uint16_t)0xe9));
    }
}

static int received, diagnosed;
extern const uint8_t sigmal_program_source[], sigmal_program_source_end[];
extern const uint8_t sigmal_word_source[], sigmal_word_source_end[];
extern const uint8_t sigmal_retained_source[], sigmal_retained_source_end[];
static sigmal_status accept(void *ctx, sigmal_bytes output) {
    (void)ctx;
    received = output.len == 3 && output.ptr[0] == 9 &&
               output.ptr[1] == 1 && output.ptr[2] == 7;
    return SIGMAL_OK;
}

static void diagnostic(void *ctx, int32_t status, sigmal_bytes output,
                       sigmal_bytes message, sigmal_bytes unit,
                       size_t start, size_t end) {
    (void)ctx;
    (void)status;
    (void)output;
    (void)message;
    (void)unit;
    (void)start;
    (void)end;
    diagnosed = 1;
}

_Noreturn void c_eval_run(void) {
    static const uint8_t input[] = {7, 1, 9};
    sigmal_bytes unit = {sigmal_program_source,
                         (size_t)((uintptr_t)sigmal_program_source_end -
                                  (uintptr_t)sigmal_program_source)};
    sigmal_bytes bytes = {input, sizeof input};
    sigmal_delivery delivery = {NULL, accept, diagnostic, NULL};
    sigmal_program *program = NULL;
    int32_t is_err = -1;
    log_text("Sigmal bare C evaluator\n");
    sigmal_status status = sigmal_eval_program_into(unit, NULL, bytes, &is_err, delivery);
    if (status != SIGMAL_OK || is_err != 0 || !received || diagnosed || live) leave(1);
    used = 0;
    received = diagnosed = 0;
    is_err = -1;
    status = sigmal_program_open(unit, NULL, &program, diagnostic, NULL);
    if (status != SIGMAL_OK || !program || diagnosed) leave(1);
    status = sigmal_program_eval_into(program, bytes, &is_err, delivery);
    sigmal_program_release(program);
    if (status != SIGMAL_OK || is_err != 0 || !received || diagnosed || live) leave(1);
    log_text("Evaluated byte reversal\n");
    used = 0;
    sigmal_bytes word_unit = {sigmal_word_source,
                              (size_t)((uintptr_t)sigmal_word_source_end -
                                       (uintptr_t)sigmal_word_source)};
    const uint32_t key = 250;
    sigmal_artifact *artifact = NULL;
    sigmal_delivery owned = {&artifact, NULL, diagnostic, NULL};
    is_err = -1;
    status = sigmal_eval_program_words_into(word_unit, NULL, bytes, &key, 1,
                                            &is_err, owned);
    if (status != SIGMAL_OK || is_err != 0 || !artifact || diagnosed) leave(1);
    size_t length = 0;
    const uint8_t *view = sigmal_artifact_view(artifact, &length);
    if (!view || length != 3 || view[0] != 1 || view[1] != 251 || view[2] != 3) leave(1);
    sigmal_artifact_release(artifact);
    if (live) leave(1);
    used = 0;
    program = NULL;
    artifact = NULL;
    status = sigmal_program_open_words(word_unit, NULL, 1, &program,
                                       diagnostic, NULL);
    if (status != SIGMAL_OK || !program || diagnosed) leave(1);
    is_err = -1;
    status = sigmal_program_eval_words_into(program, bytes, &key, 1,
                                            &is_err, owned);
    sigmal_program_release(program);
    if (status != SIGMAL_OK || is_err != 0 || !artifact || diagnosed) leave(1);
    view = sigmal_artifact_view(artifact, &length);
    if (!view || length != 3 || view[0] != 1 || view[1] != 251 || view[2] != 3) leave(1);
    sigmal_artifact_release(artifact);
    if (live) leave(1);
    log_text("Evaluated caller word\n");
    used = 0;
    sigmal_bytes retained_unit = {sigmal_retained_source,
        (size_t)((uintptr_t)sigmal_retained_source_end -
                 (uintptr_t)sigmal_retained_source)};
    sigmal_session *session = NULL;
    uint8_t retained_input[] = {7, 1, 9};
    sigmal_bytes retained_bytes = {retained_input, sizeof retained_input};
    artifact = NULL;
    is_err = -1;
    status = sigmal_session_open(retained_unit, NULL, &session, diagnostic, NULL);
    if (status != SIGMAL_OK || !session || diagnosed) leave(1);
    status = sigmal_session_step(session, retained_bytes, &is_err, &artifact,
                                 diagnostic, NULL);
    if (status != SIGMAL_OK || is_err != 0 || !artifact || diagnosed) leave(1);
    view = sigmal_artifact_view(artifact, &length);
    if (view || length) leave(1);
    sigmal_artifact_release(artifact);
    retained_input[0] = retained_input[1] = retained_input[2] = 0xa5;
    static const uint8_t next[] = {4};
    artifact = NULL;
    is_err = -1;
    status = sigmal_session_step(session, (sigmal_bytes){next, sizeof next},
                                 &is_err, &artifact, diagnostic, NULL);
    if (status != SIGMAL_OK || is_err != 0 || !artifact || diagnosed) leave(1);
    poison_frees = 1;
    sigmal_session_release(session);
    view = sigmal_artifact_view(artifact, &length);
    if (!view || length != 3 || view[0] != 7 || view[1] != 1 || view[2] != 9) leave(1);
    sigmal_artifact_release(artifact);
    poison_frees = 0;
    if (live) leave(1);
    log_text("Evaluated retained session\n");
    leave(42);
}
