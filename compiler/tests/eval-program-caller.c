/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include "sigmal.h"
#include <assert.h>
#include <string.h>

#define B(s) (sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1}
#define COPY "&{ List; } = .std.core; &{ U8; } = .machine; \\ (xs : List U8) -> List U8 = xs"
#define RESULT "&{ List; Result; } = .std.core; &{ U8; } = .machine; L = List U8; \\ (xs : L) -> Result L L = ^ xs { Nil => Result.Ok L L xs; Cons _ tail => Result.Err L L tail; }"
static const char wide[] =
    "&{ Nat; List; } = .std.core; &{ U8; } = .machine; "
    "\\ (xs : List U8) -> List U8 = { "
    "n = ^ xs { Nil => 340282366920938463463374607431768211456; Cons _ _ => 0; }; "
    "^ n { Zero => List.Nil U8; S earlier => List.Cons U8 7 (List.Nil U8); } }";

struct seen { int diagnostics, status, accepts, decline; uint8_t bytes[8]; size_t length; };

static void diagnostic(void *ctx, int32_t status, sigmal_bytes output,
                       sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct seen *seen = ctx;
    (void)start;
    (void)end;
    assert(!output.len && message.len && !unit.len);
    seen->diagnostics++;
    seen->status = status;
}

static sigmal_status accept(void *ctx, sigmal_bytes output) {
    struct seen *seen = ctx;
    assert(output.len <= sizeof seen->bytes);
    if (output.len) memcpy(seen->bytes, output.ptr, output.len);
    seen->length = output.len;
    seen->accepts++;
    return seen->decline ? SIGMAL_REQUEST_FAILED : SIGMAL_OK;
}

static sigmal_status resolve(void *ctx, int32_t kind, sigmal_bytes key,
                             sigmal_bytes site, sigmal_offer offer, void *sink) {
    (void)ctx;
    assert(!site.len && key.len == 4 && !memcmp(key.ptr, "prog", 4));
    if (kind == SIGMAL_LOOKUP_TEXT) return offer(sink, B("prog"));
    if (kind == SIGMAL_LOOKUP_READ) return offer(sink, B(COPY));
    return SIGMAL_INPUT_MISSING;
}

int main(void) {
    struct seen seen = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery owned = {&artifact, NULL, diagnostic, &seen};
    int32_t is_err = -7;
    size_t length = 99;
    const uint8_t *view;

    assert(sigmal_eval_program_into(B(RESULT), NULL, B("\x05\x06"), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 1 && artifact && !seen.diagnostics);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 6);
    sigmal_artifact_release(artifact);

    artifact = NULL;
    is_err = -7;
    assert(sigmal_eval_program_into(B(RESULT), NULL, B(""), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(view == NULL && length == 0);
    sigmal_artifact_release(artifact);

    artifact = NULL;
    is_err = -7;
    assert(sigmal_eval_program_into(B(wide), NULL, B(""), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 7);
    sigmal_artifact_release(artifact);
    seen = (struct seen){0};
    assert(sigmal_compile(B(wide), NULL, 0, SIGMAL_PROGRAM_IR, B("wide"), 0,
                          SIGMAL_X86_64, diagnostic, &seen) == SIGMAL_CHECK_INCOMPLETE);
    assert(seen.diagnostics == 1 && seen.status == SIGMAL_CHECK_INCOMPLETE);

    is_err = -7;
    seen = (struct seen){0};
    sigmal_delivery borrowed = {NULL, accept, diagnostic, &seen};
    assert(sigmal_eval_program_into(B(COPY), NULL, B("\x01\x02\x03"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 3);
    assert(!memcmp(seen.bytes, "\x01\x02\x03", 3));

    is_err = -7;
    seen = (struct seen){0};
    sigmal_resolver resolver = {B("entry"), resolve, NULL};
    assert(sigmal_eval_program_into(B(".prog"), &resolver, B("\x02\x03"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 2);
    assert(!memcmp(seen.bytes, "\x02\x03", 2));

    is_err = -7;
    seen = (struct seen){0};
    seen.decline = 1;
    assert(sigmal_eval_program_into(B(COPY), NULL, B("x"), &is_err, borrowed) == SIGMAL_REQUEST_FAILED);
    assert(is_err == -7 && seen.accepts == 1 && seen.diagnostics == 1);

    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B("42"), NULL, B(""), &is_err, owned) == SIGMAL_REQUEST_FAILED);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);

    artifact = (sigmal_artifact *)1;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B(COPY), NULL, B(""), NULL, owned) == SIGMAL_REQUEST_FAILED);
    assert(artifact == NULL && seen.diagnostics == 1);

    is_err = -7;
    seen = (struct seen){0};
    sigmal_delivery neither = {NULL, NULL, diagnostic, &seen};
    assert(sigmal_eval_program_into(B(COPY), NULL, B(""), &is_err, neither) == SIGMAL_REQUEST_FAILED);
    assert(is_err == -7 && seen.diagnostics == 1);
    sigmal_delivery both = {&artifact, accept, diagnostic, &seen};
    assert(sigmal_eval_program_into(B(COPY), NULL, B(""), &is_err, both) == SIGMAL_REQUEST_FAILED);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 2);

    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B(".prog"), NULL, B(""), &is_err, owned) == SIGMAL_INPUT_MISSING);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);

    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B("missing"), NULL, B(""), &is_err, owned) == SIGMAL_REJECTED);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);

    static const uint8_t huge[50000] = {0};
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B(COPY), NULL, (sigmal_bytes){huge, sizeof huge}, &is_err, owned)
           == SIGMAL_CHECK_INCOMPLETE);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);
    return 0;
}
