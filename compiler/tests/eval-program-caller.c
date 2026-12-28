/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include "sigmal.h"
#include <assert.h>
#include <string.h>

#define B(s) (sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1}
#define COPY "&{ List; } = .std.core; &{ U8; } = .machine; \\ (xs : List U8) -> List U8 = xs"
#define WORD_PROGRAM "&{ List; } = .std.core; &{ U8; U32; wrapSub; shiftRight; lowByte; } = .machine; " \
    "\\ (xs : List U8) (a : U32) (b : U32) -> List U8 = " \
    "List.Cons U8 (lowByte (shiftRight (wrapSub a b) 24)) xs"
#define CONTRACT_COPY "&{ Contract; transfer; } = .std.ownership; &{ List; } = .std.core; " \
    "&{ U8; } = .machine; H = &@{} { number : U8; }; " \
    "pass = \\ (h : H) -> H = h; _ (Contract 0 (H -> H) pass) = transfer H pass; " \
    "\\ (xs : List U8) -> List U8 = xs"
#define RESULT "&{ List; Result; } = .std.core; &{ U8; } = .machine; L = List U8; \\ (xs : L) -> Result L L = ^ xs { Nil => Result.Ok L L xs; Cons _ tail => Result.Err L L tail; }"
#define NAT_NEXT "Nat = .std.core.Nat; \\ (n : Nat) -> Nat = Nat.S n"
#define NAT_PAIR "Nat = .std.core.Nat; \\ (a : Nat) (b : Nat) -> Nat = a"
#define LIST_LENGTH "&{ Nat; List; } = .std.core; &{ U8; } = .machine; " \
    "length = \\ (xs : List U8) -> Nat = ^ xs { Nil => 0; " \
    "Cons byte tail => Nat.S (length tail); }; length"
#define FALLIBLE_COUNT "&{ Nat; List; Result; } = .std.core; &{ U8; } = .machine; " \
    "L = List U8; \\ (xs : L) -> Result Nat L = ^ xs { " \
    "Nil => Result.Ok Nat L 0; " \
    "Cons _ _ => Result.Err Nat L (List.Cons U8 63 (List.Nil U8)); }"
#define RETAINED "&{ List; Result; } = .std.core; &{ U8; } = .machine; " \
    "L = List U8; &{ start = List.Cons U8 90 (List.Nil U8); " \
    "step = \\ (before : L) (now : L) -> &{ state : L; output : Result L L; } = " \
    "&{ state = now; output = ^ now { Nil => Result.Ok L L before; " \
    "Cons _ _ => Result.Err L L before; }; }; }"
static const char wide[] =
    "&{ Nat; List; } = .std.core; &{ U8; } = .machine; "
    "\\ (xs : List U8) -> List U8 = { "
    "n = ^ xs { Nil => 340282366920938463463374607431768211456; Cons _ _ => 0; }; "
    "^ n { Zero => List.Nil U8; S earlier => List.Cons U8 7 (List.Nil U8); } }";

struct seen { int diagnostics, status, accepts, decline, lookups; uint8_t bytes[8]; size_t length; };

static void diagnostic(void *ctx, int32_t status, sigmal_bytes output,
                       sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct seen *seen = ctx;
    (void)start;
    (void)end;
    assert(!output.len && message.len && !unit.len);
    seen->diagnostics++;
    seen->status = status;
}

static void compiled(void *ctx, int32_t status, sigmal_bytes output,
                     sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct seen *seen = ctx;
    (void)start;
    (void)end;
    assert(status == SIGMAL_OK && output.len && !message.len && !unit.len);
    seen->accepts++;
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
    if (ctx) ((struct seen *)ctx)->lookups++;
    assert(!site.len && key.len == 4 && !memcmp(key.ptr, "prog", 4));
    if (kind == SIGMAL_LOOKUP_TEXT) return offer(sink, B("prog"));
    if (kind == SIGMAL_LOOKUP_READ) return offer(sink, B(COPY));
    return SIGMAL_INPUT_MISSING;
}

int main(void) {
    static const uint8_t medium[25000] = {0};
    static const uint8_t huge[50000] = {0};
    struct seen seen = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery owned = {&artifact, NULL, diagnostic, &seen};
    int32_t is_err = -7;
    size_t length = 99;
    const uint8_t *view;

    assert(sigmal_eval_program_into(B(LIST_LENGTH), NULL, B(""), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(view == NULL && length == 0);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    is_err = -7;

    assert(sigmal_eval_program_into(B(FALLIBLE_COUNT), NULL, B(""), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(view == NULL && length == 0);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    is_err = -7;
    assert(sigmal_eval_program_into(B(FALLIBLE_COUNT), NULL, B("a"), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == '?');
    sigmal_artifact_release(artifact);
    artifact = NULL;
    is_err = -7;
    assert(sigmal_eval_program_into(B(LIST_LENGTH), NULL, B("\0\0"), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 2);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    is_err = -7;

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
                          SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
    seen = (struct seen){0};
    assert(sigmal_compile(B(LIST_LENGTH), NULL, 0, SIGMAL_PROGRAM_IR,
                          B("lengthBytes"), 0, SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
    seen = (struct seen){0};
    assert(sigmal_compile(B(FALLIBLE_COUNT), NULL, 0, SIGMAL_PROGRAM_IR,
                          B("countOrError"), 0, SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
    seen = (struct seen){0};
    assert(sigmal_compile(B(NAT_NEXT), NULL, 0, SIGMAL_NAT_PROGRAM_IR,
                          B("nextNat"), 1, SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
    seen = (struct seen){0};
    assert(sigmal_compile(B(NAT_PAIR), NULL, 0, SIGMAL_NAT_PROGRAM_IR,
                          B("pickFirst"), 2, SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
#ifdef TEST_LLVM
    seen = (struct seen){0};
    assert(sigmal_compile(B(NAT_PAIR), NULL, 0, SIGMAL_NAT_PROGRAM_OBJECT,
                          B("pickFirst"), 2, SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
#endif

    const uint32_t words[] = {0x12345678u, 0x02345678u};
    artifact = NULL;
    is_err = -7;
    assert(sigmal_eval_program_words_into(B(WORD_PROGRAM), NULL, B("x"),
                                          words, 2, &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 2 && view[0] == 16 && view[1] == 'x');
    sigmal_artifact_release(artifact);
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_words_into(B(WORD_PROGRAM), NULL, B("x"),
                                          words, 1, &is_err, owned) == SIGMAL_REQUEST_FAILED);
    assert(!artifact && is_err == -7 && seen.diagnostics == 1 &&
           seen.status == SIGMAL_REQUEST_FAILED);
    assert(sigmal_eval_program_words_into(B(WORD_PROGRAM), NULL, B("x"),
                                          (const uint32_t *)1, 1, &is_err, owned) == SIGMAL_REQUEST_FAILED);
    assert(!artifact && is_err == -7);
    sigmal_program *word_program = NULL;
    assert(sigmal_program_open_words(B(WORD_PROGRAM), NULL, 2, &word_program,
                                     diagnostic, &seen) == SIGMAL_OK);
    assert(word_program);
    assert(sigmal_program_eval_words_into(word_program, B("z"), words, 2,
                                          &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 2 && view[0] == 16 && view[1] == 'z');
    sigmal_artifact_release(artifact);
    artifact = NULL;
    is_err = -7;
    assert(sigmal_program_eval_words_into(word_program, B("z"), words, 1,
                                          &is_err, owned) == SIGMAL_REQUEST_FAILED);
    assert(!artifact && is_err == -7);
    sigmal_program_release(word_program);

    sigmal_session *session = NULL;
    seen = (struct seen){0};
    assert(sigmal_session_open(B(RETAINED), NULL, &session, diagnostic, &seen) == SIGMAL_OK);
    assert(session && !seen.diagnostics);
    artifact = NULL;
    is_err = -7;
    assert(sigmal_session_step(session, B("A"), &is_err, &artifact,
                               diagnostic, &seen) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 'Z');
    sigmal_artifact_release(artifact);
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    assert(sigmal_session_step(session, (sigmal_bytes){huge, sizeof huge},
                               &is_err, &artifact, diagnostic, &seen)
           == SIGMAL_CHECK_INCOMPLETE);
    assert(!artifact && is_err == -7 && seen.status == SIGMAL_CHECK_INCOMPLETE);
    seen = (struct seen){0};
    artifact = NULL;
    is_err = -7;
    assert(sigmal_session_step(session, B("B"), &is_err, NULL,
                               diagnostic, &seen) == SIGMAL_REQUEST_FAILED);
    assert(is_err == -7 && seen.diagnostics == 1);
    assert(sigmal_session_step(session, B("B"), &is_err, &artifact,
                               diagnostic, &seen) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 'A');
    sigmal_artifact_release(artifact);
    artifact = NULL;
    assert(sigmal_session_step(session, B(""), &is_err, &artifact,
                               diagnostic, &seen) == SIGMAL_OK);
    assert(is_err == 0 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 'B');
    sigmal_artifact_release(artifact);
    artifact = NULL;
    assert(sigmal_session_step(session, (sigmal_bytes){medium, sizeof medium},
                               &is_err, &artifact, diagnostic, &seen) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(!view && !length);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    assert(sigmal_session_step(session, (sigmal_bytes){medium, sizeof medium},
                               &is_err, &artifact, diagnostic, &seen) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == sizeof medium && view[0] == 0 && view[length - 1] == 0);
    sigmal_artifact_release(artifact);
    sigmal_session_release(session);
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    assert(sigmal_session_step(NULL, B(""), &is_err, &artifact,
                               diagnostic, &seen) == SIGMAL_REQUEST_FAILED);
    assert(!artifact && is_err == -7);
    session = (sigmal_session *)1;
    assert(sigmal_session_open(B(COPY), NULL, &session,
                               diagnostic, &seen) == SIGMAL_REQUEST_FAILED);
    assert(!session);

    is_err = -7;
    seen = (struct seen){0};
    sigmal_delivery borrowed = {NULL, accept, diagnostic, &seen};
    assert(sigmal_eval_program_into(B(COPY), NULL, B("\x01\x02\x03"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 3);
    assert(!memcmp(seen.bytes, "\x01\x02\x03", 3));

    is_err = -7;
    seen = (struct seen){0};
    sigmal_resolver resolver = {B("entry"), resolve, &seen};
    assert(sigmal_eval_program_into(B(".prog"), &resolver, B("\x02\x03"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 2);
    assert(!memcmp(seen.bytes, "\x02\x03", 2));

    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B(CONTRACT_COPY), NULL, B("xy"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 2);
    assert(!memcmp(seen.bytes, "xy", 2));
    seen = (struct seen){0};
    assert(sigmal_compile(B(CONTRACT_COPY), NULL, 0, SIGMAL_PROGRAM_IR, B("noGrant"), 0,
                          SIGMAL_X86_64, compiled, &seen) == SIGMAL_OK);
    assert(seen.accepts == 1 && !seen.diagnostics);
    sigmal_program *contract_program = NULL;
    seen = (struct seen){0};
    assert(sigmal_program_open(B(CONTRACT_COPY), NULL, &contract_program,
                               diagnostic, &seen) == SIGMAL_OK);
    assert(contract_program && !seen.diagnostics);
    is_err = -7;
    assert(sigmal_program_eval_into(contract_program, B("z"), &is_err, borrowed) == SIGMAL_OK);
    assert(is_err == 0 && seen.accepts == 1 && seen.length == 1 && seen.bytes[0] == 'z');
    sigmal_program_release(contract_program);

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

    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_eval_program_into(B(COPY), NULL, (sigmal_bytes){huge, sizeof huge}, &is_err, owned)
           == SIGMAL_CHECK_INCOMPLETE);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);

    char imported[] = ".prog";
    sigmal_program *program = (sigmal_program *)1;
    seen = (struct seen){0};
    assert(sigmal_program_open((sigmal_bytes){(const uint8_t *)imported, 5}, &resolver,
                               &program, diagnostic, &seen) == SIGMAL_OK);
    assert(program && seen.lookups >= 2 && !seen.diagnostics);
    const int lookups = seen.lookups;
    memset(imported, '!', 5);
    resolver.lookup = NULL;
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    assert(sigmal_program_eval_into(program, (sigmal_bytes){huge, sizeof huge},
                                    &is_err, owned) == SIGMAL_CHECK_INCOMPLETE);
    assert(artifact == NULL && is_err == -7 && seen.lookups == lookups);
    assert(seen.diagnostics == 1 && seen.status == SIGMAL_CHECK_INCOMPLETE);
    seen.decline = 1;
    assert(sigmal_program_eval_into(program, B("x"), &is_err, borrowed)
           == SIGMAL_REQUEST_FAILED);
    assert(is_err == -7 && seen.lookups == lookups);
    seen.decline = 0;
    artifact = NULL;
    assert(sigmal_program_eval_into(program, B("\x02\x03"), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 0 && artifact && seen.lookups == lookups);
    sigmal_program_release(program);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 2 && !memcmp(view, "\x02\x03", 2));
    sigmal_artifact_release(artifact);
    sigmal_program_release(NULL);

    program = NULL;
    seen = (struct seen){0};
    assert(sigmal_program_open(B(RESULT), NULL, &program, diagnostic, &seen) == SIGMAL_OK);
    artifact = NULL;
    is_err = -7;
    assert(sigmal_program_eval_into(program, B("\x05\x06"), &is_err, owned) == SIGMAL_OK);
    assert(is_err == 1 && artifact);
    view = sigmal_artifact_view(artifact, &length);
    assert(length == 1 && view[0] == 6);
    sigmal_artifact_release(artifact);
    sigmal_program_release(program);

    program = (sigmal_program *)1;
    seen = (struct seen){0};
    assert(sigmal_program_open(B("42"), NULL, &program, diagnostic, &seen)
           == SIGMAL_REQUEST_FAILED);
    assert(program == NULL && seen.diagnostics == 1);
    program = (sigmal_program *)1;
    assert(sigmal_program_open(B(COPY), NULL, &program, NULL, &seen)
           == SIGMAL_REQUEST_FAILED);
    assert(program == NULL);
    artifact = (sigmal_artifact *)1;
    is_err = -7;
    seen = (struct seen){0};
    assert(sigmal_program_eval_into(NULL, B(""), &is_err, owned) == SIGMAL_REQUEST_FAILED);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 1);
    artifact = (sigmal_artifact *)1;
    assert(sigmal_program_eval_into((const sigmal_program *)1, B(""), &is_err, owned)
           == SIGMAL_REQUEST_FAILED);
    assert(artifact == NULL && is_err == -7 && seen.diagnostics == 2);
    return 0;
}
