/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#include "sigmal.h"
#include "identity-fixture.h"
#include <assert.h>
#include <string.h>
#ifdef TEST_LLVM
#include <stdio.h>
#endif
#define B(s) (sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1}
typedef struct { int called, status, has_ir, named_unit, limit_kind; size_t start, end, output_len; } result;
static void receive(void *ctx, int32_t status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    result *r = ctx;
    size_t i;
    assert((output.ptr == NULL) == (output.len == 0));
    assert((message.ptr == NULL) == (message.len == 0));
    assert((unit.ptr == NULL) == (unit.len == 0));
    r->named_unit = unit.len == 4 && memcmp(unit.ptr, "test", 4) == 0;
    r->output_len = output.len;
    r->called++; r->status = status; r->start = start; r->end = end;
    r->limit_kind = message.len == sizeof "term limit exceeded" - 1 &&
                    !memcmp(message.ptr, "term limit exceeded", message.len) ? 1 :
                    message.len == sizeof "checking step limit exceeded" - 1 &&
                    !memcmp(message.ptr, "checking step limit exceeded", message.len) ? 2 : 0;
    for (i = 0; i + 10 <= output.len; ++i)
        if (memcmp(output.ptr + i, "ret i32 42", 10) == 0) r->has_ir = 1;
}

struct row {
    int32_t kind;
    sigmal_bytes key, source;
    size_t site_present;
    sigmal_status status;
    int reads;
};

static sigmal_status lookup(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                            sigmal_offer offer, void *sink) {
    struct row *row = ctx;
    assert((key.ptr == NULL) == (key.len == 0));
    assert((site.ptr == NULL) == (site.len == 0));
    if (kind != SIGMAL_LOOKUP_READ) {
        if (kind != row->kind || (site.len != 0) != row->site_present || key.len != row->key.len ||
            (key.len && memcmp(key.ptr, row->key.ptr, key.len)))
            return SIGMAL_INPUT_MISSING;
        assert(offer(sink, B("te")) == SIGMAL_OK);
        assert(offer(sink, B("st")) == SIGMAL_OK);
        return SIGMAL_OK;
    }
    assert(!site.len && key.len == 4 && !memcmp(key.ptr, "test", 4));
    row->reads++;
    if (row->source.ptr) {
        for (size_t i = 0; i < row->source.len; i++) {
            uint8_t slot = row->source.ptr[i];
            assert(offer(sink, (sigmal_bytes){&slot, 1}) == SIGMAL_OK);
            slot = 0;
        }
    } else {
        assert(offer(sink, row->source) == (row->source.len ? SIGMAL_PROVIDER_FAILED : SIGMAL_OK));
    }
    return row->status;
}

static sigmal_status select_std_id(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                                   sigmal_offer offer, void *sink) {
    assert(kind == SIGMAL_LOOKUP_BYTES && key.len == 3 && !memcmp(key.ptr, "std", 3) && !site.len);
    ++*(int *)ctx;
    return offer(sink, B("std"));
}

static sigmal_status oversized_id(void *ctx, int32_t kind, sigmal_bytes key,
                                  sigmal_bytes site, sigmal_offer offer, void *sink) {
    (void)ctx;
    static const uint8_t oversized[4097] = {0};
    assert(kind == SIGMAL_LOOKUP_TEXT && key.len == 2 && site.len == 0);
    assert(offer(sink, (sigmal_bytes){oversized, sizeof oversized}) == SIGMAL_PROVIDER_FAILED);
    return SIGMAL_OK;
}

static sigmal_status provide_library(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    assert(key.len == 32);
    return offer(sink, *(sigmal_bytes *)ctx);
}

static void replay_reference(void *ctx, int32_t status, sigmal_bytes output,
                             sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    assert(status == SIGMAL_OK && output.len && !message.len && !unit.len && !start && !end);
    result r = {0};
    sigmal_bytes claim = {expected_claim, sizeof expected_claim};
    assert(sigmal_replay_with(output, claim, NULL, 0, provide_library, ctx, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && !r.output_len);
}

static sigmal_status provide_package(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    static const uint8_t digest[] = {
        0x1a, 0x65, 0x22, 0xf5, 0x63, 0x61, 0x32, 0x7e,
        0xc2, 0x2f, 0x91, 0xc7, 0x12, 0x37, 0x6f, 0x64,
        0xba, 0x83, 0xa3, 0xde, 0x72, 0x0e, 0x7c, 0xd5,
        0x14, 0x5c, 0xac, 0x43, 0xed, 0xc3, 0x4c, 0x18
    };
    assert(key.len == sizeof digest && !memcmp(key.ptr, digest, key.len));
    ++*(int *)ctx;
    for (size_t i = 0; i < sizeof proof_library; ++i) {
        uint8_t byte = proof_library[i];
        sigmal_status status = offer(sink, (sigmal_bytes){&byte, 1});
        if (status) return status;
    }
    return SIGMAL_OK;
}

static sigmal_status partial_package(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    (void)ctx;
    (void)key;
    assert(offer(sink, B("x")) == SIGMAL_OK);
    return SIGMAL_INPUT_MISSING;
}

static sigmal_status broken_package(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    (void)ctx;
    (void)key;
    assert(offer(sink, (sigmal_bytes){NULL, 1}) == SIGMAL_PROVIDER_FAILED);
    return SIGMAL_OK;
}

static void test_resolver(void) {
    struct example {
        sigmal_bytes input;
        struct row row;
    } examples[] = {
        {B("A : $ { 12 } = $ { .a.b }; A"), {SIGMAL_LOOKUP_TEXT, B("a"), B("&{ b = 11; }"), 0, 0, 0}},
        {B("A : $ { 13 } = $ { .`a.b` }; A"), {SIGMAL_LOOKUP_TEXT, B("a.b"), B("12"), 0, 0, 0}},
        {B("A : $ { 14 } = $ { .x }; A"), {SIGMAL_LOOKUP_TEXT, B("x"), B("13"), 0, 0, 0}},
        {B("A : $ { 15 } = $ { .`x\\0y` }; A"), {SIGMAL_LOOKUP_TEXT, B("x\0y"), B("14"), 0, 0, 0}},
        {B("A : $ { 16 } = $ { .@{ .std.core.BytesSym b\"x\\x00y\" } }; A"),
            {SIGMAL_LOOKUP_BYTES, B("x\0y"), B("15"), 0, 0, 0}},
        {B(".@{ .std.core.NatSym 256 }"), {SIGMAL_LOOKUP_NAT, B("\x00\x01"), B("16"), 0, 0, 0}},
        {B(".@{ .std.core.NatSym 0 }"), {SIGMAL_LOOKUP_NAT, B(""), B("17"), 0, 0, 0}},
        {B("k = @{}; .@{ k }"), {SIGMAL_LOOKUP_LOCAL, B("Entry"), B("18"), 1, 0, 0}},
        {B(".@{ .std.core.NatSym 0x1_0000_0000_0000_0000_0000_0000_0000_0001 }"),
            {SIGMAL_LOOKUP_NAT, B("\1\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\1"), B("19"), 0, 0, 0}},
    };
    sigmal_request req = {0};
    sigmal_resolver resolver = {B("Entry"), lookup, NULL};
    result r = {0};
    for (size_t i = 0; i < sizeof examples / sizeof examples[0]; ++i) {
        resolver.ctx = &examples[i].row;
        req.source = examples[i].input;
        r = (result){0};
        assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_OK);
        assert(r.called == 1 && examples[i].row.reads == 1);
    }
    struct row local = {SIGMAL_LOOKUP_LOCAL, B(""), B("18"), 1, 0, 0};
    r = (result){0};
    resolver.ctx = &local;
    resolver.entry_id = B("");
    req.source = B("k = @{}; .@{ k }");
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && local.reads == 1);
    resolver.entry_id = B("Entry");
    for (size_t i = 3; i <= 4; ++i) {
        req.source = examples[i].input;
        resolver.ctx = &examples[7 - i].row;
        assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    }
    struct row row = {SIGMAL_LOOKUP_TEXT, B("id"), B("42"), 0, SIGMAL_PROVIDER_FAILED, 0};
    resolver.ctx = &row;
    req.source = B("&{ id = .id; }");
    r = (result){0};
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_PROVIDER_FAILED);
    assert(r.called == 1 && !r.output_len && r.start == 9 && r.end == 11);
    row.status = SIGMAL_OK;
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_OK);
    row.source = (sigmal_bytes){NULL, 1};
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_PROVIDER_FAILED);
    row.source = (sigmal_bytes){NULL, 0};
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_OK);
    row.source = B("42\xff");
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 2 && r.end == 3);
    resolver.lookup = oversized_id;
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_PROVIDER_FAILED);
    resolver.lookup = lookup;
    resolver.entry_id = B("test");
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 9 && r.end == 11 && row.reads == 5);
    resolver.entry_id = B("Entry");
    req.operation = SIGMAL_IR;
    req.export_name = B("probe");
    req.source = B(".id");
    row.source = B("&{ U32; } = .machine; \\ (R : $ { 0 }) (done : U32 -> R) "
                   "(ops : &{ getWord : U32 -> (U32 -> R) -> R; }) -> R = ops.getWord 42 done");
    sigmal_binding binding = {B("getWord"), SIGMAL_CALL_U32, 1};
    assert(sigmal_build_resolved(&req, &resolver, &binding, 1, receive, &r) == SIGMAL_OK);
    assert(r.output_len && row.reads == 6);
    assert(sigmal_build_resolved(&req, NULL, NULL, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    resolver.lookup = NULL;
    assert(sigmal_build_resolved(&req, &resolver, NULL, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
}

struct observed {
    sigmal_bytes expected;
    int errors, offers, decline;
    sigmal_status status;
    const sigmal_request *nested;
};

static void report(void *ctx, sigmal_status status, sigmal_bytes output,
                   sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct observed *obs = ctx;
    assert(status != SIGMAL_OK && message.ptr && message.len && !output.ptr && !output.len);
    (void)unit;
    assert(start <= end);
    obs->errors++;
    obs->status = status;
}

static void report_std_table(void *ctx, sigmal_status status, sigmal_bytes output,
                             sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    assert(unit.len == 3 && !memcmp(unit.ptr, "std", 3) && !start && !end);
    report(ctx, status, output, message, unit, start, end);
}

static sigmal_status accept_artifact(void *ctx, sigmal_bytes bytes) {
    struct observed *obs = ctx;
    obs->offers++;
    assert(bytes.len == obs->expected.len && !memcmp(bytes.ptr, obs->expected.ptr, bytes.len));
    if (obs->nested) {
        sigmal_artifact *nested = NULL;
        sigmal_delivery output = { &nested, NULL, report, ctx };
        assert(sigmal_build_into(obs->nested, NULL, NULL, 0, output) == SIGMAL_OK);
        size_t length;
        const uint8_t *data = sigmal_artifact_view(nested, &length);
        assert(length == bytes.len && data != bytes.ptr && !memcmp(bytes.ptr, data, length));
        sigmal_artifact_release(nested);
        assert(!memcmp(bytes.ptr, obs->expected.ptr, bytes.len));
    }
    return obs->decline ? SIGMAL_REQUEST_FAILED : SIGMAL_OK;
}

static void test_delivery(int32_t operation, int32_t target) {
    sigmal_request req = {0};
    req.source = operation >= SIGMAL_BYTES_IR
        ? B("&{ ... } = .machine; foldBytes (\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0")
        : B("answer : .machine.U32 = 42; answer");
    req.operation = operation;
    req.export_name = B("answer");
    req.target = target;
    struct observed obs = {0};
    sigmal_artifact *first = NULL;
    sigmal_delivery output = {&first, NULL, report, &obs};
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    assert(first && !obs.errors && !obs.offers);
    size_t length;
    const uint8_t *ptr = sigmal_artifact_view(first, &length);
    assert(ptr && length);
    obs.expected = (sigmal_bytes){ptr, length};

    sigmal_request bad = req;
    bad.source = B(".absent");
    sigmal_artifact *later = NULL;
    output.out = &later;
    assert(sigmal_build_into(&bad, NULL, NULL, 0, output) == SIGMAL_INPUT_MISSING);
    assert(!later && obs.errors == 1 && obs.status == SIGMAL_INPUT_MISSING);
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    size_t fresh;
    const uint8_t *next = sigmal_artifact_view(later, &fresh);
    assert(next != ptr && fresh == length && !memcmp(ptr, next, length));
    sigmal_artifact_release(later);

    output.out = NULL;
    output.accept = accept_artifact;
    assert(sigmal_build_into(&bad, NULL, NULL, 0, output) == SIGMAL_INPUT_MISSING);
    assert(obs.errors == 2 && obs.offers == 0);
    obs.decline = 1;
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(obs.errors == 3 && obs.offers == 1 && obs.status == SIGMAL_REQUEST_FAILED);
    obs.decline = 0;
    obs.nested = &req;
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    assert(obs.errors == 3 && obs.offers == 2);
    sigmal_link_options options = {0};
    options.output_bytes = length - 1;
    assert(sigmal_link_into(&req, NULL, options, output) == SIGMAL_REQUEST_FAILED);
    assert(obs.errors == 4 && obs.offers == 2);
    if (operation == SIGMAL_LINK || operation == SIGMAL_BYTES_LINK) {
        options.output_bytes++;
        assert(sigmal_link_into(&req, NULL, options, output) == SIGMAL_OK);
        assert(obs.errors == 4 && obs.offers == 3);
    }
    if (operation == SIGMAL_BYTES_LINK) {
        /* The saved entry carries the Wasm memory contract across links. */
        sigmal_request saved = req;
        saved.operation = SIGMAL_BYTES_OBJECT;
        sigmal_artifact *code = NULL;
        sigmal_delivery capture = {&code, NULL, report, &obs};
        assert(sigmal_build_into(&saved, NULL, NULL, 0, capture) == SIGMAL_OK);
        sigmal_bytes object;
        object.ptr = sigmal_artifact_view(code, &object.len);
        sigmal_object input = {B("entry"), &object};
        saved.operation = SIGMAL_LINK_OBJECTS;
        saved.source = (sigmal_bytes){0};
        saved.objects = &input;
        saved.object_count = 1;
        obs.nested = NULL;
        assert(sigmal_link_into(&saved, NULL, options, output) == SIGMAL_OK);
        assert(obs.errors == 4 && obs.offers == 4);
        sigmal_artifact_release(code);
    }
    assert(sigmal_artifact_view(first, &fresh) == ptr && fresh == length);
    sigmal_artifact_release(first);
}

static void test_delivery_selection(void) {
    sigmal_request req = {0};
    req.source = B(".id");
    req.operation = SIGMAL_IR;
    req.export_name = B("answer");
    struct row row = {SIGMAL_LOOKUP_TEXT, B("id"), B("x : .machine.U32 = 42; x"), 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    struct observed obs = {0};
    size_t empty = 1;
    assert(!sigmal_artifact_view(NULL, &empty) && !empty);
    sigmal_artifact *slot = (sigmal_artifact *)&row;
    sigmal_delivery output = { &slot, accept_artifact, report, &obs };
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && !obs.offers && obs.errors == 1 && !row.reads);
    output.accept = NULL;
    slot = (sigmal_artifact *)&row;
    output.diagnostic = NULL;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && !obs.offers && obs.errors == 1 && !row.reads);
    output.diagnostic = report;
    slot = (sigmal_artifact *)&row;
    assert(sigmal_build_into(NULL, NULL, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && obs.errors == 2);
    output.out = NULL;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(obs.errors == 3 && !row.reads);
    req.operation = SIGMAL_CHECK;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_OK);
    assert(obs.errors == 3 && row.reads == 1);
    output.out = &slot;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && obs.errors == 4 && row.reads == 1);
    req.operation = SIGMAL_IR;
    row.status = SIGMAL_PROVIDER_FAILED;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_PROVIDER_FAILED);
    assert(!slot && obs.errors == 5 && row.reads == 2);
    row.status = SIGMAL_OK;
    assert(sigmal_build_into(&req, &resolver, NULL, 0, output) == SIGMAL_OK);
    assert(slot && !obs.offers && obs.errors == 5 && row.reads == 3);
    sigmal_artifact_release(slot);
}

static void test_interface(void) {
    struct observed obs = {0};
    sigmal_artifact *saved = NULL;
    sigmal_delivery output = {&saved, NULL, report, &obs};
    sigmal_request req = {0};
    req.source = B("&@{} { value : .std.core.Nat; }");
    req.operation = SIGMAL_INTERFACE;
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    sigmal_unit unit = {B("id"), req.source};
    sigmal_evidence entry = {unit.name, {0}, SIGMAL_EVIDENCE_CLAIM};
    entry.package.ptr = sigmal_artifact_view(saved, &entry.package.len);
    req.units = &unit;
    req.unit_count = 1;
    req.source = B("x : .id = &{ value = 42; }; x.value");
    req.operation = SIGMAL_CHECK;
    output.out = NULL;
    assert(sigmal_build_with_interfaces_into(&req, NULL, NULL, 0, &entry, 1, NULL, NULL, output) == SIGMAL_OK);
    assert(sigmal_build_with_interfaces_into(&req, NULL, &entry, 1, &entry, 1, NULL, NULL, output) == SIGMAL_REQUEST_FAILED);
    entry.package.len--;
    assert(sigmal_build_with_interfaces_into(&req, NULL, NULL, 0, &entry, 1, NULL, NULL, output) == SIGMAL_REJECTED);
    assert(obs.errors == 2);
    sigmal_artifact_release(saved);
}

static void test_evidence(int32_t operation, int32_t target) {
    struct observed obs = {0};
    sigmal_artifact *proof = NULL, *direct = NULL;
    sigmal_delivery output = {&proof, NULL, report, &obs};
    sigmal_request request = {0};
    request.source = (sigmal_bytes){twice_source, sizeof twice_source};
    request.operation = SIGMAL_PROVE;
    assert(sigmal_build_with_evidence_into(&request, NULL, NULL, 0, output) == SIGMAL_OK);
    sigmal_evidence entry = {B("twice"), {0}, SIGMAL_EVIDENCE_CLAIM};
    entry.package.ptr = sigmal_artifact_view(proof, &entry.package.len);

    sigmal_unit unit = {B("twice"), request.source};
    request.source = (sigmal_bytes){twice_client, sizeof twice_client};
    request.units = &unit;
    request.unit_count = 1;
    request.operation = operation;
    request.target = target;
    request.export_name = B("addTwo");
    request.arity = 1;
    output.out = &direct;
    assert(sigmal_build_into(&request, NULL, NULL, 0, output) == SIGMAL_OK);
    obs.expected.ptr = sigmal_artifact_view(direct, &obs.expected.len);
    unit.source = (sigmal_bytes){twice_claim, sizeof twice_claim};
    sigmal_delivery compare = {NULL, accept_artifact, report, &obs};
    assert(sigmal_build_with_evidence_into(&request, NULL, &entry, 1, compare) == SIGMAL_OK);
    assert(sigmal_build_with_evidence_into(&request, NULL, NULL, 1, compare) == SIGMAL_REQUEST_FAILED);
    request.units = NULL;
    request.unit_count = 0;
    entry.kind = SIGMAL_EVIDENCE_PORTABLE;
    assert(sigmal_build_with_evidence_into(&request, NULL, &entry, 1, compare) == SIGMAL_OK);
    entry.kind = 3;
    assert(sigmal_build_with_evidence_into(&request, NULL, &entry, 1, compare) == SIGMAL_REQUEST_FAILED);
    entry.kind = SIGMAL_EVIDENCE_CLAIM;
    struct row row = {SIGMAL_LOOKUP_TEXT, unit.name, unit.source, 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    entry.unit_id = B("test");
    assert(sigmal_build_with_evidence_into(&request, &resolver, &entry, 1, compare) == SIGMAL_OK);
    row.source = B(".machine.U32");
    assert(sigmal_build_with_evidence_into(&request, &resolver, &entry, 1, compare) == SIGMAL_REJECTED);
    assert(obs.offers == 3 && obs.errors == 3 && row.reads == 2);
    sigmal_artifact_release(direct);

    /* Only the package reader can supply the imported definition. */
    int reads = 0;
    request.source = (sigmal_bytes){identity_consumer, sizeof identity_consumer};
    unit = (sigmal_unit){B("theorem"), {identity_source, sizeof identity_source}};
    request.units = &unit;
    request.unit_count = 1;
    direct = NULL;
    assert(sigmal_build_into(&request, NULL, NULL, 0, output) == SIGMAL_OK);
    obs.expected.ptr = sigmal_artifact_view(direct, &obs.expected.len);
    entry.package = (sigmal_bytes){proof_client, sizeof proof_client};
    entry.unit_id = unit.name;
    unit.source = (sigmal_bytes){expected_claim, sizeof expected_claim};
    assert(sigmal_build_with_evidence_into(&request, NULL, &entry, 1, compare) == SIGMAL_INPUT_MISSING);
    assert(sigmal_build_with_packages_into(&request, NULL, &entry, 1, provide_package,
                                           &reads, compare) == SIGMAL_OK);
    request.units = NULL;
    request.unit_count = 0;
    row = (struct row){SIGMAL_LOOKUP_TEXT, unit.name, unit.source, 0, 0, 0};
    entry.unit_id = B("test");
    assert(sigmal_build_with_packages_into(&request, &resolver, &entry, 1, provide_package,
                                           &reads, compare) == SIGMAL_OK);
    assert(sigmal_build_with_packages_into(&request, &resolver, &entry, 1, broken_package,
                                           NULL, compare) == SIGMAL_PROVIDER_FAILED);
    assert(sigmal_build_with_packages_into(&request, &resolver, &entry, 1, NULL,
                                           NULL, compare) == SIGMAL_INPUT_MISSING);
    assert(sigmal_build_with_packages_into(&request, &resolver, &entry, 1, partial_package,
                                           NULL, compare) == SIGMAL_PROVIDER_FAILED);
    assert(reads == 2 && row.reads == 4 && obs.offers == 5 && obs.errors == 7);
    sigmal_artifact_release(direct);
    sigmal_artifact_release(proof);
}

static void test_portable_builtin_id(void) {
    sigmal_request request = {0};
    request.source = B(".@{ .std.core.BytesSym b\"std\" }");
    request.operation = SIGMAL_CHECK;
    sigmal_evidence entry = {B("std"), {proof_package, sizeof proof_package}, SIGMAL_EVIDENCE_PORTABLE};
    int selections = 0;
    sigmal_resolver resolver = {B("client"), select_std_id, &selections};
    struct observed obs = {0};
    sigmal_delivery output = {NULL, NULL, report, &obs};
    assert(sigmal_build_with_evidence_into(&request, &resolver, &entry, 1, output) == SIGMAL_OK);
    assert(selections == 1 && obs.errors == 0);
    entry.package.len--;
    assert(sigmal_build_with_evidence_into(&request, &resolver, &entry, 1, output) == SIGMAL_REJECTED);
    assert(selections == 2 && obs.errors == 1);
    entry.package.len++;
    output.diagnostic = report_std_table;
    assert(sigmal_build_with_evidence_into(&request, NULL, &entry, 1, output) == SIGMAL_REQUEST_FAILED);
    assert(selections == 2 && obs.errors == 2);
}

static void test_raw_evidence(void) {
    const uint8_t payload[] = {0xff, 0, '"'};
    sigmal_evidence raw = {B("raw"), {payload, sizeof payload}, SIGMAL_EVIDENCE_RAW};
    sigmal_request request = {0};
    request.source = B(".std.core.bytes.length (.raw)");
    request.operation = SIGMAL_NAT_BYTES;
    sigmal_artifact *answer = NULL;
    struct observed obs = {0};
    sigmal_delivery delivery = {&answer, NULL, report, &obs};
    assert(sigmal_build_with_evidence_into(&request, NULL, &raw, 1, delivery) == SIGMAL_OK);
    size_t length = 0;
    const uint8_t *value = sigmal_artifact_view(answer, &length);
    assert(length == 1 && value[0] == 3);
    sigmal_artifact_release(answer);
}

struct raw_fixture {
    const uint8_t *bytes;
    uint64_t length;
    size_t quantum, reads, eof;
    int fault;
};

static sigmal_status read_raw_fixture(void *ctx, uint64_t offset, uint8_t *out,
                                      size_t capacity, size_t *written) {
    struct raw_fixture *raw = ctx;
    assert(capacity && out && written);
    raw->reads++;
    if (offset == raw->length) {
        raw->eof++;
        if (raw->fault == 4) {
            out[0] = 0;
            *written = 1;
        } else {
            *written = 0;
        }
        return SIGMAL_OK;
    }
    if (offset > raw->length) return SIGMAL_PROVIDER_FAILED;
    if (raw->fault == 1) return SIGMAL_INPUT_MISSING;
    if (raw->fault == 2) { *written = 0; return SIGMAL_OK; }
    if (raw->fault == 3) { *written = capacity + 1; return SIGMAL_OK; }
    uint64_t available = raw->length - offset;
    size_t count = capacity < available ? capacity : (size_t)available;
    if (count > raw->quantum) count = raw->quantum;
    for (size_t i = 0; i < count; ++i) {
        uint8_t byte = raw->bytes ? raw->bytes[(size_t)offset + i] : (uint8_t)(offset + i);
        out[i] = raw->fault == 5 && raw->eof ? byte ^ 1 : byte;
    }
    *written = count;
    return SIGMAL_OK;
}

static sigmal_status select_raw_fixture(void *ctx, int32_t kind, sigmal_bytes key,
                                        sigmal_bytes site, sigmal_offer offer, void *sink) {
    assert(kind == SIGMAL_LOOKUP_TEXT && key.len == 5 &&
           !memcmp(key.ptr, "asset", 5) && !site.len);
    ++*(int *)ctx;
    return offer(sink, B("raw"));
}

static void test_raw_stores(void) {
    const uint8_t payload[] = {0xff, 0, '"'};
    struct raw_fixture raw = {payload, sizeof payload, 1, 0, 0, 0};
    sigmal_raw_store store = {B("raw"), sizeof payload, read_raw_fixture, &raw};
    sigmal_build_inputs inputs = {0};
    inputs.raw_stores = &store;
    inputs.raw_count = 1;
    sigmal_request request = {0};
    request.source = B(".raw");
    request.operation = SIGMAL_INTERFACE;
    sigmal_artifact *from_store = NULL, *resident = NULL;
    result observed = {0};
    sigmal_delivery delivery = {&from_store, NULL, receive, &observed};
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    assert(raw.reads >= sizeof payload + 1 && raw.eof == 1);
    sigmal_evidence evidence = {B("raw"), {payload, sizeof payload}, SIGMAL_EVIDENCE_RAW};
    delivery.out = &resident;
    assert(sigmal_build_with_evidence_into(&request, NULL, &evidence, 1, delivery) == SIGMAL_OK);
    size_t stored_len = 0, resident_len = 0;
    const uint8_t *stored = sigmal_artifact_view(from_store, &stored_len);
    const uint8_t *direct = sigmal_artifact_view(resident, &resident_len);
    assert(stored_len == resident_len && !memcmp(stored, direct, stored_len));
    sigmal_artifact_release(from_store);
    sigmal_artifact_release(resident);

    int selections = 0;
    sigmal_resolver resolver = {B("entry"), select_raw_fixture, &selections};
    request.source = B(".std.core.bytes.length (.asset)");
    request.operation = SIGMAL_NAT_BYTES;
    delivery.out = &from_store;
    from_store = NULL;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_OK);
    assert(selections == 1);
    stored = sigmal_artifact_view(from_store, &stored_len);
    assert(stored_len == 1 && stored[0] == 3);
    sigmal_artifact_release(from_store);

    request.source = B(".std.core.bytes.length (.raw)");
    request.operation = SIGMAL_NAT_BYTES;
    raw.bytes = NULL;
    raw.quantum = 4096;
    for (size_t i = 0; i < 3; ++i) {
        const uint64_t lengths[] = {0, 65536, 65537};
        raw.length = store.length = lengths[i];
        raw.eof = 0;
        from_store = NULL;
        delivery.out = &from_store;
        assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
        assert(raw.eof == 1);
        stored = sigmal_artifact_view(from_store, &stored_len);
        assert(stored_len == (i == 0 ? 0 : 3));
        if (i == 1) assert(stored[0] == 0 && stored[1] == 0 && stored[2] == 1);
        if (i == 2) assert(stored[0] == 1 && stored[1] == 0 && stored[2] == 1);
        sigmal_artifact_release(from_store);
    }

    raw.length = store.length = 3;
    raw.bytes = payload;
    raw.quantum = 1;
    request.source = B(".raw");
    request.operation = SIGMAL_PROVE;
    for (int fault = 1; fault <= 5; ++fault) {
        raw.fault = fault;
        raw.eof = 0;
        from_store = NULL;
        delivery.out = &from_store;
        assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_PROVIDER_FAILED);
        assert(!from_store);
    }
    raw.fault = 0;
    store.read_at = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    store.read_at = read_raw_fixture;
    inputs.evidence = &evidence;
    inputs.evidence_count = 1;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    inputs.evidence = NULL;
    inputs.evidence_count = 0;

    raw.bytes = NULL;
    raw.length = store.length = 16 * 1024 * 1024 + 1;
    raw.quantum = 65536;
    request.source = B(".std.core.bytes.length (.raw)");
    request.operation = SIGMAL_NAT_BYTES;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_CHECK_INCOMPLETE);
    inputs.resolver_bytes = (size_t)raw.length;
    from_store = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    stored = sigmal_artifact_view(from_store, &stored_len);
    assert(stored_len == 4 && stored[0] == 1 && stored[1] == 0 &&
           stored[2] == 0 && stored[3] == 1);
    sigmal_artifact_release(from_store);

    request.source = B("0");
    request.operation = SIGMAL_CHECK;
    inputs.resolver_bytes = 0;
    delivery.out = NULL;
    size_t reads = raw.reads;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    assert(raw.reads == reads);

    raw.length = store.length = 1024 * 1024 + 1;
    inputs.resolver_bytes = (size_t)raw.length;
    request.source = B(".raw");
    request.operation = SIGMAL_PROVE;
    request.check_steps = 16 * 1024 * 1024;
    delivery.out = &from_store;
    from_store = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_CHECK_INCOMPLETE);
    inputs.source_bytes = 2 * 1024 * 1024;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    sigmal_artifact_release(from_store);

    raw.bytes = payload;
    raw.length = store.length = 3;
    raw.quantum = 3;
    sigmal_raw_store other = {B("other"), 3, read_raw_fixture, &raw};
    sigmal_raw_store stores[] = {store, other};
    inputs.raw_stores = stores;
    inputs.raw_count = 2;
    inputs.resolver_bytes = 5;
    request.source = B("a = .raw; .other");
    request.operation = SIGMAL_CHECK;
    request.check_steps = 0;
    delivery.out = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_CHECK_INCOMPLETE);
    inputs.resolver_bytes = 6;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
}

struct source_fixture {
    const uint8_t *entry, *unit;
    uint64_t entry_len, unit_len, entry_next, unit_next;
    size_t quantum, reads;
    int fault, named_entry;
};

static sigmal_status read_source_fixture(void *ctx, sigmal_bytes id, uint64_t offset,
                                         uint8_t *out, size_t capacity, size_t *written) {
    struct source_fixture *source = ctx;
    int import = id.len == 4 && !memcmp(id.ptr, "test", 4);
    assert(import || !id.len || (id.len == 5 && !memcmp(id.ptr, "entry", 5)));
    if (!import) assert((id.len != 0) == source->named_entry);
    uint64_t length = import ? source->unit_len : source->entry_len;
    uint64_t *next = import ? &source->unit_next : &source->entry_next;
    const uint8_t *data = import ? source->unit : source->entry;
    assert(capacity && offset == *next);
    source->reads++;
    if (source->fault == 1 || (source->fault == 5 && import)) return SIGMAL_PROVIDER_FAILED;
    if (source->fault == 6 && import) return SIGMAL_INPUT_MISSING;
    if (source->fault == 2) return SIGMAL_OK; /* Leave *written unset. */
    if (source->fault == 3) { *written = capacity + 1; return SIGMAL_OK; }
    if (offset == length) {
        if (source->fault == 4) return SIGMAL_PROVIDER_FAILED;
        *written = 0;
        return SIGMAL_OK;
    }
    size_t count = length - offset < capacity ? (size_t)(length - offset) : capacity;
    if (count > source->quantum) count = source->quantum;
    for (size_t i = 0; i < count; ++i)
        out[i] = data ? data[(size_t)offset + i] :
                 (offset + i + 1 == length ? '7' : ' ');
    *written = count;
    *next += count;
    return SIGMAL_OK;
}

static void test_pinned_sources(void) {
    struct source_fixture source = {
        .entry = (const uint8_t *)"x = 7; x", .entry_len = 8, .quantum = 1
    };
    sigmal_build_inputs inputs = {0};
    inputs.read_source = read_source_fixture;
    inputs.source_ctx = &source;
    sigmal_request request = {0};
    request.operation = SIGMAL_INTERFACE;
    sigmal_artifact *streamed = NULL, *buffered = NULL;
    result observed = {0};
    sigmal_delivery delivery = {&streamed, NULL, receive, &observed};
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    assert(source.entry_next == source.entry_len);
    request.source = B("x = 7; x");
    delivery.out = &buffered;
    assert(sigmal_build_into(&request, NULL, NULL, 0, delivery) == SIGMAL_OK);
    size_t streamed_len = 0, buffered_len = 0;
    const uint8_t *left = sigmal_artifact_view(streamed, &streamed_len);
    const uint8_t *right = sigmal_artifact_view(buffered, &buffered_len);
    assert(streamed_len == buffered_len && !memcmp(left, right, streamed_len));
    sigmal_artifact_release(streamed);
    sigmal_artifact_release(buffered);

    source.entry = (const uint8_t *)"\\ (x : .machine.U32) -> .machine.U32 = x";
    source.entry_len = sizeof "\\ (x : .machine.U32) -> .machine.U32 = x" - 1;
    source.entry_next = 0;
    source.quantum = 4096;
    request.source = (sigmal_bytes){0};
    request.operation = SIGMAL_IR;
    request.target = SIGMAL_WASM32;
    request.export_name = B("identity");
    request.arity = 1;
    streamed = buffered = NULL;
    delivery.out = &streamed;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    request.source = (sigmal_bytes){source.entry, (size_t)source.entry_len};
    delivery.out = &buffered;
    assert(sigmal_build_into(&request, NULL, NULL, 0, delivery) == SIGMAL_OK);
    left = sigmal_artifact_view(streamed, &streamed_len);
    right = sigmal_artifact_view(buffered, &buffered_len);
    assert(streamed_len == buffered_len && !memcmp(left, right, streamed_len));
    sigmal_artifact_release(streamed);
    sigmal_artifact_release(buffered);

    source.entry = NULL;
    source.entry_len = 1024 * 1024 + 2;
    source.entry_next = 0;
    request.source = (sigmal_bytes){0};
    request.operation = SIGMAL_NAT_BYTES;
    request.export_name = (sigmal_bytes){0};
    request.arity = 0;
    delivery.out = &streamed;
    streamed = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_CHECK_INCOMPLETE);
    inputs.source_bytes = (size_t)source.entry_len;
    source.entry_next = 0;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    left = sigmal_artifact_view(streamed, &streamed_len);
    assert(streamed_len == 1 && left[0] == 7 && source.entry_next == source.entry_len);
    sigmal_artifact_release(streamed);

    source.entry = (const uint8_t *)".a";
    source.entry_len = 2;
    source.unit = (const uint8_t *)"x = 7; x";
    source.unit_len = 8;
    source.named_entry = 1;
    source.entry_next = source.unit_next = 0;
    struct row row = {SIGMAL_LOOKUP_TEXT, B("a"), B("unused"), 0, 0, 0};
    sigmal_resolver resolver = {B("entry"), lookup, &row};
    streamed = NULL;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_OK);
    left = sigmal_artifact_view(streamed, &streamed_len);
    assert(streamed_len == 1 && left[0] == 7 && !row.reads &&
           source.entry_next == 2 && source.unit_next == 8);
    sigmal_artifact_release(streamed);

    request.source = B("7");
    size_t reads = source.reads;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    assert(source.reads == reads);
    request.source = (sigmal_bytes){0};
    sigmal_unit unit = {B("u"), B("7")};
    request.units = &unit;
    request.unit_count = 1;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    assert(source.reads == reads);
    request.units = NULL;
    request.unit_count = 0;

    for (int fault = 1; fault <= 4; ++fault) {
        source.fault = fault;
        source.entry_next = source.unit_next = 0;
        streamed = NULL;
        assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_PROVIDER_FAILED);
        assert(!streamed);
    }
    source.fault = 5;
    source.entry_next = source.unit_next = 0;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_PROVIDER_FAILED);
    source.fault = 6;
    source.entry_next = source.unit_next = 0;
    assert(sigmal_build_with_inputs_into(&request, &resolver, inputs, delivery) == SIGMAL_PROVIDER_FAILED);

    source.fault = 0;
    source.named_entry = 0;
    source.entry = (const uint8_t *)"0";
    source.entry_len = 1;
    source.entry_next = 0;
    sigmal_evidence evidence = {B("std"), {0}, SIGMAL_EVIDENCE_PORTABLE};
    inputs.evidence = &evidence;
    inputs.evidence_count = 1;
    reads = source.reads;
    struct observed table_error = {0};
    delivery.diagnostic = report_std_table;
    delivery.ctx = &table_error;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    assert(source.reads == reads && table_error.errors == 1);
    delivery.diagnostic = receive;
    delivery.ctx = &observed;
    evidence.unit_id = B("claim");
    evidence.kind = SIGMAL_EVIDENCE_CLAIM;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    inputs.evidence = NULL;
    inputs.evidence_count = 0;

    const uint8_t payload[] = {0xff, 0, 7};
    struct raw_fixture raw = {payload, sizeof payload, 3, 0, 0, 0};
    sigmal_raw_store store = {B("raw"), sizeof payload, read_raw_fixture, &raw};
    inputs.raw_stores = &store;
    inputs.raw_count = 1;
    store.unit_id = B("std");
    table_error.errors = 0;
    delivery.diagnostic = report_std_table;
    delivery.ctx = &table_error;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_REQUEST_FAILED);
    assert(table_error.errors == 1 && !raw.reads);
    delivery.diagnostic = receive;
    delivery.ctx = &observed;
    store.unit_id = B("raw");
    source.entry = (const uint8_t *)".std.core.bytes.length (.raw)";
    source.entry_len = sizeof ".std.core.bytes.length (.raw)" - 1;
    source.entry_next = 0;
    streamed = NULL;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
    left = sigmal_artifact_view(streamed, &streamed_len);
    assert(streamed_len == 1 && left[0] == 3 && raw.eof == 1);
    sigmal_artifact_release(streamed);
    inputs.raw_stores = NULL;
    inputs.raw_count = 0;

    static const uint8_t large_unit[1024 * 1024 + 1] = {0};
    unit = (sigmal_unit){B("large"), {large_unit, sizeof large_unit}};
    request.source = B("0");
    request.units = &unit;
    request.unit_count = 1;
    request.operation = SIGMAL_CHECK;
    delivery.out = NULL;
    inputs.read_source = NULL;
    inputs.source_bytes = 0;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_CHECK_INCOMPLETE);
    inputs.source_bytes = sizeof large_unit;
    assert(sigmal_build_with_inputs_into(&request, NULL, inputs, delivery) == SIGMAL_OK);
}

static void test_portable_local_brands(void) {
    sigmal_request request = {0};
    request.source = (sigmal_bytes){portable_local_brands, sizeof portable_local_brands};
    request.operation = SIGMAL_PROVE;
    sigmal_artifact *proof = NULL;
    struct observed obs = {0};
    sigmal_delivery delivery = {&proof, NULL, report, &obs};
    assert(sigmal_build_into(&request, NULL, NULL, 0, delivery) == SIGMAL_OK);
    sigmal_bytes package = {0};
    package.ptr = sigmal_artifact_view(proof, &package.len);
    sigmal_evidence entries[] = {
        {B("left"), package, SIGMAL_EVIDENCE_PORTABLE},
        {B("right"), package, SIGMAL_EVIDENCE_PORTABLE},
    };

    request.source = B("x = .left.readUser (.left.makeUser 7); .right.readUser (.right.makeUser x)");
    request.operation = SIGMAL_NAT_BYTES;
    sigmal_artifact *answer = NULL;
    delivery.out = &answer;
    assert(sigmal_build_with_evidence_into(&request, NULL, entries, 2, delivery) == SIGMAL_OK);
    size_t length = 0;
    const uint8_t *value = sigmal_artifact_view(answer, &length);
    assert(length == 1 && value[0] == 7);
    sigmal_artifact_release(answer);

    request.source = B(".left.readUser (.right.makeUser 7)");
    answer = NULL;
    result mismatch = {0};
    delivery.diagnostic = receive;
    delivery.ctx = &mismatch;
    assert(sigmal_build_with_evidence_into(&request, NULL, entries, 2, delivery) == SIGMAL_REJECTED);
    assert(!answer && !obs.errors && mismatch.called == 1 && mismatch.status == SIGMAL_REJECTED);
    assert(mismatch.start == 15 && mismatch.end == 34);
    sigmal_artifact_release(proof);
}

static void test_bound_exports(int32_t operation, int32_t target) {
    sigmal_request request = {0};
    request.operation = operation;
    request.target = target;
    request.source = B(".api");
    struct row row = {SIGMAL_LOOKUP_TEXT, B("api"), {access_source, sizeof access_source}, 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    struct observed obs = {0};
    sigmal_artifact *slot = NULL;
    sigmal_delivery output = {&slot, NULL, report, &obs};
    const uint8_t words[] = {SIGMAL_U32, SIGMAL_U32};
    const uint8_t write[] = {SIGMAL_U32, SIGMAL_U8, SIGMAL_U32};
    const uint8_t fold[] = {SIGMAL_BYTES, SIGMAL_U32};
    uint8_t reply[] = {SIGMAL_U32, SIGMAL_I32};
    sigmal_typed_binding read_ops[] = {
        {B("access"), SIGMAL_LOAD_U8, {0}, NULL, 0},
        {B("report"), SIGMAL_CALL, {words, sizeof words}, NULL, 0}
    };
    sigmal_typed_binding write_ops[] = {
        {B("report"), SIGMAL_CALL, {reply, sizeof reply}, NULL, 0},
        {B("access"), SIGMAL_STORE_U8, {0}, NULL, 0}
    };
    sigmal_bound_field_export fields[] = {
        {{B("peek"), {words, sizeof words}}, read_ops, 2},
        {{B("poke"), {write, sizeof write}}, write_ops, 2},
        {{B("sum"), {fold, sizeof fold}}, read_ops, 1}
    };
    /* A shared external symbol has conflicting results of the same width. */
    assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    reply[1] = SIGMAL_U32;
    assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 3, output) == SIGMAL_REQUEST_FAILED);
    fields[2].bindings = NULL;
    assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 3, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && !row.reads && obs.errors == 3);
    fields[2].binding_count = 0;
    read_ops[1].kind = write_ops[0].kind = SIGMAL_CALLBACK;
    assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 3, output) == SIGMAL_OK);
    assert(slot && row.reads == 1);
    sigmal_artifact_release(slot);

    if (operation == SIGMAL_LINK) {
        sigmal_request provider = {0};
        provider.source = B(".machine.wrapAdd 1");
        provider.operation = SIGMAL_OBJECT;
        provider.target = target;
        provider.export_name = B("report");
        provider.arity = 1;
        sigmal_artifact *object = NULL;
        sigmal_delivery store = {&object, NULL, report, &obs};
        assert(sigmal_build_into(&provider, NULL, NULL, 0, store) == SIGMAL_OK);
        sigmal_bytes buffer;
        buffer.ptr = sigmal_artifact_view(object, &buffer.len);
        sigmal_object input = {B("provider"), &buffer};
        request.objects = &input;
        request.object_count = 1;
        read_ops[1].kind = write_ops[0].kind = SIGMAL_CALL;
        request.operation = SIGMAL_OBJECT;
        assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 2, output) == SIGMAL_REQUEST_FAILED);
        assert(!slot && row.reads == 1);
        request.operation = SIGMAL_LINK;
        if (target == SIGMAL_WASM32) {
            assert(sigmal_build_bound_exports_into(&request, &resolver, fields, 3, output) == SIGMAL_REQUEST_FAILED);
            assert(!slot && row.reads == 1);
        }
        assert(sigmal_build_bound_exports_into(&request, &resolver, fields, target == SIGMAL_WASM32 ? 2 : 3, output) == SIGMAL_OK);
        assert(slot && row.reads == 2);
        sigmal_artifact_release(slot);
        sigmal_artifact_release(object);
    }
}

static void test_nat_fields(int32_t operation, int32_t target) {
    sigmal_request request = {0};
    request.operation = operation;
    request.target = target;
    request.source = B("Nat = .std.core.Nat; &{ bump = \\ (n : Nat) -> Nat = Nat.S n;"
                       " left = \\ (a : Nat) (_b : Nat) -> Nat = a; }");
    const uint8_t one[] = {SIGMAL_NAT, SIGMAL_NAT};
    const uint8_t two[] = {SIGMAL_NAT, SIGMAL_NAT, SIGMAL_NAT};
    sigmal_field_export fields[] = {
        {B("bump"), {one, sizeof one}}, {B("left"), {two, sizeof two}}
    };
    struct observed obs = {0};
    sigmal_artifact *slot = NULL;
    sigmal_delivery output = {&slot, NULL, report, &obs};
    if (operation == SIGMAL_IR) {
        request.target = -1;
        assert(sigmal_build_exports_into(&request, NULL, fields, 2, output) == SIGMAL_REQUEST_FAILED);
        request.target = SIGMAL_WINDOWS_X86_64_EXE;
        assert(sigmal_build_exports_into(&request, NULL, fields, 2, output) == SIGMAL_REQUEST_FAILED);
        request.target = target;
    }
    fields[1].signature.len = 2;
    assert(sigmal_build_exports_into(&request, NULL, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    fields[1].signature.len = sizeof two;
    assert(sigmal_build_exports_into(&request, NULL, fields, 2, output) == SIGMAL_OK);
    size_t length = 0;
    assert(sigmal_artifact_view(slot, &length) && length);
    sigmal_artifact_release(slot);
}

static void test_exports(int32_t operation, int32_t target) {
    test_evidence(operation, target);
    test_bound_exports(operation, target);
    sigmal_request request = {0};
    request.operation = operation;
    request.target = target;
    request.source = B(".api");
    struct row row = {SIGMAL_LOOKUP_TEXT, B("api"),
        B("&{ ... } = .machine;"
          "step = \\ (n : U32) (b : U8) -> U32 = wrapAdd n (widen b);"
          "&{ plus = wrapAdd; bits = toBits64;"
          "   update = \\ (s : Bytes) (n : U32) -> M U32 = foldBytes step n s;"
          "   sum = \\ (s : Bytes) -> M U32 = update s 0; }"), 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    struct observed obs = {0};
    sigmal_artifact *slot = NULL;
    sigmal_delivery output = {&slot, NULL, report, &obs};
    const uint8_t plus[] = {SIGMAL_U32, SIGMAL_U32, SIGMAL_U32};
    uint8_t bits[] = {SIGMAL_FLOAT64, SIGMAL_U64};
    const uint8_t sum[] = {SIGMAL_BYTES, SIGMAL_U32};
    uint8_t update[] = {SIGMAL_BYTES, SIGMAL_U32, SIGMAL_U32};
    sigmal_field_export fields[] = {
        {B("plus"), {plus, sizeof plus}}, {B("bits"), {bits, sizeof bits}},
        {B("sum"), {sum, sizeof sum}}, {B("update"), {update, sizeof update}}
    };
    assert(sigmal_build_exports_into(&request, &resolver, fields, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_exports_into(&request, &resolver, NULL, 2, output) == SIGMAL_REQUEST_FAILED);
    fields[1].name = B("plus");
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    fields[1].name = B("bits");
    bits[1] = 255;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && !row.reads && obs.errors == 4);
    bits[1] = SIGMAL_U64;
    request.target = -1;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    request.target = target;
    uint8_t too_many[65];
    memset(too_many, SIGMAL_U32, sizeof too_many);
    too_many[0] = SIGMAL_BYTES;
    fields[3].signature = (sigmal_bytes){too_many, sizeof too_many};
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    fields[3].signature = (sigmal_bytes){update, 1};
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    fields[3].signature.len = sizeof update;
    update[1] = SIGMAL_BYTES;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    update[1] = SIGMAL_U32;
    update[2] = SIGMAL_U64;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    update[2] = SIGMAL_U32;
    assert(!slot && !row.reads && obs.errors == 9);
    /* With 62 words the binding is valid, but update takes just one. */
    fields[3].signature = (sigmal_bytes){too_many, sizeof too_many - 1};
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && row.reads == 1 && obs.errors == 10);
    fields[3].signature = (sigmal_bytes){update, sizeof update};
    bits[1] = SIGMAL_U32;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && row.reads == 2 && obs.errors == 11);
    bits[1] = SIGMAL_U64;
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_OK);
    assert(slot && row.reads == 3 && obs.errors == 11);
    obs.expected.ptr = sigmal_artifact_view(slot, &obs.expected.len);
    assert(obs.expected.ptr && obs.expected.len);
    sigmal_delivery borrowed = {NULL, accept_artifact, report, &obs};
    assert(sigmal_build_exports_into(&request, &resolver, fields, 4, borrowed) == SIGMAL_OK);
    assert(obs.offers == 1 && row.reads == 4);
    if (operation == SIGMAL_LINK) {
        sigmal_artifact *object = NULL;
        output.out = &object;
        request.operation = SIGMAL_OBJECT;
        assert(sigmal_build_exports_into(&request, &resolver, fields, 4, output) == SIGMAL_OK);
        sigmal_bytes buffer;
        buffer.ptr = sigmal_artifact_view(object, &buffer.len);
        sigmal_object input = {B("api.o"), &buffer};
        request.operation = SIGMAL_LINK_OBJECTS;
        request.source = (sigmal_bytes){0};
        request.object_count = 1;
        request.objects = &input;
        assert(sigmal_build_exports_into(&request, NULL, fields, 4, borrowed) == SIGMAL_REQUEST_FAILED);
        for (size_t i = 0; i < 4; ++i) fields[i].signature = (sigmal_bytes){0};
        fields[1].name = B("absent");
        assert(sigmal_build_exports_into(&request, NULL, fields, 4, borrowed) == SIGMAL_REQUEST_FAILED);
        assert(obs.offers == 1);
        fields[1].name = B("bits");
        assert(sigmal_build_exports_into(&request, NULL, fields, 4, borrowed) == SIGMAL_OK);
        assert(obs.offers == 2);
        sigmal_artifact_release(object);
    }
    sigmal_artifact_release(slot);
}

static void test_void_callback(int32_t operation, int32_t target) {
    sigmal_request request = {0};
    request.operation = operation;
    request.target = target;
    request.export_name = B("notify");
    request.source = B("U = .std.core.Unit; \\ (R : $ { 0 }) (done : U -> R)"
                       " (io : &{ flush : (U -> R) -> R; }) -> R = io.flush done");
    const uint8_t tags[] = {SIGMAL_UNIT};
    sigmal_bytes signature = {tags, sizeof tags};
    sigmal_typed_binding field = {B("flush"), SIGMAL_CALLBACK, signature, NULL, 0};
    sigmal_artifact *slot = NULL;
    struct observed obs = {0};
    sigmal_delivery output = {&slot, NULL, report, &obs};
    assert(sigmal_build_typed_into(&request, NULL, signature, &field, 1, output) == SIGMAL_OK);
    assert(slot);
    sigmal_artifact_release(slot);
}

static void test_typed(int32_t operation, int32_t target) {
    test_void_callback(operation, target);
    sigmal_request request = {0};
    request.source = B(".handler");
    request.export_name = B("convert");
    request.arity = 1;
    request.operation = operation;
    request.target = target;
    struct row row = {SIGMAL_LOOKUP_TEXT, B("handler"),
        B("&{ ... } = .machine; \\ (R : $ { 0 }) (done : I16 -> R)"
          " (io : &{ read : U32 -> (U8 -> R) -> R; use : U8 -> Float64 -> (I16 -> R) -> R; })"
          " (v : Float64) -> R = io.read 0 \\ (n : U8) -> R = io.use n v done"), 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    const uint8_t entry[] = {SIGMAL_FLOAT64, SIGMAL_I16};
    uint8_t use[] = {SIGMAL_U8, SIGMAL_FLOAT64, SIGMAL_I16};
    sigmal_bytes signature = {entry, sizeof entry};
    sigmal_typed_binding fields[] = {
        {B("read"), SIGMAL_LOAD_U8, {0}, NULL, 0},
        {B("use"), SIGMAL_CALLBACK, {use, sizeof use}, NULL, 0},
    };
    struct observed obs = {0};
    sigmal_artifact *slot = NULL;
    sigmal_delivery output = {&slot, NULL, report, &obs};
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 0, output) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_typed_into(&request, &resolver, signature, NULL, 2, output) == SIGMAL_REQUEST_FAILED);
    fields[0].signature = signature;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    fields[0].signature = (sigmal_bytes){0};
    fields[1].kind = 123;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    fields[1].kind = SIGMAL_CALLBACK;
    use[0] = 255;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    request.arity = 2;
    use[0] = SIGMAL_I8;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    assert(!row.reads && !slot && obs.errors == 6);
    request.arity = 1;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
    assert(row.reads == 1 && !slot && obs.errors == 7);
    use[0] = SIGMAL_U8;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_OK);
    assert(slot && row.reads == 2);
    obs.expected.ptr = sigmal_artifact_view(slot, &obs.expected.len);
    sigmal_delivery borrowed = {NULL, accept_artifact, report, &obs};
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, borrowed) == SIGMAL_OK);
    assert(obs.offers == 1 && obs.errors == 7);
    sigmal_artifact_release(slot);
    fields[1].kind = SIGMAL_CALL;
    sigmal_artifact *provider = NULL;
    sigmal_bytes buffer;
    sigmal_object input = {B("provider"), &buffer};
    if (operation == SIGMAL_LINK) {
        sigmal_request definition = {0};
        definition.operation = SIGMAL_OBJECT;
        definition.target = target;
        definition.arity = 2;
        definition.export_name = fields[1].name;
        definition.source = B("&{ ... } = .machine; \\ (_ : U8) (_ : Float64) -> I16 = 42");
        sigmal_delivery object = {&provider, NULL, report, &obs};
        assert(sigmal_build_scalars_into(&definition, NULL, fields[1].signature, object) == SIGMAL_OK);
        buffer.ptr = sigmal_artifact_view(provider, &buffer.len);
        request.objects = &input;
        request.object_count = 1;
    }
    slot = NULL;
    assert(sigmal_build_typed_into(&request, &resolver, signature, fields, 2, output) == SIGMAL_OK);
    assert(slot && obs.errors == 7);
    sigmal_artifact_release(slot);
    sigmal_artifact_release(provider);
}

static void test_scalars(int32_t operation, int32_t target) {
    sigmal_request request = {0};
    request.operation = operation;
    request.target = target;
    request.source = B(".read");
    request.export_name = B("word");
    request.arity = 1;
    struct row row = {SIGMAL_LOOKUP_TEXT, B("read"), B(".machine.toBits64"), 0, 0, 0};
    sigmal_resolver resolver = {B("client"), lookup, &row};
    struct observed obs = {0};
    sigmal_artifact *slot = NULL;
    sigmal_delivery output = {&slot, NULL, report, &obs};
    uint8_t tags[] = {SIGMAL_FLOAT64, SIGMAL_U64};
    sigmal_bytes signature = {tags, sizeof tags};

    const uint8_t bytes[] = {SIGMAL_BYTES, SIGMAL_U32};
    const sigmal_bytes invalid[] = {{NULL, 0}, {NULL, 2}, {tags, 1}, B("\003\377"), {bytes, sizeof bytes}};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        slot = (sigmal_artifact *)&row;
        assert(sigmal_build_scalars_into(&request, &resolver, invalid[i], output) == SIGMAL_REQUEST_FAILED);
        assert(!slot && !row.reads);
    }
    request.arity = SIZE_MAX;
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_REQUEST_FAILED);
    request.arity = 1;
    request.import_u32 = B("getWord");
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_REQUEST_FAILED);
    request.import_u32 = (sigmal_bytes){0};
    request.operation = SIGMAL_CHECK;
    sigmal_delivery diagnostics = {NULL, NULL, report, &obs};
    assert(sigmal_build_scalars_into(&request, &resolver, signature, diagnostics) == SIGMAL_REQUEST_FAILED);
    assert(!row.reads && obs.errors == 8);

    request.operation = operation;
    tags[1] = SIGMAL_FLOAT64;
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && row.reads == 1 && obs.errors == 9);
    tags[1] = SIGMAL_U64;
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_OK);
    assert(slot && row.reads == 2 && obs.errors == 9);
    obs.expected.ptr = sigmal_artifact_view(slot, &obs.expected.len);
    assert(obs.expected.ptr && obs.expected.len);
    output.out = NULL;
    output.accept = accept_artifact;
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_OK);
    assert(obs.offers == 1 && row.reads == 3 && obs.errors == 9);
    if (operation == SIGMAL_LINK) {
        sigmal_link_options opts = {0};
        opts.signature = signature;
        opts.output_bytes = obs.expected.len;
        assert(sigmal_link_into(&request, &resolver, opts, output) == SIGMAL_OK);
        assert(obs.offers == 2 && row.reads == 4 && obs.errors == 9);
    }
    sigmal_artifact_release(slot);

    output = (sigmal_delivery){&slot, NULL, report, &obs};
    request.source = B("\\ (b : .std.core.Bool) -> .std.core.Bool = b");
    tags[0] = tags[1] = SIGMAL_BOOL;
    assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_OK);
    assert(slot);
    sigmal_artifact_release(slot);
    tags[0] = SIGMAL_U8;
    assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot);

    request.source = B("\\ (_ : .machine.U8) -> .std.core.Unit = {}");
    tags[1] = SIGMAL_UNIT;
    assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_OK);
    assert(slot);
    sigmal_artifact_release(slot);
    tags[0] = SIGMAL_UNIT;
    int reads = row.reads;
    request.source = B(".read");
    assert(sigmal_build_scalars_into(&request, &resolver, signature, output) == SIGMAL_REQUEST_FAILED);
    assert(!slot && row.reads == reads);

    const sigmal_bytes views[] = {B(".machine.toBitsI8"), B(".machine.toBitsI16"),
                                  B(".machine.toBitsI32"), B(".machine.toBitsI64")};
    const uint8_t inputs[] = {SIGMAL_I8, SIGMAL_I16, SIGMAL_I32, SIGMAL_I64};
    const uint8_t results[] = {SIGMAL_U8, SIGMAL_U16, SIGMAL_U32, SIGMAL_U64};
    for (size_t i = 0; i < sizeof views / sizeof *views; ++i) {
        request.source = views[i];
        tags[0] = inputs[i];
        tags[1] = results[i];
        assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_OK);
        assert(slot);
        sigmal_artifact_release(slot);
        tags[0] = results[i];
        assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_REQUEST_FAILED);
        assert(!slot);
    }
    for (int wide = 0; wide <= 1; ++wide) {
        uint8_t narrow = wide ? SIGMAL_U16 : SIGMAL_U8;
        request.source = wide ? B(".machine.low16") : B(".machine.lowByte");
        tags[0] = SIGMAL_U32;
        tags[1] = narrow;
        assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_OK);
        assert(slot);
        sigmal_artifact_release(slot);
        tags[0] = narrow;
        assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_REQUEST_FAILED);
        assert(!slot);
        request.source = wide ? B(".machine.widen16") : B(".machine.widen");
        tags[1] = SIGMAL_U32;
        assert(sigmal_build_scalars_into(&request, NULL, signature, output) == SIGMAL_OK);
        assert(slot);
        sigmal_artifact_release(slot);
    }
}

static void test_c_records(int32_t operation) {
    sigmal_request request = {0};
    request.source = (sigmal_bytes){c_abi_bump_source, sizeof c_abi_bump_source};
    request.operation = operation;
    request.target = SIGMAL_X86_64;
    request.export_name = B("bump");
    request.arity = 2;
    sigmal_c_field fields[] = {
        {B("count"), SIGMAL_U64}, {B("value"), SIGMAL_FLOAT64}
    };
    sigmal_c_type types[] = {
        {SIGMAL_C_RECORD, 0, fields, 2},
        {SIGMAL_C_SCALAR, SIGMAL_FLOAT64, NULL, 0},
        {SIGMAL_C_RECORD, 0, fields, 2}
    };
    struct observed obs = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery output = {&artifact, NULL, report, &obs};

    assert(sigmal_build_c_records_into(&request, NULL, NULL, 3, output) == SIGMAL_REQUEST_FAILED);
    assert(!artifact);
    fields[1].key = fields[0].key;
    assert(sigmal_build_c_records_into(&request, NULL, types, 3, output) == SIGMAL_REQUEST_FAILED);
    assert(!artifact);
    fields[1].key = B("value");
    request.target = SIGMAL_X86_64_EXE;
    assert(sigmal_build_c_records_into(&request, NULL, types, 3, output) == SIGMAL_REQUEST_FAILED);
    request.target = SIGMAL_X86_64;
    assert(sigmal_build_c_records_into(&request, NULL, types, 3, output) == SIGMAL_OK);
    assert(artifact);
    size_t length;
    const uint8_t *bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        int named = 0;
        for (size_t i = 0; i + 4 <= length; ++i)
            if (!memcmp(bytes + i, "bump", 4)) named = 1;
        assert(named);
    }
#ifdef TEST_LLVM
    else {
        assert(length >= 4 && !memcmp(bytes, "\177ELF", 4));
        FILE *file = fopen("record.o", "wb");
        assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
    }
#endif
    sigmal_artifact_release(artifact);

    artifact = NULL;
    request.target = SIGMAL_WASM32;
    assert(sigmal_build_c_records_into(&request, NULL, types, 3, output) == SIGMAL_OK);
    bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        static const char signature[] =
            "define void @bump(ptr sret(%sigmal_result) align 8 %out, ptr byval(%sigmal_arg0) align 8 %arg0, double %flat2)";
        int found = 0;
        for (size_t i = 0; i + sizeof signature - 1 <= length; ++i)
            if (!memcmp(bytes + i, signature, sizeof signature - 1)) found = 1;
        assert(found);
    }
#ifdef TEST_LLVM
    else {
        assert(length >= 4 && !memcmp(bytes, "\0asm", 4));
        FILE *file = fopen("record-wasm.o", "wb");
        assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
    }
#endif
    sigmal_artifact_release(artifact);
    request.target = SIGMAL_X86_64;

    artifact = NULL;
    request.source = (sigmal_bytes){checked_byte_c_record_source,
                                    sizeof checked_byte_c_record_source};
    request.export_name = B("checked_byte");
    request.arity = 1;
    sigmal_c_field byte_fields[] = {
        {B("status"), SIGMAL_U64}, {B("value"), SIGMAL_U64}
    };
    sigmal_c_type byte_types[] = {
        {SIGMAL_C_SCALAR, SIGMAL_I64, NULL, 0},
        {SIGMAL_C_RECORD, 0, byte_fields, 2}
    };
    assert(sigmal_build_c_records_into(&request, NULL, byte_types, 2, output) == SIGMAL_OK);
    bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        static const char signature[] = "define { i64, i64 } @checked_byte(i64 %flat0)";
        int found = 0;
        for (size_t i = 0; i + sizeof signature - 1 <= length; ++i)
            if (!memcmp(bytes + i, signature, sizeof signature - 1)) found = 1;
        assert(found);
    }
#ifdef TEST_LLVM
    if (operation != SIGMAL_IR) {
        FILE *file = fopen("checked-byte.o", "wb");
        assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
    }
#endif
    sigmal_artifact_release(artifact);

    artifact = NULL;
    request.source = B("&{ U64; I64; } = .machine; "
                       "Pair = &@{} { left : U64; right : I64; }; "
                       "\\ (x : Pair) -> Pair = x");
    request.export_name = B("roundtrip_nominal");
    request.arity = 1;
    sigmal_c_field param_fields[] = {
        {B("right"), SIGMAL_I64}, {B("left"), SIGMAL_U64}
    };
    sigmal_c_field result_fields[] = {
        {B("right"), SIGMAL_I64}, {B("left"), SIGMAL_U64}
    };
    sigmal_c_type nominal_types[] = {
        {SIGMAL_C_RECORD, 0, param_fields, 2},
        {SIGMAL_C_RECORD, 0, result_fields, 2}
    };
    param_fields[0].scalar = SIGMAL_U64;
    assert(sigmal_build_c_records_into(&request, NULL, nominal_types, 2, output) == SIGMAL_REQUEST_FAILED);
    assert(!artifact);
    param_fields[0].scalar = SIGMAL_I64;
    result_fields[1].scalar = SIGMAL_I64;
    assert(sigmal_build_c_records_into(&request, NULL, nominal_types, 2, output) == SIGMAL_REQUEST_FAILED);
    assert(!artifact);
    result_fields[1].scalar = SIGMAL_U64;
    assert(sigmal_build_c_records_into(&request, NULL, nominal_types, 2, output) == SIGMAL_OK);
    assert(artifact);
    bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        static const char signature[] = "define { i64, i64 } @roundtrip_nominal";
        int found = 0;
        for (size_t i = 0; i + sizeof signature - 1 <= length; ++i)
            if (!memcmp(bytes + i, signature, sizeof signature - 1)) found = 1;
        assert(found);
    }
#ifdef TEST_LLVM
    else assert(length >= 4 && !memcmp(bytes, "\177ELF", 4));
#endif
    sigmal_artifact_release(artifact);

    artifact = NULL;
    request.source = B("\\ (n : .machine.I8) (_ : &{ value : .machine.U64; }) -> .machine.I8 = n");
    request.export_name = B("echo_signed");
    request.arity = 2;
    sigmal_c_field narrow_field[] = {{B("value"), SIGMAL_U64}};
    sigmal_c_type narrow_types[] = {
        {SIGMAL_C_SCALAR, SIGMAL_U8, NULL, 0},
        {SIGMAL_C_RECORD, 0, narrow_field, 1},
        {SIGMAL_C_SCALAR, SIGMAL_I8, NULL, 0}
    };
    assert(sigmal_build_c_records_into(&request, NULL, narrow_types, 3, output) == SIGMAL_REQUEST_FAILED);
    assert(!artifact);
    narrow_types[0].scalar = SIGMAL_I8;
    assert(sigmal_build_c_records_into(&request, NULL, narrow_types, 3, output) == SIGMAL_OK);
    assert(artifact);
    bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        static const char signature[] = "define signext i8 @echo_signed(i8 signext %flat0, i64 %flat1)";
        int found = 0;
        for (size_t i = 0; i + sizeof signature - 1 <= length; ++i)
            if (!memcmp(bytes + i, signature, sizeof signature - 1)) found = 1;
        assert(found);
    }
#ifdef TEST_LLVM
    else assert(length >= 4 && !memcmp(bytes, "\177ELF", 4));
#endif
    sigmal_artifact_release(artifact);
}

static void test_c_record_call(int32_t operation) {
    sigmal_request request = {0};
    request.source = (sigmal_bytes){c_record_argument_source, sizeof c_record_argument_source};
    request.operation = operation;
    request.target = SIGMAL_X86_64;
    request.export_name = B("runPair");
    request.arity = 1;
    const uint8_t entry[] = {SIGMAL_U64, SIGMAL_U64};
    sigmal_c_field members[] = {
        {B("left"), SIGMAL_U64}, {B("right"), SIGMAL_FLOAT64}
    };
    sigmal_c_type types[] = {
        {SIGMAL_C_RECORD, 0, members, 2},
        {SIGMAL_C_RECORD, 0, members, 2}
    };
    sigmal_typed_binding binding = {
        B("swapPair"), SIGMAL_RECORD_CALL, {0}, types, 2
    };
    struct observed obs = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery output = {&artifact, NULL, report, &obs};
    sigmal_bytes signature = {entry, sizeof entry};

    request.target = SIGMAL_WINDOWS_X86_64;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_REQUEST_FAILED);
    request.target = SIGMAL_X86_64;
    binding.signature = signature;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_REQUEST_FAILED);
    binding.signature = (sigmal_bytes){0};
    types[1].kind = SIGMAL_C_SCALAR;
    types[1].scalar = SIGMAL_U64;
    types[1].fields = NULL;
    types[1].field_count = 0;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_REQUEST_FAILED);
    types[1] = types[0];
    binding.kind = SIGMAL_CALL;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_REQUEST_FAILED);
    binding.kind = SIGMAL_RECORD_CALL;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_OK);
    assert(artifact);
    sigmal_artifact_release(artifact);

    artifact = NULL;
    request.target = SIGMAL_WASM32;
    assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_OK);
    size_t length;
    const uint8_t *bytes = sigmal_artifact_view(artifact, &length);
    assert(bytes && length);
    if (operation == SIGMAL_IR) {
        static const char declaration[] =
            "declare hidden void @swapPair(ptr sret({ i64, double }) align 8, ptr byval({ i64, double }) align 8)";
        int found = 0;
        for (size_t i = 0; i + sizeof declaration - 1 <= length; ++i)
            if (!memcmp(bytes + i, declaration, sizeof declaration - 1)) found = 1;
        assert(found);
    }
#ifdef TEST_LLVM
    else {
        assert(length >= 4 && !memcmp(bytes, "\0asm", 4));
        FILE *file = fopen("record-call-wasm.o", "wb");
        assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
    }
#endif
    sigmal_artifact_release(artifact);
    request.target = SIGMAL_X86_64;

    const char prefix[] = "&{ runPair = { ";
    const char suffix[] = " }; }";
    uint8_t wrapped[sizeof prefix - 1 + sizeof c_record_argument_source + sizeof suffix - 1];
    memcpy(wrapped, prefix, sizeof prefix - 1);
    memcpy(wrapped + sizeof prefix - 1, c_record_argument_source, sizeof c_record_argument_source);
    memcpy(wrapped + sizeof prefix - 1 + sizeof c_record_argument_source, suffix, sizeof suffix - 1);
    request.source = (sigmal_bytes){wrapped, sizeof wrapped};
    request.export_name = (sigmal_bytes){0};
    request.arity = 0;
    sigmal_bound_field_export field = {
        {B("runPair"), {entry, sizeof entry}}, &binding, 1
    };
    assert(sigmal_build_bound_exports_into(&request, NULL, &field, 1, output) == SIGMAL_OK);
    assert(artifact);
    sigmal_artifact_release(artifact);

#if defined(TEST_LLVM) && defined(__linux__) && defined(__x86_64__)
    if (operation == SIGMAL_OBJECT) {
        sigmal_bytes startup = {linux_entry, sizeof linux_entry};
        sigmal_bytes imported = {record_call_import, sizeof record_call_import};
        sigmal_object objects[] = {
            {B("startup"), &startup}, {B("import"), &imported}
        };
        sigmal_request exe = {0};
        exe.source = (sigmal_bytes){c_record_argument_source, sizeof c_record_argument_source};
        exe.operation = SIGMAL_LINK;
        exe.target = SIGMAL_X86_64_EXE;
        exe.export_name = B("addTwo");
        exe.arity = 1;
        exe.objects = objects;
        exe.object_count = 1;
        artifact = NULL;
        assert(sigmal_build_typed_into(&exe, NULL, signature, &binding, 1, output) == SIGMAL_REQUEST_FAILED);
        assert(!artifact);
        exe.object_count = 2;
        assert(sigmal_build_typed_into(&exe, NULL, signature, &binding, 1, output) == SIGMAL_OK);
        const uint8_t *image = sigmal_artifact_view(artifact, &length);
        assert(length >= 64 && !memcmp(image, "\177ELF\2\1", 6));
        FILE *file = fopen("record-call-exe", "wb");
        assert(file && fwrite(image, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
    }
#endif
}

static void test_word_pair(int32_t operation) {
    sigmal_request request = {0};
    request.source = (sigmal_bytes){c_word_pair_swap_source, sizeof c_word_pair_swap_source};
    request.operation = operation;
    request.export_name = B("swap");
    request.arity = 1;
    sigmal_c_field fields[] = {{B("code"), SIGMAL_U32}, {B("len"), SIGMAL_U32}};
    sigmal_c_type records[] = {
        {SIGMAL_C_RECORD, 0, fields, 2}, {SIGMAL_C_RECORD, 0, fields, 2}
    };
    const uint8_t signature_bytes[] = {SIGMAL_U32, SIGMAL_U32};
    sigmal_bytes signature = {signature_bytes, sizeof signature_bytes};
    sigmal_typed_binding binding = {
        B("echo"), SIGMAL_RECORD_CALL, {0}, records, 2
    };
    struct observed obs = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery output = {&artifact, NULL, report, &obs};
    for (int target = 0; target < 2; ++target) {
        request.target = target ? SIGMAL_WASM32 : SIGMAL_X86_64;
        assert(sigmal_build_c_records_into(&request, NULL, records, 2, output) == SIGMAL_OK);
        size_t length;
        const uint8_t *bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "word-pair-export-wasm.o" : "word-pair-export-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        request.source = (sigmal_bytes){c_word_pair_call_source, sizeof c_word_pair_call_source};
        request.export_name = B("run");
        assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_OK);
        bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "word-pair-import-wasm.o" : "word-pair-import-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        request.source = (sigmal_bytes){c_word_pair_mixed_source, sizeof c_word_pair_mixed_source};
        request.export_name = B("mixed");
        fields[1].scalar = SIGMAL_I32;
        assert(sigmal_build_c_records_into(&request, NULL, records, 2, output) == SIGMAL_OK);
        bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "word-pair-mixed-wasm.o" : "word-pair-mixed-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        fields[1].scalar = SIGMAL_U32;
        request.source = (sigmal_bytes){c_word_pair_swap_source, sizeof c_word_pair_swap_source};
        request.export_name = B("swap");
    }
}

static void test_one_float_record(int32_t operation) {
    sigmal_request request = {0};
    request.source = (sigmal_bytes){c_one_float_after_words_source, sizeof c_one_float_after_words_source};
    request.operation = operation;
    request.export_name = B("six_then_float");
    request.arity = 7;
    sigmal_c_field field = {B("value"), SIGMAL_FLOAT32};
    sigmal_c_type types[] = {
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_SCALAR, SIGMAL_U64, NULL, 0},
        {SIGMAL_C_RECORD, 0, &field, 1},
        {SIGMAL_C_SCALAR, SIGMAL_U32, NULL, 0}
    };
    sigmal_c_type record_types[] = {
        {SIGMAL_C_RECORD, 0, &field, 1},
        {SIGMAL_C_RECORD, 0, &field, 1}
    };
    sigmal_c_type stack_types[11] = {0};
    for (size_t i = 0; i < 8; ++i)
        stack_types[i] = (sigmal_c_type){SIGMAL_C_SCALAR, SIGMAL_FLOAT32, NULL, 0};
    stack_types[8] = types[6];
    stack_types[9] = types[7];
    stack_types[10] = types[7];
    sigmal_typed_binding binding = {B("bounce"), SIGMAL_RECORD_CALL, {0}, record_types, 2};
    const uint8_t scalar_tags[] = {SIGMAL_FLOAT32, SIGMAL_FLOAT32};
    sigmal_bytes signature = {scalar_tags, sizeof scalar_tags};
    struct observed obs = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery output = {&artifact, NULL, report, &obs};
    for (int target = 0; target < 2; ++target) {
        request.target = target ? SIGMAL_WASM32 : SIGMAL_X86_64;
        assert(sigmal_build_c_records_into(&request, NULL, types, 8, output) == SIGMAL_OK);
        size_t length;
        const uint8_t *bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "one-float-export-wasm.o" : "one-float-export-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        request.source = (sigmal_bytes){c_one_float_stack_source, sizeof c_one_float_stack_source};
        request.export_name = B("eight_then_float");
        request.arity = 10;
        assert(sigmal_build_c_records_into(&request, NULL, stack_types, 11, output) == SIGMAL_OK);
        bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "one-float-stack-wasm.o" : "one-float-stack-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        request.source = (sigmal_bytes){c_one_float_call_source, sizeof c_one_float_call_source};
        request.export_name = B("runFloat");
        request.arity = 1;
        assert(sigmal_build_typed_into(&request, NULL, signature, &binding, 1, output) == SIGMAL_OK);
        bytes = sigmal_artifact_view(artifact, &length);
        assert(bytes && length);
#ifdef TEST_LLVM
        if (operation == SIGMAL_OBJECT) {
            const char *path = target ? "one-float-import-wasm.o" : "one-float-import-x86.o";
            FILE *file = fopen(path, "wb");
            assert(file && fwrite(bytes, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
        request.source = (sigmal_bytes){c_one_float_after_words_source, sizeof c_one_float_after_words_source};
        request.export_name = B("six_then_float");
        request.arity = 7;
    }
}

#ifdef TEST_LLVM
static sigmal_status read_object(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    struct row *row = ctx;
    assert(key.len == row->key.len && !memcmp(key.ptr, row->key.ptr, key.len));
    row->reads++;
    /* Deliberately ignore refusal. A provider cannot turn it into success. */
    (void)offer(sink, row->source);
    return row->status;
}

static void test_startup(int32_t target) {
    sigmal_request req = {0};
    req.source = (sigmal_bytes){greeting_source, sizeof greeting_source};
    req.export_name = B("run");
    req.operation = SIGMAL_LINK;
    req.target = target;
    sigmal_binding writer = {B("emitByte"), SIGMAL_CALL_U32, 1};
    sigmal_link_options opts = {0};
    opts.bindings = &writer;
    opts.binding_count = 1;
    opts.output_bytes = SIZE_MAX;
    struct row unused = {0};
    opts.ctx = &unused;
    opts.read_object = read_object;

    sigmal_artifact *image = NULL;
    struct observed obs = {0};
    sigmal_delivery output = {&image, NULL, report, &obs};
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_OK);
    assert(image && !unused.reads && !obs.errors);
    obs.expected.ptr = sigmal_artifact_view(image, &obs.expected.len);
    assert(obs.expected.len >= 64 && !memcmp(obs.expected.ptr, "\177ELF\2\1", 6));
    assert(obs.expected.ptr[16] == 2 && obs.expected.ptr[17] == 0);
    output.out = NULL;
    output.accept = accept_artifact;
    opts.output_bytes = obs.expected.len;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_OK);
    opts.output_bytes--;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);

    /* Check the ABI before attempting to resolve the source. */
    opts.output_bytes = SIZE_MAX;
    req.source = B(".missing");
    writer.kind = SIGMAL_CALLBACK_U32;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);
    writer.kind = SIGMAL_CALL_U32;
    writer.arity = 0;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);
    writer.arity = 1;
    sigmal_object extra = {B("unused"), NULL};
    req.object_count = 1;
    req.objects = &extra;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);
    assert(!unused.reads && obs.offers == 1 && obs.errors == 4);
    sigmal_artifact_release(image);

    result r = {0};
    assert(sigmal_compile(B(".machine.wrapAdd 40 2"), NULL, 0, SIGMAL_LINK,
                          B("run"), 0, target, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.output_len >= 64);
    assert(sigmal_compile(B(".missing"), NULL, 0, SIGMAL_OBJECT,
                          B("run"), 0, target, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.called == 2 && !r.output_len);
}

static void test_executable(void) {
    sigmal_request req = {0};
    req.source = B(".machine.wrapAdd 2");
    req.export_name = B("addTwo");
    req.arity = 1;
    req.operation = SIGMAL_OBJECT;
    req.target = SIGMAL_X86_64;
    struct observed obs = {0};
    sigmal_artifact *code = NULL, *image = NULL;
    sigmal_delivery output = {&code, NULL, report, &obs};
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    sigmal_bytes compiled;
    compiled.ptr = sigmal_artifact_view(code, &compiled.len);

    sigmal_bytes interp = {interpreter_request, sizeof interpreter_request};
    sigmal_object objects[] = {
        {B("code"), &compiled}, {B("startup"), NULL}, {B("interp"), &interp}
    };
    struct row row = {0, objects[1].key, {linux_entry, sizeof linux_entry}, 0, SIGMAL_OK, 0};
    sigmal_link_options opts = {0};
    opts.read_object = read_object;
    opts.ctx = &row;
    opts.provider_bytes = row.source.len;
    opts.output_bytes = SIZE_MAX;
    req.operation = SIGMAL_LINK;
    req.target = SIGMAL_X86_64_EXE;
    req.objects = &objects[1];
    req.object_count = 1;
    output.out = &image;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_OK);
    assert(row.reads == 1 && image && obs.errors == 0);
    obs.expected.ptr = sigmal_artifact_view(image, &obs.expected.len);
    assert(obs.expected.len >= 64 && !memcmp(obs.expected.ptr, "\177ELF\2\1", 6));
    assert(obs.expected.ptr[16] == 2 && obs.expected.ptr[17] == 0);

    req.source = (sigmal_bytes){0};
    req.arity = 0;
    req.operation = SIGMAL_LINK_OBJECTS;
    req.objects = objects;
    req.object_count = 2;
    output.out = NULL;
    output.accept = accept_artifact;
    opts.output_bytes = obs.expected.len;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_OK);
    assert(row.reads == 2 && obs.offers == 1);
    opts.output_bytes--;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);
    assert(row.reads == 3 && obs.offers == 1 && obs.errors == 1);

    /* A rejected ELF after LLD commits must not reach the receiver. */
    opts.output_bytes = SIZE_MAX;
    req.object_count = 3;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_REQUEST_FAILED);
    assert(row.reads == 4 && obs.offers == 1 && obs.errors == 2);
    req.object_count = 2;
    assert(sigmal_link_into(&req, NULL, opts, output) == SIGMAL_OK);
    assert(row.reads == 5 && obs.offers == 2 && obs.errors == 2);
    sigmal_artifact_release(image);
    sigmal_artifact_release(code);
}

#ifdef TEST_COFF
static void test_windows_executable(void) {
    sigmal_bytes entry = {windows_entry, sizeof windows_entry};
    sigmal_bytes imports = {windows_import, sizeof windows_import};
    sigmal_object objects[] = {{B("entry"), &entry}, {B("kernel32"), &imports}};
    sigmal_request req = {0};
    req.source = B(".machine.wrapAdd 40 2");
    req.export_name = B("answer");
    req.operation = SIGMAL_LINK;
    req.target = SIGMAL_WINDOWS_X86_64_EXE;
    req.objects = objects;
    req.object_count = 2;
    sigmal_artifact *image = NULL;
    struct observed obs = {0};
    sigmal_delivery output = {&image, NULL, report, &obs};
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    size_t size;
    const uint8_t *bytes = sigmal_artifact_view(image, &size);
    assert(size > 256 && !memcmp(bytes, "MZ", 2));
    size_t pe = (size_t)bytes[60] | (size_t)bytes[61] << 8 |
                (size_t)bytes[62] << 16 | (size_t)bytes[63] << 24;
    assert(pe + 24 + 128 < size && !memcmp(bytes + pe, "PE\0\0", 4));
    assert(bytes[pe + 24 + 16] || bytes[pe + 24 + 17]);
    assert(bytes[pe + 24 + 68] == 3 && bytes[pe + 24 + 69] == 0);
    assert(obs.errors == 0);
    sigmal_artifact_release(image);
}
#endif

static void test_streamed_link(int32_t target) {
    sigmal_request req = {0};
    req.target = target;
    req.operation = SIGMAL_OBJECT;
    req.source = B("x : .machine.U32 = 42; x");
    req.export_name = B("other");
    sigmal_artifact *object = NULL;
    struct observed obs = {0};
    sigmal_delivery output = {&object, NULL, report, &obs};
    assert(sigmal_build_into(&req, NULL, NULL, 0, output) == SIGMAL_OK);
    sigmal_bytes bytes;
    bytes.ptr = sigmal_artifact_view(object, &bytes.len);

    struct row unit = {SIGMAL_LOOKUP_TEXT, B("code"),
        B("&{ U32; } = .machine; \\ (R : $ { 0 }) (done : U32 -> R) "
          "(ops : &{ other : (U32 -> R) -> R; }) -> R = ops.other done"), 0, 0, 0};
    sigmal_resolver resolver = {B("root"), lookup, &unit};
    sigmal_object input = {B("@key\0v1"), NULL};
    struct row row = {0, input.key, bytes, 0, SIGMAL_OK, 0};
    sigmal_binding binding = {B("other"), SIGMAL_CALL_U32, 0};
    sigmal_link_options opts = {0};
    opts.read_object = read_object;
    opts.ctx = &row;
    opts.provider_bytes = bytes.len;
    opts.output_bytes = SIZE_MAX;
    opts.bindings = &binding;
    opts.binding_count = 1;
    req.operation = SIGMAL_LINK;
    req.source = B(".code");
    req.export_name = B("answer");
    req.objects = &input;
    req.object_count = 1;
    sigmal_artifact *image = NULL;
    output.out = &image;
    opts.signature = B("\0");
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_REQUEST_FAILED);
    assert(!unit.reads && !row.reads && !image);
    opts.signature = (sigmal_bytes){0};
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_OK);
    assert(unit.reads == 1 && row.reads == 1 && image);
    obs.expected.ptr = sigmal_artifact_view(image, &obs.expected.len);
    output.out = NULL;
    output.accept = accept_artifact;
    opts.output_bytes = obs.expected.len;
    opts.provider_bytes--;
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_REQUEST_FAILED);
    opts.provider_bytes++;
    row.status = SIGMAL_INPUT_MISSING;
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_PROVIDER_FAILED);
    row.status = SIGMAL_OK;
    row.source = (sigmal_bytes){NULL, 3};
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_PROVIDER_FAILED);
    row.source = bytes;
    assert(!obs.offers && obs.errors == 4 && row.reads == 4);
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_OK);
    assert(obs.offers == 1 && obs.errors == 4 && row.reads == 5);
    input.contents = &bytes;
    opts.provider_bytes = 0;
    assert(sigmal_link_into(&req, &resolver, opts, output) == SIGMAL_OK);
    assert(obs.offers == 2 && row.reads == 5);
    sigmal_artifact_release(image);
    sigmal_artifact_release(object);
}
#endif

struct nat_observation { sigmal_bytes expected; int calls, status; };

static void receive_nat(void *ctx, int32_t status, sigmal_bytes output,
                        sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct nat_observation *obs = ctx;
    obs->calls++;
    obs->status = status;
    if (status == SIGMAL_OK) {
        assert(!unit.len && !start && !end);
        assert(!message.len && output.len == obs->expected.len);
        assert((output.ptr == NULL) == (output.len == 0));
        if (output.len) assert(!memcmp(output.ptr, obs->expected.ptr, output.len));
    } else {
        assert(status == SIGMAL_REJECTED && message.len && !output.len);
    }
}

static void test_nat_bytes(void) {
    static const uint8_t wide[17] = {[16] = 1};
    struct nat_observation obs = {{wide, sizeof wide}, 0, 0};
    sigmal_bytes empty = {0};
    assert(sigmal_compile(B("340282366920938463463374607431768211456"), NULL, 0,
                          SIGMAL_NAT_BYTES, B("ignored"), 99, -1, receive_nat, &obs) == SIGMAL_OK);
    assert(obs.calls == 1 && obs.status == SIGMAL_OK);
    obs.expected = empty;
    assert(sigmal_compile(B("0"), NULL, 0, SIGMAL_NAT_BYTES, empty, 0, -1,
                          receive_nat, &obs) == SIGMAL_OK);
    assert(obs.calls == 2 && obs.status == SIGMAL_OK);
    const uint8_t two_bytes[] = {0, 1};
    const uint8_t one_byte[] = {255};
    obs.expected = (sigmal_bytes){two_bytes, sizeof two_bytes};
    assert(sigmal_compile(B("256"), NULL, 0, SIGMAL_NAT_BYTES, empty, 0, -1,
                          receive_nat, &obs) == SIGMAL_OK);
    obs.expected = (sigmal_bytes){one_byte, sizeof one_byte};
    assert(sigmal_compile(B("255"), NULL, 0, SIGMAL_NAT_BYTES, empty, 0, -1,
                          receive_nat, &obs) == SIGMAL_OK);
    assert(sigmal_compile(B("x : .machine.U32 = 42; x"), NULL, 0, SIGMAL_NAT_BYTES,
                          empty, 0, -1, receive_nat, &obs) == SIGMAL_REJECTED);
    assert(obs.calls == 5 && obs.status == SIGMAL_REJECTED);
    assert(sigmal_compile(B("x ="), NULL, 0, SIGMAL_NAT_BYTES,
                          empty, 0, -1, receive_nat, &obs) == SIGMAL_REJECTED);
    assert(obs.calls == 6 && obs.status == SIGMAL_REJECTED);

    sigmal_request req = {0};
    req.source = B("Nat = .std.core.Nat; Nat.S 340282366920938463463374607431768211455");
    req.operation = SIGMAL_NAT_BYTES;
    sigmal_artifact *owned = NULL;
    struct observed report_state = {0};
    sigmal_delivery delivery = {&owned, NULL, report, &report_state};
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    size_t len = 0;
    const uint8_t *bytes = sigmal_artifact_view(owned, &len);
    assert(len == sizeof wide && !memcmp(bytes, wide, len));
    sigmal_artifact_release(owned);
    req.source = B("0");
    owned = NULL;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    bytes = sigmal_artifact_view(owned, &len);
    assert(!bytes && !len && !report_state.errors);
    sigmal_artifact_release(owned);
    req.source = B("x : .machine.U32 = 42; x");
    owned = NULL;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REJECTED);
    assert(!owned && report_state.errors == 1 && report_state.status == SIGMAL_REJECTED);
}

static void test_nat_export(void) {
    const int ir_targets[] = {SIGMAL_WASM32, SIGMAL_X86_64, SIGMAL_WINDOWS_X86_64};
    sigmal_request req = {0};
    req.source = B("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = Nat.S n");
    req.operation = SIGMAL_NAT_IR;
    req.export_name = B("runtimePlus1");
    req.arity = 1;
    struct observed errors = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, report, &errors};
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        int target = ir_targets[i];
        req.target = target;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        const char *width = target == SIGMAL_WASM32 ? "i32 %input_len" : "i64 %input_len";
        size_t n = strlen(width), found = 0;
        for (size_t i = 0; i + n <= length; ++i)
            if (!memcmp(ir + i, width, n)) found = 1;
        assert(found && !errors.errors);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }

    req.source = B("Nat = .std.core.Nat; \\ (a : Nat) (b : Nat) -> Nat = a");
    req.arity = 2;
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        int target = ir_targets[i];
        req.target = target;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t two_length;
        const uint8_t *two_ir = sigmal_artifact_view(artifact, &two_length);
        const char *second = target == SIGMAL_WASM32 ? "i32 %b_len" : "i64 %b_len";
        size_t second_length = strlen(second), second_found = 0;
        for (size_t i = 0; i + second_length <= two_length; ++i)
            if (!memcmp(two_ir + i, second, second_length)) second_found = 1;
        assert(second_found && !errors.errors);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }

    req.source = B("missing");
    req.target = SIGMAL_WASM32;
    sigmal_binding binding = {B("read"), SIGMAL_CALL_U32, 0};
    for (int operation = SIGMAL_NAT_IR; operation <= SIGMAL_NAT_OBJECT; ++operation) {
        req.operation = operation;
        for (size_t arity = 0; arity <= 3; arity += 3) {
            req.arity = arity;
            assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
            assert(!artifact);
        }
        req.arity = 1;
        for (int target = SIGMAL_X86_64_EXE; target <= SIGMAL_WINDOWS_X86_64_EXE; ++target) {
            if (target == SIGMAL_WINDOWS_X86_64) continue;
            req.target = target;
            assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
        }
        req.target = 99;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
        req.target = SIGMAL_WASM32;
        req.import_u32 = B("read");
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = (sigmal_bytes){0};
        req.object_count = 1;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
        req.object_count = 0;
        assert(sigmal_build_into(&req, NULL, &binding, 1, delivery) == SIGMAL_REQUEST_FAILED);
    }

    req.operation = SIGMAL_NAT_IR;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REJECTED);
    req.source = B("\\ (x : .machine.U32) -> .machine.U32 = x");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#ifndef TEST_LLVM
    req.operation = SIGMAL_NAT_OBJECT;
    req.source = B("missing");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#else
    req.source = B("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = Nat.S n");
    req.operation = SIGMAL_NAT_OBJECT;
#ifndef TEST_COFF
    req.target = SIGMAL_WINDOWS_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
    const int object_targets[] = {SIGMAL_WASM32, SIGMAL_X86_64,
#ifdef TEST_COFF
                                  SIGMAL_WINDOWS_X86_64,
#endif
    };
    for (size_t i = 0; i < sizeof object_targets / sizeof object_targets[0]; ++i) {
        int target = object_targets[i];
        req.target = target;
        req.source = B("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = Nat.S n");
        req.arity = 1;
        req.export_name = B("runtimePlus1");
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        assert(!memcmp(object, target == SIGMAL_WASM32 ? "\0asm" :
                       target == SIGMAL_X86_64 ? "\177ELF" : "\x64\x86",
                       target == SIGMAL_WINDOWS_X86_64 ? 2 : 4));
        const char *path = target == SIGMAL_WASM32 ? "runtime-nat-c-api-wasm.o" :
                           target == SIGMAL_X86_64 ? "runtime-nat-c-api-x86.o" :
                           "runtime-nat-c-api-coff.o";
        FILE *file = fopen(path, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = B("Nat = .std.core.Nat; \\ (a : Nat) (b : Nat) -> Nat = a");
        req.arity = 2;
        req.export_name = B("runtimeLeft");
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        assert(!memcmp(object, target == SIGMAL_WASM32 ? "\0asm" :
                       target == SIGMAL_X86_64 ? "\177ELF" : "\x64\x86",
                       target == SIGMAL_WINDOWS_X86_64 ? 2 : 4));
        path = target == SIGMAL_WASM32 ? "runtime-nat2-c-api-wasm.o" :
               target == SIGMAL_X86_64 ? "runtime-nat2-c-api-x86.o" :
               "runtime-nat2-c-api-coff.o";
        file = fopen(path, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
#endif
}

static void test_list_export(void) {
    const int ir_targets[] = {SIGMAL_WASM32, SIGMAL_X86_64, SIGMAL_WINDOWS_X86_64};
    sigmal_request req = {0};
    req.source = B("&{ List; } = .std.core; &{ U8; } = .machine; "
                   "copy = \\ (xs : List U8) -> List U8 = ^ xs { "
                   "Nil => List.Nil U8; "
                   "Cons b tail => List.Cons U8 b (copy tail); }; copy");
    sigmal_bytes copy_source = req.source;
    req.operation = SIGMAL_LIST_IR;
    req.export_name = B("copy");
    struct observed errors = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, report, &errors};
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        int target = ir_targets[i];
        req.target = target;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 50 && !memcmp(ir, "define i32 @copy", strlen("define i32 @copy")));
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.arity = 1;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = B("&{ List; } = .std.core; &{ U8; U32; } = .machine; "
                   "\\ (xs : List U8) (_key : U32) (_mark : U32) -> List U8 = xs");
    req.arity = 2;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    const char *word_signature =
        "define i32 @copy(ptr %input, i64 %input_len, i32 %arg0, i32 %arg1, ptr %output";
    size_t word_ir_len;
    const uint8_t *word_ir = sigmal_artifact_view(artifact, &word_ir_len);
    assert(word_ir_len >= strlen(word_signature) &&
           !memcmp(word_ir, word_signature, strlen(word_signature)));
    sigmal_artifact_release(artifact);
    artifact = NULL;
    req.source = B("missing");
    req.arity = 60;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = copy_source;
    req.arity = 0;
    req.target = SIGMAL_WASM32;
    req.operation = SIGMAL_LIST_OBJECT;
#ifdef TEST_LLVM
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    size_t length;
    const uint8_t *object = sigmal_artifact_view(artifact, &length);
    assert(length >= 4 && !memcmp(object, "\0asm", 4));
    sigmal_artifact_release(artifact);
    artifact = NULL;
#ifdef TEST_COFF
    req.target = SIGMAL_WINDOWS_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    object = sigmal_artifact_view(artifact, &length);
    assert(length >= 2 && !memcmp(object, "\x64\x86", 2));
    FILE *file = fopen("list-copy-c-api-coff.o", "wb");
    assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
    sigmal_artifact_release(artifact);
#else
    req.target = SIGMAL_WINDOWS_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
#else
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
}

static void test_int_program_export(void) {
    sigmal_request req = {0};
    req.source = (sigmal_bytes){int_negate_source, sizeof int_negate_source};
    req.operation = SIGMAL_INT_PROGRAM_IR;
    req.export_name = B("negate");
    req.arity = 1;
    struct observed errors = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, report, &errors};
    const int targets[] = {SIGMAL_WASM32, SIGMAL_X86_64,
                           SIGMAL_WINDOWS_X86_64};
    for (size_t i = 0; i < sizeof targets / sizeof targets[0]; ++i) {
        req.target = targets[i];
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 100 && !memcmp(ir, "define i32 @negate", 18));
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){int_second_source, sizeof int_second_source};
    req.export_name = B("secondInt");
    req.arity = 2;
    for (size_t i = 0; i < sizeof targets / sizeof targets[0]; ++i) {
        req.target = targets[i];
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 100 && !memcmp(ir, "define i32 @secondInt", 21));
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){int_negate_source, sizeof int_negate_source};
    req.export_name = B("negate");
    req.arity = 1;
    req.target = SIGMAL_WASM32;
    req.arity = 0;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.arity = 1;
    req.import_u32 = B("read");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.import_u32 = (sigmal_bytes){0};
    sigmal_binding binding = {B("read"), SIGMAL_CALL_U32, 0};
    assert(sigmal_build_into(&req, NULL, &binding, 1, delivery) == SIGMAL_REQUEST_FAILED);
    req.target = SIGMAL_X86_64_EXE;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.operation = SIGMAL_INT_PROGRAM_OBJECT;
#ifdef TEST_LLVM
    const int object_targets[] = {SIGMAL_X86_64,
#ifdef TEST_COFF
                                  SIGMAL_WINDOWS_X86_64,
#endif
    };
    for (size_t i = 0; i < sizeof object_targets / sizeof object_targets[0]; ++i) {
        req.target = object_targets[i];
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4 && !memcmp(object,
                                      req.target == SIGMAL_X86_64 ? "\177ELF" : "\x64\x86",
                                      req.target == SIGMAL_X86_64 ? 4 : 2));
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){int_second_source, sizeof int_second_source};
        req.export_name = B("secondInt");
        req.arity = 2;
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4 && !memcmp(object,
                                      req.target == SIGMAL_X86_64 ? "\177ELF" : "\x64\x86",
                                      req.target == SIGMAL_X86_64 ? 4 : 2));
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){int_negate_source, sizeof int_negate_source};
        req.export_name = B("negate");
        req.arity = 1;
    }
#else
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
}

static void test_program_export(void) {
    sigmal_request req = {0};
    req.source = (sigmal_bytes){program_reverse_source, sizeof program_reverse_source};
    req.operation = SIGMAL_PROGRAM_IR;
    req.export_name = B("reverseBytes");
    struct observed errors = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, report, &errors};
    const int targets[] = {SIGMAL_WASM32, SIGMAL_X86_64, SIGMAL_WINDOWS_X86_64};
    for (size_t i = 0; i < sizeof targets / sizeof targets[0]; ++i) {
        req.target = targets[i];
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 100 && !memcmp(ir, "define i32 @reverseBytes", 24));
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){program_word_source, sizeof program_word_source};
    req.export_name = B("addKey");
    req.arity = 1;
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    req.arity = 58;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.export_name = B("reverseBytes");
    req.source = (sigmal_bytes){program_reverse_source, sizeof program_reverse_source};
    req.arity = 1;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = B("missing");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REJECTED);
    req.arity = 0;
    req.import_u32 = B("read");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.import_u32 = (sigmal_bytes){0};
    req.object_count = 1;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.object_count = 0;
    sigmal_binding binding = {B("read"), SIGMAL_CALL_U32, 0};
    assert(sigmal_build_into(&req, NULL, &binding, 1, delivery) == SIGMAL_REQUEST_FAILED);
    req.target = SIGMAL_X86_64_EXE;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.target = SIGMAL_WASM32;
    req.source = B("\\ (n : .std.core.Nat) -> .std.core.Nat = n");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = (sigmal_bytes){program_reverse_source, sizeof program_reverse_source};
    req.operation = SIGMAL_PROGRAM_OBJECT;
    req.source = B("missing");
#ifdef TEST_LLVM
    req.source = (sigmal_bytes){program_reverse_source, sizeof program_reverse_source};
    const int object_targets[] = {SIGMAL_WASM32, SIGMAL_X86_64};
    const char *object_paths[] = {"reverse-program-c-api-wasm.o",
                                  "reverse-program-c-api-x86.o"};
    for (size_t i = 0; i < 2; ++i) {
        req.target = object_targets[i];
        assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4 && !memcmp(object, i == 0 ? "\0asm" : "\177ELF", 4));
        FILE *file = fopen(object_paths[i], "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
#ifdef TEST_COFF
    req.target = SIGMAL_WINDOWS_X86_64;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    sigmal_artifact_release(artifact);
#else
    req.target = SIGMAL_WINDOWS_X86_64;
    req.source = B("missing");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
#else
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
#endif
    req.operation = SIGMAL_RETAINED_PROGRAM_IR;
    req.source = (sigmal_bytes){retained_source, sizeof retained_source};
    req.export_name = B("retained");
    req.target = SIGMAL_WASM32;
    req.arity = 0;
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_OK);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    req.arity = 1;
    req.source = B("missing");
    assert(sigmal_build_into(&req, NULL, NULL, 0, delivery) == SIGMAL_REQUEST_FAILED);
}

static void test_variant_export(void) {
    const uint8_t lit[] = {SIGMAL_U32};
    const uint8_t sub[] = {SIGMAL_VARIANT_CHILD, SIGMAL_VARIANT_CHILD};
    const uint8_t pick[] = {SIGMAL_BOOL, SIGMAL_VARIANT_CHILD, SIGMAL_U32, SIGMAL_VARIANT_CHILD};
    sigmal_variant_case expr_cases[] = {
        {B("Lit"), {(const uint8_t *)lit, sizeof lit}},
        {B("Sub"), {(const uint8_t *)sub, sizeof sub}},
        {B("Pick"), {(const uint8_t *)pick, sizeof pick}},
    };
    const uint8_t nat_child[] = {SIGMAL_VARIANT_CHILD};
    sigmal_variant_case nat_cases[] = {
        {B("Zero"), {0}},
        {B("S"), {(const uint8_t *)nat_child, sizeof nat_child}},
    };
    const uint8_t lit_choice[] = {SIGMAL_BOOL, SIGMAL_U32};
    sigmal_variant_case choice_cases[] = {
        {B("Lit"), {(const uint8_t *)lit_choice, sizeof lit_choice}},
        {B("A"), {(const uint8_t *)lit, sizeof lit}},
        {B("B"), {(const uint8_t *)nat_child, sizeof nat_child}},
    };
    sigmal_variant_case tree_cases[] = {
        {B("Leaf"), {(const uint8_t *)lit, sizeof lit}},
        {B("Wrap"), {(const uint8_t *)nat_child, sizeof nat_child}},
        {B("Pair"), {(const uint8_t *)sub, sizeof sub}},
    };
    const uint8_t selected_fields[] = {SIGMAL_BOOL, SIGMAL_VARIANT_CHILD, SIGMAL_VARIANT_CHILD};
    sigmal_variant_case selected_cases[] = {
        {B("Leaf"), {(const uint8_t *)lit, sizeof lit}},
        {B("Pick"), {(const uint8_t *)selected_fields, sizeof selected_fields}},
    };
    sigmal_variant_case selected_result_cases[] = {
        {B("Leaf"), {(const uint8_t *)lit, sizeof lit}},
        {B("Wrap"), {(const uint8_t *)nat_child, sizeof nat_child}},
        {B("Choose"), {(const uint8_t *)selected_fields, sizeof selected_fields}},
    };
    const uint8_t item_fields[] = {SIGMAL_U32, SIGMAL_VARIANT_CHILD};
    sigmal_variant_case cross_input[] = {
        {B("Leaf"), {(const uint8_t *)lit, sizeof lit}},
        {B("Wrap"), {(const uint8_t *)nat_child, sizeof nat_child}},
    };
    sigmal_variant_case cross_output[] = {
        {B("Item"), {(const uint8_t *)item_fields, sizeof item_fields}},
        {B("Nil"), {0}},
        {B("Spare"), {0}},
    };
    const uint8_t bool_field[] = {SIGMAL_BOOL};
    sigmal_variant_case bool_input[] = {
        {B("Leaf"), {(const uint8_t *)lit, sizeof lit}},
        {B("Flag"), {(const uint8_t *)bool_field, sizeof bool_field}},
        {B("Wrap"), {(const uint8_t *)nat_child, sizeof nat_child}},
    };
    sigmal_variant_case bool_output[] = {{B("True"), {0}}, {B("False"), {0}}};
    const uint8_t wide_field[] = {SIGMAL_U64};
    const uint8_t two_children[] = {SIGMAL_VARIANT_CHILD, SIGMAL_VARIANT_CHILD};
    sigmal_variant_case wide_cases[] = {
        {B("Leaf"), {(const uint8_t *)wide_field, sizeof wide_field}},
        {B("Pair"), {(const uint8_t *)two_children, sizeof two_children}},
    };
#ifdef TEST_LLVM
    sigmal_variant_case tree_permuted[] = {tree_cases[2], tree_cases[0], tree_cases[1]};
    const uint8_t green[] = {SIGMAL_U8};
    const uint8_t blue[] = {SIGMAL_U32, SIGMAL_BOOL};
    const uint8_t float_field[] = {SIGMAL_FLOAT32};
    sigmal_variant_case score_cases[] = {
        {B("Red"), {0}},
        {B("Green"), {(const uint8_t *)green, sizeof green}},
        {B("Blue"), {(const uint8_t *)blue, sizeof blue}},
        {B("Float"), {(const uint8_t *)float_field, sizeof float_field}},
    };
#endif
    sigmal_request req = {0};
    req.source = (sigmal_bytes){variant_expr_source, sizeof variant_expr_source};
    req.operation = SIGMAL_IR;
    req.export_name = B("evalExpr");
    struct observed errors = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, report, &errors};
    const int ir_targets[] = {SIGMAL_WASM32, SIGMAL_X86_64, SIGMAL_WINDOWS_X86_64};
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 50 && !memcmp(ir, "define i32 @evalExpr", strlen("define i32 @evalExpr")));
        const char *width = req.target == SIGMAL_WASM32 ? "i32 %word_count" : "i64 %word_count";
        int found_width = 0;
        for (size_t j = 0; j + strlen(width) <= length; ++j)
            if (!memcmp(ir + j, width, strlen(width))) found_width = 1;
        assert(found_width);
#ifdef TEST_LLVM
        if (req.target == SIGMAL_X86_64) {
            FILE *file = fopen("variant-expr-c-api-x86.ll", "wb");
            assert(file && fwrite(ir, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_OK);
    sigmal_artifact *typed = NULL;
    sigmal_delivery typed_delivery = {&typed, NULL, report, &errors};
    assert(sigmal_build_variant_scalars_into(&req, NULL, expr_cases, 3, SIGMAL_U32, typed_delivery) == SIGMAL_OK);
    size_t old_len, typed_len;
    const uint8_t *old_ir = sigmal_artifact_view(artifact, &old_len);
    const uint8_t *typed_ir = sigmal_artifact_view(typed, &typed_len);
    assert(old_len == typed_len && !memcmp(old_ir, typed_ir, old_len));
    sigmal_artifact_release(artifact);
    sigmal_artifact_release(typed);
    artifact = NULL;
    const uint8_t search_leaf[] = {SIGMAL_U32};
    const uint8_t search_fork[] = {SIGMAL_VARIANT_CHILD, SIGMAL_U32, SIGMAL_VARIANT_CHILD};
    sigmal_variant_case search_cases[] = {
        {B("Leaf"), {(const uint8_t *)search_leaf, sizeof search_leaf}},
        {B("Fork"), {(const uint8_t *)search_fork, sizeof search_fork}},
    };
    req.source = (sigmal_bytes){variant_runtime_key_source, sizeof variant_runtime_key_source};
    req.export_name = B("searchTree");
    req.arity = 1;
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_scalars_into(&req, NULL, search_cases, 2, SIGMAL_BOOL, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        const char *key_arg = "i32 %arg0, ptr %scratch";
        int found_key_arg = 0;
        for (size_t j = 0; j + strlen(key_arg) <= length; ++j)
            if (!memcmp(ir + j, key_arg, strlen(key_arg))) found_key_arg = 1;
        assert(length > 50 && found_key_arg);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.arity = 0;
    assert(sigmal_build_variant_scalars_into(&req, NULL, search_cases, 2, SIGMAL_BOOL, delivery) == SIGMAL_REQUEST_FAILED);
    req.arity = 2;
    assert(sigmal_build_variant_scalars_into(&req, NULL, search_cases, 2, SIGMAL_BOOL, delivery) == SIGMAL_REQUEST_FAILED);
    req.arity = 0;
    req.source = (sigmal_bytes){variant_wide_sum_source, sizeof variant_wide_sum_source};
    req.export_name = B("wideSum");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_U64, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_UNIT, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, 255, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_U32, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_I64, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_FLOAT64, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = (sigmal_bytes){variant_computed_bool_source, sizeof variant_computed_bool_source};
    req.export_name = B("boolFold");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, SIGMAL_BOOL, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, SIGMAL_U8, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = B("missing");
    assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, SIGMAL_UNIT, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, 12, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, 255, delivery) == SIGMAL_REQUEST_FAILED);
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_variants_into(&req, NULL, NULL, 3, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 0, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 65, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].fields = (sigmal_bytes){NULL, 1};
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].fields = (sigmal_bytes){sub, sizeof sub};
    const uint8_t many_fields[65] = {0};
    expr_cases[1].fields = (sigmal_bytes){many_fields, sizeof many_fields};
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].fields = (sigmal_bytes){sub, sizeof sub};
    req.arity = 1;
    req.source = (sigmal_bytes){variant_expr_source, sizeof variant_expr_source};
    req.export_name = B("evalExpr");
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = B("missing");
    assert(sigmal_build_variant_results_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.arity = 0;
    req.import_u32 = B("other");
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.import_u32 = (sigmal_bytes){0};
    req.object_count = 1;
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.object_count = 0;
    req.operation = SIGMAL_LINK;
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.operation = SIGMAL_IR;
    const int bad_targets[] = {SIGMAL_X86_64_EXE, SIGMAL_WINDOWS_X86_64_EXE, 99};
    for (size_t i = 0; i < sizeof bad_targets / sizeof bad_targets[0]; ++i) {
        req.target = bad_targets[i];
        assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    }
    req.target = SIGMAL_X86_64;
    expr_cases[1].key = B("Lit");
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].key = B("Sub");
    const uint8_t bad_utf8[] = {255};
    expr_cases[1].key = (sigmal_bytes){bad_utf8, sizeof bad_utf8};
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].key = B("Sub");
    const uint8_t bad_fields[] = {SIGMAL_UNIT, SIGMAL_BYTES, 255};
    for (size_t i = 0; i < sizeof bad_fields; ++i) {
        expr_cases[1].fields = (sigmal_bytes){bad_fields + i, 1};
        assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    }
    expr_cases[1].fields = (sigmal_bytes){sub, sizeof sub};
    assert(artifact == NULL);
    req.source = (sigmal_bytes){variant_expr_source, sizeof variant_expr_source};
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 2, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].key = B("Missing");
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].key = B("Sub");
    const uint8_t wrong[] = {SIGMAL_U32, SIGMAL_VARIANT_CHILD};
    expr_cases[1].fields = (sigmal_bytes){wrong, sizeof wrong};
    assert(sigmal_build_variants_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    expr_cases[1].fields = (sigmal_bytes){sub, sizeof sub};
    req.source = (sigmal_bytes){variant_map_source, sizeof variant_map_source};
    req.export_name = B("mapExpr");
    req.operation = SIGMAL_IR;
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *ir = sigmal_artifact_view(artifact, &length);
        assert(length > 50 && !memcmp(ir, "define i32 @mapExpr", strlen("define i32 @mapExpr")));
#ifdef TEST_LLVM
        if (req.target == SIGMAL_X86_64) {
            FILE *file = fopen("variant-map-c-api-x86.ll", "wb");
            assert(file && fwrite(ir, 1, length, file) == length && fclose(file) == 0);
        }
#endif
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_nat_source, sizeof variant_nat_source};
    req.export_name = B("bumpNat");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, nat_cases, 2, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_choice_source, sizeof variant_choice_source};
    req.export_name = B("chooseResult");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, choice_cases, 3, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_inspect_source, sizeof variant_inspect_source};
    req.export_name = B("rewriteTree");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, tree_cases, 3, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_scalar_source, sizeof variant_scalar_source};
    req.export_name = B("rewriteScalar");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, tree_cases, 2, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_selected_source, sizeof variant_selected_source};
    req.export_name = B("selectedAnswer");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, selected_cases, 2, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_selected_result_source, sizeof variant_selected_result_source};
    req.export_name = B("selectedResult");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_results_into(&req, NULL, selected_result_cases, 3, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = B("missing");
    req.target = SIGMAL_X86_64;
    req.arity = 1;
    assert(sigmal_build_variant_results_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.arity = 0;
    assert(sigmal_build_variant_results_into(&req, NULL, expr_cases, 0, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = (sigmal_bytes){variant_cross_family_source, sizeof variant_cross_family_source};
    req.export_name = B("toChain");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.target = SIGMAL_X86_64_UEFI;
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_REQUEST_FAILED);
    req.target = SIGMAL_X86_64;
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 0, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 1, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 2, delivery) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, NULL, 2, delivery) == SIGMAL_REQUEST_FAILED);
    cross_output[2].fields = (sigmal_bytes){lit, sizeof lit};
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_REQUEST_FAILED);
    cross_output[2].fields = (sigmal_bytes){0};
    cross_output[1].fields = (sigmal_bytes){lit, sizeof lit};
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_REQUEST_FAILED);
    cross_output[1].fields = (sigmal_bytes){0};
    cross_output[1].key = B("Item");
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_REQUEST_FAILED);
    cross_output[1].key = B("Nil");
    cross_output[0].fields = (sigmal_bytes){nat_child, sizeof nat_child};
    assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_REQUEST_FAILED);
    cross_output[0].fields = (sigmal_bytes){item_fields, sizeof item_fields};
    assert(sigmal_build_variant_results_into(&req, NULL, cross_input, 2, delivery) == SIGMAL_REQUEST_FAILED);
    req.source = (sigmal_bytes){variant_computed_bool_source, sizeof variant_computed_bool_source};
    req.export_name = B("isZero");
    for (size_t i = 0; i < sizeof ir_targets / sizeof ir_targets[0]; ++i) {
        req.target = ir_targets[i];
        assert(sigmal_build_variant_maps_into(&req, NULL, bool_input, 3, bool_output, 2, delivery) == SIGMAL_OK);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
    req.source = (sigmal_bytes){variant_map_source, sizeof variant_map_source};
#ifdef TEST_LLVM
    struct variant_target { int target; const char *score, *expr, *map, *nat, *choice, *tree, *permuted, *scalar, *selected, *selected_result, *cross, *predicate, *wide, *bool_fold; } targets[] = {
        {SIGMAL_WASM32, "variant-score-c-api-wasm.o", "variant-expr-c-api-wasm.o", "variant-map-c-api-wasm.o", "variant-nat-c-api-wasm.o", "variant-choice-c-api-wasm.o", "variant-inspect-c-api-wasm.o", "variant-inspect-permuted-c-api-wasm.o", "variant-scalar-c-api-wasm.o", "variant-selected-c-api-wasm.o", "variant-selected-result-c-api-wasm.o", "variant-cross-c-api-wasm.o", "variant-bool-c-api-wasm.o", "variant-wide-c-api-wasm.o", "variant-bool-fold-c-api-wasm.o"},
        {SIGMAL_X86_64, "variant-score-c-api-x86.o", "variant-expr-c-api-x86.o", "variant-map-c-api-x86.o", "variant-nat-c-api-x86.o", "variant-choice-c-api-x86.o", "variant-inspect-c-api-x86.o", "variant-inspect-permuted-c-api-x86.o", "variant-scalar-c-api-x86.o", "variant-selected-c-api-x86.o", "variant-selected-result-c-api-x86.o", "variant-cross-c-api-x86.o", "variant-bool-c-api-x86.o", "variant-wide-c-api-x86.o", "variant-bool-fold-c-api-x86.o"},
#ifdef TEST_COFF
        {SIGMAL_WINDOWS_X86_64, "variant-score-c-api-coff.o", "variant-expr-c-api-coff.o", "variant-map-c-api-coff.o", "variant-nat-c-api-coff.o", "variant-choice-c-api-coff.o", "variant-inspect-c-api-coff.o", "variant-inspect-permuted-c-api-coff.o", "variant-scalar-c-api-coff.o", "variant-selected-c-api-coff.o", "variant-selected-result-c-api-coff.o", "variant-cross-c-api-coff.o", "variant-bool-c-api-coff.o", "variant-wide-c-api-coff.o", "variant-bool-fold-c-api-coff.o"},
#endif
    };
    req.operation = SIGMAL_OBJECT;
    for (size_t i = 0; i < sizeof targets / sizeof targets[0]; ++i) {
        req.target = targets[i].target;
        for (int which = 0; which < 2; ++which) {
            req.source = which ? (sigmal_bytes){variant_expr_source, sizeof variant_expr_source}
                               : (sigmal_bytes){variant_score_source, sizeof variant_score_source};
            req.export_name = which ? B("evalExpr") : B("variantScore");
            const sigmal_variant_case *cases = which ? expr_cases : score_cases;
            size_t count = which ? 3 : 4;
            assert(sigmal_build_variants_into(&req, NULL, cases, count, delivery) == SIGMAL_OK);
            size_t length;
            const uint8_t *object = sigmal_artifact_view(artifact, &length);
            assert(length >= 4);
            if (req.target == SIGMAL_WASM32) assert(!memcmp(object, "\0asm", 4));
            else if (req.target == SIGMAL_X86_64) assert(!memcmp(object, "\177ELF", 4));
            else assert(object[0] == 0x64 && object[1] == 0x86);
            if (which && req.target == SIGMAL_X86_64) {
                sigmal_artifact *again = NULL;
                sigmal_delivery second = {&again, NULL, report, &errors};
                assert(sigmal_build_variants_into(&req, NULL, cases, count, second) == SIGMAL_OK);
                size_t again_length;
                const uint8_t *again_bytes = sigmal_artifact_view(again, &again_length);
                assert(again_length == length && !memcmp(object, again_bytes, length));
                sigmal_artifact_release(again);
            }
            FILE *file = fopen(which ? targets[i].expr : targets[i].score, "wb");
            assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
            sigmal_artifact_release(artifact);
            artifact = NULL;
        }
        req.source = (sigmal_bytes){variant_map_source, sizeof variant_map_source};
        req.export_name = B("mapExpr");
        assert(sigmal_build_variant_results_into(&req, NULL, expr_cases, 3, delivery) == SIGMAL_OK);
        size_t length;
        const uint8_t *object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        FILE *file = fopen(targets[i].map, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_nat_source, sizeof variant_nat_source};
        req.export_name = B("bumpNat");
        assert(sigmal_build_variant_results_into(&req, NULL, nat_cases, 2, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].nat, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_choice_source, sizeof variant_choice_source};
        req.export_name = B("chooseResult");
        assert(sigmal_build_variant_results_into(&req, NULL, choice_cases, 3, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].choice, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_inspect_source, sizeof variant_inspect_source};
        req.export_name = B("rewriteTree");
        assert(sigmal_build_variant_results_into(&req, NULL, tree_cases, 3, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].tree, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.export_name = B("rewriteTreePermuted");
        assert(sigmal_build_variant_results_into(&req, NULL, tree_permuted, 3, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].permuted, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_scalar_source, sizeof variant_scalar_source};
        req.export_name = B("rewriteScalar");
        assert(sigmal_build_variant_results_into(&req, NULL, tree_cases, 2, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].scalar, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_selected_source, sizeof variant_selected_source};
        req.export_name = B("selectedAnswer");
        assert(sigmal_build_variant_results_into(&req, NULL, selected_cases, 2, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].selected, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_selected_result_source, sizeof variant_selected_result_source};
        req.export_name = B("selectedResult");
        assert(sigmal_build_variant_results_into(&req, NULL, selected_result_cases, 3, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].selected_result, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_cross_family_source, sizeof variant_cross_family_source};
        req.export_name = B("toChain");
        assert(sigmal_build_variant_maps_into(&req, NULL, cross_input, 2, cross_output, 3, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].cross, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_computed_bool_source, sizeof variant_computed_bool_source};
        req.export_name = B("isZero");
        assert(sigmal_build_variant_maps_into(&req, NULL, bool_input, 3, bool_output, 2, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        assert(length >= 4);
        file = fopen(targets[i].predicate, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_wide_sum_source, sizeof variant_wide_sum_source};
        req.export_name = B("wideSum");
        assert(sigmal_build_variant_scalars_into(&req, NULL, wide_cases, 2, SIGMAL_U64, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        file = fopen(targets[i].wide, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
        req.source = (sigmal_bytes){variant_computed_bool_source, sizeof variant_computed_bool_source};
        req.export_name = B("boolFold");
        assert(sigmal_build_variant_scalars_into(&req, NULL, bool_input, 3, SIGMAL_BOOL, delivery) == SIGMAL_OK);
        object = sigmal_artifact_view(artifact, &length);
        file = fopen(targets[i].bool_fold, "wb");
        assert(file && fwrite(object, 1, length, file) == length && fclose(file) == 0);
        sigmal_artifact_release(artifact);
        artifact = NULL;
    }
#endif
}

static void register_ir(void *ctx, int32_t status, sigmal_bytes output,
                        sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    int *seen = ctx;
    const char *needles[] = {"load volatile i32", "store volatile i32"};
    (void)message; (void)unit; (void)start; (void)end;
    assert(status == SIGMAL_OK);
    for (size_t n = 0; n < 2; ++n)
        for (size_t i = 0; i + strlen(needles[n]) <= output.len; ++i)
            if (!memcmp(output.ptr + i, needles[n], strlen(needles[n]))) *seen |= 1 << n;
}

static void test_register_u32(void) {
    sigmal_request request = {0};
    request.source = B("&{ Unit; } = .std.core.prelude; &{ U32; } = .machine; "
        "\\ (R : $ { 0 }) (done : U32 -> R) (ops : &{ "
        "read : U32 -> (U32 -> R) -> R; write : U32 -> U32 -> (Unit -> R) -> R; }) -> R = "
        "ops.read 4 \\ (v : U32) -> R = ops.write 8 v \\ (_ : Unit) -> R = done v");
    request.operation = SIGMAL_IR;
    request.target = SIGMAL_X86_64;
    request.export_name = B("registers");
    sigmal_binding bindings[] = {{B("read"), SIGMAL_READ_REGISTER_U32, 0},
                                 {B("write"), SIGMAL_WRITE_REGISTER_U32, 0}};
    int seen = 0;
    assert(sigmal_build_operations(&request, bindings, 2, register_ir, &seen) == SIGMAL_OK);
    assert(seen == 3);
    request.target = SIGMAL_WASM32;
    result unsupported = {0};
    assert(sigmal_build_operations(&request, bindings, 2, receive, &unsupported) != SIGMAL_OK);
    request.target = SIGMAL_AARCH64;
    assert(sigmal_build_operations(&request, bindings, 2, receive, &unsupported) != SIGMAL_OK);
    request.target = SIGMAL_X86_64;
    for (size_t i = 0; i < 2; ++i) {
        result r = {0};
        bindings[i].arity = 1;
        assert(sigmal_build_operations(&request, bindings, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        bindings[i].arity = 0;
    }
    sigmal_typed_binding fields[] = {{B("read"), SIGMAL_READ_REGISTER_U32, {0}, NULL, 0},
                                      {B("write"), SIGMAL_WRITE_REGISTER_U32, {0}, NULL, 0}};
    const uint8_t entry[] = {SIGMAL_U32};
    sigmal_bytes signature = {entry, sizeof entry};
    struct observed obs = {0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery output = {&artifact, NULL, report, &obs};
    assert(sigmal_build_typed_into(&request, NULL, signature, fields, 2, output) == SIGMAL_OK);
    size_t length;
    const uint8_t *bytes = sigmal_artifact_view(artifact, &length);
    sigmal_bytes ir = {bytes, length};
    seen = 0;
    register_ir(&seen, SIGMAL_OK, ir, (sigmal_bytes){0}, (sigmal_bytes){0}, 0, 0);
    assert(seen == 3);
    sigmal_artifact_release(artifact);
    artifact = NULL;
    for (size_t i = 0; i < 2; ++i) {
        fields[i].signature = signature;
        assert(sigmal_build_typed_into(&request, NULL, signature, fields, 2, output) == SIGMAL_REQUEST_FAILED);
        fields[i].signature = (sigmal_bytes){0};
    }
    fields[0].kind = SIGMAL_WRITE_REGISTER_U32;
    fields[1].kind = SIGMAL_READ_REGISTER_U32;
    assert(sigmal_build_typed_into(&request, NULL, signature, fields, 2, output) != SIGMAL_OK);
}

static void test_check_limits(void) {
    const sigmal_bytes sources[] = {
        {identity_source, sizeof identity_source},
        {invalid_identity_source, sizeof invalid_identity_source}
    };
    const sigmal_status outcomes[] = {SIGMAL_OK, SIGMAL_REJECTED};
    sigmal_request request = {0};
    request.operation = SIGMAL_CHECK;
    for (size_t i = 0; i < 2; ++i) {
        request.source = sources[i];
        request.check_nodes = 1;
        result r = {0};
        assert(sigmal_build(&request, receive, &r) == SIGMAL_CHECK_INCOMPLETE);
        assert(r.called == 1 && r.status == SIGMAL_CHECK_INCOMPLETE && !r.output_len);
        assert(r.limit_kind == 1);
        request.check_nodes = 0;
        int settled = 0;
        for (size_t steps = 1; steps <= 1048576; steps *= 2) {
            request.check_steps = steps;
            r = (result){0};
            sigmal_status status = sigmal_build(&request, receive, &r);
            assert(r.called == 1 && r.status == status && !r.output_len);
            assert(status == SIGMAL_CHECK_INCOMPLETE || status == outcomes[i]);
            if (status == SIGMAL_CHECK_INCOMPLETE) assert(r.limit_kind == 2);
            if (status == outcomes[i]) {
                settled = 1;
                if (steps < 1048576) {
                    request.check_steps = steps * 2;
                    assert(sigmal_build(&request, receive, &r) == outcomes[i]);
                }
                break;
            }
        }
        assert(settled);
        request.check_steps = 0;
        assert(sigmal_build(&request, receive, &r) == outcomes[i]);
    }
    request.source = sources[0];
    request.operation = SIGMAL_INTERFACE;
    request.check_steps = 1;
    result r = {0};
    assert(sigmal_build(&request, receive, &r) == SIGMAL_CHECK_INCOMPLETE);
    assert(r.limit_kind == 2 && !r.output_len);
    request.check_steps = 0;
    r = (result){0};
    assert(sigmal_build(&request, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.output_len);
}

int main(void) {
    test_check_limits();
    test_register_u32();
    test_nat_bytes();
    test_nat_export();
    test_int_program_export();
    test_list_export();
    test_program_export();
    test_variant_export();
    test_portable_builtin_id();
    test_portable_local_brands();
    test_c_records(SIGMAL_IR);
    test_c_record_call(SIGMAL_IR);
    test_word_pair(SIGMAL_IR);
    test_one_float_record(SIGMAL_IR);
    test_interface();
    test_raw_evidence();
    test_raw_stores();
    test_pinned_sources();
    test_exports(SIGMAL_IR, SIGMAL_WASM32);
    test_nat_fields(SIGMAL_IR, SIGMAL_WASM32);
    test_scalars(SIGMAL_IR, SIGMAL_WASM32);
    test_typed(SIGMAL_IR, SIGMAL_WASM32);
    test_delivery_selection();
    test_delivery(SIGMAL_IR, SIGMAL_WASM32);
    test_delivery(SIGMAL_BYTES_IR, SIGMAL_WASM32);
#ifdef TEST_LLVM
    test_c_records(SIGMAL_OBJECT);
    test_c_record_call(SIGMAL_OBJECT);
    test_word_pair(SIGMAL_OBJECT);
    test_one_float_record(SIGMAL_OBJECT);
    test_executable();
    test_startup(SIGMAL_X86_64_LINUX);
    test_startup(SIGMAL_X86_64_QEMU_PVH);
    for (int target = SIGMAL_WASM32; target <= SIGMAL_X86_64; ++target) {
        test_streamed_link(target);
        test_exports(SIGMAL_OBJECT, target);
        test_nat_fields(SIGMAL_OBJECT, target);
        test_exports(SIGMAL_LINK, target);
        test_nat_fields(SIGMAL_LINK, target);
        test_typed(SIGMAL_OBJECT, target);
        test_typed(SIGMAL_LINK, target);
        test_scalars(SIGMAL_OBJECT, target);
        test_scalars(SIGMAL_LINK, target);
        test_delivery(SIGMAL_OBJECT, target);
        test_delivery(SIGMAL_LINK, target);
        test_delivery(SIGMAL_BYTES_OBJECT, target);
        test_delivery(SIGMAL_BYTES_LINK, target);
    }
    test_delivery(SIGMAL_OBJECT, SIGMAL_AARCH64);
    test_delivery(SIGMAL_LINK, SIGMAL_AARCH64);
    test_delivery(SIGMAL_BYTES_OBJECT, SIGMAL_AARCH64);
    test_delivery(SIGMAL_BYTES_LINK, SIGMAL_AARCH64);
#ifdef TEST_COFF
    test_delivery(SIGMAL_OBJECT, SIGMAL_WINDOWS_X86_64);
    test_delivery(SIGMAL_LINK, SIGMAL_WINDOWS_X86_64);
    test_windows_executable();
#endif
#endif
    test_resolver();
    sigmal_bytes source = B("&{ ... } = .machine; answer : U32 = wrapAdd 40 2; answer");
    sigmal_bytes empty = { 0, 0 }, bad = { 0, 1 };
    sigmal_unit units[] = {{ B("test"), B("42") }};
    result r = {0};
    sigmal_bytes package = { proof_package, sizeof proof_package };
    sigmal_bytes claim = { expected_claim, sizeof expected_claim };
    sigmal_unit claims[] = {{ B("claim"), claim }};
    assert(sigmal_replay(package, B(".claim"), claims, 1, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.status == SIGMAL_OK && !r.output_len);
    assert(sigmal_replay(package, B("$ { 0 }"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 2 && r.start == 0 && r.end == package.len);
    assert(sigmal_replay(bad, claim, NULL, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_replay(package, claim, NULL, 0, NULL, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.called == 3);
    r = (result){0};
    int reads = 0;
    sigmal_bytes client = { proof_client, sizeof proof_client };
    assert(sigmal_replay(client, claim, NULL, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    assert(sigmal_replay_with(client, B(".claim"), claims, 1, provide_package, &reads, receive, &r) == SIGMAL_OK);
    assert(r.called == 2 && r.status == SIGMAL_OK && reads == 1 && !r.output_len);
    assert(sigmal_replay_with(client, claim, NULL, 0, broken_package, NULL, receive, &r) == SIGMAL_PROVIDER_FAILED);
    assert(r.called == 3 && r.start == 0 && r.end == client.len);
    assert(sigmal_replay_with(client, claim, NULL, 0, provide_package, &reads, NULL, &r) == SIGMAL_REQUEST_FAILED);
    assert(reads == 1 && r.called == 3);
    struct row wanted = { SIGMAL_LOOKUP_TEXT, B("claim"), claim, 0, SIGMAL_OK, 0 };
    sigmal_resolver request = { B("root"), lookup, &wanted };
    assert(sigmal_replay_resolved(client, B(".claim"), &request, provide_package, &reads,
                                  receive, &r) == SIGMAL_OK);
    assert(r.called == 4 && !r.output_len && wanted.reads == 1 && reads == 2);
    assert(sigmal_replay_resolved(package, B(".claim"), &request, NULL, NULL,
                                  receive, &r) == SIGMAL_OK);
    wanted.source = B("=");
    assert(sigmal_replay_resolved(client, B(".claim"), &request, provide_package, &reads,
                                  receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 6 && r.named_unit && wanted.reads == 3 && reads == 2);
    assert(sigmal_replay_resolved(client, claim, NULL, provide_package, &reads,
                                  receive, &r) == SIGMAL_REQUEST_FAILED);
    request.lookup = NULL;
    assert(sigmal_replay_resolved(client, claim, &request, provide_package, &reads,
                                  receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.called == 8 && reads == 2);
    request = (sigmal_resolver){ B("test"), lookup, &wanted };
    assert(sigmal_replay_resolved(client, B("0"), &request, provide_package, &reads,
                                  receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 9 && r.named_unit && r.start == 0 && r.end == 1 && reads == 2);
    r = (result){0};
    sigmal_request proof = {0};
    proof.operation = SIGMAL_PROVE;
    proof.source = B(".theorem");
    proof.target = -1;
    struct row row = { SIGMAL_LOOKUP_TEXT, B("theorem"),
                       { identity_source, sizeof identity_source }, 0, SIGMAL_OK, 0 };
    sigmal_resolver provider = { B("root"), lookup, &row };
    sigmal_artifact *owned = NULL;
    struct observed obs = {0};
    sigmal_delivery delivery = { &owned, NULL, report, &obs };
    assert(sigmal_build_into(&proof, &provider, NULL, 0, delivery) == SIGMAL_OK);
    assert(owned && !obs.errors && row.reads == 1);
    sigmal_bytes generated;
    generated.ptr = sigmal_artifact_view(owned, &generated.len);
    assert(generated.ptr && generated.len);
    assert(sigmal_replay(generated, claim, NULL, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_replay(generated, B("$ { 0 }"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    sigmal_artifact_release(owned);
    sigmal_bytes invalid_proof = { invalid_identity_source, sizeof invalid_identity_source };
    assert(sigmal_compile(invalid_proof, NULL, 0, SIGMAL_PROVE, empty, 0, -1, receive, &r)
           == SIGMAL_REJECTED);
    assert(r.called == 3 && !r.output_len);
    row.source = B("42");
    owned = NULL;
    assert(sigmal_build_into(&proof, &provider, NULL, 0, delivery) == SIGMAL_OK);
    assert(owned && !obs.errors && row.reads == 2);
    generated.ptr = sigmal_artifact_view(owned, &generated.len);
    assert(sigmal_replay(generated, B(".std.core.Nat"), NULL, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_replay(generated, B(".std.core.Bool"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    sigmal_artifact_release(owned);
    row.source = B("x : .machine.U32 = 42; x");
    owned = NULL;
    assert(sigmal_build_into(&proof, &provider, NULL, 0, delivery) == SIGMAL_OK);
    assert(owned && !obs.errors && row.reads == 3);
    generated.ptr = sigmal_artifact_view(owned, &generated.len);
    assert(sigmal_replay(generated, B(".machine.U32"), NULL, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_replay(generated, B(".machine.I32"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    sigmal_artifact_release(owned);
    row.source = B("\\ (x : .machine.U32) -> .machine.U32 = .machine.wrapAdd x 1");
    owned = NULL;
    assert(sigmal_build_into(&proof, &provider, NULL, 0, delivery) == SIGMAL_OK);
    assert(owned && !obs.errors && row.reads == 4);
    generated.ptr = sigmal_artifact_view(owned, &generated.len);
    assert(sigmal_replay(generated, B(".machine.U32 -> .machine.U32"), NULL, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_replay(generated, B(".machine.U32 -> .machine.I32"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    sigmal_artifact_release(owned);
    assert(sigmal_compile(B(".machine.foldBytes"),
                          NULL, 0, SIGMAL_PROVE, empty, 0, -1, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.called == 10 && !r.output_len);
    proof.import_u32 = B("bad");
    assert(sigmal_build(&proof, receive, &r) == SIGMAL_REQUEST_FAILED);
    proof.import_u32 = empty;
    proof.object_count = 1;
    assert(sigmal_build(&proof, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.called == 12 && !r.output_len);
    proof.object_count = 0;
    proof.operation = SIGMAL_PROVE_LIBRARY;
    proof.import_u32 = B("bad");
    owned = NULL;
    r = (result){0};
    assert(sigmal_build(&proof, receive, &r) == SIGMAL_REQUEST_FAILED);
    proof.import_u32 = empty;
    proof.source = (sigmal_bytes){identity_source, sizeof identity_source};
    assert(sigmal_build_into(&proof, NULL, NULL, 0, delivery) == SIGMAL_OK);
    generated.ptr = sigmal_artifact_view(owned, &generated.len);
    assert(sigmal_proof_reference(generated, B(".claim"), claims, 1, replay_reference, &generated) == SIGMAL_OK);
    assert(sigmal_proof_reference(empty, claim, NULL, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 2 && !r.output_len);
    assert(sigmal_proof_reference(generated, B("$ { 0 }"), NULL, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 3 && !r.output_len && !r.start && r.end == generated.len);
    sigmal_artifact_release(owned);
    r = (result){0};
    sigmal_bytes counter = B("N = .std.core.Nat; W = .machine.U32; "
        "go = \\ (n : N) -> W = ^ n { Zero => 42; S k => go k; }; go 4096");
    assert(sigmal_compile(counter, 0, 0, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.has_ir);
    r = (result){0};
    sigmal_bytes identity = { identity_source, sizeof identity_source };
    sigmal_bytes invalid_identity = { invalid_identity_source, sizeof invalid_identity_source };
    assert(sigmal_compile(identity, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(invalid_identity, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.called == 2);
    r = (result){0};
    assert(sigmal_compile(source, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.called == 1 && r.status == SIGMAL_OK);
    assert(sigmal_compile(source, 0, 0, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("unused = missing; 42"), 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.end > r.start && r.end <= sizeof("unused = missing; 42") - 1);
    assert(sigmal_compile(bad, 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(r.status == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B(".absent"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    assert(sigmal_compile(B("x = 1.5; x"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("x : .std.core.Int = 1.5; x"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    r.has_ir = 0;
    assert(sigmal_compile(B(".machine.toBits 5.9e-44"), 0, 0, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B("x : .machine.Float64 = 1e309; x"), 0, 0, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(sigmal_compile(B("1e-39"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("1e-9999999999999999999999"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_CHECK_INCOMPLETE);
    r.has_ir = 0;
    assert(sigmal_compile(B("_ (.machine.U32) = 40; .machine.wrapAdd _ 2"), units, 1, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B(".machine.wrapAdd _ 2"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.start == 17 && r.end == 18);
    r.has_ir = 0;
    assert(sigmal_compile(B("@{ .std.core.TextSym \"key\" } : .machine.U32 = 42; key"),
                          units, 1, SIGMAL_IR, B("answer"), 0, 0, receive, &r) == SIGMAL_OK);
    assert(r.has_ir);
    assert(sigmal_compile(B("key = 1; @{ .std.core.TextSym \"key\" } = 2; key"),
                          units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.start == 9 && r.end == 9 + sizeof("@{ .std.core.TextSym \"key\" }") - 1);
    assert(sigmal_compile(B("F = \\ (k : .std.core.Sym) -> $ { 0 } = #@ @{ k } { A; };"
                            "tag = @{}; x : F tag = F.A tag; x"),
                          units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(B("&{ Nat; NatSym; } = .std.core.prelude;"
                            "F = \\ (i : Nat) -> $ { 0 } = #@ @{ NatSym i } { A : F 0; }; F"),
                          units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    units[0].source = B("\xef\xbb\xbfU = #{ Z; };\r\n\xe2\x80\x83U.Bad");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 22 && r.end == 25);
    units[0].source = B("&{ id = .id; }");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_INPUT_MISSING);
    assert(r.named_unit && r.start == 9 && r.end == 11);
    {
        sigmal_unit table[] = {{ B("test"), B("&{ id=.x.no; }") }, { B("x"), B("&{ id = 7; }") }};
        assert(sigmal_compile(B(".test"), table, 2, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
        assert(r.named_unit && r.start == 9 && r.end == 11);
        table[1] = table[0];
        assert(sigmal_compile(B("0"), table, 2, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.named_unit && r.start == 0 && r.end == 0);
    }
    assert(sigmal_compile(B("missing"), 0, 0, 99, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_LINK, B("answer"), 0, 99, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_IR, B("answer"), 65, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_IR, B("answer"), 64, 99, receive, &r) == SIGMAL_REJECTED);
    assert(sigmal_compile(B(".missing"), 0, 0, SIGMAL_IR, B(""), 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    assert(sigmal_compile(source, 0, 0, SIGMAL_CHECK, empty, 65, 99, receive, &r) == SIGMAL_OK);
    assert(sigmal_compile(source, 0, 0, SIGMAL_IR, B("answer"), 0, 99, receive, &r) == SIGMAL_OK);
    {
        sigmal_unit reserved = { B("std"), B("0") };
        assert(sigmal_compile(source, &reserved, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
    }
    units[0].source = B("missing");
    assert(sigmal_compile(B(".test"), units, 1, SIGMAL_CHECK, empty, 0, 0, receive, &r) == SIGMAL_REJECTED);
    assert(r.named_unit && r.start == 0 && r.end == 7);
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("one");
        req.source = B("&{ U32; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ getWord : U32 -> (U32 -> R) -> R; }) -> R = ops.getWord 42 done");
        sigmal_word_import calls[] = {{B("getWord"), 1}, {B("getWord"), 2}};
        r = (result){0};
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_OK);
        assert(r.called == 1 && r.output_len);
        assert(sigmal_build_calls(&req, calls, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, NULL, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, calls, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_calls(&req, calls + 1, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = B("other");
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = empty;
        req.operation = SIGMAL_CHECK;
        assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.called == 7 && r.output_len == 0);
        req.operation = SIGMAL_OBJECT;
        for (int target = SIGMAL_WASM32; target <= SIGMAL_X86_64; ++target) {
            req.target = target;
#ifdef TEST_LLVM
            assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_OK);
            assert(r.output_len);
#else
            assert(sigmal_build_calls(&req, calls, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
#endif
        }
    }
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("visit");
        req.source = B("&{ U8; U32; widen; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ load : U32 -> (U8 -> R) -> R; notify : U32 -> (U32 -> R) -> R; }) "
            "-> R = ops.load 0 \\ (x : U8) -> R = ops.notify (widen x) done");
        sigmal_binding ops[] = {
            {B("notify"), SIGMAL_CALLBACK_U32, 1}, {B("load"), SIGMAL_LOAD_U8, 0}
        };
        r = (result){0};
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_OK);
        assert(r.output_len != 0 && r.called == 1);
        ops[0].kind = SIGMAL_CALL_U32;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_OK);
        ops[0].kind = SIGMAL_CALLBACK_U32;
        assert(sigmal_build_operations(&req, ops, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, ops, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, NULL, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, ops, SIZE_MAX, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = SIGMAL_STORE_U8;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = 99;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].kind = SIGMAL_LOAD_U8;
        ops[1].arity = 1;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        ops[1].arity = 0;
        req.operation = SIGMAL_CHECK;
        assert(sigmal_build_operations(&req, ops, 2, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.called == 10 && r.output_len == 0);
    }
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("loop");
        req.arity = 1;
        req.source = B("&{ U32; eqWord; wrapSub; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) (ops : &{ again : U32 -> R; }) (n : U32) -> R = "
            "^ eqWord n 0 { True => done 42; False => ops.again (wrapSub n 1); }");
        sigmal_binding again = {B("again"), SIGMAL_REPEAT, 0};
        r = (result){0};
        assert(sigmal_build_operations(&req, &again, 1, receive, &r) == SIGMAL_OK);
        assert(r.output_len && r.called == 1);
        again.arity = 1;
        assert(sigmal_build_operations(&req, &again, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        const uint8_t tags[] = {SIGMAL_U32, SIGMAL_U32};
        sigmal_bytes signature = {tags, sizeof tags};
        sigmal_typed_binding field = {B("again"), SIGMAL_REPEAT, signature, NULL, 0};
        sigmal_artifact *slot = NULL;
        struct observed obs = {0};
        sigmal_delivery output = {&slot, NULL, report, &obs};
        assert(sigmal_build_typed_into(&req, NULL, signature, &field, 1, output) == SIGMAL_REQUEST_FAILED);
        field.signature = (sigmal_bytes){0};
        assert(sigmal_build_typed_into(&req, NULL, signature, &field, 1, output) == SIGMAL_OK);
        assert(slot);
        sigmal_artifact_release(slot);
    }
    {
        sigmal_request req = {0};
        req.operation = SIGMAL_IR;
        req.export_name = B("sum");
        req.source = B("&{ U8; U32; wrapAdd; widen; } = .machine; "
            "\\ (R : $ { 0 }) (done : U32 -> R) "
            "(ops : &{ scan : U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R; }) "
            "-> R = ops.scan 1 2 (\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0 done");
        sigmal_binding scan = {B("scan"), SIGMAL_FOLD_U8, 0};
        r = (result){0};
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_OK);
        assert(r.output_len != 0 && r.called == 1);
        scan.arity = 1;
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        scan.arity = 0;
        req.arity = 64;
        assert(sigmal_build_operations(&req, &scan, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.output_len == 0 && r.called == 3);
    }
    {
        int target, operation, repeat;
        for (target = SIGMAL_WASM32; target <= SIGMAL_X86_64; ++target)
            for (operation = SIGMAL_OBJECT; operation <= SIGMAL_LINK; ++operation)
                for (repeat = 0; repeat < 2; ++repeat) {
#ifdef TEST_LLVM
                    assert(sigmal_compile(source, 0, 0, operation, B("answer"), 0, target, receive, &r) == SIGMAL_OK);
                    assert(r.status == SIGMAL_OK && r.output_len > 0);
#else
                    assert(sigmal_compile(source, 0, 0, operation, B("answer"), 0, target, receive, &r) == SIGMAL_REQUEST_FAILED);
                    assert(r.status == SIGMAL_REQUEST_FAILED && r.output_len == 0);
#endif
                }
    }
    {
        sigmal_request request = {0};
        request.source = B("\\ (x : .machine.U32) -> .machine.U32 = x");
        request.operation = SIGMAL_IR;
        request.export_name = B("answer");
        request.import_u32 = B("other");
        assert(sigmal_build(&request, receive, &r) == SIGMAL_OK);
        assert(r.output_len > 0);
        request.import_u32 = request.export_name;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        request.import_u32 = B("other");
        request.object_count = 1;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        request.operation = SIGMAL_LINK;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build(NULL, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build(&request, NULL, &r) == SIGMAL_REQUEST_FAILED);
#ifdef TEST_LLVM
        sigmal_object input = {B("test"), NULL};
        request.objects = &input;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_INPUT_MISSING);
        assert(r.named_unit && r.output_len == 0);
        input.contents = &empty;
        assert(sigmal_build(&request, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.named_unit && r.output_len == 0);
#endif
    }
    {
        sigmal_bytes fold = B("&{ ... } = .machine; foldBytes (\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0");
        sigmal_request req = {0};
        req.source = fold;
        req.export_name = B("sum");
        req.operation = SIGMAL_BYTES_IR;
        req.import_u32 = B("other");
        assert(sigmal_build(&req, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.import_u32 = empty;
        req.object_count = 1;
        assert(sigmal_build(&req, receive, &r) == SIGMAL_REQUEST_FAILED);
        sigmal_bytes update = B("&{ ... } = .machine;"
            "\\ (bs : Bytes) (n : U32) -> M U32 = foldBytes "
            "(\\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) n bs");
        assert(sigmal_compile(update, 0, 0, SIGMAL_BYTES_IR, B("update"), 0, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        req.object_count = 0;
        req.source = update;
        req.arity = 1;
        sigmal_word_import call = {B("f"), 1};
        sigmal_binding load = {B("load"), SIGMAL_LOAD_U8, 0};
        assert(sigmal_build_calls(&req, &call, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_build_operations(&req, &load, 1, receive, &r) == SIGMAL_REQUEST_FAILED);
        /* A valid request reaches source checking. Wider requests fail first. */
        assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_BYTES_IR, B("update"), 62, 0, receive, &r) == SIGMAL_REJECTED);
        const size_t excessive[] = {63, 64, SIZE_MAX};
        for (size_t i = 0; i < sizeof excessive / sizeof *excessive; ++i)
            assert(sigmal_compile(B("missing"), 0, 0, SIGMAL_BYTES_IR, B("update"),
                                  excessive[i], 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(r.output_len == 0);
        assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_IR, B("sum"), 0, 99, receive, &r) == SIGMAL_REQUEST_FAILED);
        assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_LINK, B("sum"), 2, 0, receive, &r) == SIGMAL_REQUEST_FAILED);
        for (int t = SIGMAL_WASM32; t <= SIGMAL_X86_64; ++t) {
            assert(sigmal_compile(update, 0, 0, SIGMAL_BYTES_IR, B("update"), 1, t, receive, &r) == SIGMAL_OK);
            assert(r.output_len > 0);
            assert(sigmal_compile(fold, 0, 0, SIGMAL_BYTES_IR, B("sum"), 0, t, receive, &r) == SIGMAL_OK);
            assert(r.output_len > 0);
            for (int op = SIGMAL_BYTES_OBJECT; op <= SIGMAL_BYTES_LINK; ++op) {
#ifdef TEST_LLVM
                assert(sigmal_compile(update, 0, 0, op, B("update"), 1, t, receive, &r) == SIGMAL_OK);
                assert(r.output_len > 0);
                assert(sigmal_compile(fold, 0, 0, op, B("sum"), 0, t, receive, &r) == SIGMAL_OK);
                assert(r.output_len > 0);
#else
                assert(sigmal_compile(fold, 0, 0, op, B("sum"), 0, t, receive, &r) == SIGMAL_REQUEST_FAILED);
#endif
            }
        }
    }
    return 0;
}
