/* SPDX-License-Identifier: Apache-2.0 OR MPL-2.0 */
#define SIGMAL_FREESTANDING
#include "sigmal.h"
#include <string.h>

struct comparison {
    sigmal_bytes expected;
    int calls, equal;
};

static void receive(void *ctx, sigmal_status status, sigmal_bytes output,
                    sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct comparison *test = ctx;
    test->calls++;
    if (status == SIGMAL_REQUEST_FAILED) {
        test->equal = !output.ptr && !output.len && message.len && !unit.len;
        return;
    }
    if (status == SIGMAL_PROVIDER_FAILED) {
        test->equal = !output.ptr && !output.len && message.len && start < end;
        return;
    }
    if (status == SIGMAL_INPUT_MISSING) {
        test->equal = output.ptr == NULL && output.len == 0 && message.len != 0 &&
                      unit.len == 6 && !memcmp(unit.ptr, "addTwo", 6) && start < end && end <= 8;
        return;
    }
    test->equal = status == SIGMAL_OK && output.len == test->expected.len &&
                  (!output.len || !memcmp(output.ptr, test->expected.ptr, output.len));
}

static sigmal_status read_library(void *ctx, sigmal_bytes digest, sigmal_offer offer, void *sink) {
    const sigmal_bytes *library = ctx;
    if (digest.len != 32 || !library->len) return SIGMAL_PROVIDER_FAILED;
    sigmal_status status = offer(sink, (sigmal_bytes){library->ptr, 1});
    if (status) return status;
    return offer(sink, (sigmal_bytes){library->ptr + 1, library->len - 1});
}

int check_producer(sigmal_bytes source, sigmal_bytes expected, sigmal_bytes claim,
                   sigmal_bytes library, sigmal_bytes reference) {
    struct comparison test = {expected, 0, 0};
    sigmal_bytes empty = {0};
    int status = sigmal_compile(source, NULL, 0, SIGMAL_PROVE, empty, 0, -1, receive, &test);
    if (status != SIGMAL_OK || test.calls != 1 || !test.equal)
        return 0;
    test.expected = empty;
    status = sigmal_replay(expected, claim, NULL, 0, receive, &test);
    if (status != SIGMAL_OK || test.calls != 2 || !test.equal)
        return 0;
    test.expected = library;
    status = sigmal_compile(source, NULL, 0, SIGMAL_PROVE_LIBRARY, empty, 0, -1, receive, &test);
    if (status != SIGMAL_OK || test.calls != 3 || !test.equal)
        return 0;
    test.expected = reference;
    status = sigmal_proof_reference(library, claim, NULL, 0, receive, &test);
    return status == SIGMAL_OK && test.calls == 4 && test.equal;
}

static sigmal_status read_claim(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                                sigmal_offer offer, void *sink) {
    if (site.len || key.len != 5 || memcmp(key.ptr, "claim", 5)) return SIGMAL_INPUT_MISSING;
    if (kind == SIGMAL_LOOKUP_TEXT) return offer(sink, key);
    if (kind == SIGMAL_LOOKUP_READ) return offer(sink, *(const sigmal_bytes *)ctx);
    return SIGMAL_INPUT_MISSING;
}

int check_replay(sigmal_bytes package, sigmal_bytes claim, sigmal_bytes client, sigmal_bytes library) {
    struct comparison test = {0};
    int status = sigmal_replay(package, claim, NULL, 0, receive, &test);
    if (status != SIGMAL_OK || test.calls != 1 || !test.equal)
        return 0;
    sigmal_bytes wrong = {(const uint8_t *)"$ { 0 }", 7};
    status = sigmal_replay(package, wrong, NULL, 0, receive, &test);
    if (status != SIGMAL_REJECTED || test.calls != 2 || test.equal)
        return 0;
    status = sigmal_replay_with(client, claim, NULL, 0, read_library, &library, receive, &test);
    if (status != SIGMAL_OK || test.calls != 3 || !test.equal)
        return 0;
    sigmal_bytes request = {(const uint8_t *)".claim", 6};
    sigmal_resolver resolver = {{0}, read_claim, &claim};
    status = sigmal_replay_resolved(client, request, &resolver, read_library, &library, receive, &test);
    if (status != SIGMAL_OK || test.calls != 4 || !test.equal)
        return 0;
    status = sigmal_replay_resolved(client, request, &resolver, read_library, &package, receive, &test);
    return status == SIGMAL_PROVIDER_FAILED && test.calls == 5 && test.equal;
}

struct store {
    sigmal_bytes source;
    int interrupted;
};

static sigmal_status lookup(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                            sigmal_offer offer, void *sink) {
    struct store *store = ctx;
    if (!site.len && kind == SIGMAL_LOOKUP_BYTES && key.len == 7 && !memcmp(key.ptr, "add\0two", 7)) {
        return offer(sink, (sigmal_bytes){(const uint8_t *)"addTwo", 6});
    }
    if (site.len || kind != SIGMAL_LOOKUP_READ || key.len != 6 || memcmp(key.ptr, "addTwo", 6))
        return SIGMAL_INPUT_MISSING;
    if (!store->interrupted) {
        offer(sink, (sigmal_bytes){(const uint8_t *)"42", 2});
        store->interrupted = 1;
        return SIGMAL_PROVIDER_FAILED;
    }
    uint8_t slot[7];
    for (size_t i = 0; i < store->source.len; i += sizeof slot) {
        size_t len = store->source.len - i;
        if (len > sizeof slot) len = sizeof slot;
        memcpy(slot, store->source.ptr + i, len);
        if (offer(sink, (sigmal_bytes){slot, len}) != SIGMAL_OK)
            return SIGMAL_PROVIDER_FAILED;
        memset(slot, 0, sizeof slot);
    }
    return SIGMAL_OK;
}

static sigmal_status count_reads(void *ctx, int32_t kind, sigmal_bytes key, sigmal_bytes site,
                                 sigmal_offer offer, void *sink) {
    (void)kind;
    (void)key;
    (void)site;
    (void)offer;
    (void)sink;
    ++*(int *)ctx;
    return SIGMAL_INPUT_MISSING;
}

int check_missing_target(int32_t target) {
    static const uint8_t src[] = ".missing";
    int reads = 0;
    sigmal_resolver resolver = {{0}, count_reads, &reads};
    sigmal_request request = {0};
    request.source = (sigmal_bytes){src, sizeof src - 1};
    request.export_name = (sigmal_bytes){(const uint8_t *)"addTwo", 6};
    request.target = target;
    const int ops[] = {SIGMAL_OBJECT, SIGMAL_LINK, SIGMAL_BYTES_OBJECT,
                       SIGMAL_BYTES_LINK, SIGMAL_NAT_OBJECT};
    for (size_t i = 0; i < sizeof ops / sizeof ops[0]; ++i) {
        struct comparison test = {0};
        request.operation = ops[i];
        request.arity = ops[i] == SIGMAL_NAT_OBJECT ? 1 : 0;
        sigmal_status status = sigmal_build_resolved(&request, &resolver, NULL, 0, receive, &test);
        if (status != SIGMAL_REQUEST_FAILED || test.calls != 1 || !test.equal || reads)
            return 0;
    }
    return 1;
}

int check_c(const uint8_t *source, size_t size, int32_t target, const uint8_t *expected, size_t len) {
    const sigmal_bytes name = {(const uint8_t *)"addTwo", 6};
    struct comparison test = {{expected, len}, 0, 0};
    const sigmal_bytes entry = {(const uint8_t *)".addTwo", 7};
    sigmal_unit input = {name, {(const uint8_t *)".missing", 8}};
    sigmal_status status = sigmal_compile(entry, &input, 1, SIGMAL_CHECK, name, 1,
                                          target, receive, &test);
    if (status != SIGMAL_INPUT_MISSING || test.calls != 1 || !test.equal)
        return 0;
    input.source = (sigmal_bytes){source, size};
    test.calls = test.equal = 0;
    status = sigmal_compile(entry, &input, 1, SIGMAL_LINK, name, 1, target, receive, &test);
    if (status != SIGMAL_OK || test.calls != 1 || !test.equal)
        return 0;
    static const uint8_t src[] = ".@{ .std.core.BytesSym b\"add\\x00two\" }";
    struct store rows = {input.source, 0};
    sigmal_resolver resolver = {{0}, lookup, &rows};
    sigmal_request request = {0};
    request.source = (sigmal_bytes){src, sizeof src - 1};
    request.operation = SIGMAL_LINK;
    request.export_name = name;
    request.arity = 1;
    request.target = target;
    test.calls = test.equal = 0;
    status = sigmal_build_resolved(&request, &resolver, NULL, 0, receive, &test);
    if (status != SIGMAL_PROVIDER_FAILED || test.calls != 1 || !test.equal)
        return 0;
    test.calls = test.equal = 0;
    status = sigmal_build_resolved(&request, &resolver, NULL, 0, receive, &test);
    return status == SIGMAL_OK && test.calls == 1 && test.equal;
}

struct link_check {
    sigmal_bytes expected;
    sigmal_status status;
    int calls, passed;
};

static void check_link(void *ctx, sigmal_status status, sigmal_bytes output,
                       sigmal_bytes message, sigmal_bytes unit, size_t start, size_t end) {
    struct link_check *test = ctx;
    test->calls++;
    if (status != test->status)
        return;
    if (status == SIGMAL_OK) {
        test->passed = output.len == test->expected.len && output.len &&
                       !memcmp(output.ptr, test->expected.ptr, output.len);
    } else if (!output.len && message.len && !start && !end) {
        if (status == SIGMAL_INPUT_MISSING) {
            test->passed = unit.len == 8 && !memcmp(unit.ptr, "provider", 8);
        } else {
            sigmal_bytes needle = test->expected;
            if (!needle.len)
                needle = (sigmal_bytes){(const uint8_t *)"other", 5};
            for (size_t i = 0; i + needle.len <= message.len; ++i)
                if (!memcmp(message.ptr + i, needle.ptr, needle.len))
                    test->passed = 1;
        }
    }
}

static int expect(const sigmal_request *request, sigmal_status status, sigmal_bytes expected) {
    struct link_check test = {expected, status, 0, 0};
    return sigmal_build(request, check_link, &test) == status && test.calls == 1 && test.passed;
}

#define TEXT(s) (sigmal_bytes){(const uint8_t *)(s), sizeof(s) - 1}

int check_checksum(int32_t target, const sigmal_bytes *cases) {
    enum { SOURCE, INPUTS, IMAGE, UPDATE, UPDATED_IMAGE, DIGEST, DIGEST_IMAGE };
    sigmal_unit input = {TEXT("checksumInputs"), cases[INPUTS]};
    sigmal_request request = {0};
    request.source = cases[SOURCE];
    request.units = &input;
    request.unit_count = 1;
    request.export_name = TEXT("checksum");
    request.target = target;
    request.operation = SIGMAL_BYTES_LINK;
    if (!expect(&request, SIGMAL_OK, cases[IMAGE]))
        return 0;

    request.source = cases[UPDATE];
    request.units = NULL;
    request.unit_count = 0;
    request.export_name = TEXT("crcUpdate");
    request.arity = 1;
    if (!expect(&request, SIGMAL_OK, cases[UPDATED_IMAGE]))
        return 0;

    request.source = cases[DIGEST];
    request.export_name = TEXT("byteDigest");
    request.arity = 2;
    return expect(&request, SIGMAL_OK, cases[DIGEST_IMAGE]);
}

static int same_view(const sigmal_artifact *artifact, sigmal_bytes expected) {
    size_t len;
    const uint8_t *ptr = sigmal_artifact_view(artifact, &len);
    return len == expected.len && len && ptr != expected.ptr &&
           !memcmp(ptr, expected.ptr, len);
}

int check_reports(int32_t target, sigmal_bytes source, sigmal_bytes report, sigmal_bytes image) {
    sigmal_unit input = {TEXT("report"), report};
    sigmal_request request = {0};
    request.source = source;
    request.units = &input;
    request.unit_count = 1;
    request.operation = SIGMAL_LINK;
    request.target = target;
    const uint8_t tags[] = {SIGMAL_U32, SIGMAL_U32, SIGMAL_U32, SIGMAL_U32};
    const sigmal_bytes signature = {tags, sizeof tags};
    const sigmal_field_export fields[] = {
        {TEXT("signed_byte"), signature},
        {TEXT("unsigned_byte"), signature},
    };
    sigmal_artifact *artifact = NULL;
    struct comparison test = {0};
    sigmal_delivery output = {&artifact, NULL, receive, &test};
    sigmal_status status = sigmal_build_exports_into(&request, NULL, fields, 2, output);
    int ok = status == SIGMAL_OK && !test.calls && same_view(artifact, image);
    sigmal_artifact_release(artifact);
    return ok;
}

struct samples {
    unsigned calls;
    uint64_t bits;
};

static double read_sample(void *state, int8_t channel, uint16_t slot) {
    struct samples *s = state;
    ++s->calls;
    return channel == -128 && slot == 65535 ? -0.0 : 1.0;
}

static double last_sample(void *state, int8_t channel) {
    struct samples *s = state;
    ++s->calls;
    union { uint64_t bits; double value; } cached = {UINT64_C(0x7ff8000000000042)};
    return channel == -128 ? cached.value : 2.0;
}

static int16_t record_sample(void *state, uint16_t slot, double value) {
    struct samples *s = state;
    ++s->calls;
    memcpy(&s->bits, &value, sizeof value);
    return slot == 65535 ? -32768 : 0;
}

int check_log(int32_t target, sigmal_bytes source, sigmal_bytes image, const uint8_t *entry) {
    sigmal_request request = {0};
    request.source = source;
    request.operation = SIGMAL_LINK;
    request.target = target;
    request.export_name = TEXT("logSample");
    request.arity = 3;
    const uint8_t tags[] = {SIGMAL_U32, SIGMAL_I8, SIGMAL_U16, SIGMAL_I16};
    const uint8_t read[] = {SIGMAL_I8, SIGMAL_U16, SIGMAL_FLOAT64};
    const uint8_t last[] = {SIGMAL_I8, SIGMAL_FLOAT64};
    const uint8_t record[] = {SIGMAL_U16, SIGMAL_FLOAT64, SIGMAL_I16};
    const sigmal_typed_binding fields[] = {
        {TEXT("readSample"), SIGMAL_CALLBACK, {read, sizeof read}, NULL, 0},
        {TEXT("lastSample"), SIGMAL_CALLBACK, {last, sizeof last}, NULL, 0},
        {TEXT("record"), SIGMAL_CALLBACK, {record, sizeof record}, NULL, 0},
    };
    sigmal_artifact *artifact = NULL;
    struct comparison test = {0};
    sigmal_delivery output = {&artifact, NULL, receive, &test};
    sigmal_status status = sigmal_build_typed_into(&request, NULL,
        (sigmal_bytes){tags, sizeof tags}, fields, 3, output);
    int ok = status == SIGMAL_OK && !test.calls && same_view(artifact, image);
    sigmal_artifact_release(artifact);
    if (!ok || target == SIGMAL_WASM32) return ok && !entry;
    if (!entry) return 0;

    typedef int16_t (*log_fn)(double (*)(void *, int8_t, uint16_t), void *,
                              double (*)(void *, int8_t), void *,
                              int16_t (*)(void *, uint16_t, double), void *,
                              uint32_t, int8_t, uint16_t);
    log_fn log = (log_fn)entry;
    struct samples current = {0}, cached = {0}, output_log = {0};
    for (uint32_t live = 0; live <= 1; ++live) {
        if (log(read_sample, &current, last_sample, &cached, record_sample, &output_log,
                live, -128, 65535) != -32768 ||
            current.calls != live || cached.calls != 1 || output_log.calls != live + 1 ||
            output_log.bits != (live ? UINT64_C(0x8000000000000000) : UINT64_C(0x7ff8000000000042)))
            return 0;
    }
    return 1;
}

int check_uefi(sigmal_bytes source, sigmal_bytes image, int console) {
    sigmal_request request = {0};
    request.source = source;
    request.operation = SIGMAL_LINK;
    request.target = SIGMAL_X86_64_UEFI;
    request.export_name = TEXT("run");
    request.arity = 1;
    const uint8_t tags[] = {SIGMAL_U64, SIGMAL_U64};
    sigmal_link_options options = {0};
    options.signature = (sigmal_bytes){tags, sizeof tags};
    options.output_bytes = image.len - 1;
    sigmal_artifact *artifact = NULL;
    struct comparison test = {0};
    sigmal_delivery output = {&artifact, NULL, receive, &test};
    if (console) {
        const uint8_t signature[] = {SIGMAL_U32, SIGMAL_U64};
        const sigmal_typed_binding field = {
            TEXT("outputChar"), SIGMAL_CALLBACK, {signature, sizeof signature}, NULL, 0
        };
        sigmal_status status = sigmal_build_typed_into(
            &request, NULL, options.signature, &field, 1, output);
        int ok = status == SIGMAL_OK && !test.calls && same_view(artifact, image);
        sigmal_artifact_release(artifact);
        return ok;
    }
    sigmal_status status = sigmal_link_into(&request, NULL, options, output);
    if (status != SIGMAL_REQUEST_FAILED || artifact || test.calls != 1 || !test.equal)
        return 0;
    options.output_bytes = image.len;
    status = sigmal_link_into(&request, NULL, options, output);
    int ok = status == SIGMAL_OK && test.calls == 1 && same_view(artifact, image);
    sigmal_artifact_release(artifact);
    return ok;
}

int check_scalar(int32_t target, const sigmal_bytes *cases, const uint8_t *entry) {
    sigmal_request request = {0};
    request.source = cases[0];
    request.operation = SIGMAL_LINK;
    request.target = target;
    request.export_name = TEXT("sampleOr");
    request.arity = 3;
    const uint8_t tags[] = { SIGMAL_U32, SIGMAL_U64, SIGMAL_FLOAT64, SIGMAL_FLOAT64 };
    sigmal_artifact *artifact = NULL;
    struct comparison test = {0};
    sigmal_delivery output = {&artifact, NULL, receive, &test};
    sigmal_status status = sigmal_build_scalars_into(&request, NULL,
        (sigmal_bytes){tags, sizeof tags}, output);
    int ok = status == SIGMAL_OK && !test.calls && same_view(artifact, cases[1]);
    sigmal_artifact_release(artifact);
    if (!ok || target == SIGMAL_WASM32) return ok && !entry;
    if (!entry) return 0;

    /* Only the C side uses the native double calling convention. */
    double (*sample)(uint32_t, uint64_t, double) = (double (*)(uint32_t, uint64_t, double))entry;
    const uint64_t patterns[] = {0, 1, 0x8000000000000000ULL, 0x7ff0000000000000ULL,
                                 0xfff0000000001234ULL, 0x7ff8000000005678ULL};
    const size_t count = sizeof patterns / sizeof *patterns;
    for (size_t i = 0; i < count; ++i) {
        double fallback;
        memcpy(&fallback, &patterns[i], sizeof fallback);
        uint64_t supplied = patterns[count - 1 - i];
        for (uint32_t present = 0; present <= 1; ++present) {
            double value = sample(present, supplied, fallback);
            uint64_t bits;
            memcpy(&bits, &value, sizeof bits);
            if (bits != (present ? supplied : patterns[i])) return 0;
        }
    }
    return 1;
}

struct offer_check {
    struct link_check error;
    sigmal_bytes image;
    const sigmal_request *request;
    void (*refuse)(void);
    int offers, equal;
};

static sigmal_status decline(void *ctx, sigmal_bytes bytes) {
    struct offer_check *check = ctx;
    check->offers++;
    sigmal_artifact *nested = NULL;
    sigmal_delivery delivery = {&nested, NULL, check_link, &check->error};
    check->equal = !sigmal_build_into(check->request, NULL, NULL, 0, delivery) &&
                   nested && same_view(nested, bytes);
    sigmal_artifact_release(nested);

    sigmal_request missing = *check->request;
    sigmal_object inputs[] = {missing.objects[0], {TEXT("provider"), NULL}};
    missing.objects = inputs;
    missing.object_count = 2;
    check->equal = check->equal && expect(&missing, SIGMAL_INPUT_MISSING, TEXT("")) &&
                   bytes.len == check->image.len &&
                   !memcmp(bytes.ptr, check->image.ptr, bytes.len);
    /* Declining and reporting it must work with no more Rust allocations. */
    check->refuse();
    return SIGMAL_REQUEST_FAILED;
}

static sigmal_request entry_request(int32_t target, sigmal_bytes source) {
    sigmal_request request = {0};
    request.operation = SIGMAL_OBJECT;
    request.source = source;
    request.target = target;
    request.export_name = TEXT("answer");
    request.import_u32 = TEXT("other");
    return request;
}

static int keep_artifacts(int32_t target, sigmal_bytes source, sigmal_bytes entry,
                          sigmal_bytes other, sigmal_bytes expected, void (*refuse)(void)) {
    sigmal_artifact *object = NULL, *first = NULL, *later = NULL;
    struct link_check test = {{0}, SIGMAL_INPUT_MISSING, 0, 0};
    sigmal_delivery delivery = {&object, NULL, check_link, &test};
    sigmal_request request = entry_request(target, source);
    int ok = 0;
    if (sigmal_build_into(&request, NULL, NULL, 0, delivery) || !object ||
        !same_view(object, entry))
        goto done;
    sigmal_bytes saved;
    saved.ptr = sigmal_artifact_view(object, &saved.len);
    if (!((uintptr_t)saved.ptr & 1))
        goto done;
    sigmal_object inputs[] = {{TEXT("entry"), &saved}, {TEXT("provider"), &other}};
    request.operation = SIGMAL_LINK_OBJECTS;
    request.source = request.import_u32 = TEXT("");
    request.objects = inputs;
    request.object_count = 2;
    delivery.out = &first;
    if (sigmal_build_into(&request, NULL, NULL, 0, delivery) || !first ||
        !same_view(first, expected))
        goto done;
    size_t length;
    const uint8_t *view = sigmal_artifact_view(first, &length);
    if ((uintptr_t)view % _Alignof(max_align_t))
        goto done;
    delivery.out = &later;
    inputs[1].contents = NULL;
    if (sigmal_build_into(&request, NULL, NULL, 0, delivery) != SIGMAL_INPUT_MISSING ||
        later || test.calls != 1 || !test.passed)
        goto done;
    inputs[1].contents = &other;
    if (sigmal_build_into(&request, NULL, NULL, 0, delivery) || !later ||
        !same_view(later, expected) || test.calls != 1)
        goto done;
    sigmal_artifact_release(later);
    later = NULL;
    struct offer_check borrowed = {
        {TEXT("artifact delivery declined"), SIGMAL_REQUEST_FAILED, 0, 0},
        expected, &request, refuse, 0, 0
    };
    delivery = (sigmal_delivery){NULL, decline, check_link, &borrowed};
    if (sigmal_build_into(&request, NULL, NULL, 0, delivery) != SIGMAL_REQUEST_FAILED ||
        borrowed.offers != 1 || !borrowed.equal || borrowed.error.calls != 1 ||
        !borrowed.error.passed)
        goto done;
    size_t len;
    ok = sigmal_artifact_view(first, &len) == view && len == length &&
         same_view(first, expected) && sigmal_artifact_view(object, &len) == saved.ptr &&
         len == saved.len && same_view(object, entry);
done:
    sigmal_artifact_release(later);
    sigmal_artifact_release(first);
    sigmal_artifact_release(object);
    return ok;
}

static int expect_allocation_failure(const sigmal_request *request, sigmal_bytes message) {
    struct link_check test = {message, SIGMAL_REQUEST_FAILED, 0, 0};
    sigmal_artifact *artifact = NULL;
    sigmal_delivery delivery = {&artifact, NULL, check_link, &test};
    sigmal_status status = sigmal_build_into(request, NULL, NULL, 0, delivery);
    int ok = status == SIGMAL_REQUEST_FAILED && !artifact && test.calls == 1 && test.passed;
    sigmal_artifact_release(artifact);
    return ok;
}

int check_handle_failure(void) {
    sigmal_request request = {0};
    request.source = TEXT("x : .machine.U32 = 42; x");
    request.operation = SIGMAL_IR;
    request.export_name = TEXT("answer");
    return expect_allocation_failure(&request, TEXT("cannot allocate artifact handle"));
}

int check_object_failure(int32_t target, const sigmal_bytes *source) {
    sigmal_request request = entry_request(target, *source);
    return expect_allocation_failure(&request, TEXT("cannot allocate backend reply"));
}

int check_output_failure(int32_t target, const sigmal_bytes *entry, const sigmal_bytes *other) {
    sigmal_object inputs[] = {{TEXT("entry"), entry}, {TEXT("provider"), other}};
    sigmal_request request = {0};
    request.operation = SIGMAL_LINK_OBJECTS;
    request.target = target;
    request.export_name = TEXT("answer");
    request.objects = inputs;
    request.object_count = 2;
    return expect_allocation_failure(&request, TEXT("cannot allocate link output"));
}

struct object_row {
    sigmal_bytes object;
    sigmal_status status;
    int reads;
};

static sigmal_status read_provider(void *ctx, sigmal_bytes key, sigmal_offer offer, void *sink) {
    struct object_row *row = ctx;
    if (key.len != 8 || memcmp(key.ptr, "provider", 8)) return SIGMAL_INPUT_MISSING;
    row->reads++;
    uint8_t chunk[17];
    for (size_t pos = 0; pos < row->object.len;) {
        size_t n = row->object.len - pos;
        if (n > sizeof chunk) n = sizeof chunk;
        memcpy(chunk, row->object.ptr + pos, n);
        if (offer(sink, (sigmal_bytes){chunk, n})) return SIGMAL_PROVIDER_FAILED;
        pos += n;
    }
    return row->status;
}

static int stream_object(const sigmal_request *request, sigmal_bytes object, sigmal_bytes image) {
    struct object_row row = {object, SIGMAL_PROVIDER_FAILED, 0};
    sigmal_link_options options = {0};
    options.read_object = read_provider;
    options.ctx = &row;
    options.provider_bytes = object.len;
    options.output_bytes = image.len;
    sigmal_artifact *owner = NULL;
    struct link_check test = {TEXT("object read failed"), SIGMAL_PROVIDER_FAILED, 0, 0};
    sigmal_delivery delivery = {&owner, NULL, check_link, &test};
    int ok = 0;
    if (sigmal_link_into(request, NULL, options, delivery) != SIGMAL_PROVIDER_FAILED ||
        owner || test.calls != 1 || !test.passed) goto done;
    row.status = SIGMAL_OK;
    test = (struct link_check){TEXT("output byte limit"), SIGMAL_REQUEST_FAILED, 0, 0};
    options.output_bytes--;
    if (sigmal_link_into(request, NULL, options, delivery) != SIGMAL_REQUEST_FAILED ||
        owner || test.calls != 1 || !test.passed) goto done;
    options.output_bytes++;
    ok = sigmal_link_into(request, NULL, options, delivery) == SIGMAL_OK &&
         same_view(owner, image) && test.calls == 1 && row.reads == 3;
done:
    sigmal_artifact_release(owner);
    return ok;
}

int check_external(int32_t target, const sigmal_bytes *cases, void (*refuse)(void)) {
    enum { SOURCE, ENTRY, GOOD, UNRELATED, IMAGE };
    sigmal_request request = entry_request(target, cases[SOURCE]);
    if (!expect(&request, SIGMAL_OK, cases[ENTRY]))
        return 0;

    sigmal_object inputs[] = {{TEXT("entry"), &cases[ENTRY]}, {TEXT("provider"), &cases[GOOD]}};
    request.operation = SIGMAL_LINK;
    request.objects = &inputs[1];
    request.object_count = 1;
    if (!expect(&request, SIGMAL_OK, cases[IMAGE]))
        return 0;
    inputs[1].contents = &cases[UNRELATED];
    if (!expect(&request, SIGMAL_REQUEST_FAILED, TEXT("")))
        return 0;
    inputs[1].contents = NULL;
    if (!expect(&request, SIGMAL_INPUT_MISSING, TEXT("")))
        return 0;
    inputs[1].contents = &cases[GOOD];
    if (!expect(&request, SIGMAL_OK, cases[IMAGE]))
        return 0;
    request.operation = SIGMAL_LINK_OBJECTS;
    request.source = request.import_u32 = TEXT("");
    request.objects = inputs;
    request.object_count = 2;
    if (!expect(&request, SIGMAL_OK, cases[IMAGE]))
        return 0;
    inputs[1].contents = NULL;
    if (!stream_object(&request, cases[GOOD], cases[IMAGE])) return 0;
    return keep_artifacts(target, cases[SOURCE], cases[ENTRY], cases[GOOD], cases[IMAGE], refuse);
}

int check_transfer(int32_t target, const sigmal_bytes *cases) {
    enum { SOURCE, PORTS, IMAGE };
    sigmal_request request = {0};
    sigmal_object provider = {TEXT("ports"), &cases[PORTS]};
    const sigmal_word_import calls[] = {
        {TEXT("finishTransfer"), 0}, {TEXT("sendWord"), 2}, {TEXT("samplePort"), 1}
    };
    request.source = cases[SOURCE];
    request.export_name = TEXT("transfer");
    request.arity = 2;
    request.target = target;
    request.operation = SIGMAL_LINK;
    request.objects = &provider;
    request.object_count = 1;
    struct link_check test = {cases[IMAGE], SIGMAL_OK, 0, 0};
    return sigmal_build_calls(&request, calls, 3, check_link, &test) == SIGMAL_OK &&
           test.calls == 1 && test.passed;
}

int check_machine(int32_t target, const sigmal_bytes *cases) {
    enum { RAM, DEVICE, DELTA, SECOND, ENTRY, PATCH, PATCH_IMAGE };
    const sigmal_binding scan[] = {
        {TEXT("scan"), SIGMAL_FOLD_U8, 0}, {TEXT("store"), SIGMAL_STORE_U8, 0}
    };
    const sigmal_binding memory[] = {
        {TEXT("load"), SIGMAL_LOAD_U8, 0}, {TEXT("store"), SIGMAL_STORE_U8, 0}
    };
    const sigmal_binding read = {TEXT("read"), SIGMAL_CALLBACK_U32, 0};
    sigmal_request request = {0};
    request.operation = SIGMAL_LINK;
    request.target = target;
    request.source = cases[RAM];
    request.export_name = TEXT("store_delta");
    struct link_check test = {cases[DELTA], SIGMAL_OK, 0, 0};
    if (sigmal_build_operations(&request, memory, 2, check_link, &test) != SIGMAL_OK ||
        test.calls != 1 || !test.passed)
        return 0;
    request.source = cases[PATCH];
    request.export_name = TEXT("patchDelta");
    request.arity = 3;
    test = (struct link_check){cases[PATCH_IMAGE], SIGMAL_OK, 0, 0};
    if (sigmal_build_operations(&request, scan, 2, check_link, &test) != SIGMAL_OK ||
        test.calls != 1 || !test.passed)
        return 0;
    request.arity = 0;
    request.source = cases[DEVICE];
    request.export_name = TEXT("read_second");
    test = (struct link_check){cases[SECOND], SIGMAL_OK, 0, 0};
    if (sigmal_build_operations(&request, &read, 1, check_link, &test) != SIGMAL_OK ||
        test.calls != 1 || !test.passed)
        return 0;
    sigmal_object input = {TEXT("entry"), &cases[ENTRY]};
    request.operation = SIGMAL_LINK_OBJECTS;
    request.source = TEXT("");
    request.objects = &input;
    request.object_count = 1;
    return expect(&request, SIGMAL_OK, cases[SECOND]);
}
