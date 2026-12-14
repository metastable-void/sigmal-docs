#include <stddef.h>
#include <stdint.h>

typedef void (*Value)(void *, const uint8_t *, size_t);
typedef void (*Diagnostic)(void *, size_t, size_t, const uint8_t *, size_t);
extern int32_t fixture_read_identity(const uint8_t *, size_t, void *, Value, Diagnostic);

extern int32_t fixture_check_identity(const uint8_t *, size_t, uint32_t, uint32_t, void *, Value);

struct Source { unsigned unit, revision; const uint8_t *bytes; size_t len; };
struct Location { unsigned unit, revision; size_t start, end; };
struct Host {
    struct Source source;
    struct Location saved;
    const uint8_t *expected_term;
    size_t term_len;
    unsigned values, diagnostics;
    int mismatch;
};

static int bytes_equal(const uint8_t *left, const uint8_t *right, size_t len)
{
    for (size_t i = 0; i < len; ++i)
        if (left[i] != right[i])
            return 0;
    return 1;
}

static void value(void *context, const uint8_t *bytes, size_t len)
{
    struct Host *host = context;
    ++host->values;
    if (len != host->term_len || !bytes_equal(bytes, host->expected_term, len))
        host->mismatch = 1;
}

static void diagnostic(void *context, size_t start, size_t end, const uint8_t *message, size_t len)
{
    struct Host *host = context;
    ++host->diagnostics;
    host->saved = (struct Location){host->source.unit, host->source.revision, start, end};
    if (message == NULL || len == 0 || start > end || end > host->source.len)
        host->mismatch = 1;
}

static int excerpt(struct Location loc, struct Source source, const uint8_t *expected, size_t len)
{
    if (source.unit != loc.unit || source.revision != loc.revision ||
        loc.start > loc.end || loc.end > source.len || loc.end - loc.start != len)
        return 0;
    return bytes_equal(source.bytes + loc.start, expected, len);
}

static int run(struct Host *host, struct Source source)
{
    host->source = source;
    host->values = host->diagnostics = 0;
    int status = fixture_read_identity(source.bytes, source.len, host, value, diagnostic);
    if (host->mismatch || host->values != (status == 0) || host->diagnostics != (status == 1))
        return -1;
    return status;
}

int32_t check_identity_reader(const uint8_t *input, size_t len, const uint8_t *term, size_t term_len)
{
    struct Host host = {.expected_term = term, .term_len = term_len};
    if (run(&host, (struct Source){1, 0, input, len}) != 0)
        return 1;

    static const uint8_t old[] = "\xef\xbb\xbf" "U = #{ Z; };\r\n" "\xe2\x80\x83" "U.Bad";
    static const uint8_t revised[] = "\xef\xbb\xbf" "U = #{ Z; };\r\n" "\xe2\x80\x83" "U.Z  ";
    struct Source pinned = {2, 17, old, sizeof old - 1};
    if (run(&host, pinned) != 1 || host.saved.start != 22 || host.saved.end != 25)
        return 2;
    struct Location saved = host.saved;

    static const uint8_t truncated[] = {'(', 0xf0, 0x9f};
    struct Source more = {2, 18, truncated, sizeof truncated};
    if (run(&host, more) != 1 || host.saved.start != 1 || host.saved.end != 3)
        return 3;
    more.len = 1;
    more.revision = 19;
    if (run(&host, more) != 1 || host.saved.start != 1 || host.saved.end != 1)
        return 4;

    struct Source latest = {2, 20, revised, sizeof revised - 1};
    struct Source different_unit = {3, 17, old, sizeof old - 1};
    static const uint8_t bad_key[] = "Bad", latest_key[] = "Z  ";
    if (!excerpt(saved, pinned, bad_key, sizeof bad_key - 1) ||
        excerpt(saved, latest, latest_key, sizeof latest_key - 1) ||
        excerpt(saved, different_unit, bad_key, sizeof bad_key - 1))
        return 5;

    // Each call supplies a complete unit from a prefix of one row without a terminator.
    static const uint8_t row[] = {'$', '{', '0', '}', 0xe2, 0x80, 0x83, 0xff};
    static const uint8_t universe[] = "reading [] (U 0)";
    host = (struct Host){.expected_term = universe, .term_len = sizeof universe - 1};
    if (run(&host, (struct Source){4, 1, row, 4}) != 0)
        return 6;
    if (run(&host, (struct Source){4, 2, row, 6}) != 1 || host.saved.start != 4 || host.saved.end != 6)
        return 7;
    if (run(&host, (struct Source){4, 3, row, 8}) != 1 || host.saved.start != 7 || host.saved.end != 8)
        return 8;
    if (run(&host, (struct Source){4, 4, row, 7}) != 0)
        return 9;

    // A zero byte inside a comment does not end the supplied slice.
    static const uint8_t comment[] = {':', ':', 0, '\n', '$', '{', '0', '}', 0xff};
    if (run(&host, (struct Source){5, 1, comment, 8}) != 0)
        return 10;
    if (run(&host, (struct Source){5, 2, comment, 9}) != 1 || host.saved.start != 8 || host.saved.end != 9)
        return 11;

    static const uint8_t empty_result[] = "reading [] (profileUnit 0)";
    host = (struct Host){.expected_term = empty_result, .term_len = sizeof empty_result - 1};
    if (run(&host, (struct Source){6, 1, NULL, 0}) != 0 ||
        run(&host, (struct Source){6, 2, row, 0}) != 0)
        return 12;
    return 0;
}

int32_t check_identity_replay(const uint8_t *input, size_t len,
                              const uint8_t *bad, size_t bad_len,
                              const uint8_t *pair, size_t pair_len)
{
    static const uint8_t limit[] = "Incomplete", ill[] = "IllTyped", wrong[] = "WrongClaim";
    static const uint8_t unsupported[] = "Unsupported", invalid[] = "InvalidUtf8", broken[] = {0xff};
    static const uint8_t too_big[513] = {0}, bound[] = "FixtureLimit";
    const struct Trial {
        const uint8_t *source;
        size_t len;
        uint32_t endpoint, allowance;
        int32_t status;
        const uint8_t *expected;
        size_t size;
    } trials[] = {
        {input, len, 0, 0, 2, limit, sizeof limit - 1},
        {input, len, 1, 1024, 1, wrong, sizeof wrong - 1},
        {bad, bad_len, 0, 1024, 1, ill, sizeof ill - 1},
        {input, len, 2, 1024, 5, unsupported, sizeof unsupported - 1},
        {broken, sizeof broken, 0, 1024, 1, invalid, sizeof invalid - 1},
        {too_big, sizeof too_big, 0, UINT32_MAX, 5, bound, sizeof bound - 1},
        {input, len, 0, 1024, 0, pair, pair_len},
    };
    for (size_t i = 0; i < sizeof trials / sizeof trials[0]; ++i) {
        const struct Trial *t = &trials[i];
        struct Host host = {.expected_term = t->expected, .term_len = t->size};
        int32_t status = fixture_check_identity(t->source, t->len, t->endpoint,
                                                t->allowance, &host, value);
        if (status != t->status || host.mismatch || host.values != 1)
            return (int32_t)i + 1;
    }
    return 0;
}
