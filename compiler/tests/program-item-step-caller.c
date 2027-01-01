// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int itemStep(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                    size_t *, uint64_t *, size_t);
extern int sourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

#define SCRATCH_WORDS 8388608
static uint64_t scratch[SCRATCH_WORDS];
static uint8_t combined[4096], whole[4096];

static void put64(uint8_t *at, uint64_t value) {
    for (unsigned i = 0; i < 8; ++i) {
        at[i] = (uint8_t)value;
        value >>= 8;
    }
}
static uint64_t get64(const uint8_t *at) {
    uint64_t value = 0;
    for (unsigned i = 8; i != 0; --i)
        value = (value << 8) | at[i - 1];
    return value;
}
struct bound {
    uint8_t name[32], ty[128], proof[1024], kind;
    size_t name_size, ty_size, proof_size;
    uint64_t key, slot;
};
static size_t write_entry(uint8_t *at, const struct bound *b) {
    size_t pos = 0;
    put64(at + pos, b->key); pos += 8;
    put64(at + pos, b->slot); pos += 8;
    at[pos++] = b->kind;
    put64(at + pos, b->ty_size); pos += 8;
    memcpy(at + pos, b->ty, b->ty_size); pos += b->ty_size;
    put64(at + pos, b->name_size); pos += 8;
    memcpy(at + pos, b->name, b->name_size); pos += b->name_size;
    return pos;
}
static size_t make_frame(uint8_t *at, uint8_t tag, uint64_t count,
                         uint64_t cursor, const struct bound *newest,
                         const struct bound *older, const char *source,
                         size_t source_size) {
    uint8_t entries[512];
    size_t entry_size = 0, pos = 0;
    if (count > 0 && newest)
        entry_size += write_entry(entries + entry_size, newest);
    if (count > 1 && older)
        entry_size += write_entry(entries + entry_size, older);
    at[pos++] = tag;
    put64(at + pos, count); pos += 8;
    put64(at + pos, cursor); pos += 8;
    at[pos++] = 1; at[pos++] = 'n';
    put64(at + pos, entry_size); pos += 8;
    memcpy(at + pos, entries, entry_size); pos += entry_size;
    memcpy(at + pos, source, source_size); pos += source_size;
    return pos;
}
static int call(uint8_t tag, uint64_t count, uint64_t cursor,
                const struct bound *newest, const struct bound *older,
                const char *source, size_t source_size,
                uint8_t *out, size_t *out_size) {
    uint8_t input[1024];
    size_t length = make_frame(input, tag, count, cursor, newest, older,
                               source, source_size);
    return itemStep(input, length, 4096, out, 4096, out_size,
                    scratch, SCRATCH_WORDS);
}
static int parse_bound(const uint8_t *out, size_t length,
                       uint64_t end, struct bound *b) {
    if (length < 16 || get64(out) != end ||
        get64(out + 8) > sizeof(b->name))
        return 0;
    b->name_size = (size_t)get64(out + 8);
    if (length < 16 + b->name_size + 33)
        return 0;
    memcpy(b->name, out + 16, b->name_size);
    const uint8_t *p = out + 16 + b->name_size;
    size_t rest = length - 16 - b->name_size;
    b->key = get64(p);
    b->slot = get64(p + 8);
    b->kind = p[16];
    b->ty_size = (size_t)get64(p + 17);
    b->proof_size = (size_t)get64(p + 25);
    if (b->ty_size > sizeof(b->ty) ||
        b->proof_size > sizeof(b->proof) ||
        b->ty_size + b->proof_size != rest - 33)
        return 0;
    memcpy(b->ty, p + 33, b->ty_size);
    memcpy(b->proof, p + 33 + b->ty_size, b->proof_size);
    return 1;
}
int check_item_step(void) {
    static const char first[] = "N=.n;";
    static const char second[] = "f=\\ (x : N) -> N = x;";
    static const char final[] = "f 24";
    static const char full[] = "N=.n;f=\\ (x : N) -> N = x;f 24";
    const uint64_t one_end = sizeof(first) - 1;
    const uint64_t two_end = one_end + sizeof(second) - 1;
    const uint64_t all_end = two_end + sizeof(final) - 1;
    struct bound n = {0}, f = {0};
    uint8_t out[4096], input[1024];
    size_t length = 0;
    if (call(1, 0, 0, NULL, NULL, first, sizeof(first) - 1,
             out, &length) != 0 ||
        !parse_bound(out, length, one_end, &n) ||
        n.key != 0 || n.slot != 0 || n.name_size != 1 || n.name[0] != 'N')
        return 1;
    if (call(1, 0, 0, NULL, NULL, "&{ N; }=.n;", 11,
             out, &length) != 4 || length != 1 || out[0] != 2 ||
        call(1, 1, one_end, &n, NULL, "&{ N; }=.n;", 11,
             out, &length) != 4 || length != 1 || out[0] != 6)
        return 54;
    if (call(1, 1, one_end, &n, NULL, second, sizeof(second) - 1,
             out, &length) != 0 ||
        !parse_bound(out, length, two_end, &f) ||
        f.key != one_end || f.slot != 1 ||
        f.name_size != 1 || f.name[0] != 'f')
        return 2;
    if (call(0, 2, two_end, &f, &n, final, sizeof(final) - 1,
             out, &length) != 0 ||
        length < 32 || get64(out) != all_end || get64(out + 8) != 0)
        return 3;
    const uint8_t *packet = out + 16;
    size_t packet_size = length - 16;
    if (packet_size < 16 ||
        get64(packet) > packet_size - 16 ||
        get64(packet + 8) > packet_size - 16)
        return 4;
    size_t head = (size_t)get64(packet);
    size_t tail = (size_t)get64(packet + 8);
    if (head + tail != packet_size - 16 ||
        head + n.proof_size + f.proof_size + tail > sizeof(combined))
        return 5;
    size_t pos = 0;
    memcpy(combined + pos, packet + 16, head); pos += head;
    memcpy(combined + pos, n.proof, n.proof_size); pos += n.proof_size;
    memcpy(combined + pos, f.proof, f.proof_size); pos += f.proof_size;
    memcpy(combined + pos, packet + 16 + head, tail); pos += tail;
    input[0] = 0; input[1] = 1; input[2] = 'n';
    memcpy(input + 3, full, sizeof(full) - 1);
    size_t whole_size = 0;
    if (sourceCheck(input, 3 + sizeof(full) - 1, 4096,
                    whole, sizeof(whole), &whole_size,
                    scratch, SCRATCH_WORDS) != 0 ||
        whole_size != pos || memcmp(whole, combined, pos) != 0)
        return 6;
    if (call(1, 1, one_end, &n, NULL, "f=1;b", 5,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 7;
    if (call(0, 1, one_end, &n, NULL, "f=1;", 4,
             out, &length) != 4 || length != 1 || out[0] != 1)
        return 8;
    if (call(1, 1, one_end, &n, NULL, "N=2;", 4,
             out, &length) != 4 || length != 1 || out[0] != 6)
        return 9;
    if (call(2, 2, two_end, &f, &n, "", 0,
             out, &length) != 4 || length != 1 || out[0] != 251)
        return 10;
    if (call(0, 2, two_end, &f, &n, "f 24", 4,
             out, &length) != 0)
        return 11;
    static const char second_multi[] =
        "f=(\\ (x : N) (y : N) -> N = x);";
    const uint64_t multi_end = one_end + sizeof(second_multi) - 1;
    struct bound multi_f = {0};
    if (call(1, 1, one_end, &n, NULL,
             second_multi, sizeof(second_multi) - 1,
             out, &length) != 0 ||
        !parse_bound(out, length, multi_end, &multi_f) ||
        multi_f.key != one_end || multi_f.slot != 1)
        return 47;
    if (call(0, 2, multi_end, &multi_f, &n, "f 1 2", 5,
             out, &length) != 0)
        return 48;
    if (call(0, 1, one_end, &n, NULL, "", 0,
             out, &length) != 0 ||
        length < 32 || get64(out) != one_end || get64(out + 8) != 0)
        return 12;
    if (call(0, 2, two_end, &f, &n, "N", 1,
             out, &length) != 0)
        return 13;
    if (call(1, 2, two_end, &f, &n, "N=2;", 4,
             out, &length) != 4 || length != 1 || out[0] != 6)
        return 14;
    if (call(1, 1, one_end, &n, NULL, "f=x;", 4,
             out, &length) != 4 || length != 1 || out[0] != 5)
        return 15;
    if (call(1, 2, two_end, &f, NULL, "x=2;", 4,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 16;
    if (call(0, 2, two_end, &n, &f, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 17;
    if (call(1, 1, one_end, &n, NULL, "f=1; ", 5,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 18;
    if (call(1, 1, one_end, &n, NULL, "f=1;f=2;", 8,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 19;
    if (call(1, 1, one_end, &n, NULL, "f=1", 3,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 20;
    if (call(1, 1, one_end, &n, NULL, "f=);", 4,
             out, &length) != 4 || length != 1 || out[0] != 1)
        return 49;
    static const char whole_malformed[] = "N=.n;f=);";
    input[0] = 0; input[1] = 1; input[2] = 'n';
    memcpy(input + 3, whole_malformed, sizeof(whole_malformed) - 1);
    if (sourceCheck(input, 3 + sizeof(whole_malformed) - 1, 4096,
                    out, sizeof(out), &length, scratch, SCRATCH_WORDS) != 4 ||
        length != 1 || out[0] != 1)
        return 50;
    if (call(1, 1, one_end, &n, NULL, "f=(", 3,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 51;
    if (call(0, 1, one_end, &n, NULL, "f=(", 3,
             out, &length) != 4 || length != 1 || out[0] != 1)
        return 52;
    if (call(1, 1, one_end, &n, NULL, ";", 1,
             out, &length) != 4 || length != 1 || out[0] != 1)
        return 53;
    static const char whole_bare[] = "N=.n;;";
    input[0] = 0; input[1] = 1; input[2] = 'n';
    memcpy(input + 3, whole_bare, sizeof(whole_bare) - 1);
    if (sourceCheck(input, 3 + sizeof(whole_bare) - 1, 4096,
                    out, sizeof(out), &length, scratch, SCRATCH_WORDS) != 4 ||
        length != 1 || out[0] != 1)
        return 55;
    static const char inner_arm[] = "f=^ N {Zero=>0;";
    if (call(1, 1, one_end, &n, NULL, inner_arm, sizeof(inner_arm) - 1,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 54;
    const uint64_t high = UINT64_C(0x100000003);
    struct bound high_n = {0};
    if (call(1, 0, high, NULL, NULL, first, sizeof(first) - 1,
             out, &length) != 0 ||
        !parse_bound(out, length, high + one_end, &high_n) ||
        high_n.key != high || high_n.slot != 0)
        return 21;
    if (call(0, 1, high + one_end, &high_n, NULL, "N", 1,
             out, &length) != 0)
        return 22;
    size_t input_size = make_frame(input, 1, 0, 0, NULL, NULL,
                                   first, sizeof(first) - 1);
    out[0] = 91;
    if (itemStep(input, input_size, 4096, out, 1, &length,
                 scratch, SCRATCH_WORDS) != 3 ||
        length <= 1 || out[0] != 91 ||
        itemStep(input, input_size, 4096, out, sizeof(out), &length,
                 scratch, SCRATCH_WORDS) != 0)
        return 23;
    static const char spaced[] = " \tN=.n;";
    struct bound spaced_n = {0};
    int spaced_status = call(1, 0, 0, NULL, NULL, spaced,
                             sizeof(spaced) - 1, out, &length);
    if (spaced_status != 0)
        return 24 + spaced_status + (length == 1 ? out[0] : 0);
    if (!parse_bound(out, length, sizeof(spaced) - 1, &spaced_n) ||
        spaced_n.key != 2 || spaced_n.name_size != 1 ||
        spaced_n.name[0] != 'N')
        return 30;
    static const char commented[] = ":: note; not an item\nN=.n;";
    struct bound commented_n = {0};
    if (call(1, 0, 0, NULL, NULL, commented, sizeof(commented) - 1,
             out, &length) != 0 ||
        !parse_bound(out, length, sizeof(commented) - 1, &commented_n) ||
        commented_n.key != sizeof(":: note; not an item\n") - 1)
        return 31;
    if (call(0, 2, two_end, &f, &n, "f 24 ", 5,
             out, &length) != 0)
        return 32;
    if (call(1, 1, one_end, &n, NULL, "f=1 ", 4,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 33;
    if (call(1, 1, one_end, &n, NULL, "", 0,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 34;
    if (call(1, 0, 0, NULL, NULL, "x : Nat = 1;", 12,
             out, &length) != 4 || length != 1 || out[0] != 2)
        return 35;
    if (call(0, 0, 0, NULL, NULL, "a=1", 3,
             out, &length) != 4 || length != 1 || out[0] != 1)
        return 36;
    struct bound malformed = f;
    malformed.ty_size = 0;
    if (call(0, 2, two_end, &malformed, &n, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 8)
        return 37;
    malformed = f;
    malformed.ty[malformed.ty_size++] = 0;
    if (call(0, 2, two_end, &malformed, &n, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 8)
        return 38;
    malformed = f;
    malformed.kind = 2;
    if (call(0, 2, two_end, &malformed, &n, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 8)
        return 39;
    malformed = f;
    malformed.key = two_end;
    if (call(0, 2, two_end, &malformed, &n, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 40;
    malformed = n;
    malformed.name_size = 10;
    if (call(0, 2, two_end, &f, &malformed, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 41;
    malformed = n;
    malformed.name[0] = 'f';
    if (call(0, 2, two_end, &f, &malformed, "f", 1,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 42;
    input_size = make_frame(input, 0, 2, two_end, &f, &n, "f", 1);
    put64(input + 19, get64(input + 19) + 1);
    if (itemStep(input, input_size, 4096, out, sizeof(out), &length,
                 scratch, SCRATCH_WORDS) != 4 ||
        length != 1 || out[0] != 253)
        return 43;
    if (call(3, 0, 0, NULL, NULL, "", 0,
             out, &length) != 4 || length != 1 || out[0] != 253)
        return 44;
    if (itemStep(input, 0, 4096, out, sizeof(out), &length,
                 scratch, SCRATCH_WORDS) != 4 ||
        length != 1 || out[0] != 253)
        return 45;
    if (call(1, 0, UINT64_MAX - 2, NULL, NULL,
             first, sizeof(first) - 1, out, &length) != 4 ||
        length != 1 || out[0] != 253)
        return 46;
    static const char recursive[] = "f=\\ (x:N)->N= f x;";
    if (call(1, 1, one_end, &n, NULL, recursive,
             sizeof(recursive) - 1, out, &length) != 4 ||
        length != 1 || out[0] != 2)
        return 47;
    return 0;
}
int main(void) { return check_item_step(); }
