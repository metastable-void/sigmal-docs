// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#ifdef SIGMAL_PROOF_OUTPUT
#include <stdio.h>
#include <stdlib.h>
#endif

extern int sourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

static uint64_t scratch[4194305];
#define SCRATCH_WORDS 4194304

static int call(const char *name, const char *source, uint32_t allowance,
                uint8_t *output, size_t capacity, size_t *length) {
    uint8_t input[512];
    static const char prelude[] = "Nat=.nat;";
    size_t name_size = 0, source_size = 0;
    while (name[name_size] != '\0')
        ++name_size;
    while (source[source_size] != '\0')
        ++source_size;
    if (name_size > 255 ||
        name_size + source_size + sizeof(prelude) + 1 > sizeof(input))
        return -1;
    input[0] = 0;
    input[1] = (uint8_t)name_size;
    for (size_t i = 0; i < name_size; ++i)
        input[2 + i] = (uint8_t)name[i];
    for (size_t i = 0; i < sizeof(prelude) - 1; ++i)
        input[2 + name_size + i] = (uint8_t)prelude[i];
    for (size_t i = 0; i < source_size; ++i)
        input[2 + name_size + sizeof(prelude) - 1 + i] = (uint8_t)source[i];
    return sourceCheck(input, 1 + name_size + sizeof(prelude) + source_size,
                       allowance, output, capacity, length, scratch,
                       SCRATCH_WORDS);
}

static int cbor_head(const uint8_t *bytes, size_t length, size_t *at,
                     uint8_t *major, uint64_t *n) {
    if (*at >= length)
        return 0;
    uint8_t lead = bytes[(*at)++];
    *major = lead >> 5;
    uint8_t extra = lead & 31;
    if (extra < 24) {
        *n = extra;
        return 1;
    }
    size_t count = extra == 24 ? 1 : extra == 25 ? 2 :
                   extra == 26 ? 4 : extra == 27 ? 8 : 0;
    if (!count || count > length - *at)
        return 0;
    *n = 0;
    for (size_t i = 0; i < count; ++i)
        *n = (*n << 8) | bytes[(*at)++];
    return 1;
}

static int skip_cbor(const uint8_t *bytes, size_t length, size_t *at,
                     unsigned depth) {
    uint8_t major;
    uint64_t n;
    if (depth > 64 || !cbor_head(bytes, length, at, &major, &n))
        return 0;
    if (major == 0)
        return 1;
    if (major == 2 || major == 3) {
        if (n > length - *at)
            return 0;
        *at += (size_t)n;
        return 1;
    }
    if (major != 4 || n > length - *at)
        return 0;
    for (uint64_t i = 0; i < n; ++i)
        if (!skip_cbor(bytes, length, at, depth + 1))
            return 0;
    return 1;
}

static int equal_bytes(const uint8_t *left, const uint8_t *right,
                       size_t length) {
    for (size_t i = 0; i < length; ++i)
        if (left[i] != right[i])
            return 0;
    return 1;
}

static int succeeds(const char *source, const uint8_t *expected,
                    size_t expected_size) {
    static const uint8_t prefix[] =
        "\x88\x6csigmal-proof\x02\x65" "first\x80\x82"
        "\x82\x67profile\x63Nat\x82\x67profile\x64Unit";
    uint8_t output[4096];
    size_t length = 0;
    if (call("nat", source, 100, output, sizeof(output), &length) != 0 ||
        length <= sizeof(prefix) - 1 ||
        !equal_bytes(output, prefix, sizeof(prefix) - 1))
        return 0;
    size_t at = sizeof(prefix) - 1;
    uint8_t major;
    uint64_t definitions;
    if (!cbor_head(output, length, &at, &major, &definitions) || major != 4)
        return 0;
    for (uint64_t i = 0; i < definitions; ++i)
        if (!skip_cbor(output, length, &at, 0))
            return 0;
    size_t claim = at;
    return skip_cbor(output, length, &at, 0) &&
           at - claim == expected_size &&
           equal_bytes(output + claim, expected, expected_size) &&
           skip_cbor(output, length, &at, 0) && at == length;
}

static int fails(const char *source, uint8_t code) {
    uint8_t output[32];
    size_t length = 0;
    return call("nat", source, 100, output, sizeof(output), &length) == 4 &&
           length == 1 && output[0] == code;
}

static void deep_source(char *out, const char *tail) {
    size_t at = 0;
    for (const char *p = "T=Nat"; *p; ++p)
        out[at++] = *p;
    for (unsigned i = 0; i < 60; ++i)
        for (const char *p = "->Nat"; *p; ++p)
            out[at++] = *p;
    for (const char *p = tail; *p; ++p)
        out[at++] = *p;
    out[at] = '\0';
}

int check_source_check(void) {
    static const uint8_t function[] = {0x83, 3, 0x82, 10, 0,
                                       0x82, 10, 0};
    static const uint8_t higher[] = {0x83, 3, 0x83, 3,
                                     0x82, 10, 0, 0x82, 10, 0,
                                     0x82, 10, 0};
    static const uint8_t nested[] = {0x83, 3, 0x83, 3,
                                     0x82, 10, 0, 0x82, 10, 0,
                                     0x83, 3, 0x82, 10, 0, 0x82, 10, 0};
    static const uint8_t captured[] = {0x83, 3, 0x82, 10, 0,
                                       0x83, 3, 0x82, 10, 0, 0x82, 10, 0};
    static const uint8_t captured3[] = {0x83, 3, 0x82, 10, 0,
                                        0x83, 3, 0x82, 10, 0,
                                        0x83, 3, 0x82, 10, 0, 0x82, 10, 0};
    static const uint8_t base[] = {0x82, 10, 0};
    static const uint8_t type[] = {0x82, 2, 0};
    static const uint8_t unit[] = {0x82, 10, 1};
    uint8_t output[32];
    size_t length = 0;
    static const uint8_t two_key_frame[] = {
        1, 1, 'a', 3, 'z', 'z', '9', ' ', ' ', ' ', '7'
    };
    if (sourceCheck(two_key_frame, sizeof(two_key_frame), 8192,
                    output, sizeof(output), &length, scratch,
                    SCRATCH_WORDS) != 4 ||
        length != 1 || output[0] != 2)
        return 130;
    if (!succeeds("\\ (x : Nat) -> Nat = x", function, sizeof(function)))
        return 1;
    if (!succeeds("Nat", type, sizeof(type)) ||
        !succeeds("Nat -> Nat", type, sizeof(type)) ||
        !succeeds("0", base, sizeof(base)))
        return 12;
    if (!succeeds("A=Nat;id=\\ (x : A) -> A = x;id 3",
                  base, sizeof(base)) ||
        !succeeds("A=Nat;A -> A", type, sizeof(type)) ||
        !succeeds("f=\\ (x : Nat) -> Nat = x;",
                  unit, sizeof(unit)))
        return 19;
    if (!fails("A=0;\\ (x : A) -> Nat = x", 7) ||
        !fails("f=\\ (x : Nat) -> Nat = Nat;f", 7) ||
        !fails("a=b;b=0;a", 5) ||
        !fails("a=0;a=1;a", 6) ||
        !fails("&{ Zero; } = .nat; Zero", 2) ||
        !fails("R=&{ A : Nat; };R", 2) ||
        !fails("$ { 0 }", 2) ||
        !fails("Nat.Nil", 2) ||
        !fails("18446744073709551616", 2))
        return 20;
    {
        const char *growing = "A=Nat;B=A->A;C=B->B;D=C->C;E=D->D;F=E->E;F";
        if (call("nat", growing, 62, output, sizeof(output), &length) != 4 ||
            length != 1 || output[0] != 3 ||
            call("nat", "A=Nat;B=A->A;C=B->B;D=C->C;E=D->D;"
                        "F=E->E;f=\\ (x : F) -> F = x;f",
                 126, output, sizeof(output), &length) != 4 ||
            length != 1 || output[0] != 3 ||
            !succeeds(growing, type, sizeof(type)))
            return 21;
    }
    {
        char deep[512];
        deep_source(deep, ";U=T->Nat;V=U->Nat;W=V->Nat;W");
        int status = call("nat", deep, 300, output, sizeof(output), &length);
        if (status != 4)
            return 30 + status;
        if (length != 1)
            return 31;
        if (output[0] != 4)
            return 100 + output[0];
    }
    if (!succeeds("\\ (f : Nat -> Nat) -> Nat = f 0",
                  higher, sizeof(higher)))
        return 2;
    if (!succeeds("(\\ (x : Nat) -> Nat = x) 0", base, sizeof(base)))
        return 3;
    if (!succeeds("\\ (x : Nat -> Nat) -> Nat -> Nat = "
                  "\\ (y : Nat) -> Nat = y", nested, sizeof(nested)))
        return 4;
    if (!succeeds("\\ (x : Nat -> Nat) -> Nat -> Nat = "
                  "\\ (x : Nat) -> Nat = x", nested, sizeof(nested)) ||
        !succeeds("\\ (x : Nat) -> Nat -> Nat = "
                  "\\ (y : Nat) -> Nat = x", captured, sizeof(captured)))
        return 15;
    if (!succeeds("\\ (x : Nat) (y : Nat) -> Nat = x",
                  captured, sizeof(captured)) ||
        !succeeds("\\ (x : Nat) (y : Nat) -> Nat = y",
                  captured, sizeof(captured)) ||
        !succeeds("f=\\ (x : Nat) (y : Nat) -> Nat = x;f 1 2",
                  base, sizeof(base)))
        return 23;
    if (!succeeds("\\ (x : Nat) (y : Nat) (z : Nat) -> Nat = x",
                  captured3, sizeof(captured3)))
        return 25;
    if (!succeeds("(\\ (x : Nat) (y : Nat) -> Nat = x) 1 2",
                  base, sizeof(base)) ||
        !succeeds("f=(\\ (x : Nat) (y : Nat) -> Nat = x);f 1 2",
                  base, sizeof(base)))
        return 26;
    if (!fails("\\ (x : Nat) (y : Nat) -> Nat -> Nat = x", 7) ||
        !fails("\\ (Nat : Nat) (x : Nat) -> Nat = 0", 7))
        return 24;
    if (!fails("\\ (x : Nat) -> Nat -> Nat = x", 7))
        return 5;
    if (!fails("\\ (Nat : Nat) -> Nat = 0", 7))
        return 13;
    if (!fails("Nat 0", 7) || !fails("0 Nat", 7) ||
        !fails("(\\ (x : Nat) -> Nat = x) Nat", 7) ||
        !fails("\\ (x : \\ (y : Nat) -> Nat = y) -> Nat = 0", 7))
        return 16;
    if (!fails("\\ (x : Nat) -> Nat)", 1))
        return 17;
    if (!fails("\\ (_ : Nat) -> Nat = 0", 2)) {
        int status = call("nat", "\\ (_ : Nat) -> Nat = 0", 100,
                          output, sizeof(output), &length);
        return status == 4 && length == 1 ? 100 + output[0] : 14;
    }
    if (!fails("\\ (x : x) -> Nat = 0", 5) ||
        !fails("(\\ (x : Nat) -> Nat = x) x", 5))
        return 6;
    if (call("N", "\\ (x : Nat) -> Nat = x", 100, output,
             sizeof(output), &length) != 4 ||
        length != 1 || output[0] != 5)
        return 7;
    if (call("int", "0", 100, output,
             sizeof(output), &length) != 4 ||
        length != 1 || output[0] != 5)
        return 22;
    if (call("nat", "\\ (x : Nat) -> Nat = x", 10, output,
             sizeof(output), &length) != 4 ||
        length != 1 || output[0] != 3)
        return 8;
    output[0] = 99;
    output[1] = 88;
    if (call("nat", "\\ (x : Nat) -> Nat = x", 100, output, 2,
             &length) != 3 || length <= 2 ||
        output[0] != 99 || output[1] != 88)
        return 9;
    {
        const uint8_t failed[] = {2};
        scratch[524288] = UINT64_C(0x123456789abcdef0);
        if (sourceCheck(failed, sizeof(failed), 100, output, sizeof(output),
                        &length, scratch, 524288) != 4 ||
            length != 1 || output[0] != 251)
            return 10;
    }
    {
        const uint8_t short_name[] = {0, 2, 'N'};
        if (sourceCheck(short_name, sizeof(short_name), 100, output,
                        sizeof(output), &length, scratch, 524288) != 4 ||
            length != 1 || output[0] != 253)
            return 18;
    }
    if (!fails("^ 0 { Zero => 0; S k => k; }", 2))
        return 97;
    return scratch[524288] == UINT64_C(0x123456789abcdef0) ? 0 : 11;
}

#ifdef SIGMAL_PROOF_OUTPUT
int main(int argc, char **argv) {
    static const char *cases[] = {
        "0", "23", "24", "255", "256", "65535", "65536",
        "4294967296", "18446744073709551615",
        "id=\\ (x : Nat) -> Nat = x;id",
        "id=\\ (x : Nat) -> Nat = x;id 24",
        "A=Nat;id=\\ (x : A) -> A = x;id 3",
        "\\ (x : Nat) -> Nat = x",
        "a00=0;a01=0;a02=0;a03=0;a04=0;a05=0;a06=0;a07=0;"
        "a08=0;a09=0;a10=0;a11=0;a12=0;a13=0;a14=0;a15=0;"
        "a16=0;a17=0;a18=0;a19=0;a20=0;a21=0;a22=0;a23=23;a23",
        "\\ (x : Nat) -> Nat -> Nat = \\ (y : Nat) -> Nat = x",
        "\\ (x : Nat -> Nat) -> Nat -> Nat = \\ (x : Nat) -> Nat = x",
        "Nat -> Nat",
        "",
        "Nat",
        "(\\ (x : Nat) -> Nat = x) 24",
        "4294967295",
        "\\ (x : Nat) (y : Nat) -> Nat = x",
        "\\ (x : Nat) (y : Nat) -> Nat = y",
    };
    char *end;
    if (argc != 2)
        return 1;
    unsigned long index = strtoul(argv[1], &end, 10);
    unsigned long count = sizeof(cases) / sizeof(cases[0]);
    if (*end != '\0' || index > count)
        return 1;
    char deep[512];
    const char *source = index < count ? cases[index] : deep;
    if (index == count)
        deep_source(deep, ";U=T->Nat;V=U->Nat;V");
    uint8_t output[4096];
    size_t length = 0;
    int status = call("nat", source, 300,
                      output, sizeof(output), &length);
    if (status != 0)
        return status == 4 && length == 1 ? 100 + output[0] : 10 + status;
    return fwrite(output, 1, length, stdout) == length ? 0 : 3;
}
#elif !defined(SIGMAL_WASM)
int main(void) { return check_source_check(); }
#endif
