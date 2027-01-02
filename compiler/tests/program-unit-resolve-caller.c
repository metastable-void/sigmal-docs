// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int unitResolve(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                       size_t *, uint64_t *, size_t);

static uint64_t scratch[524289];

static uint64_t word(const uint8_t *bytes) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static int row(const uint8_t *bytes, size_t index, uint8_t kind,
               uint64_t first, uint64_t end) {
    const uint8_t *item = bytes + 17 * index;
    return item[0] == kind && word(item + 1) == first && word(item + 9) == end;
}

static int run_key(const char *key, const char *source, uint8_t tag,
                   uint32_t allowance, uint8_t *output, size_t *length) {
    uint8_t input[512];
    size_t key_size = 0, size = 0;
    while (key[key_size] != '\0')
        ++key_size;
    while (source[size] != '\0')
        ++size;
    if (key_size > 255 || size + key_size + 2 > sizeof(input))
        return -1;
    input[0] = tag;
    input[1] = (uint8_t)key_size;
    for (size_t i = 0; i < key_size; ++i)
        input[i + 2] = (uint8_t)key[i];
    for (size_t i = 0; i < size; ++i)
        input[i + key_size + 2] = (uint8_t)source[i];
    return unitResolve(input, size + key_size + 2, allowance, output,
                       4096, length, scratch, 524288);
}

static int run(const char *source, uint8_t tag, uint32_t allowance,
               uint8_t *output, size_t *length) {
    return run_key("", source, tag, allowance, output, length);
}

static int run_two_tag(uint8_t tag, const char *first, const char *second,
                       const char *source, uint8_t *output, size_t *length) {
    uint8_t input[512];
    size_t a = 0, b = 0, size = 0;
    while (first[a] != '\0')
        ++a;
    while (second[b] != '\0')
        ++b;
    while (source[size] != '\0')
        ++size;
    if (a > 255 || b > 255 || a + b + size + 3 > sizeof(input))
        return -1;
    input[0] = tag;
    input[1] = (uint8_t)a;
    for (size_t i = 0; i < a; ++i)
        input[2 + i] = (uint8_t)first[i];
    input[2 + a] = (uint8_t)b;
    for (size_t i = 0; i < b; ++i)
        input[3 + a + i] = (uint8_t)second[i];
    for (size_t i = 0; i < size; ++i)
        input[3 + a + b + i] = (uint8_t)source[i];
    return unitResolve(input, 3 + a + b + size, 100, output,
                       4096, length, scratch, 524288);
}

static int run_two(const char *first, const char *second, const char *source,
                   uint8_t *output, size_t *length) {
    return run_two_tag(1, first, second, source, output, length);
}

static int run_three(const char *first, const char *second,
                     const char *third, const char *source,
                     uint8_t *output, size_t *length) {
    uint8_t input[512];
    size_t a = 0, b = 0, c = 0, size = 0;
    while (first[a] != '\0')
        ++a;
    while (second[b] != '\0')
        ++b;
    while (third[c] != '\0')
        ++c;
    while (source[size] != '\0')
        ++size;
    if (a > 255 || b > 255 || c > 255 ||
        a + b + c + size + 4 > sizeof(input))
        return -1;
    input[0] = 5;
    input[1] = (uint8_t)a;
    for (size_t i = 0; i < a; ++i)
        input[2 + i] = (uint8_t)first[i];
    input[2 + a] = (uint8_t)b;
    input[3 + a + b] = (uint8_t)c;
    for (size_t i = 0; i < b; ++i)
        input[3 + a + i] = (uint8_t)second[i];
    for (size_t i = 0; i < c; ++i)
        input[4 + a + b + i] = (uint8_t)third[i];
    for (size_t i = 0; i < size; ++i)
        input[4 + a + b + c + i] = (uint8_t)source[i];
    return unitResolve(input, a + b + c + size + 4, 100, output,
                       4096, length, scratch, 524288);
}

static int fails(const char *source, uint8_t tag, uint32_t allowance,
                 uint8_t code) {
    uint8_t output[4096];
    size_t length = 0;
    return run(source, tag, allowance, output, &length) == 4 &&
           length == 1 && output[0] == code;
}

int check_unit_resolve(void) {
    uint8_t output[4096];
    size_t length = 0;
    scratch[524288] = UINT64_C(0x123456789abcdef0);
    if (run("", 0, 10, output, &length) != 0 || length != 0)
        return 1;
    if (!fails("x : Nat", 0, 100, 1))
        return 247;
    if (run_key("nat", "Nat = .nat; x = 0; y = x : Nat; y",
                0, 100, output, &length) != 0)
        return 248;
    int saw_ascription = 0;
    for (size_t i = 0; i < length / 17; ++i)
        saw_ascription |= output[i * 17] == 28;
    if (!saw_ascription)
        return 249;
    if (run_key("nat", "Nat = .nat; x = 0; (x : Nat)",
                0, 100, output, &length) != 0)
        return 250;
    int record_status = run("R = &{ A : $ {0}; }; R", 0, 100,
                            output, &length);
    if (record_status != 0)
        return record_status == 4 && length == 1 ? 240 + output[0] : 240;
    if (length != 7 * 17 || !row(output, 0, 24, 4, 5) ||
        !row(output, 1, 2, 14, 15) || !row(output, 2, 11, 11, 16) ||
        !row(output, 3, 25, 7, 8) || !row(output, 4, 27, 4, 19) ||
        !row(output, 5, 9, 0, 20) || !row(output, 6, 8, 21, 0))
        return 219;
    if (run_key("std", "&{ List; Nat; } = .std.core; Nat", 0, 100,
                output, &length) != 0 || length != 9 * 17 ||
        !row(output, 0, 10, 19, 0) || !row(output, 1, 15, 23, 27) ||
        !row(output, 2, 19, 3, 7) || !row(output, 3, 9, 3, 28) ||
        !row(output, 4, 10, 19, 0) || !row(output, 5, 15, 23, 27) ||
        !row(output, 6, 19, 9, 12) || !row(output, 7, 9, 9, 28) ||
        !row(output, 8, 8, 29, 9))
        return 201;
    if (run_key("std", "&{ Nat; Nat; } = .std.core; Nat", 0, 100,
                output, &length) != 4 || length != 1 || output[0] != 6)
        return 202;
    if (run_key("std", "&{ Nat; } = .missing.core; Nat", 0, 100,
                output, &length) != 4 || length != 1 || output[0] != 5)
        return 203;
    if (run_key("std", "&{} = .std.core;", 0, 100,
                output, &length) != 4 || length != 1 || output[0] != 1)
        return 204;
    if (run_key("std", "&{ Nat } = .std.core; Nat", 0, 100,
                output, &length) != 0 || length != 5 * 17 ||
        !row(output, 0, 10, 12, 0) || !row(output, 1, 15, 16, 20) ||
        !row(output, 2, 19, 3, 6) || !row(output, 3, 9, 3, 21) ||
        !row(output, 4, 8, 22, 3))
        return 205;
    if (run_key("std", "&{ _; } = .std.core;", 0, 100,
                output, &length) != 4 || length != 1 || output[0] != 2)
        return 206;
    if (run_two("nat", "std", "&{ Nat; }=.std;Nat",
                output, &length) != 0 || length != 4 * 17 ||
        !row(output, 0, 10, 11, 1) || !row(output, 1, 19, 3, 6) ||
        !row(output, 2, 9, 3, 15) || !row(output, 3, 8, 15, 3))
        return 207;
    if (run_key("std", "&{ Nat } = .std.core.value; Nat", 0, 100,
                output, &length) != 0 || length != 6 * 17 ||
        !row(output, 1, 15, 16, 20) ||
        !row(output, 2, 15, 21, 26) ||
        !row(output, 3, 19, 3, 6))
        return 208;
    if (run_key("std", "Nat=1;&{ Nat; }=.std;Nat", 0, 100,
                output, &length) != 4 || length != 1 || output[0] != 6)
        return 209;
    if (run("&{ x = 1; }", 0, 100, output, &length) != 0 ||
        length != 5 * 17 || !row(output, 0, 24, 0, 1) ||
        !row(output, 1, 29, 3, 4) || !row(output, 2, 2, 7, 8) ||
        !row(output, 3, 26, 3, 4) || !row(output, 4, 27, 0, 11))
        return 210;
    if (run_key("std", "&{ a; b; c; } = .std.a.b.c.d.e;", 0, 30,
                output, &length) != 4 || length != 1 || output[0] != 3)
        return 211;
    if (run_key("std", "&{ a; b; c; d; } = .std.p.p.p.p.p.p;", 0, 130,
                output, &length) != 0 || length != 36 * 17)
        return 212;
    if (run_key("std", "&{ a; b; c; d; } = .std.p.p.p.p.p.p; "
                 "&{ e; f; g; h; } = .std.p.p.p.p.p.p;", 0, 130,
                output, &length) != 4 || length != 1 || output[0] != 3)
        return 213;
    if (run_two("nat", "list", "Nat=.nat;List=.list;Nat",
                output, &length) != 0 || length != 5 * 17 ||
        !row(output, 0, 10, 5, 0) || !row(output, 2, 10, 15, 1) ||
        !row(output, 4, 8, 20, 0))
        return 119;
    if (run_key("nat", ".nat", 0, 100, output, &length) != 0 ||
        length != 17 || !row(output, 0, 10, 1, 0) ||
        run_two("nat", "list", "x=.nat;.list", output, &length) != 0 ||
        length != 3 * 17 || !row(output, 2, 10, 8, 1))
        return 214;
    if (run_key("_", "._", 0, 100, output, &length) != 0 ||
        length != 17 || !row(output, 0, 10, 1, 0) ||
        run_key("_", "x=._;x", 0, 100, output, &length) != 0 ||
        length != 3 * 17 || !row(output, 0, 10, 3, 0))
        return 216;
    if (run_key("nat", ".missing", 0, 100, output, &length) != 4 ||
        length != 1 || output[0] != 5 ||
        run_key("nat", ".", 0, 100, output, &length) != 4 ||
        length != 1 || output[0] != 1 ||
        run_key("nat", ".1", 0, 100, output, &length) != 4 ||
        length != 1 || output[0] != 1 ||
        run_key("nat", ".nat.x", 0, 100, output, &length) != 0 ||
        length != 2 * 17 || !row(output, 0, 10, 1, 0) ||
        !row(output, 1, 15, 5, 6))
        return 215;
    if (run_key("std", ".std.core.value", 0, 100, output, &length) != 0 ||
        length != 3 * 17 || !row(output, 0, 10, 1, 0) ||
        !row(output, 1, 15, 5, 9) ||
        !row(output, 2, 15, 10, 15) ||
        run_key("nat", "f=.nat;f (.nat)", 0, 100, output, &length) != 0 ||
        length != 5 * 17 || !row(output, 3, 10, 11, 0) ||
        !row(output, 4, 4, 7, 15))
        return 217;
    if (run_two_tag(3, "b", "l", "U8=.b;List=.l;U8",
                    output, &length) != 0 || length != 5 * 17 ||
        !row(output, 0, 10, 4, 0) || !row(output, 2, 10, 12, 1) ||
        !row(output, 4, 8, 14, 0))
        return 123;
    if (run_three("b", "l", "n", "U8=.b;List=.l;Nat=.n;Nat",
                  output, &length) != 0 || length != 7 * 17 ||
        !row(output, 0, 10, 4, 0) || !row(output, 2, 10, 12, 1) ||
        !row(output, 4, 10, 19, 2) || !row(output, 6, 8, 21, 14))
        return 124;
    if (run_three("b", "l", "b", "", output, &length) != 4 ||
        length != 1 || output[0] != 6 ||
        run_three("b", "l", "l", "", output, &length) != 4 ||
        length != 1 || output[0] != 6 ||
        run_three("b", "l", "", "", output, &length) != 4 ||
        length != 1 || output[0] != 253)
        return 125;
    static const uint8_t short_third[] = "\5\1b\1l\2n";
    if (unitResolve(short_third, sizeof(short_third) - 1, 100,
                    output, sizeof(output), &length, scratch,
                    524288) != 4 || length != 1 || output[0] != 253)
        return 127;
    if (run_two("abc", "abd", "A=.abc;B=.abd;B",
                output, &length) != 0 || length != 5 * 17 ||
        !row(output, 0, 10, 3, 0) || !row(output, 2, 10, 10, 1))
        return 122;
    if (run_two("same", "same", "", output, &length) != 4 ||
        length != 1 || output[0] != 6 ||
        run_two("", "list", "", output, &length) != 4 ||
        length != 1 || output[0] != 253)
        return 120;
    static const uint8_t truncated_keys[] = {1, 3, 'n', 'a', 't', 4, 'l', 'i'};
    if (unitResolve(truncated_keys, sizeof(truncated_keys), 100,
                    output, sizeof(output), &length, scratch, 524288) != 4 ||
        length != 1 || output[0] != 253)
        return 121;
    static const uint8_t truncated_first_key[] = {1, 4, 'n', 'a', 't'};
    if (unitResolve(truncated_first_key, sizeof(truncated_first_key), 100,
                    output, sizeof(output), &length, scratch, 524288) != 4 ||
        length != 1 || output[0] != 253)
        return 123;
    if (run("$ { 0 }", 0, 10, output, &length) != 0 ||
        length != 34 || !row(output, 0, 2, 4, 5) ||
        !row(output, 1, 11, 0, 7))
        return 84;
    if (run("($ { 0 })", 0, 12, output, &length) != 0 ||
        length != 34 || !row(output, 0, 2, 5, 6) ||
        !row(output, 1, 11, 0, 9))
        return 85;
    if (run("f=1; f $ { 0 }", 0, 12, output, &length) != 0 ||
        length != 102 || !row(output, 3, 2, 11, 12) ||
        !row(output, 4, 11, 7, 14) || !row(output, 5, 4, 5, 14))
        return 87;
    if (run("$ { 0 }", 0, 2, output, &length) != 0 || length != 34 ||
        !fails("$ { 0 }", 0, 1, 3))
        return 88;
    if (!fails("$ { }", 0, 10, 1))
        return 89;
    if (!fails("$ { 0", 0, 10, 1))
        return 90;
    if (!fails("$ {", 0, 10, 1))
        return 92;
    if (!fails("$ { 0 1 }", 0, 10, 2))
        return 91;
    if (!fails("&@ $ {}", 0, 10, 2) ||
        !fails("#@ $ {}", 0, 10, 2))
        return 93;
    if (run("$ { 0 } -> $ { 1 }", 0, 10, output, &length) != 0 ||
        length != 85 || !row(output, 0, 2, 4, 5) ||
        !row(output, 1, 11, 0, 7) || !row(output, 2, 2, 15, 16) ||
        !row(output, 3, 11, 11, 18) || !row(output, 4, 5, 0, 18))
        return 94;
    if (run("\\ (A : $ { 0 }) (x : A) -> A = x", 0, 25,
            output, &length) != 0 || length != 153 ||
        !row(output, 0, 2, 11, 12) || !row(output, 1, 11, 7, 14) ||
        !row(output, 2, 6, 3, 4) || !row(output, 3, 8, 21, 3) ||
        !row(output, 4, 6, 17, 18))
        return 95;
    if (!fails("\\ ($ { 0 } : 1) -> 1 = 0", 0, 25, 1))
        return 98;
    {
        char nested[160];
        size_t at = 0;
        for (size_t i = 0; i < 63; ++i)
            nested[at++] = '(';
        for (const char *part = "$ { 0 }"; *part != '\0'; ++part)
            nested[at++] = *part;
        for (size_t i = 0; i < 63; ++i)
            nested[at++] = ')';
        nested[at] = '\0';
        if (!fails(nested, 0, 150, 4))
            return 96;
        at = 0;
        for (size_t i = 0; i < 62; ++i)
            nested[at++] = '(';
        for (const char *part = "1 -> $ { 0 }"; *part != '\0'; ++part)
            nested[at++] = *part;
        for (size_t i = 0; i < 62; ++i)
            nested[at++] = ')';
        nested[at] = '\0';
        if (!fails(nested, 0, 150, 4))
            return 97;
    }
    if (!fails("$ { x }", 0, 10, 2))
        return 86;
    int grouped_status = run("({ x = 1; x })", 0, 20,
                             output, &length);
    if (grouped_status != 0 || length != 7 * 17 ||
        !row(output, 1, 30, 3, 4) || !row(output, 6, 23, 0, 14))
        return 87;
    if (run("a = 1; a", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 0, 2, 4, 5) || !row(output, 1, 9, 0, 6) ||
        !row(output, 2, 8, 7, 0))
        return 2;
    if (run("a = 1;", 0, 20, output, &length) != 0 || length != 34 ||
        !row(output, 1, 9, 0, 6))
        return 3;
    if (run("+ = 1; +", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 2, 8, 7, 0))
        return 4;
    if (run("& = 1; &", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 2, 8, 7, 0))
        return 14;
    if (run_key("nat", "N=.nat;f=\\ (x : N) -> N = x;f 0",
                0, 21, output, &length) != 0 || length != 187 ||
        !row(output, 0, 10, 3, 0) || !row(output, 1, 9, 0, 7) ||
        !row(output, 2, 8, 16, 0) || !row(output, 5, 8, 26, 12) ||
        !row(output, 10, 4, 28, 31))
        return 52;
    if (run_key("nat", "N=.nat;N", 0, 10,
                output, &length) != 0 || length != 51 ||
        !row(output, 2, 8, 7, 0))
        return 53;
    if (run("N=.nat;0", 0, 10, output, &length) != 4 ||
        length != 1 || output[0] != 5)
        return 54;
    if (run_key("nat", "N=.na;0", 0, 10,
                output, &length) != 4 || length != 1 || output[0] != 5)
        return 55;
    if (run_key("nat", "N=.int;0", 0, 10,
                output, &length) != 4 || length != 1 || output[0] != 5)
        return 59;
    if (run_key("nat", "N=.;", 0, 10,
                output, &length) != 4 || length != 1 || output[0] != 1 ||
        run_key("nat", "N=.1;", 0, 10,
                output, &length) != 4 || length != 1 || output[0] != 1)
        return 60;
    if (run_key("nat", "N=.nat.x;0", 0, 10,
                output, &length) != 0 || length != 4 * 17 ||
        !row(output, 0, 10, 3, 0) || !row(output, 1, 15, 7, 8))
        return 56;
    if (run_key("nat", "N=.nat;N=0;N", 0, 15,
                output, &length) != 4 || length != 1 || output[0] != 6)
        return 57;
    if (run_key("nat", "N=.nat;f=\\ (x : N) -> N = x;f 0",
                0, 20, output, &length) != 4 ||
        length != 1 || output[0] != 3)
        return 58;
    if (run("^ = 1; 2", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 0, 2, 4, 5) || !row(output, 1, 9, 0, 6) ||
        !row(output, 2, 2, 7, 8))
        return 20;
    if (run("&@ = 1; 2", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 0, 2, 5, 6) || !row(output, 1, 9, 0, 7))
        return 25;
    if (run("#@ = 1; 2", 0, 20, output, &length) != 0 || length != 51 ||
        !row(output, 1, 9, 0, 7))
        return 26;
    if (run("a = 1; ab = 2; a", 0, 30, output, &length) != 0 ||
        length != 85 || !row(output, 4, 8, 15, 0))
        return 5;
    if (run("ab=1;ac=2;ab", 0, 30, output, &length) != 0 ||
        length != 85 || !row(output, 4, 8, 10, 0))
        return 29;
    if (run("a=1;b=a;b", 0, 20, output, &length) != 0 || length != 85 ||
        !row(output, 2, 8, 6, 0) || !row(output, 3, 9, 4, 8) ||
        !row(output, 4, 8, 8, 4))
        return 19;
    {
        int status = run("a=1; :: note\n a", 0, 6, output, &length);
        if (status != 0)
            return status == 4 ? 80 + output[0] : 60 + status;
        if (length != 51)
            return 70;
        if (!row(output, 2, 8, 14, 0))
            return 71;
    }
    if (run("f=1;x=2;f x", 0, 30, output, &length) != 0 ||
        length != 119 || !row(output, 4, 8, 8, 0) ||
        !row(output, 5, 8, 10, 4) || !row(output, 6, 4, 8, 11))
        return 12;
    if (run("f=1;x=2;f (x)", 0, 30, output, &length) != 0 ||
        length != 119 || !row(output, 5, 8, 11, 4) ||
        !row(output, 6, 4, 8, 13))
        return 13;
    if (run("A=1;B=2;A -> B", 0, 30, output, &length) != 0 ||
        length != 119 || !row(output, 4, 8, 8, 0) ||
        !row(output, 5, 8, 13, 4) || !row(output, 6, 5, 8, 14))
        return 30;
    if (run("N=1;f=\\ (x : N) -> N = x;f", 0, 40,
            output, &length) != 0 || length != 153 ||
        !row(output, 2, 8, 13, 0) || !row(output, 3, 6, 9, 10) ||
        !row(output, 4, 8, 19, 0) || !row(output, 5, 8, 23, 9) ||
        !row(output, 6, 7, 6, 24) || !row(output, 8, 8, 25, 4))
        return 31;
    if (run("N=1;f=\\ (_ : N) (x : N) -> N = x;f", 0, 60,
            output, &length) != 0 ||
        run("N=1;\\ (_ : N) (_ : N) -> N = 1", 0, 60,
            output, &length) != 0 ||
        run("N=1;\\ (_x : N) -> N = _x", 0, 50,
            output, &length) != 0 ||
        !fails("N=1;\\ (_ : N) -> N = _", 0, 50, 2))
        return 189;
    if (run("N=1;x=2;f=\\ (x : N) -> N = x;x", 0, 50,
            output, &length) != 0 || length != 187 ||
        !row(output, 7, 8, 27, 13) ||
        !row(output, 10, 8, 29, 4))
        return 32;
    if (run("N=1;f=\\ (x : N) -> N = \\ (y : N) -> N = x;f",
            0, 60, output, &length) != 0 || length != 221 ||
        !row(output, 8, 8, 40, 9))
        return 33;
    if (run("N=1;x=2;f=\\ (x : x) -> x = x;f", 0, 50,
            output, &length) != 0 || length != 187 ||
        !row(output, 4, 8, 17, 4) || !row(output, 6, 8, 23, 13) ||
        !row(output, 7, 8, 27, 13))
        return 35;
    if (run("N=1;x=2;f=(\\ (x : N) -> N = x) x;f", 0, 50,
            output, &length) != 0 || length != 221 ||
        !row(output, 7, 8, 28, 14) || !row(output, 8, 7, 10, 30) ||
        !row(output, 9, 8, 31, 4))
        return 36;
    if (run("N=1;f=\\ (x : N) -> N = (\\ (x : N) -> N = x) x;f",
            0, 60, output, &length) != 0 || length != 255 ||
        !row(output, 8, 8, 41, 27) || !row(output, 10, 8, 44, 9))
        return 37;
    if (!fails("N=1;T=(\\ (x : N) -> N);T", 0, 40, 2) ||
        !fails("N=1;f=\\ (g : \\ (y : N) -> N) -> N = 1;f",
               0, 50, 2))
        return 38;
    if (run("N=1;f=\\ (x : N) -> N = x;f", 0, 19,
            output, &length) != 0 ||
        !fails("N=1;f=\\ (x : N) -> N = x;f", 0, 18, 3))
        return 39;
    if (run("N=1;f=\\ (x : N) -> N = x;x=2;x", 0, 50,
            output, &length) != 0 || length != 187 ||
        !row(output, 10, 8, 29, 25))
        return 40;
    if (!fails("N=1;T=(\\ (x : N) -> N = \\ (y : N) -> N);T",
               0, 60, 2) ||
        !fails("N=1;f=\\ (g : \\ (y : N) -> N = "
               "\\ (z : N) -> N) -> N = 1;f", 0, 70, 2))
        return 41;
    if (!fails("N=1;f=\\ (x : \\ (y : N) -> N = y) -> N = y;f",
               0, 60, 5))
        return 42;
    if (run("N=1;\\ (x : N) -> N = x", 0, 40,
            output, &length) != 0 || length != 119 ||
        !row(output, 5, 8, 21, 7))
        return 43;
    if (run("N=1;f=\\ (A : N) -> N = \\ (x : A) -> A = x;f",
            0, 60, output, &length) != 0 || length != 221 ||
        !row(output, 5, 8, 30, 9) || !row(output, 7, 8, 36, 9) ||
        !row(output, 8, 8, 40, 26))
        return 44;
    if (!fails("N=1;f=\\ (x : x) -> N = x;f", 0, 40, 5) ||
        !fails("N=1;f=\\ (x : N) -> N = x;x", 0, 40, 5))
        return 34;
    if (!fails("x", 0, 10, 5) || !fails("x = x;", 0, 20, 5) ||
        !fails("a = b; b = 1; a", 0, 30, 5))
        return 6;
    if (run("n=1;^ n { Zero => 0; S k => k; }", 0, 35,
            output, &length) != 0 || length != 10 * 17 ||
        !row(output, 2, 8, 6, 0) || !row(output, 3, 12, 10, 14) ||
        !row(output, 5, 13, 21, 22) || !row(output, 6, 6, 23, 24) ||
        !row(output, 7, 8, 28, 23) || !row(output, 9, 14, 4, 32))
        return 99;
    if (!fails("n=1;^ n { Zero => k; S k => k; }", 0, 35, 5) ||
        !fails("n=1;^ n { Zero => 0; S k => k; } k", 0, 40, 5))
        return 100;
    if (run("n=1;^ n { Zero => 0; S n => n; }", 0, 35,
            output, &length) != 0 || !row(output, 7, 8, 28, 23))
        return 101;
    if (run("n=1;^ n { Nil => 0; Cons x xs => x; }", 0, 45,
            output, &length) != 0 || length != 12 * 17 ||
        !row(output, 5, 13, 20, 24) ||
        !row(output, 6, 6, 25, 26) ||
        !row(output, 7, 6, 27, 29) ||
        !row(output, 8, 8, 33, 25) ||
        !row(output, 9, 7, 27, 34) ||
        !row(output, 10, 7, 25, 34) ||
        !row(output, 11, 14, 4, 37))
        return 115;
    if (!fails("n=1;^ n { Nil => 0; Cons x xs => x; } xs",
               0, 50, 5))
        return 116;
    if (!fails("n=1;^ n { Nil => 0; Cons x xs => x; } x",
               0, 50, 5) ||
        !fails("n=1;^ n { Nil => xs; Cons x xs => x; }",
               0, 45, 5))
        return 118;
    if (run("n=1;^ n { Nil => 0; Cons x xs => xs; }", 0, 45,
            output, &length) != 0 || !row(output, 8, 8, 33, 27))
        return 117;
    {
        static const char three_arms[] =
            "n=1;^ n {One=>1;Two=>2;Three=>3;}";
        if (run(three_arms, 0, 45, output, &length) != 0 ||
            !row(output, length / 17 - 1, 14, 4,
                 sizeof(three_arms) - 1))
            return 126;
    }
    if (!fails("n=1;^ n { Nil => 0; Cons h h => h; }",
               0, 45, 6) ||
        !fails("n=1;^ n { Node x y x => x; }", 0, 45, 6) ||
        run("n=1;^ n { Left x => x; Right x => x; }", 0, 45,
            output, &length) != 0 ||
        run("N=1;\\ (x : N) (x : N) -> N = x", 0, 45,
            output, &length) != 0)
        return 124;
    {
        static const char wild[] =
            "n=1;^ n { Nil => 0; Cons _ _ => n; }";
        if (run(wild, 0, 45, output, &length) != 0 ||
            length != 12 * 17 ||
            !row(output, 6, 6, 25, 26) ||
            !row(output, 7, 6, 27, 28) ||
            !row(output, 8, 8, 32, 0) ||
            !row(output, 9, 7, 27, 33) ||
            !row(output, 10, 7, 25, 33))
            return 214;
    }
    if (!fails("n=1;^ n { Node x _ x => x; }", 0, 45, 6) ||
        !fails("n=1;^ n { Node _x _x => 1; }", 0, 45, 6) ||
        !fails("n=1;^ n { Node _ => _; }", 0, 45, 2) ||
        !fails("n=1;^ n { _ => 0; }", 0, 45, 2))
        return 215;
    if (run("n=1;^ n { Zero => 0; S k => ^ k { Zero => 0; S j => j; }; }",
            0, 60, output, &length) != 0 || length != 17 * 17 ||
        !row(output, 16, 14, 4, 59))
        return 102;
    {
        static const char nested[] =
            "n=1;^ n {Cons h t=> ^ t {Cons h u=>h;};}";
        const char *inner = strstr(nested, "Cons h u");
        const char *use = strstr(nested, "=>h;");
        int found = 0;
        if (run(nested, 0, 60, output, &length) != 0)
            return 125;
        for (size_t i = 0; i < length / 17; ++i)
            found |= row(output, i, 8, (uint64_t)(use - nested + 2),
                         (uint64_t)(inner - nested + 5));
        if (!found)
            return 125;
    }
    if (run("N=1;\\ (n : N) -> N = ^ n { Zero => 0; S k => k; }",
            0, 60, output, &length) != 0)
        return 103;
    if (length != 14 * 17)
        return 104;
    if (!row(output, 13, 7, 4, 49))
        return 105;
    if (!fails("& = 1; ^ & { Zero => 0; S k => k; }", 0, 40, 2))
        return 106;
    if (run("n=1;^ n { True => 1; False => 0; }",
            0, 40, output, &length) != 0 || length != 8 * 17)
        return 108;
    if (run("N=1;f=\\ (x : N) -> N = { x };f",
            0, 40, output, &length) != 0)
        return 109;
    if (!fails("a = 1; a = 2; a", 0, 30, 6))
        return 7;
    if (!fails("a = 1", 0, 20, 1) || !fails("1;", 0, 10, 1) ||
        !fails("a = ;", 0, 10, 1))
        return 8;
    if (!fails("x : Nat = 1; x", 0, 20, 2) ||
        !fails("f x = 1; x", 0, 20, 2) ||
        !fails("_ = 1;", 0, 20, 2) ||
        !fails("&{ Nat = renamed; } = .std.core; Nat", 0, 30, 2) ||
        !fails("a = (1; a", 0, 20, 1))
        return 18;
    if (run("a = ({ x = 1; x });", 0, 30, output, &length) != 0)
        return 118;
    if (!fails("1e5", 0, 10, 248) || !fails("x = ;", 2, 10, 251))
        return 9;
    if (!fails("a = 1; a", 0, 1, 3) || !fails("a = 1; a", 4, 20, 253))
        return 10;
    if (!fails("a=1;b=2;b", 0, 5, 3) ||
        run("a=1;b=2;b", 0, 10, output, &length) != 0 || length != 85)
        return 17;
    {
        char grouped[132];
        for (size_t i = 0; i < 63; ++i)
            grouped[i] = '(';
        grouped[63] = '1';
        for (size_t i = 0; i < 63; ++i)
            grouped[64 + i] = ')';
        grouped[127] = '\0';
        if (run(grouped, 0, 128, output, &length) != 0 || length != 17 ||
            !row(output, 0, 2, 63, 64))
            return 27;
        grouped[63] = '(';
        grouped[64] = '1';
        for (size_t i = 0; i < 64; ++i)
            grouped[65 + i] = ')';
        grouped[129] = '\0';
        if (!fails(grouped, 0, 130, 4))
            return 28;
    }
    if (run("a=1;a", 0, UINT32_MAX, output, &length) != 0 ||
        length != 51)
        return 21;
    {
        char many[512];
        size_t at = 0;
        for (unsigned i = 0; i < 20; ++i) {
            many[at++] = 'v';
            many[at++] = (char)('0' + i / 10);
            many[at++] = (char)('0' + i % 10);
            many[at++] = '=';
            many[at++] = '1';
            many[at++] = ';';
        }
        many[at++] = 'v';
        many[at++] = '1';
        many[at++] = '9';
        many[at] = '\0';
        int status = run(many, 0, 82, output, &length);
        if (status != 0)
            return 40 + status;
        if (length != 41 * 17)
            return 50;
        if (!row(output, 40, 8, 120, 114))
            return 51;
        many[at - 2] = '0';
        many[at - 1] = '0';
        if (run(many, 0, 82, output, &length) != 0 ||
            length != 41 * 17 || !row(output, 40, 8, 120, 0))
            return 30;
        if (!fails(many, 0, 81, 3))
            return 23;
    }
    {
        const uint8_t input[] = {0, 0, 'a', '=', '1', ';', 'a'};
        uint8_t small[1] = {0x5a};
        size_t required = 77;
        if (unitResolve(input, sizeof(input), 20, small, sizeof(small),
                        &required, scratch, 524288) != 3 ||
            required != 51 || small[0] != 0x5a)
            return 15;
        if (unitResolve(input, sizeof(input), 20, output, sizeof(output),
                        &length, scratch, 524288) != 0 || length != 51 ||
            !row(output, 2, 8, 4, 0))
            return 24;
        required = 77;
        if (unitResolve(input, sizeof(input), 20, small, sizeof(small),
                        &required, scratch, 1) != 2 ||
            required != 77 || small[0] != 0x5a)
            return 16;
    }
    return scratch[524288] == UINT64_C(0x123456789abcdef0) ? 0 : 11;
}

#ifndef SIGMAL_WASM
int main(void) { return check_unit_resolve(); }
#endif
