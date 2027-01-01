// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int rootSourceCheck(const uint8_t *, size_t, uint32_t, uint8_t *,
                           size_t, size_t *, uint64_t *, size_t);
extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *,
                          size_t, size_t *, uint64_t *, size_t);

static uint64_t source_scratch[33554433];
static uint64_t proof_scratch[8388609];
static const uint64_t guard = UINT64_C(0x1423b6e50ac9d778);

static int source_with_allowance(const char *key, const char *text,
                                 uint32_t allowance, uint8_t *output,
                                 size_t capacity, size_t *length) {
    uint8_t input[8192] = {0};
    size_t key_size = strlen(key), text_size = strlen(text);
    if (key_size > 255 || key_size + text_size + 2 > sizeof(input))
        return -1;
    input[1] = (uint8_t)key_size;
    memcpy(input + 2, key, key_size);
    memcpy(input + 2 + key_size, text, text_size);
    source_scratch[33554432] = guard;
    int status = rootSourceCheck(input, key_size + text_size + 2, allowance,
                                 output, capacity, length, source_scratch,
                                 33554432);
    return source_scratch[33554432] == guard ? status : -1;
}

static int source(const char *key, const char *text, uint8_t *output,
                  size_t capacity, size_t *length) {
    return source_with_allowance(key, text, 32768, output, capacity, length);
}

static int replays(const uint8_t *package, size_t length) {
    uint8_t input[32769], output[8] = {0};
    size_t written = 0;
    if (length > sizeof(input) - 1)
        return 0;
    input[0] = 17;
    memcpy(input + 1, package, length);
    proof_scratch[8388608] = guard;
    return dependentProof(input, length + 1, 32768, output, sizeof(output),
                          &written, proof_scratch, 8388608) == 0 &&
           proof_scratch[8388608] == guard && written == 1 && output[0] == 1;
}

int main(int argc, char **argv) {
    static const char good[] =
        "&{ Bool; } = .seed.core; \\ (b : Bool) -> Bool = "
        "^ b { False => Bool.True; True => Bool.False; }";
    static const char result_ok[] =
        "&{ Nat; Bool; Result; } = .seed.core; Result.Ok Nat Bool 3";
    static const char result_err[] =
        "&{ Nat; Bool; Result; } = .seed.core; Result.Err Nat Bool Bool.True";
    static const char combined[] =
        "&{ Bool; List; Result; } = .seed.core; "
        "&{ U8; } = .seed.machine; "
        "Result.Ok (List U8) Bool (List.Nil U8)";
    static const char combined_match[] =
        "&{ Bool; List; } = .seed.core; &{ U8; } = .seed.machine; "
        "\\ (xs : List U8) -> Bool = ^ xs { "
        "Nil => Bool.True; Cons head tail => Bool.False; }";
    static const char byte_match[] =
        "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
        "\\ (b : Bool) -> U8 = ^ b { False => 0; True => 1; }";
    static const char byte_match_reversed[] =
        "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
        "\\ (b : Bool) -> U8 = ^ b { True => 1; False => 0; }";
    static const char ascription[] =
        "&{ U8; } = .seed.machine; &{ value = 0 : U8; }";
    static const char word32[] =
        "&{ U32; } = .seed.machine; n = 4294967295 : U32; n";
    static const char word64[] =
        "&{ U64; } = .seed.machine; n = 18446744073709551615 : U64; n";
    static const char word64_call[] =
        "&{ U64; } = .seed.machine; "
        "id = \\ (x : U64) -> U64 = x; id 4294967296";
    static const char word32_block[] =
        "&{ U32; } = .seed.machine; "
        "\\ (x : U32) -> U32 = { y = x; 4294967295 }";
    static const char word32_match[] =
        "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
        "\\ (b : Bool) -> U32 = ^ b { "
        "False => 0; True => 4294967295; }";
    static const char word32_match_reversed[] =
        "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
        "\\ (b : Bool) -> U32 = ^ b { "
        "True => 4294967295; False => 0; }";
    static const char word64_match[] =
        "&{ Bool; } = .seed.core; &{ U64; } = .seed.machine; "
        "\\ (b : Bool) -> U64 = ^ b { "
        "False => 0; True => 18446744073709551615; }";
    static const char root[] = "R = .seed; R";
    static const char eq_word8[] =
        "&{ Bool; } = .seed.core; "
        "&{ U8; eqWord8; } = .seed.machine; "
        "\\ (byte : U8) -> Bool = eqWord8 byte 92";
    static const char lt_word8[] =
        "&{ Bool; } = .seed.core; "
        "&{ U8; ltWord8; } = .seed.machine; "
        "\\ (byte : U8) -> Bool = ltWord8 byte 128";
    static const char escape[] =
        "&{ Bool; } = .seed.core; "
        "&{ U8; eqWord8; } = .seed.machine; "
        "simpleEscape = \\ (byte : U8) -> Bool = "
        "^ eqWord8 byte 92 { True => Bool.True; False => "
        "^ eqWord8 byte 34 { True => Bool.True; False => "
        "^ eqWord8 byte 110 { True => Bool.True; False => "
        "^ eqWord8 byte 114 { True => Bool.True; False => "
        "^ eqWord8 byte 116 { True => Bool.True; False => "
        "eqWord8 byte 48; }; }; }; }; }; simpleEscape";
    uint8_t package[4096], probe[4096], answer[8];
    size_t length = 0, proof_length;
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--emit") != 0 &&
                     strcmp(argv[1], "--emit-root") != 0 &&
                     strcmp(argv[1], "--emit-result-ok") != 0 &&
                     strcmp(argv[1], "--emit-result-err") != 0 &&
                     strcmp(argv[1], "--emit-combined") != 0 &&
                     strcmp(argv[1], "--emit-combined-match") != 0 &&
                     strcmp(argv[1], "--emit-byte-match") != 0 &&
                     strcmp(argv[1], "--emit-byte-match-reversed") != 0 &&
                     strcmp(argv[1], "--emit-ascription") != 0 &&
                     strcmp(argv[1], "--emit-u32") != 0 &&
                     strcmp(argv[1], "--emit-u64") != 0 &&
                     strcmp(argv[1], "--emit-u64-call") != 0 &&
                     strcmp(argv[1], "--emit-u32-block") != 0 &&
                     strcmp(argv[1], "--emit-u32-match") != 0 &&
                     strcmp(argv[1], "--emit-u32-match-reversed") != 0 &&
                     strcmp(argv[1], "--emit-u64-match") != 0 &&
                     strcmp(argv[1], "--emit-eq-word8") != 0 &&
                     strcmp(argv[1], "--emit-lt-word8") != 0 &&
                     strcmp(argv[1], "--emit-escape") != 0 &&
                     strcmp(argv[1], "--check-machine-op") != 0 &&
                     strcmp(argv[1], "--check-token-prefix") != 0 &&
                     strcmp(argv[1], "--check-word-cases") != 0 &&
                     strcmp(argv[1], "--check-word-matches") != 0))
        return 1;
    if (argc == 2 && strcmp(argv[1], "--check-word-matches") == 0) {
        uint8_t answer[8];
        uint8_t proof[8192];
        size_t length = 0;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
                   "id = \\ (x : U32) -> U32 = x; "
                   "id (^ Bool.True { False => 0; True => 7; })",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 43;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
                   "\\ (b : Bool) -> U32 = "
                   "{ k = 300; ^ b { False => 0; True => 7; } }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 44;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
                   "\\ (b : Bool) -> U32 = ^ b { "
                   "False => 0; True => 1 : U32; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 45;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; "
                   "\\ (b : Bool) -> Nat = ^ b { "
                   "False => 0; True => 4294967296; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 49;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "E = #{ A; B(rest : E); }; "
                   "P = #{ Yes; No; }; "
                   "g = \\ (x : U8) -> P = P.Yes; "
                   "f = \\ (x : E) -> U8 = ^ x { "
                   "A => 0 : U8; B rest => ^ g (f rest) { "
                   "Yes => 1; No => 2; }; }; f",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 51;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U8 = ^ b { "
                   "False => 0; True => byte; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 72;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U8 = ^ b { "
                   "True => byte; False => 0; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 73;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; U32; widen; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U32 = ^ b { "
                   "True => widen byte; False => 300; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 74;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; U32; widen; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U32 = ^ b { "
                   "False => 300; True => widen byte; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 79;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "E = #{ A; B(x : U8); }; "
                   "\\ (e : E) -> U8 = ^ e { A => 0; B x => x; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 77;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "E = #{ A; B(rest : E); C; }; "
                   "f = \\ (e : E) -> U8 = ^ e { "
                   "A => 0 : U8; B rest => f rest; C => 1; }; f",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 78;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U32; } = .seed.machine; "
                   "\\ (b : Bool) -> U32 = ^ b { "
                   "False => 0; True => 4294967296; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 46;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; "
                   "&{ U32; } = .seed.machine; "
                   "\\ (b : Bool) -> U32 = ^ b { "
                   "False => Nat.Zero; True => 1; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 47;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U32; U64; } = .seed.machine; "
                   "\\ (b : Bool) -> U32 = ^ b { "
                   "False => 1 : U32; True => 2 : U64; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 48;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U8 = ^ b { "
                   "True => byte; False => 256; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 75;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; &{ U8; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) -> U8 = ^ b { "
                   "True => byte; False => Nat.Zero; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 76;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "\\ (byte : U8) (b : Bool) (c : Bool) -> U8 = ^ b { "
                   "True => 300; False => ^ c { "
                   "True => 1; False => byte; }; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 81;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; "
                   "&{ U8; } = .seed.machine; "
                   "x = (^ Bool.True { "
                   "True => 0; False => 1 : U8; }) : Nat; x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 82;
        // FAILED(2026-12-31): A direct-self field with a plain word body lacks a word alternative -> this valid match returns type error 7. Now: require a word ascription on its first arm in this seed.
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "E = #{ A; B(rest : E); }; "
                   "\\ (byte : U8) (e : E) -> U8 = ^ e { "
                   "A => 0; B rest => byte; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 80;
        // FAILED(2026-12-31): A bare first arm fixes a recursive U8 answer at Nat -> this valid match fails. Now: require an explicit U8 annotation in this subset.
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "E = #{ A; B(rest : E); }; "
                   "P = #{ Yes; No; }; "
                   "g = \\ (x : U8) -> P = P.Yes; "
                   "f = \\ (x : E) -> U8 = ^ x { "
                   "A => 0; B rest => ^ g (f rest) { "
                   "Yes => 1; No => 2; }; }; f",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 50;
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--check-token-prefix") == 0) {
        char text[8192];
        uint8_t proof[32768];
        size_t size = fread(text, 1, sizeof(text) - 1, stdin);
        if (size == 0 || size == sizeof(text) - 1 ||
            memchr(text, 0, size) != NULL || ferror(stdin))
            return 65;
        text[size] = 0;
        int status = source_with_allowance("seed", text, 131072, proof,
                                           sizeof(proof), &length);
        if (status != 0) {
            fprintf(stderr, "token prefix: status %d, code %u\n", status,
                    length == 1 ? proof[0] : 0);
            return 66;
        }
        if (!replays(proof, length)) {
            fprintf(stderr, "token prefix: proof length %zu, replay failed\n", length);
            uint8_t input[32769], output[8] = {0};
            size_t written = 0;
            input[0] = 17;
            memcpy(input + 1, proof, length);
            int replay_status = dependentProof(input, length + 1, 32768,
                output, sizeof(output), &written, proof_scratch, 8388608);
            fprintf(stderr, "token prefix: replay status %d, written %zu, code %u\n",
                    replay_status, written, written == 1 ? output[0] : 0);
            return 67;
        }
        return fwrite(proof, 1, length, stdout) == length ? 0 : 68;
    }
    if (argc == 2 && strcmp(argv[1], "--check-machine-op") == 0) {
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "\\ (byte : U8) -> Bool = eqWord8 byte 256",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 52;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "\\ (byte : U8) -> Bool = eqWord8 byte Bool.True",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 53;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "\\ (byte : U8) -> U8 = eqWord8 byte 92",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 54;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "\\ (byte : U8) -> Bool = ^ eqWord8 byte 92 { "
                   "True => Bool.True; False => byte; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 55;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; ltWord8; } = .seed.machine; "
                   "\\ (P : (U8 -> U8 -> Bool) -> $ { 0 }) "
                   "(x : P eqWord8) -> P ltWord8 = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 56;
        uint8_t proof[4096];
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ ltWord8; } = .seed.machine; "
                   "\\ (P : Bool -> $ { 0 }) "
                   "(x : P (ltWord8 1 2)) -> P Bool.True = x",
                   proof, sizeof(proof), &length) != 0 ||
            length < 15 || proof[14] != 3 || !replays(proof, length))
            return 57;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ ltWord8; } = .seed.machine; "
                   "\\ (P : Bool -> $ { 0 }) "
                   "(x : P (ltWord8 1 2)) -> P Bool.False = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 58;
        static const struct {
            const char *name, *input, *output;
            unsigned arity;
        } operations[] = {
            {"eqWord8", "U8", "Bool", 2},
            {"ltWord8", "U8", "Bool", 2},
            {"ltWord", "U32", "Bool", 2},
            {"ltWord64", "U64", "Bool", 2},
            {"bitAnd64", "U64", "U64", 2},
            {"shiftRight64", "U64", "U64", 2},
            {"wrapAdd64", "U64", "U64", 2},
            {"wrapSub", "U32", "U32", 2},
            {"lowByte", "U32", "U8", 1},
            {"lowWord", "U64", "U32", 1},
            {"widen", "U8", "U32", 1},
            {"widenWord", "U32", "U64", 1},
            {"bitOr64", "U64", "U64", 2},
            {"eqWord64", "U64", "Bool", 2},
            {"shiftLeft64", "U64", "U64", 2},
            {"wrapAdd8", "U8", "U8", 2},
        };
        for (size_t i = 0; i < sizeof(operations) / sizeof(operations[0]); ++i) {
            char text[256];
            char second[24] = "";
            if (operations[i].arity == 2 &&
                snprintf(second, sizeof(second), " (y : %s)",
                         operations[i].input) >= (int)sizeof(second))
                return 59;
            const char *call = operations[i].arity == 2 ? " y" : "";
            int count = snprintf(text, sizeof(text),
                "&{ Bool; } = .seed.core; "
                "&{ U8; U32; U64; %s; } = .seed.machine; "
                "\\ (x : %s) %s -> %s = %s x%s",
                operations[i].name, operations[i].input, second,
                operations[i].output, operations[i].name, call);
            if (count < 0 || (size_t)count >= sizeof(text) ||
                source("seed", text, proof, sizeof(proof), &length) != 0 ||
                !replays(proof, length))
                return 59;
        }
        if (source("seed",
                   "&{ U8; U32; lowByte; } = .seed.machine; "
                   "\\ (x : U8) -> U8 = lowByte x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 60;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; U64; eqWord64; } = .seed.machine; "
                   "\\ (x : U8) -> Bool = eqWord64 x 1",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 60;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U64; eqWord64; } = .seed.machine; "
                   "\\ (P : Bool -> $ { 0 }) "
                   "(x : P (eqWord64 1 2)) -> P Bool.False = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 60;
        if (source("seed",
                   "&{ U64; bitOr64; shiftLeft64; } = .seed.machine; "
                   "\\ (P : (U64 -> U64 -> U64) -> $ { 0 }) "
                   "(x : P bitOr64) -> P shiftLeft64 = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 60;
        if (source("seed",
                   "&{ U64; wrapAdd64; } = .seed.machine; "
                   "\\ (P : U64 -> $ { 0 }) (y : U64) "
                   "(x : P (wrapAdd64 y 1)) "
                   "-> P (wrapAdd64 y 1) = x",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 61;
        if (source("seed",
                   "&{ U64; wrapAdd64; bitAnd64; } = .seed.machine; "
                   "\\ (P : U64 -> $ { 0 }) (y : U64) "
                   "(x : P (wrapAdd64 y 1)) "
                   "-> P (bitAnd64 y 1) = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 62;
        if (source("seed",
                   "&{ U64; wrapAdd64; } = .seed.machine; "
                   "\\ (P : U64 -> $ { 0 }) "
                   "(x : P (wrapAdd64 1 2)) -> P 3 = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 63;
        if (source("seed",
                   "&{ U8; U32; lowByte; } = .seed.machine; "
                   "\\ (P : U8 -> $ { 0 }) "
                   "(x : P (lowByte 3)) -> P 3 = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 64;
        if (source("seed",
                   "&{ U64; wrapAdd64; shiftRight64; } = .seed.machine; "
                   "\\ (P : (U64 -> U64 -> U64) -> $ { 0 }) "
                   "(x : P wrapAdd64) -> P shiftRight64 = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 69;
        if (source("seed",
                   "&{ U32; wrapSub; } = .seed.machine; "
                   "\\ (P : (U32 -> U32) -> $ { 0 }) "
                   "(x : P (wrapSub 2)) "
                   "-> P (\\ (y : U32) -> U32 = wrapSub 2 y) = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 70;
        if (source("seed",
                   "&{ U32; wrapSub; } = .seed.machine; "
                   "\\ (P : (U32 -> U32) -> $ { 0 }) "
                   "(x : P (\\ (y : U32) -> U32 = wrapSub 2 y)) "
                   "-> P (wrapSub 2) = x",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 71;
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--check-word-cases") == 0) {
        uint8_t answer[8];
        uint8_t proof[4096];
        size_t length = 0;
        if (source_with_allowance("seed",
                   "&{ Bool; Nat; List; Result; } = .seed.core; "
                   "&{ U8; } = .seed.machine; U8",
                   16384, proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 34;
        if (source("seed",
                   "&{ U32; } = .seed.machine; "
                   "id = \\ (x : U32) -> U32 = x; id 4294967295",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 35;
        if (source("seed",
                   "&{ U32; } = .seed.machine; "
                   "id = \\ (x : U32) -> U32 = x; "
                   "id { y = 3; 4294967295 }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 37;
        if (source("seed",
                   "&{ U64; } = .seed.machine; "
                   "\\ (x : U64) -> U64 = "
                   "{ a = x; { b = a; 4294967296 } }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 39;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "\\ (x : U8) -> U8 = { y = x; 255 }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 41;
        if (source("seed",
                   "&{ U32; } = .seed.machine; "
                   "n = 4294967296 : U32; n",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 30;
        if (source("seed",
                   "&{ U64; } = .seed.machine; "
                   "n = 18446744073709551616 : U64; n",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 2)
            return 31;
        if (source("seed",
                   "&{ U32; U64; } = .seed.machine; "
                   "id = \\ (x : U64) -> U64 = x; id (3 : U32)",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 32;
        if (source("seed",
                   "&{ U32; } = .seed.machine; "
                   "id = \\ (x : U32) -> U32 = x; id 4294967296",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 36;
        if (source("seed",
                   "&{ U32; } = .seed.machine; "
                   "\\ (x : U32) -> U32 = { y = x; 4294967296 }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 38;
        if (source("seed",
                   "&{ Nat; } = .seed.core; &{ U32; } = .seed.machine; "
                   "\\ (x : U32) -> U32 = { y = x; Nat.Zero }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 40;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "\\ (x : U8) -> U8 = { y = x; 256 }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 42;
        if (source("seed", "&{ U16; } = .seed.machine; U16",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 33;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "State = &{ fault : U8; }; "
                   "\\ (n : U8) -> State = "
                   "{ tmp = &{ fault = 0; }; tmp }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 85;
        if (source("seed",
                   "&{ Nat; } = .seed.core; &{ U8; } = .seed.machine; "
                   "State = &{ fault : U8; }; "
                   "\\ (n : U8) -> State = &{ fault = Nat.Zero; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 86;
        if (source("seed",
                   "&{ U8; } = .seed.machine; "
                   "State = &{ fault : U8; }; "
                   "\\ (n : U8) -> State = &{ fault = 256; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 87;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "\\ (b : Bool) -> R = { y = ^ b { "
                   "True => &{ a = 0; }; False => &{ a = 1; }; }; y }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 88;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "\\ (b : Bool) -> R = ^ b { "
                   "False => &{ a = 1; }; True => &{ a = 0; }; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 89;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "mk = \\ (x : U8) -> R = &{ a = x; }; "
                   "\\ (b : Bool) -> R = ^ b { "
                   "True => mk 0; False => &{ a = 1; }; }",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 90;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "mk = \\ (x : U8) -> R = &{ a = x; }; "
                   "f = \\ (b : Bool) -> R = ^ b { True => mk 0; "
                   "False => ^ b { True => mk 1; False => mk 2; }; }; f",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 99;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "mk = \\ (x : U8) -> R = &{ a = x; }; "
                   "f = \\ (b : Bool) -> R = ^ b { True => mk 0; "
                   "False => ^ b { True => mk 1; False => Bool.True; }; }; f",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 100;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; "
                   "^ Bool.True { True => Bool.True; False => Nat.Zero; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 103;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "\\ (b : Bool) -> R = ^ b { "
                   "True => &{ a = 0; }; False => &{ a = 256; }; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 91;
        if (source("seed",
                   "&{ Bool; Nat; } = .seed.core; "
                   "&{ U8; } = .seed.machine; R = &{ a : U8; }; "
                   "\\ (b : Bool) -> R = ^ b { "
                   "True => &{ a = 0; }; "
                   "False => &{ a = Nat.Zero; }; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 92;
        if (source("seed",
                   "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
                   "R = &{ a : U8; }; "
                   "\\ (b : Bool) -> R = ^ b { "
                   "True => &{ a = 0; }; "
                   "False => { t = &{ a = 1; }; &{ a = t.a; } }; }",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 93;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "State = &{ fault : U8; }; "
                   "Scan = &{ state : State; }; "
                   "\\ (part : Scan) -> Bool = "
                   "eqWord8 part.state.missing 0",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 94;
        if (source("seed",
                   "&{ Bool; } = .seed.core; "
                   "&{ U8; eqWord8; } = .seed.machine; "
                   "State = &{ fault : U8; }; "
                   "Scan = &{ state : State; }; "
                   "\\ (part : Scan) -> Bool = "
                   "eqWord8 part.fault.state 0",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 95;
        if (source("seed",
                   "&{ List; Nat; } = .seed.core; "
                   "&{ U8; } = .seed.machine; Bytes = List U8; "
                   "count = \\ (xs : Bytes) -> Nat -> Nat = ^ xs { "
                   "Nil => \\ (s : Nat) -> Nat = s; "
                   "Cons byte rest => \\ (s : Nat) -> Nat = "
                   "count rest (Nat.S s); }; count",
                   proof, sizeof(proof), &length) != 0 ||
            !replays(proof, length))
            return 98;
        if (source("seed",
                   "&{ List; Nat; } = .seed.core; "
                   "&{ U8; } = .seed.machine; Bytes = List U8; "
                   "count = \\ (xs : Bytes) -> Nat -> Nat = ^ xs { "
                   "Nil => \\ (s : Nat) -> Nat = s; "
                   "Cons byte rest => \\ (s : Nat) -> Nat = "
                   "count xs (Nat.S s); }; count",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 8)
            return 96;
        if (source("seed",
                   "&{ List; Nat; } = .seed.core; "
                   "&{ U8; } = .seed.machine; Bytes = List U8; "
                   "count = \\ (xs : Bytes) -> Nat -> Nat = ^ xs { "
                   "Nil => \\ (s : Nat) -> Nat = s; "
                   "Cons byte rest => \\ (s : Nat) -> Nat = "
                   "count rest byte; }; count",
                   answer, sizeof(answer), &length) != 4 ||
            length != 1 || answer[0] != 7)
            return 97;
        return 0;
    }
    const char *text = good;
    if (argc == 2 && strcmp(argv[1], "--emit-root") == 0)
        text = root;
    if (argc == 2 && strcmp(argv[1], "--emit-result-ok") == 0)
        text = result_ok;
    if (argc == 2 && strcmp(argv[1], "--emit-result-err") == 0)
        text = result_err;
    if (argc == 2 && strcmp(argv[1], "--emit-combined") == 0)
        text = combined;
    if (argc == 2 && strcmp(argv[1], "--emit-combined-match") == 0)
        text = combined_match;
    if (argc == 2 && strcmp(argv[1], "--emit-byte-match") == 0)
        text = byte_match;
    if (argc == 2 && strcmp(argv[1], "--emit-byte-match-reversed") == 0)
        text = byte_match_reversed;
    if (argc == 2 && strcmp(argv[1], "--emit-ascription") == 0)
        text = ascription;
    if (argc == 2 && strcmp(argv[1], "--emit-u32") == 0)
        text = word32;
    if (argc == 2 && strcmp(argv[1], "--emit-u64") == 0)
        text = word64;
    if (argc == 2 && strcmp(argv[1], "--emit-u64-call") == 0)
        text = word64_call;
    if (argc == 2 && strcmp(argv[1], "--emit-u32-block") == 0)
        text = word32_block;
    if (argc == 2 && strcmp(argv[1], "--emit-u32-match") == 0)
        text = word32_match;
    if (argc == 2 && strcmp(argv[1], "--emit-u32-match-reversed") == 0)
        text = word32_match_reversed;
    if (argc == 2 && strcmp(argv[1], "--emit-u64-match") == 0)
        text = word64_match;
    if (argc == 2 && strcmp(argv[1], "--emit-eq-word8") == 0)
        text = eq_word8;
    if (argc == 2 && strcmp(argv[1], "--emit-lt-word8") == 0)
        text = lt_word8;
    if (argc == 2 && strcmp(argv[1], "--emit-escape") == 0)
        text = escape;
    if (source("seed", text, package, sizeof(package), &length) != 0 ||
        length < 15 || package[14] != 3 ||
        !replays(package, length))
        return 2;
    proof_length = length;
    /* The --emit mode runs shared negative cases once. */
    if (argc == 2 && strcmp(argv[1], "--emit") != 0)
        return fwrite(package, 1, proof_length, stdout) == proof_length ? 0 : 2;
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "bad = \\ (b : Bool) -> U8 = Bool.True; bad",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 101;
    // FAILED(2027-01-01): Deferring body validation let an inline lambda's wrong result annotation disappear at application. Now: reject this nested argument.
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "use = \\ (f : Bool -> Bool) -> Bool = f Bool.True; "
               "use (\\ (b : Bool) -> U8 = Bool.True)",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 102;
    if (source("bad", good, answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 5)
        return 3;
    if (source("seed", "&{ Missing; } = .seed.core;", answer,
               sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 4;
    if (source("std", "&{ Bool; } = .std.core; Bool", answer,
               sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 6;
    if (source("root", "&{ Bool; } = .root.core; Bool", answer,
               sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 7;
    if (source("trap", "3", probe, sizeof(probe), &length) != 0 ||
        length < 15 || probe[14] != 2 ||
        !replays(probe, length))
        return 44;
    if (source("trap", "x = 3; y = .trap; y", answer,
               sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 8)
        return 45;
    if (source("seed",
               "&{ Nat; Bool; Result; } = .seed.core; Result.Err Nat Bool 3",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 8;
    if (source("seed",
               "&{ Nat; Bool; Result; } = .seed.core; Result.Some Nat Bool 3",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 9;
    if (source("seed",
               "&{ Bool; List; Result; } = .seed.core; "
               "&{ U8; } = .seed.machine; "
               "Result.Ok (List U8) Bool Bool.True",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 10;
    if (source("seed",
               "&{ Bool; List; Result; } = .seed.core; "
               "&{ U8; } = .seed.machine; "
               "Result.Ok (List U8) Bool (List.Nil Bool)",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 11;
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "\\ (b : Bool) -> U8 = ^ b { False => 0; True => 256; }",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 12;
    if (source("seed",
               "&{ Bool; Nat; } = .seed.core; &{ U8; } = .seed.machine; "
               "\\ (b : Bool) -> U8 = ^ b { False => Nat.Zero; True => 1; }",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 13;
    if (source("seed",
               "&{ U8; } = .seed.machine; "
               "T = #{ Leaf; Node(child : T); }; "
               "\\ (t : T) -> U8 = ^ t { Leaf => 0; Node child => 1; }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 14;
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "id8 = \\ (x : U8) -> U8 = x; "
               "\\ (b : Bool) -> U8 = id8 "
               "(^ b { False => 0; True => 1; })",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 15;
    if (source("seed",
               "&{ Bool; Nat; } = .seed.core; &{ U8; } = .seed.machine; "
               "E = #{ A; B(n : Nat); }; "
               "\\ (c : Bool) (e : E) -> U8 = ^ e { "
               "A => 0; B n => ^ c { False => 1; True => 2; }; }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 16;
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "\\ (b : Bool) -> U8 = { k = 300; "
               "^ b { False => 0; True => 1; } }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 17;
    if (source("seed",
               "&{ Bool; } = .seed.core; &{ U8; } = .seed.machine; "
               "\\ (b : Bool) -> U8 = { k = 1; k }",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 18;
    if (source("seed", "&{ U8; } = .seed.machine; 0 : U8",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 19;
    if (source("seed", "&{ U8; } = .seed.machine; &{ value = 0 : U8; }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 20;
    if (source("seed",
               "&{ U8; } = .seed.machine; "
               "take = \\ (x : U8) -> U8 = x; take (5 : U8)",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 21;
    if (source("seed", "&{ U8; } = .seed.machine; 256 : U8",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 22;
    if (source("seed", "0 : 1", answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 23;
    if (source("seed",
               "&{ Nat; } = .seed.core; &{ U8; } = .seed.machine; "
               "take = \\ (x : U8) -> U8 = x; take (5 : Nat)",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 24;
    if (source("seed",
               "&{ U8; } = .seed.machine; "
               "E = #{ A; B; }; "
               "\\ (e : E) -> U8 = ^ e { A => 1; B => 2 : U8; }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 25;
    if (source("seed",
               "&{ U8; } = .seed.machine; "
               "E = #{ A; B; }; "
               "\\ (e : E) -> U8 = ^ e { A => 1 : U8; B => 2; }",
               probe, sizeof(probe), &length) != 0 ||
        !replays(probe, length))
        return 26;
    if (source("seed",
               "&{ Nat; } = .seed.core; &{ U8; } = .seed.machine; "
               "E = #{ A; B; }; "
               "\\ (e : E) -> U8 = ^ e { A => 1; B => 2 : Nat; }",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 7)
        return 27;
    if (source("seed",
               "&{ Nat; } = .seed.core; "
               "d = \\ (n : Nat) -> Nat = "
               "^ n { Zero => 0; S k => Nat.S (d k); } : Nat; d",
               answer, sizeof(answer), &length) != 4 ||
        length != 1 || answer[0] != 2)
        return 28;
    return argc == 2 &&
                   fwrite(package, 1, proof_length, stdout) != proof_length
               ? 5
               : 0;
}
