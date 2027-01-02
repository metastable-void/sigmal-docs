// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                          size_t *, uint64_t *, size_t);

static uint64_t scratch[1048577];
static uint64_t tower_scratch[4194305];

static int run_with_scratch(const uint8_t *input, size_t input_len,
                            uint32_t allowance, uint64_t *words,
                            size_t capacity) {
    uint8_t output[8] = {0};
    size_t length = 0;
    words[capacity] = UINT64_C(0x1423b6e50ac9d778);
    int actual = dependentProof(input, input_len, allowance, output, sizeof(output),
                                &length, words, capacity);
    if (length != 1 || words[capacity] != UINT64_C(0x1423b6e50ac9d778))
        return -1;
    if (actual == 0)
        return 256 + output[0];
    return actual == 4 ? output[0] : -1;
}

static int run(const uint8_t *input, size_t input_len, uint32_t allowance) {
    return run_with_scratch(input, input_len, allowance, scratch, 1048576);
}

static int outcome(uint8_t mode, uint32_t allowance) {
    return run(&mode, 1, allowance);
}

static int framed_goal(const char *name, const uint8_t *package,
                       size_t package_len) {
    static const uint8_t nat[] = {0x82, 10, 0};
    static const uint8_t unit[] = {0x82, 10, 1};
    static const uint8_t sort[] = {0x82, 2, 0};
    static const uint8_t function[] = {0x83, 3, 0x82, 10, 0, 0x82, 10, 0};
    const uint8_t *goal = NULL;
    size_t goal_len = 0;
    if (strcmp(name, "nat") == 0) {
        goal = nat;
        goal_len = sizeof(nat);
    } else if (strcmp(name, "unit") == 0) {
        goal = unit;
        goal_len = sizeof(unit);
    } else if (strcmp(name, "sort") == 0) {
        goal = sort;
        goal_len = sizeof(sort);
    } else if (strcmp(name, "function") == 0) {
        goal = function;
        goal_len = sizeof(function);
    } else {
        return -1;
    }
    static uint8_t packet[65535 + 2 + sizeof(function)];
    packet[0] = 18;
    packet[1] = (uint8_t)(0x40 + goal_len);
    memcpy(packet + 2, goal, goal_len);
    memcpy(packet + 2 + goal_len, package, package_len);
    return run(packet, 2 + goal_len + package_len, 8192);
}

static int framed_structural_goal(const uint8_t *frame, size_t frame_len,
                                  const uint8_t *package, size_t package_len) {
    if (frame_len > 255 || package_len > 65535)
        return -1;
    uint8_t packet[65535 + 258];
    size_t prefix = frame_len < 24 ? 2 : 3;
    packet[0] = 19;
    packet[1] = frame_len < 24 ? (uint8_t)(0x40 + frame_len) : 0x58;
    if (prefix == 3)
        packet[2] = (uint8_t)frame_len;
    memcpy(packet + prefix, frame, frame_len);
    memcpy(packet + prefix + frame_len, package, package_len);
    return run(packet, prefix + frame_len + package_len, 8192);
}

static int replay_at_with_scratch(const uint8_t *package, size_t length,
                                  uint32_t allowance, uint64_t *words,
                                  size_t capacity) {
    if (length > 65535)
        return -1;
    uint8_t packet[65536];
    packet[0] = 17;
    memcpy(packet + 1, package, length);
    return run_with_scratch(packet, length + 1, allowance, words, capacity);
}

static int replay_at(const uint8_t *package, size_t length,
                     uint32_t allowance) {
    return replay_at_with_scratch(package, length, allowance, scratch, 1048576);
}

static int replay(const uint8_t *package, size_t length) {
    return replay_at(package, length, 8192);
}

static size_t write_def_ref(uint8_t *out, uint8_t slot) {
    out[0] = 0x82;
    out[1] = 1;
    if (slot < 24) {
        out[2] = slot;
        return 3;
    }
    out[2] = 0x18;
    out[3] = slot;
    return 4;
}

static int check_wide_definitions(void) {
    static const uint8_t prefix[] = {
        0x88, 0x6c, 's', 'i', 'g', 'm', 'a', 'l', '-', 'p',
        'r', 'o', 'o', 'f', 2, 0x65, 'f', 'i', 'r', 's', 't',
        0x80, 0x81, 0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
        0x63, 'N', 'a', 't', 0x99, 0x01, 0x2c
    };
    static const uint8_t definition[] = {
        0x82, 0x82, 10, 0, 0x83, 0x13, 0x81, 0, 0
    };
    static const uint8_t sort_definition[] = {
        0x82, 0x82, 2, 1, 0x82, 2, 0
    };
    static const uint8_t claim[] = {0x82, 10, 0};
    uint8_t package[sizeof(prefix) + 300 * sizeof(definition) +
                    sizeof(claim) + 5];
    size_t at = 0;
    memcpy(package + at, prefix, sizeof(prefix));
    at += sizeof(prefix);
    for (size_t i = 0; i < 300; ++i) {
        const uint8_t *row = i == 43 || i == 256 ? sort_definition : definition;
        size_t row_size = i == 43 || i == 256 ? sizeof(sort_definition)
                                               : sizeof(definition);
        memcpy(package + at, row, row_size);
        at += row_size;
    }
    size_t claim_at = at;
    memcpy(package + at, claim, sizeof(claim));
    at += sizeof(claim);
    size_t narrow = write_def_ref(package + at, 255);
    if (replay_at_with_scratch(package, at + narrow, UINT32_MAX,
                               tower_scratch, 4194304) != 257)
        return 180;
    const uint8_t wide[] = {0x82, 1, 0x19, 1, 0};
    memcpy(package + at, wide, sizeof(wide));
    package[claim_at + 1] = 2;
    package[claim_at + 2] = 1;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 257)
        return 181;
    package[claim_at + 1] = 10;
    package[claim_at + 2] = 0;
    package[at + 4] = 43;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 257)
        return 182;
    package[at + 4] = 44;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 2)
        return 185;
    package[at + 3] = 4;
    package[at + 4] = 0;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 2)
        return 183;
    package[at + 3] = 1;
    package[at + 4] = 43;
    package[sizeof(prefix) - 2] = 4;
    package[sizeof(prefix) - 1] = 0;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 2)
        return 186;
    package[sizeof(prefix) - 2] = 4;
    package[sizeof(prefix) - 1] = 1;
    if (replay_at_with_scratch(package, at + sizeof(wide), UINT32_MAX,
                               tower_scratch, 4194304) != 4)
        return 184;
    return 0;
}

int main(int argc, char **argv) {
    if ((argc == 2 && (strcmp(argv[1], "--stdin") == 0 ||
                       strcmp(argv[1], "--stdin-bool") == 0 ||
                       strcmp(argv[1], "--stdin-op") == 0 ||
                       strcmp(argv[1], "--stdin-op-width") == 0 ||
                       strcmp(argv[1], "--stdin-op-no-u8") == 0 ||
                       strcmp(argv[1], "--stdin-op-matrix") == 0 ||
                       strcmp(argv[1], "--stdin-op-mixed") == 0 ||
                       strcmp(argv[1], "--stdin-bool-field") == 0 ||
                       strcmp(argv[1], "--stdin-result") == 0 ||
                       strcmp(argv[1], "--stdin-result-err") == 0 ||
                       strcmp(argv[1], "--stdin-result-elim") == 0 ||
                       strcmp(argv[1], "--stdin-structural") == 0 ||
                       strcmp(argv[1], "--stdin-twins") == 0 ||
                       strcmp(argv[1], "--stdin-level") == 0 ||
                       strcmp(argv[1], "--stdin-constructor") == 0 ||
                       strcmp(argv[1], "--stdin-pred") == 0 ||
                       strcmp(argv[1], "--stdin-list") == 0 ||
                       strcmp(argv[1], "--stdin-list-nil") == 0 ||
                       strcmp(argv[1], "--stdin-list-elim") == 0 ||
                       strcmp(argv[1], "--stdin-u8") == 0 ||
                       strcmp(argv[1], "--stdin-u32") == 0 ||
                       strcmp(argv[1], "--stdin-u64") == 0 ||
                       strcmp(argv[1], "--stdin-enum-elim") == 0 ||
                       strcmp(argv[1], "--stdin-enum-three") == 0 ||
                       strcmp(argv[1], "--stdin-fields") == 0 ||
                       strcmp(argv[1], "--stdin-u8-fields") == 0 ||
                       strcmp(argv[1], "--stdin-tree") == 0 ||
                       strcmp(argv[1], "--stdin-no-nat-unit") == 0 ||
                       strcmp(argv[1], "--stdin-nested-record") == 0 ||
                       strcmp(argv[1], "--stdin-prefix-u8") == 0 ||
                       strcmp(argv[1], "--stdin-record") == 0)) ||
        (argc == 4 && strcmp(argv[1], "--stdin-goals") == 0)) {
        /* shortcut: fixture packages fit in 65535 bytes; stream larger tests. */
        static uint8_t package[65535];
        size_t length = fread(package, 1, sizeof(package), stdin);
        if (ferror(stdin) || fgetc(stdin) != EOF || ferror(stdin))
            return 75;
        if (argc == 4) {
            int good = framed_goal(argv[2], package, length);
            int bad = framed_goal(argv[3], package, length);
            return good != 257 ? 93 : bad != 1 ? 94 : 0;
        }
        if (strcmp(argv[1], "--stdin-bool") == 0) {
            if (length != 51 ||
                memcmp(package + 33, "Bool", 4) != 0 ||
                memcmp(package + 47, "True", 4) != 0 ||
                replay(package, length) != 257)
                return 192;
            package[47] = 'X';
            if (replay(package, length) != 2)
                return 193;
            package[47] = 'T';
            memcpy(package + 33, "Unit", 4);
            if (replay(package, length) != 2)
                return 194;
            memcpy(package + 33, "Bool", 4);
            package[14] = 1;
            return replay(package, length) == 2 ? 0 : 195;
        }
        if (strcmp(argv[1], "--stdin-nested-record") == 0) {
            int result = replay_at_with_scratch(package, length, 8192,
                                                tower_scratch, 4194304);
            return result == 257 ? 0 : result > 0 && result < 256 ? result : 90;
        }
        if (strcmp(argv[1], "--stdin-prefix-u8") == 0) {
            static const uint8_t frame[] = {
                0x81, 0x82, 0x67,
                'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8', 0x82, 2, 0,
            };
            int result = framed_structural_goal(frame, sizeof(frame), package,
                                                length);
            return result == 257 ? 0 : result > 0 && result < 256 ? result : 196;
        }
        if (strcmp(argv[1], "--stdin-op") == 0) {
            static const uint8_t marker[] = "\x82\x15\x67" "eqWord8";
            size_t site = 0;
            while (site + sizeof(marker) - 1 <= length &&
                   memcmp(package + site, marker, sizeof(marker) - 1) != 0)
                ++site;
            if (site + sizeof(marker) - 1 > length ||
                package[14] != 3 || replay(package, length) != 257)
                return 238;
            package[14] = 2;
            if (replay(package, length) != 2)
                return 239;
            package[14] = 3;
            package[site] = 0x83;
            if (replay(package, length) != 2)
                return 240;
            package[site] = 0x82;
            package[site + 3] = 'x';
            return replay(package, length) == 4 ? 0 : 241;
        }
        if (strcmp(argv[1], "--stdin-op-width") == 0) {
            static const uint8_t marker[] = "\x82\x15\x68" "eqWord64";
            size_t site = 0;
            while (site + sizeof(marker) - 1 <= length &&
                   memcmp(package + site, marker, sizeof(marker) - 1) != 0)
                ++site;
            if (site + sizeof(marker) - 1 > length ||
                replay(package, length) != 257)
                return 250;
            memcpy(package + site + 3, "wrapAdd8", 8);
            return replay(package, length) == 1 ? 0 : 251;
        }
        if (strcmp(argv[1], "--stdin-op-no-u8") == 0) {
            if (length < 37 || package[14] != 3 ||
                memcmp(package + 33, "Bool", 4) != 0 ||
                replay(package, length) != 257)
                return 242;
            package[33] = 'X';
            return replay(package, length) == 4 ? 0 : 243;
        }
        if (strcmp(argv[1], "--stdin-op-matrix") == 0 ||
            strcmp(argv[1], "--stdin-op-mixed") == 0) {
            static const uint8_t marker[] = "\x82\x15\x67" "ltWord8";
            size_t sites[3], count = 0;
            for (size_t i = 0; i + sizeof(marker) - 1 <= length; ++i) {
                if (memcmp(package + i, marker, sizeof(marker) - 1) != 0)
                    continue;
                if (count == 3)
                    return 244;
                sites[count++] = i + 3;
                i += sizeof(marker) - 2;
            }
            if (count != 3 || replay(package, length) != 257)
                return 245;
            memcpy(package + sites[1], "eqWord8", 7);
            if (strcmp(argv[1], "--stdin-op-mixed") == 0)
                return fwrite(package, 1, length, stdout) == length ? 0 : 246;
            if (replay(package, length) != 1)
                return 247;
            memcpy(package + sites[1], "ltWord8", 7);
            memcpy(package + sites[0], "eqWord8", 7);
            memcpy(package + sites[2], "eqWord8", 7);
            if (replay(package, length) != 1)
                return 248;
            memcpy(package + sites[1], "eqWord8", 7);
            return replay(package, length) == 257 ? 0 : 249;
        }
        if (strcmp(argv[1], "--stdin-bool-field") == 0)
            return replay(package, length) == 257 ? 0 : 196;
        if (strcmp(argv[1], "--stdin-result") == 0) {
            if (length != 105 || memcmp(package + 33, "Result", 6) != 0 ||
                memcmp(package + 92, "Ok", 2) != 0 ||
                replay(package, length) != 257)
                return 197;
            static const uint8_t frame[] = {
                0x83,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x64, 'U', 'n', 'i', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x63, 'N', 'a', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x66, 'R', 'e', 's', 'u', 'l', 't',
                0x83, 5, 0x83, 5, 0x82, 10, 2, 0x82, 10, 1, 0x82, 10, 0,
            };
            if (framed_structural_goal(frame, sizeof(frame), package,
                                       length) != 257)
                return 201;
            uint8_t wrong_frame[sizeof(frame)];
            memcpy(wrong_frame, frame, sizeof(frame));
            wrong_frame[sizeof(frame) - 4] = 0;
            wrong_frame[sizeof(frame) - 1] = 1;
            if (framed_structural_goal(wrong_frame, sizeof(wrong_frame),
                                       package, length) != 1)
                return 202;
            package[92] = 'N';
            if (replay(package, length) != 2)
                return 198;
            package[92] = 'O';
            package[33] = 'r';
            if (replay(package, length) != 4)
                return 199;
            package[33] = 'R';
            package[76] = 2; /* The claim's Ok payload changes to Unit. */
            return replay(package, length) == 1 ? 0 : 200;
        }
        if (strcmp(argv[1], "--stdin-result-err") == 0) {
            if (length != 111 || memcmp(package + 33, "Result", 6) != 0 ||
                memcmp(package + 92, "Err", 3) != 0 ||
                replay(package, length) != 257)
                return 203;
            package[92] = 'X';
            if (replay(package, length) != 2)
                return 204;
            package[92] = 'E';
            package[79] = 1; /* The claim's error type changes from Unit to Nat. */
            return replay(package, length) == 1 ? 0 : 205;
        }
        if (strcmp(argv[1], "--stdin-result-elim") == 0) {
            if (length != 165 || package[0x64] != 0x88 ||
                package[0x65] != 12 || package[0x68] != 0x82 ||
                replay(package, length) != 257)
                return 206;
            static const uint8_t frame[] = {
                0x83,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x64, 'U', 'n', 'i', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x63, 'N', 'a', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                    0x66, 'R', 'e', 's', 'u', 'l', 't',
                0x83, 3, 0x83, 5, 0x83, 5, 0x82, 10, 2,
                    0x82, 10, 1, 0x82, 10, 0, 0x82, 10, 1,
            };
            if (framed_structural_goal(frame, sizeof(frame), package,
                                       length) != 257)
                return 208;
            package[0x97] = 'X'; /* Unknown arm keys cannot be replayed. */
            if (replay(package, length) != 2)
                return 209;
            package[0x97] = 'O';
            package[0x68] = 0x81; /* Result needs both A and E. */
            return replay(package, length) == 2 ? 0 : 207;
        }
        if (strcmp(argv[1], "--stdin-record") == 0) {
            if (length != 105 || package[37] != 0x82 ||
                package[42] != 0 || package[46] != 2 ||
                memcmp(package + length - 5, "\x83\x13\x81\x00\x03", 5) != 0 ||
                replay(package, length) != 257 ||
                framed_goal("nat", package, length) != 1)
                return 234;
            package[46] = 0;
            if (replay(package, length) != 2)
                return 235;
            package[46] = 2;
            package[37] = 0x83;
            if (replay(package, length) != 2)
                return 236;
            package[37] = 0x82;
            package[42] = 1;
            if (replay(package, length) != 4)
                return 237;
            package[42] = 0;
            package[length - 5] = 0x82;
            package[length - 4] = 0;
            package[length - 3] = 0;
            return replay(package, length - 2) == 2 ? 0 : 238;
        }
        if (strcmp(argv[1], "--stdin-tree") == 0) {
            if (length != 153 || replay(package, length) != 257 ||
                replay_at(package, length, 0) != 3)
                return 233;
            static const uint8_t frame[] = {
                0x82, 0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8',
                0x83, 0x80, 0x82, 2, 0, 0x82,
                0x83, 0x82, 0, 0x64, 'L', 'e', 'a', 'f',
                0x81, 0x82, 10, 0, 0x82, 10, 1,
                0x83, 0x82, 0, 0x64, 'F', 'o', 'r', 'k',
                0x82, 0x82, 10, 1, 0x82, 10, 1, 0x82, 10, 1,
                0x83, 3, 0x82, 10, 1, 0x82, 10, 0,
            };
            if (framed_structural_goal(frame, sizeof(frame), package,
                                       length) != 257)
                return 236;
            uint8_t wrong_frame[sizeof(frame)];
            memcpy(wrong_frame, frame, sizeof(frame));
            wrong_frame[0x2d] = 0; /* A caller child becomes U8. */
            if (framed_structural_goal(wrong_frame, sizeof(wrong_frame),
                                       package, length) != 1)
                return 237;
            uint8_t changed[153];
            memcpy(changed, package, length);
            changed[0x34] = 2; /* Fork.left points past the family table. */
            if (replay(changed, length) != 2)
                return 234;
            changed[0x34] = 0; /* Fork.left is U8, but its arm expects an IH. */
            if (replay(changed, length) != 1)
                return 235;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-u8") == 0) {
            if (length != 47 || replay(package, length) != 257)
                return 180;
            if (replay_at(package, length, 0) != 3)
                return 188;
            if (framed_goal("nat", package, length) != 1)
                return 189;
            uint8_t frame[16];
            memcpy(frame, package + 22, 13);
            memcpy(frame + 13, package + 36, 3);
            if (framed_structural_goal(frame, sizeof(frame), package, length) != 257)
                return 190;
            uint8_t changed[48];
            memcpy(changed, package, length);
            changed[43] = 16;
            if (replay(changed, length) != 4)
                return 181;
            changed[43] = 8;
            changed[44] = 1;
            if (replay(changed, length) != 4)
                return 182;
            changed[44] = 0;
            changed[45] = 0x19;
            changed[46] = 1;
            changed[47] = 0;
            if (replay(changed, sizeof(changed)) != 2)
                return 183;
            changed[45] = 0x18;
            changed[46] = 23;
            if (replay(changed, length) != 2)
                return 184;
            static const uint8_t large_payload[] = {
                0x1b, 0, 0, 0, 1, 0, 0, 0, 0xff,
            };
            uint8_t large[45 + sizeof(large_payload)];
            memcpy(large, package, 45);
            memcpy(large + 45, large_payload, sizeof(large_payload));
            if (replay(large, sizeof(large)) != 2)
                return 187;
            static const uint8_t nat_payload[] = {
                0x83, 19, 0x81, 0, 0x18, 0xff,
            };
            uint8_t wrong_type[39 + sizeof(nat_payload)];
            memcpy(wrong_type, package, 39);
            memcpy(wrong_type + 39, nat_payload, sizeof(nat_payload));
            if (replay(wrong_type, sizeof(wrong_type)) != 1)
                return 191;
            static const uint8_t claim[] = {
                0x83, 3, 0x83, 3, 0x82, 10, 0, 0x82, 2, 0,
                0x83, 3, 0x83, 5, 0x82, 0, 0,
                0x83, 19, 0x83, 3, 8, 0, 0x18, 0xff,
                0x83, 5, 0x82, 0, 1,
                0x83, 19, 0x83, 3, 8, 0, 0x18, 0xfe,
            };
            static const uint8_t evidence[] = {
                0x83, 4, 0x83, 3, 0x82, 10, 0, 0x82, 2, 0,
                0x83, 4, 0x83, 5, 0x82, 0, 0,
                0x83, 19, 0x83, 3, 8, 0, 0x18, 0xff,
                0x82, 0, 0,
            };
            uint8_t dependent[36 + sizeof(claim) + sizeof(evidence)];
            memcpy(dependent, package, 36);
            memcpy(dependent + 36, claim, sizeof(claim));
            memcpy(dependent + 36 + sizeof(claim), evidence, sizeof(evidence));
            if (replay(dependent, sizeof(dependent)) != 1)
                return 185;
            dependent[36 + sizeof(claim) - 1] = 0xff;
            if (replay(dependent, sizeof(dependent)) != 257)
                return 186;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-u32") == 0 ||
            strcmp(argv[1], "--stdin-u64") == 0) {
            int wide = strcmp(argv[1], "--stdin-u64") == 0;
            if (length != (wide ? 56u : 52u) ||
                package[45] != (wide ? 64u : 32u) ||
                replay(package, length) != 257 ||
                replay_at(package, length, 0) != 3 ||
                framed_goal("nat", package, length) != 1)
                return 239;
            package[45] = wide ? 32 : 64;
            if (replay(package, length) != (wide ? 2 : 1))
                return 245;
            package[45] = wide ? 64 : 32;
            uint8_t invalid_width[56];
            memcpy(invalid_width, package, length);
            invalid_width[44] = 16;
            memmove(invalid_width + 45, invalid_width + 46, length - 46);
            if (replay(invalid_width, length - 1) != 4)
                return 240;
            invalid_width[44] = 0x18;
            if (replay(invalid_width, length - 1) != 2)
                return 244;
            package[46] = 1;
            if (replay(package, length) != 4)
                return 241;
            package[46] = 0;
            package[34] = 'X';
            if (replay(package, length) != 4)
                return 242;
            package[34] = wide ? '6' : '3';
            if (!wide) {
                uint8_t overflow[47 + 9];
                memcpy(overflow, package, 47);
                static const uint8_t too_large[] = {
                    0x1b, 0, 0, 0, 1, 0, 0, 0, 0
                };
                memcpy(overflow + 47, too_large, sizeof(too_large));
                if (replay(overflow, sizeof(overflow)) != 2)
                    return 243;
            }
            return 0;
        }
        if (strcmp(argv[1], "--stdin-pred") == 0) {
            if (length != 99 || replay(package, length) != 257 ||
                framed_goal("function", package, length) != 257 ||
                framed_goal("nat", package, length) != 1 ||
                replay_at(package, length, 0) != 3 ||
                replay_at(package, length, UINT32_MAX) != 257)
                return 88;
            for (size_t prefix = 0; prefix < length; ++prefix)
                if (replay(package, prefix) == 257)
                    return 89;
            uint8_t changed[99];
            memcpy(changed, package, length);
            changed[0x32] = 0x87;
            if (replay(changed, length) != 2)
                return 90;
            memcpy(changed, package, length);
            changed[0x36] = 0x81;
            if (replay(changed, length) != 2)
                return 91;
            memcpy(changed, package, length);
            changed[0x3f] = 0x81;
            if (replay(changed, length) != 2)
                return 92;
            memcpy(changed, package, length);
            changed[0x44] = 'X';
            if (replay(changed, length) != 2)
                return 95;
            memcpy(changed, package, length);
            changed[0x50] = 2;
            if (replay(changed, length) != 1)
                return 96;
            memcpy(changed, package, length);
            changed[0x5f] = 0x81;
            if (replay(changed, length) != 2)
                return 99;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-enum-elim") == 0) {
            if (length != 126 || replay(package, length) != 257 ||
                replay_at(package, length, 0) != 3)
                return 176;
            static const uint8_t key[] = {0x64, 'L', 'e', 'f', 't'};
            size_t arm = length;
            size_t found = 0;
            for (size_t i = 0; i + sizeof(key) <= length; ++i)
                if (memcmp(package + i, key, sizeof(key)) == 0) {
                    if (++found == 2)
                        arm = i;
                }
            if (found != 2 || arm == length)
                return 177;
            package[arm + 1] = 'X';
            if (replay(package, length) != 2)
                return 178;
            package[arm + 1] = 'L';
            static const size_t lengths[] = {0x55, 0x5e, 0x7a};
            for (size_t i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i) {
                uint8_t saved = package[lengths[i]];
                package[lengths[i]] = 0x81;
                int result = replay(package, length);
                package[lengths[i]] = saved;
                if (result != 2)
                    return 179;
            }
            return 0;
        }
        if (strcmp(argv[1], "--stdin-enum-three") == 0) {
            if (replay(package, length) != 257)
                return 211;
            static const uint8_t first[] = {0x82, 0x82, 0, 0x61, 'A'};
            static const uint8_t second[] = {0x82, 0x82, 0, 0x61, 'B'};
            size_t a = length, b = length;
            for (size_t i = 0; i + sizeof(first) <= length; ++i) {
                if (memcmp(package + i, first, sizeof(first)) == 0)
                    a = i;
                if (memcmp(package + i, second, sizeof(second)) == 0)
                    b = i;
            }
            if (a == 0 || a == length || b == length ||
                package[a - 1] != 0x83)
                return 212;
            package[a - 1] = 0x82;
            if (replay(package, length) != 2)
                return 213;
            package[a - 1] = 0x83;
            package[b + 4] = 'A';
            if (replay(package, length) != 2)
                return 214;
            package[b + 4] = 'X';
            if (replay(package, length) != 2)
                return 215;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-fields") == 0) {
            static const uint8_t frame[] = {
                0x84,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x64, 'U', 'n', 'i', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x63, 'N', 'a', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x64, 'L', 'i', 's', 't',
                0x83, 0x80, 0x82, 0x02, 0x00, 0x82,
                0x83, 0x82, 0x00, 0x64, 'N', 'a', 'm', 'e',
                0x82, 0x82, 10, 1, 0x82, 10, 1, 0x82, 10, 3,
                0x83, 0x82, 0x00, 0x65, 'A', 'p', 'p', 'l', 'y',
                0x80, 0x82, 10, 3,
                0x83, 3, 0x83, 5, 0x82, 10, 2, 0x82, 10, 3,
                0x82, 10, 1,
            };
            if (replay(package, length) != 257 ||
                framed_structural_goal(frame, sizeof(frame), package,
                                       length) != 257)
                return 216;
            static const uint8_t name[] = {
                0x83, 0x82, 0x00, 0x64, 'N', 'a', 'm', 'e', 0x82,
            };
            size_t pos = sizeof(frame);
            for (size_t i = 0; i + sizeof(name) <= sizeof(frame); ++i)
                if (memcmp(frame + i, name, sizeof(name)) == 0)
                    pos = i;
            if (pos == sizeof(frame))
                return 217;
            uint8_t changed[sizeof(frame)];
            memcpy(changed, frame, sizeof(frame));
            changed[pos + 11] = 0;
            if (framed_structural_goal(changed, sizeof(changed), package,
                                       length) != 1)
                return 218;
            changed[pos + 11] = 3;
            if (framed_structural_goal(changed, sizeof(changed), package,
                                       length) != 1)
                return 219;
            changed[pos + 11] = 4;
            if (framed_structural_goal(changed, sizeof(changed), package,
                                       length) != 2)
                return 220;
            uint8_t shorter[sizeof(frame) - 3];
            memcpy(shorter, frame, pos + 12);
            memcpy(shorter + pos + 12, frame + pos + 15,
                   sizeof(frame) - pos - 15);
            shorter[pos + 8] = 0x81;
            if (framed_structural_goal(shorter, sizeof(shorter), package,
                                       length) != 1)
                return 221;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-u8-fields") == 0) {
            static const uint8_t frame[] = {
                0x83,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x63, 'N', 'a', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8',
                0x83, 0x80, 0x82, 2, 0, 0x81,
                0x83, 0x82, 0, 0x64, 'B', 'y', 't', 'e',
                0x81, 0x82, 10, 1, 0x82, 10, 2,
                0x82, 10, 2,
            };
            if (replay(package, length) != 257 ||
                framed_structural_goal(frame, sizeof(frame), package,
                                       length) != 257)
                return 230;
            uint8_t changed[sizeof(frame)];
            memcpy(changed, frame, sizeof(frame));
            static const uint8_t field[] = {
                0x64, 'B', 'y', 't', 'e', 0x81, 0x82, 10, 1,
            };
            size_t pos = sizeof(frame);
            for (size_t i = 0; i + sizeof(field) <= sizeof(frame); ++i)
                if (memcmp(frame + i, field, sizeof(field)) == 0)
                    pos = i;
            if (pos == sizeof(frame))
                return 231;
            changed[pos + sizeof(field) - 1] = 0;
            if (framed_structural_goal(changed, sizeof(changed), package,
                                       length) != 1)
                return 232;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-list") == 0) {
            if (replay(package, length) != 257 ||
                replay_at(package, length, 0) != 3 ||
                framed_goal("nat", package, length) != 1)
                return 161;
            static const uint8_t key[] = {0x64, 'C', 'o', 'n', 's'};
            for (size_t i = 0; i + sizeof(key) <= length; ++i) {
                if (memcmp(package + i, key, sizeof(key)) != 0)
                    continue;
                package[i + 1] = 'X';
                if (replay(package, length) != 2)
                    return 162;
                package[i] = 0x63;
                memcpy(package + i + 1, "Nil", 3);
                memmove(package + i + 4, package + i + 5,
                        length - i - 5);
                return replay(package, length - 1) == 1 ? 0 : 164;
            }
            return 163;
        }
        if (strcmp(argv[1], "--stdin-list-nil") == 0) {
            static const uint8_t caller[] = {
                0x82,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x64, 'L', 'i', 's', 't',
                0x83, 5, 0x82, 10, 1, 0x82, 10, 0,
            };
            static const uint8_t wrong[] = {
                0x82,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x64, 'L', 'i', 's', 't',
                0x83, 5, 0x82, 10, 1,
                0x83, 5, 0x82, 10, 1, 0x82, 10, 0,
            };
            if (replay(package, length) != 257 ||
                framed_structural_goal(caller, sizeof(caller),
                                       package, length) != 257 ||
                framed_structural_goal(wrong, sizeof(wrong),
                                       package, length) != 1)
                return 165;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-list-elim") == 0) {
            static const uint8_t caller[] = {
                0x83,
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x63, 'N', 'a', 't',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x62, 'U', '8',
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x64, 'L', 'i', 's', 't',
                0x83, 3, 0x83, 5, 0x82, 10, 2, 0x82, 10, 1,
                0x82, 10, 0,
            };
            if (replay(package, length) != 257 ||
                replay_at(package, length, 0) != 3 ||
                framed_structural_goal(caller, sizeof(caller),
                                       package, length) != 257)
                return 166;
            for (size_t i = 0; i + 5 < length; ++i) {
                if (package[i] != 0x88 || package[i + 1] != 12 ||
                    package[i + 4] != 0x81)
                    continue;
                package[i + 2] = 1;
                if (replay(package, length) != 2)
                    return 169;
                package[i + 2] = 0;
                package[i + 4] = 0x80;
                return replay(package, length) == 2 ? 0 : 167;
            }
            return 168;
        }
        if (strcmp(argv[1], "--stdin-no-nat-unit") == 0) {
            static const uint8_t nat_goal[] = {
                0x81, 0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x63, 'N', 'a', 't', 0x82, 10, 0,
            };
            return replay(package, length) != 257 ||
                           framed_goal("nat", package, length) != 1 ||
                           framed_goal("unit", package, length) != 1 ||
                           framed_structural_goal(nat_goal, sizeof(nat_goal),
                                                  package, length) != 1
                       ? 97 : 0;
        }
        if (strcmp(argv[1], "--stdin-structural") == 0) {
            if (length != 68 || replay(package, length) != 257 ||
                framed_goal("nat", package, length) != 1 ||
                framed_goal("unit", package, length) != 1)
                return 98;
            static const uint8_t structural_goal[] = {
                0x81, 0x83, 0x80, 0x82, 2, 0, 0x82,
                0x83, 0x82, 0, 0x65, 'R', 'i', 'g', 'h', 't',
                0x80, 0x82, 10, 0,
                0x83, 0x82, 0, 0x64, 'L', 'e', 'f', 't',
                0x80, 0x82, 10, 0,
                0x82, 10, 0,
            };
            if (framed_structural_goal(structural_goal,
                                       sizeof(structural_goal), package,
                                       length) != 257)
                return 130;
            uint8_t structural_request[3 + sizeof(structural_goal) + 68];
            structural_request[0] = 19;
            structural_request[1] = 0x58;
            structural_request[2] = (uint8_t)sizeof(structural_goal);
            memcpy(structural_request + 3, structural_goal,
                   sizeof(structural_goal));
            memcpy(structural_request + 3 + sizeof(structural_goal), package,
                   length);
            if (run(structural_request, sizeof(structural_request), 0) != 3 ||
                run(structural_request, sizeof(structural_request),
                    UINT32_MAX) != 257)
                return 145;
            for (size_t prefix = 0; prefix < sizeof(structural_request);
                 ++prefix)
                if (run(structural_request, prefix, 8192) == 257)
                    return 146;
            static const uint8_t bad_head[] = {19, 0x59, 0, 35};
            static const uint8_t missing_frame[] = {19, 0x58, 35, 0x81};
            static const uint8_t oversized_frame[] = {19, 0x59, 1, 0};
            if (run(bad_head, sizeof(bad_head), 8192) != 2 ||
                run(missing_frame, sizeof(missing_frame), 8192) != 2 ||
                run(oversized_frame, sizeof(oversized_frame), 8192) != 4)
                return 147;
            static const uint8_t nat_row[] = {
                0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
                0x63, 'N', 'a', 't',
            };
            uint8_t shifted_goal[sizeof(structural_goal) + sizeof(nat_row)];
            shifted_goal[0] = 0x82;
            memcpy(shifted_goal + 1, nat_row, sizeof(nat_row));
            memcpy(shifted_goal + 1 + sizeof(nat_row), structural_goal + 1,
                   sizeof(structural_goal) - 1);
            shifted_goal[32] = 1;
            shifted_goal[44] = 1;
            shifted_goal[sizeof(shifted_goal) - 1] = 1;
            if (framed_structural_goal(shifted_goal, sizeof(shifted_goal),
                                       package, length) != 257)
                return 133;
            static const uint8_t definition_suffix[] = {
                0x81, 0x82, 0x82, 10, 0,
                0x83, 11, 0, 0x82, 0, 0x64, 'L', 'e', 'f', 't',
                0x82, 10, 0, 0x82, 1, 0,
            };
            uint8_t defined[54 + sizeof(definition_suffix)];
            memcpy(defined, package, 54);
            memcpy(defined + 54, definition_suffix,
                   sizeof(definition_suffix));
            if (framed_structural_goal(shifted_goal, sizeof(shifted_goal),
                                       defined, sizeof(defined)) != 257)
                return 138;
            uint8_t changed_goal[sizeof(structural_goal)];
            memcpy(changed_goal, structural_goal, sizeof(changed_goal));
            changed_goal[33] = 1;
            if (framed_structural_goal(changed_goal, sizeof(changed_goal),
                                       defined, sizeof(defined)) != 2)
                return 139;
            changed_goal[33] = 0;
            if (framed_structural_goal(changed_goal, sizeof(changed_goal),
                                       defined, sizeof(defined)) != 2)
                return 140;
            memcpy(changed_goal, structural_goal, sizeof(changed_goal));
            changed_goal[24] = 'X';
            if (framed_structural_goal(changed_goal, sizeof(changed_goal),
                                       package, length) != 1)
                return 131;
            memcpy(changed_goal, structural_goal, sizeof(changed_goal));
            changed_goal[5] = 1;
            if (framed_structural_goal(changed_goal, sizeof(changed_goal),
                                       package, length) != 1)
                return 132;
            memcpy(changed_goal, structural_goal, sizeof(changed_goal));
            changed_goal[10] = 0x64;
            memcpy(changed_goal + 11, "Left", 4);
            memmove(changed_goal + 15, structural_goal + 16,
                    sizeof(structural_goal) - 16);
            if (framed_structural_goal(changed_goal,
                                       sizeof(changed_goal) - 1, package,
                                       length) != 2)
                return 137;
            static const uint8_t empty_goal[] = {0x80, 0x82, 10, 0};
            if (framed_structural_goal(empty_goal, sizeof(empty_goal),
                                       package, length) != 2 ||
                framed_structural_goal(structural_goal,
                                       sizeof(structural_goal) - 1, package,
                                       length) != 2)
                return 134;
            uint8_t trailing_goal[sizeof(structural_goal) + 1];
            memcpy(trailing_goal, structural_goal, sizeof(structural_goal));
            trailing_goal[sizeof(structural_goal)] = 0;
            if (framed_structural_goal(trailing_goal, sizeof(trailing_goal),
                                       package, length) != 2)
                return 135;
            if (replay_at(package, length, 4) != 3)
                return 123;
            if (replay_at(package, length, UINT32_MAX) != 257)
                return 129;
            for (size_t prefix = 0; prefix < length; ++prefix)
                if (replay(package, prefix) == 257)
                    return 124;
            uint8_t changed[68];
            memcpy(changed, package, length);
            changed[57] = 1;
            if (framed_structural_goal(structural_goal,
                                       sizeof(structural_goal), changed,
                                       length) != 2)
                return 136;
            memcpy(changed, package, length);
            changed[64] = 'X';
            if (replay(changed, length) != 2)
                return 99;
            memcpy(changed, package, length);
            changed[40] = 1;
            if (replay(changed, length) != 2)
                return 100;
            memcpy(changed, package, length);
            changed[56] = 2;
            if (replay(changed, length) != 1)
                return 101;
            memcpy(changed, package, length);
            changed[24] = 0x81;
            if (replay(changed, length) != 4)
                return 102;
            memcpy(changed, package, length);
            changed[37] = 0x81;
            if (replay(changed, length) != 4)
                return 103;
            memcpy(changed, package, length);
            changed[33] = 0xc3;
            changed[34] = 0xa9;
            if (replay(changed, length) != 4)
                return 104;
            memcpy(changed, package, length);
            changed[29] = 0x82;
            if (replay(changed, length) != 2)
                return 120;
            memcpy(changed, package, length);
            changed[31] = 9;
            if (replay(changed, length) != 2)
                return 121;
            memcpy(changed, package, length);
            changed[31] = 1;
            if (replay(changed, length) != 4)
                return 122;
            memcpy(changed, package, length);
            changed[26] = 0;
            if (replay(changed, length) != 2)
                return 125;
            memcpy(changed, package, length);
            changed[39] = 1;
            if (replay(changed, length) != 2)
                return 126;
            memcpy(changed, package, length);
            changed[39] = 2;
            if (replay(changed, length) != 1)
                return 127;
            memcpy(changed, package, length);
            changed[25] = 0x80;
            if (replay(changed, length) != 2)
                return 128;
            memcpy(changed, package, length);
            changed[44] = 0x64;
            memcpy(changed + 45, package + 33, 4);
            memmove(changed + 49, package + 50, 18);
            if (replay(changed, length - 1) != 2)
                return 105;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-twins") == 0) {
            if (length != 82 || replay(package, length) != 257)
                return 106;
            uint8_t changed[82], first[9];
            memcpy(changed, package, length);
            memcpy(first, changed + 53, sizeof(first));
            memcpy(changed + 53, changed + 62, sizeof(first));
            memcpy(changed + 62, first, sizeof(first));
            if (replay(changed, length) != 257)
                return 107;
            memcpy(changed, package, length);
            changed[66] = 'Z';
            if (replay(changed, length) != 1)
                return 108;
            memcpy(changed, package, length);
            changed[51] = 1;
            if (replay(changed, length) != 1)
                return 109;
            memcpy(changed, package, length);
            changed[61] = 0;
            if (replay(changed, length) != 1)
                return 110;
            memcpy(changed, package, length);
            changed[52] = 0x81;
            memmove(changed + 62, changed + 71, length - 71);
            if (replay(changed, length - 9) != 1)
                return 118;
            memcpy(changed, package, length);
            changed[28] = 0x81;
            memmove(changed + 38, changed + 47, length - 47);
            if (replay(changed, length - 9) != 1)
                return 119;
            return 0;
        }
        if (strcmp(argv[1], "--stdin-level") == 0) {
            if (length != 61 || replay(package, length) != 257)
                return 111;
            package[57] = 0;
            return replay(package, length) == 1 ? 0 : 112;
        }
        if (strcmp(argv[1], "--stdin-constructor") == 0) {
            if (length != 135 || replay(package, length) != 257)
                return 116;
            static const uint8_t constructor_goal[] = {
                0x81, 0x83, 0x80, 0x82, 2, 0, 0x82,
                0x83, 0x82, 0, 0x61, 'L', 0x80, 0x82, 10, 0,
                0x83, 0x82, 0, 0x61, 'R', 0x80, 0x82, 10, 0,
                0x83, 3, 0x83, 3, 0x82, 10, 0, 0x82, 2, 0,
                0x83, 3, 0x83, 5, 0x82, 0, 0,
                0x83, 11, 0, 0x82, 0, 0x61, 'L',
                0x83, 5, 0x82, 0, 1,
                0x83, 11, 0, 0x82, 0, 0x61, 'L',
            };
            if (sizeof(constructor_goal) != 61 ||
                framed_structural_goal(constructor_goal,
                                       sizeof(constructor_goal), package,
                                       length) != 257)
                return 141;
            uint8_t changed_goal[sizeof(constructor_goal)];
            memcpy(changed_goal, constructor_goal, sizeof(changed_goal));
            changed_goal[sizeof(changed_goal) - 1] = 'R';
            if (framed_structural_goal(changed_goal,
                                       sizeof(changed_goal), package,
                                       length) != 1)
                return 142;
            package[95] = 'R';
            return replay(package, length) == 1 ? 0 : 117;
        }
        int result = replay(package, length);
        return result == 257 ? 0 : result > 0 && result < 256 ? result : 90;
    }
    if (argc == 2 && strcmp(argv[1], "--wide") == 0)
        return check_wide_definitions();
    if (argc != 1)
        return 76;
    static const struct {
        uint8_t mode;
        int expected;
    } cases[] = {{0, 257}, {1, 1},   {3, 257}, {4, 1},
                 {6, 257}, {7, 1},   {8, 257}, {9, 257},
                 {10, 1},  {11, 1},  {12, 257}, {13, 257},
                 {14, 257}, {15, 1}, {16, 1}};
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        int settled = 0;
        for (uint32_t allowance = 0; allowance <= 512; ++allowance) {
            int result = outcome(cases[i].mode, allowance);
            if (result == 3 && !settled)
                continue;
            if (result != cases[i].expected)
                return 1 + (int)i;
            settled = 1;
        }
        if (!settled)
            return 5 + (int)i;
        if (outcome(cases[i].mode, UINT32_MAX) != cases[i].expected)
            return 95;
    }
    if (outcome(2, 64) != 251 || outcome(5, 64) != 2)
        return 20;
    uint8_t package[] = {
        17, 0x88, 0x6c, 's', 'i', 'g', 'm', 'a', 'l', '-', 'p',
        'r', 'o', 'o', 'f', 1, 0x65, 'f', 'i', 'r', 's', 't',
        0x80, 0x80, 0x80, 0x82, 2, 1, 0x82, 2, 0
    };
    if (run(package, sizeof(package), 64) != 257)
        return 21;
    if (run(package, sizeof(package), UINT32_MAX) != 257)
        return 96;
    int package_settled = 0;
    for (uint32_t allowance = 0; allowance <= 64; ++allowance) {
        int result = run(package, sizeof(package), allowance);
        if (result == 3 && !package_settled)
            continue;
        if (result != 257)
            return 34;
        package_settled = 1;
    }
    if (!package_settled)
        return 35;
    package[sizeof(package) - 4] = 0;
    if (run(package, sizeof(package), 64) != 1)
        return 22;
    package[sizeof(package) - 4] = 1;
    package[sizeof(package) - 2] = 0;
    if (run(package, sizeof(package), 64) != 2)
        return 23;
    package[sizeof(package) - 4] = 0;
    if (run(package, sizeof(package), 64) != 2)
        return 36;
    package[sizeof(package) - 4] = 1;
    package[sizeof(package) - 2] = 6;
    if (run(package, sizeof(package), 64) != 2)
        return 24;
    package[sizeof(package) - 2] = 2;
    package[15] = 2;
    if (run(package, sizeof(package), 64) != 257)
        return 25;
    package[15] = 1;
    package[17] = 'g';
    if (run(package, sizeof(package), 64) != 4)
        return 37;
    package[17] = 'f';
    if (run(package, sizeof(package) - 1, 64) != 2)
        return 26;
    uint8_t trailing[sizeof(package) + 1];
    memcpy(trailing, package, sizeof(package));
    trailing[sizeof(package)] = 0;
    if (run(trailing, sizeof(trailing), 64) != 2)
        return 27;
    uint8_t overlong[sizeof(package) + 1];
    memcpy(overlong, package, 15);
    overlong[15] = 0x18;
    overlong[16] = 1;
    memcpy(overlong + 17, package + 16, sizeof(package) - 16);
    if (run(overlong, sizeof(overlong), 64) != 2)
        return 28;
    static const uint8_t definition[] = {
        0x81, 0x82, 0x82, 2, 1, 0x82, 2, 0,
        0x82, 2, 1, 0x82, 1, 0
    };
    uint8_t with_definition[24 + sizeof(definition)];
    memcpy(with_definition, package, 24);
    memcpy(with_definition + 24, definition, sizeof(definition));
    if (run(with_definition, sizeof(with_definition), 64) != 257)
        return 29;
    with_definition[24 + 6] = 1;
    if (run(with_definition, sizeof(with_definition), 64) != 2)
        return 30;
    with_definition[24 + 6] = 2;
    with_definition[24 + 4] = 0;
    if (run(with_definition, sizeof(with_definition), 64) != 1)
        return 31;
    with_definition[24 + 4] = 1;
    with_definition[24 + 9] = 0;
    if (run(with_definition, sizeof(with_definition), 64) != 2)
        return 32;
    package[22] = 0x81;
    if (run(package, sizeof(package), 64) != 4)
        return 33;
    package[22] = 0x80;
    static const uint8_t wide_suffix[] = {
        0x80, 0x82, 2, 0x18, 25, 0x82, 2, 0x18, 24
    };
    uint8_t wide[24 + sizeof(wide_suffix)];
    memcpy(wide, package, 24);
    memcpy(wide + 24, wide_suffix, sizeof(wide_suffix));
    if (run(wide, sizeof(wide), 64) != 257)
        return 38;
    wide[sizeof(wide) - 1] = 23;
    if (run(wide, sizeof(wide), 64) != 2)
        return 39;
    static const uint8_t let_suffix[] = {
        0x82, 2, 1, 0x84, 6, 0x82, 2, 1,
        0x82, 2, 0, 0x82, 0, 0
    };
    uint8_t with_let[25 + sizeof(let_suffix)];
    memcpy(with_let, package, 25);
    memcpy(with_let + 25, let_suffix, sizeof(let_suffix));
    if (run(with_let, sizeof(with_let), 64) != 257)
        return 40;
    int let_settled = 0;
    for (uint32_t allowance = 0; allowance <= 64; ++allowance) {
        int result = run(with_let, sizeof(with_let), allowance);
        if (result == 3 && !let_settled)
            continue;
        if (result != 257)
            return 102;
        let_settled = 1;
    }
    if (!let_settled)
        return 103;
    with_let[25 + 7] = 0;
    if (run(with_let, sizeof(with_let), 64) != 1)
        return 97;
    with_let[25 + 7] = 1;
    with_let[25 + 13] = 1;
    if (run(with_let, sizeof(with_let), 64) != 2)
        return 98;
    with_let[25 + 13] = 0;
    with_let[25 + 3] = 0x83;
    if (run(with_let, sizeof(with_let), 64) != 2)
        return 99;
    for (size_t length = 25; length < sizeof(with_let); ++length)
        if (run(with_let, length, 64) != 2)
            return 100;
    static const uint8_t body_depth[] = {
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 4, 0x82, 0, 0,
        0x84, 6, 0x82, 0, 1, 0x82, 0, 0,
        0x84, 6, 0x82, 2, 1, 0x82, 2, 0, 0x82, 0, 1
    };
    static const uint8_t shifted_domain[] = {
        0x83, 3, 0x82, 2, 0, 0x82, 2, 0,
        0x83, 4, 0x84, 6, 0x82, 2, 1, 0x82, 2, 0,
        0x82, 0, 0, 0x82, 0, 0
    };
    static const uint8_t ill_typed_annotation[] = {
        0x82, 2, 1, 0x84, 6,
        0x83, 5, 0x83, 4, 0x82, 2, 0, 0x82, 2, 1,
        0x82, 2, 0, 0x82, 2, 0, 0x82, 0, 0
    };
    static const uint8_t initializer_depth[] = {
        0x83, 3, 0x82, 2, 0, 0x82, 2, 0,
        0x83, 4, 0x82, 2, 0,
        0x84, 6, 0x82, 2, 1, 0x82, 2, 0,
        0x84, 6, 0x82, 0, 0, 0x82, 0, 1, 0x82, 0, 0
    };
    static const uint8_t premature_binder[] = {
        0x83, 5, 0x82, 2, 0, 0x82, 2, 0,
        0x84, 6, 0x82, 2, 1, 0x82, 0, 0, 0x82, 0, 0
    };
    static const struct {
        const uint8_t *suffix;
        size_t length;
        int expected;
    } let_cases[] = {
        {body_depth, sizeof(body_depth), 257},
        {shifted_domain, sizeof(shifted_domain), 257},
        {ill_typed_annotation, sizeof(ill_typed_annotation), 1},
        {initializer_depth, sizeof(initializer_depth), 257},
        {premature_binder, sizeof(premature_binder), 2},
    };
    uint8_t nested_let[25 + sizeof(body_depth)];
    for (size_t i = 0; i < sizeof(let_cases) / sizeof(let_cases[0]); ++i) {
        memcpy(nested_let, package, 25);
        memcpy(nested_let + 25, let_cases[i].suffix, let_cases[i].length);
        if (run(nested_let, 25 + let_cases[i].length, 1024) !=
            let_cases[i].expected)
            return 107 + (int)i;
    }
    memcpy(nested_let, package, 25);
    memcpy(nested_let + 25, body_depth, sizeof(body_depth));
    nested_let[25 + sizeof(body_depth) - 1] = 0;
    if (run(nested_let, 25 + sizeof(body_depth), 1024) != 1)
        return 112;
    uint8_t empty_array[] = {17, 0x80};
    if (run(empty_array, sizeof(empty_array), 64) != 2)
        return 41;
    package[15] = 0;
    if (run(package, sizeof(package), 64) != 2)
        return 42;
    package[15] = 8;
    if (run(package, sizeof(package), 64) != 2)
        return 43;
    package[15] = 4;
    if (run(package, sizeof(package), 64) != 4)
        return 44;
    package[15] = 1;
    uint8_t unknown[sizeof(package) + 1];
    memcpy(unknown, package, sizeof(package) - 2);
    unknown[sizeof(package) - 2] = 0x18;
    unknown[sizeof(package) - 1] = 30;
    unknown[sizeof(package)] = 0;
    if (run(unknown, sizeof(unknown), 64) != 2)
        return 45;
    uint8_t noncanonical[sizeof(package) + 2];
    memcpy(noncanonical, package, sizeof(package) - 4);
    noncanonical[sizeof(package) - 4] = 0x19;
    noncanonical[sizeof(package) - 3] = 0;
    noncanonical[sizeof(package) - 2] = 1;
    memcpy(noncanonical + sizeof(package) - 1,
           package + sizeof(package) - 3, 3);
    if (run(noncanonical, sizeof(noncanonical), 64) != 2)
        return 46;
    uint8_t truncated_head[28];
    memcpy(truncated_head, package, 25);
    truncated_head[25] = 0x82;
    truncated_head[26] = 2;
    truncated_head[27] = 0x19;
    if (run(truncated_head, sizeof(truncated_head), 64) != 2)
        return 47;
    static const uint8_t lambda_suffix[] = {
        0x83, 3, 0x82, 2, 0, 0x83, 3, 0x82, 0, 0, 0x82, 0, 1,
        0x83, 4, 0x82, 2, 0, 0x83, 4, 0x82, 0, 0, 0x82, 0, 0
    };
    uint8_t lambda[25 + sizeof(lambda_suffix)];
    memcpy(lambda, package, 25);
    memcpy(lambda + 25, lambda_suffix, sizeof(lambda_suffix));
    if (run(lambda, sizeof(lambda), 64) != 257)
        return 48;
    lambda[sizeof(lambda) - 1] = 1;
    if (run(lambda, sizeof(lambda), 64) != 1)
        return 49;
    lambda[sizeof(lambda) - 1] = 0;
    lambda[25 + 17] = 1;
    if (run(lambda, sizeof(lambda), 64) != 1)
        return 50;
    static const uint8_t application_suffix[] = {
        0x82, 2, 1, 0x83, 5, 0x83, 4,
        0x82, 2, 1, 0x82, 0, 0, 0x82, 2, 0
    };
    uint8_t application[25 + sizeof(application_suffix)];
    memcpy(application, package, 25);
    memcpy(application + 25, application_suffix, sizeof(application_suffix));
    if (run(application, sizeof(application), 64) != 257)
        return 51;
    application[sizeof(application) - 2] = 0;
    if (run(application, sizeof(application), 64) != 2)
        return 52;
    uint8_t requested[sizeof(package) + 4];
    requested[0] = 18;
    requested[1] = 0x43;
    requested[2] = 0x82;
    requested[3] = 2;
    requested[4] = 1;
    memcpy(requested + 5, package + 1, sizeof(package) - 1);
    if (run(requested, sizeof(requested), 64) != 257)
        return 54;
    if (run(requested, sizeof(requested), 6) != 3)
        return 55;
    requested[4] = 2;
    if (run(requested, sizeof(requested), 64) != 1)
        return 56;
    requested[3] = 1;
    requested[4] = 0;
    if (run(requested, sizeof(requested), 64) != 2)
        return 57;
    requested[3] = 2;
    requested[4] = 1;
    requested[1] = 0x44;
    if (run(requested, sizeof(requested), 64) != 2)
        return 58;
    requested[1] = 0x43;
    requested[sizeof(requested) - 4] = 0;
    if (run(requested, sizeof(requested), 64) != 1)
        return 59;
    static const uint8_t ill_typed_goal[] = {
        0x83, 5, 0x83, 4, 0x82, 2, 1, 0x82, 2, 1, 0x82, 2, 1
    };
    uint8_t ill_typed[2 + sizeof(ill_typed_goal) + sizeof(package) - 1];
    ill_typed[0] = 18;
    ill_typed[1] = 0x40 + sizeof(ill_typed_goal);
    memcpy(ill_typed + 2, ill_typed_goal, sizeof(ill_typed_goal));
    memcpy(ill_typed + 2 + sizeof(ill_typed_goal), package + 1,
           sizeof(package) - 1);
    if (run(ill_typed, sizeof(ill_typed), 128) != 1)
        return 60;
    static const uint8_t alias_suffix[] = {
        0x81, 0x82, 0x82, 2, 2, 0x82, 2, 1,
        0x82, 1, 0, 0x82, 2, 0
    };
    uint8_t alias[5 + 23 + sizeof(alias_suffix)];
    memcpy(alias, requested, 5);
    memcpy(alias + 5, package + 1, 23);
    memcpy(alias + 28, alias_suffix, sizeof(alias_suffix));
    if (run(alias, sizeof(alias), 128) != 257)
        return 61;
    alias[3] = 1;
    alias[4] = 0;
    if (run(alias, sizeof(alias), 128) != 2)
        return 62;
    static const uint8_t two_definition_suffix[] = {
        0x82, 0x82, 0x82, 2, 2, 0x82, 2, 1,
        0x82, 0x82, 1, 0, 0x82, 2, 0,
        0x82, 1, 0, 0x82, 1, 1
    };
    uint8_t two_definitions[5 + 23 + sizeof(two_definition_suffix)];
    memcpy(two_definitions, requested, 5);
    memcpy(two_definitions + 5, package + 1, 23);
    memcpy(two_definitions + 28, two_definition_suffix,
           sizeof(two_definition_suffix));
    if (run(two_definitions, sizeof(two_definitions), 128) != 257)
        return 63;
    uint8_t standard_nat[] = {
        17, 0x88, 0x6c, 's', 'i', 'g', 'm', 'a', 'l', '-', 'p',
        'r', 'o', 'o', 'f', 2, 0x65, 'f', 'i', 'r', 's', 't',
        0x80, 0x82,
        0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e', 0x63, 'N', 'a', 't',
        0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e', 0x64, 'U', 'n', 'i', 't',
        0x80, 0x82, 10, 0, 0x83, 19, 0x81, 0, 0x18, 42
    };
    if (run(standard_nat, sizeof(standard_nat), 128) != 257)
        return 64;
    uint8_t duplicate_nat[sizeof(standard_nat) - 1];
    memcpy(duplicate_nat, standard_nat, 37);
    memcpy(duplicate_nat + 37, standard_nat + 24, 13);
    memcpy(duplicate_nat + 50, standard_nat + 51,
           sizeof(standard_nat) - 51);
    duplicate_nat[53] = 1;
    if (run(duplicate_nat, sizeof(duplicate_nat), 128) != 257)
        return 115;
    static const uint8_t unit_suffix[] = {
        0x82, 10, 1, 0x83, 11, 1, 0x82, 0, 0x64, 'u', 'n', 'i', 't'
    };
    uint8_t standard_unit[sizeof(standard_nat) - 9 + sizeof(unit_suffix)];
    memcpy(standard_unit, standard_nat, sizeof(standard_nat) - 9);
    memcpy(standard_unit + sizeof(standard_nat) - 9,
           unit_suffix, sizeof(unit_suffix));
    if (run(standard_unit, sizeof(standard_unit), 128) != 257)
        return 65;
    static const uint8_t unit_goal[] = {
        0x81, 0x82, 0x67, 'p', 'r', 'o', 'f', 'i', 'l', 'e',
        0x64, 'U', 'n', 'i', 't', 0x82, 10, 0,
    };
    static const uint8_t unit_lookalike_goal[] = {
        0x81, 0x83, 0x80, 0x82, 2, 0, 0x81,
        0x83, 0x82, 0, 0x64, 'u', 'n', 'i', 't',
        0x80, 0x82, 10, 0, 0x82, 10, 0,
    };
    if (framed_structural_goal(unit_goal, sizeof(unit_goal),
                               standard_unit + 1,
                               sizeof(standard_unit) - 1) != 257)
        return 143;
    if (framed_structural_goal(unit_lookalike_goal,
                               sizeof(unit_lookalike_goal), standard_unit + 1,
                               sizeof(standard_unit) - 1) != 1)
        return 144;
    uint8_t unit_key[sizeof(standard_unit)];
    memcpy(unit_key, standard_unit, sizeof(unit_key));
    unit_key[sizeof(unit_key) - 1] = 'x';
    if (run(unit_key, sizeof(unit_key), 128) != 2)
        return 77;
    unit_key[sizeof(unit_key) - sizeof(unit_suffix) + 2] = 0;
    unit_key[sizeof(unit_key) - sizeof(unit_suffix) + 5] = 0;
    memcpy(unit_key + sizeof(unit_key) - 4, "Zero", 4);
    if (run(unit_key, sizeof(unit_key), 128) != 257)
        return 78;
    static const uint8_t successor_suffix[] = {
        0x82, 10, 0,
        0x83, 5,
        0x83, 11, 0, 0x82, 0, 0x61, 'S',
        0x83, 11, 0, 0x82, 0, 0x64, 'Z', 'e', 'r', 'o'
    };
    uint8_t successor[sizeof(standard_nat) - 9 + sizeof(successor_suffix)];
    memcpy(successor, standard_nat, sizeof(standard_nat) - 9);
    memcpy(successor + sizeof(standard_nat) - 9, successor_suffix,
           sizeof(successor_suffix));
    if (run(successor, sizeof(successor), 128) != 257)
        return 113;
    uint8_t wrong_successor_key[sizeof(successor)];
    memcpy(wrong_successor_key, successor, sizeof(successor));
    wrong_successor_key[sizeof(standard_nat) - 9 + 11] = 's';
    if (run(wrong_successor_key, sizeof(wrong_successor_key), 128) != 2)
        return 120;
    static const uint8_t bare_successor_suffix[] = {
        0x83, 3, 0x82, 10, 0, 0x82, 10, 0,
        0x83, 11, 0, 0x82, 0, 0x61, 'S'
    };
    uint8_t bare_successor[sizeof(standard_nat) - 9 +
                           sizeof(bare_successor_suffix)];
    memcpy(bare_successor, standard_nat, sizeof(standard_nat) - 9);
    memcpy(bare_successor + sizeof(standard_nat) - 9,
           bare_successor_suffix, sizeof(bare_successor_suffix));
    if (run(bare_successor, sizeof(bare_successor), 128) != 257)
        return 118;
    uint8_t wrong_successor[sizeof(successor)];
    memcpy(wrong_successor, successor, sizeof(successor));
    wrong_successor[sizeof(wrong_successor) - 8] = 1;
    memcpy(wrong_successor + sizeof(wrong_successor) - 4, "unit", 4);
    if (run(wrong_successor, sizeof(wrong_successor), 128) != 1)
        return 119;

    /* A polymorphic identity forces conversion between P a and P b. */
    static const uint8_t successor_to_literal[] = {
        0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00,
        0x61, 0x53, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f,
        0x83, 0x05, 0x82, 0x00, 0x01, 0x83, 0x13, 0x81, 0x00, 0x01, 0x83, 0x04,
        0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x04, 0x83, 0x05,
        0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x61, 0x53,
        0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f, 0x82, 0x00,
        0x00,
    };
    static const uint8_t literal_to_successor[] = {
        0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x13, 0x81, 0x00, 0x01, 0x83, 0x05,
        0x82, 0x00, 0x01, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x61, 0x53,
        0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f, 0x83, 0x04,
        0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x04, 0x83, 0x05,
        0x82, 0x00, 0x00, 0x83, 0x13, 0x81, 0x00, 0x01, 0x82, 0x00, 0x00,
    };
    static const uint8_t zero_to_literal[] = {
        0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a,
        0x65, 0x72, 0x6f, 0x83, 0x05, 0x82, 0x00, 0x01, 0x83, 0x13, 0x81, 0x00,
        0x00, 0x83, 0x04, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83,
        0x04, 0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x64,
        0x5a, 0x65, 0x72, 0x6f, 0x82, 0x00, 0x00,
    };
    static const uint8_t successor_not_zero[] = {
        0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00,
        0x61, 0x53, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f,
        0x83, 0x05, 0x82, 0x00, 0x01, 0x83, 0x13, 0x81, 0x00, 0x00, 0x83, 0x04,
        0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x04, 0x83, 0x05,
        0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x61, 0x53,
        0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f, 0x82, 0x00,
        0x00,
    };
    static const uint8_t successor_after_max[] = {
        0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x03,
        0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82, 0x00,
        0x61, 0x53, 0x83, 0x13, 0x81, 0x00, 0x1b, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0x83, 0x05, 0x82, 0x00, 0x01, 0x83, 0x13, 0x81, 0x00,
        0x00, 0x83, 0x04, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83,
        0x04, 0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x05, 0x83, 0x0b, 0x00, 0x82,
        0x00, 0x61, 0x53, 0x83, 0x13, 0x81, 0x00, 0x1b, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0x82, 0x00, 0x00,
    };
    static const struct { const uint8_t *data; size_t length; int expected; }
        conversions[] = {
            {successor_to_literal, sizeof(successor_to_literal), 257},
            {literal_to_successor, sizeof(literal_to_successor), 257},
            {zero_to_literal, sizeof(zero_to_literal), 257},
            {successor_not_zero, sizeof(successor_not_zero), 1},
            {successor_after_max, sizeof(successor_after_max), 1},
        };
    uint8_t conversion[sizeof(standard_nat) - 9 + sizeof(successor_after_max)];
    for (size_t i = 0; i < sizeof(conversions) / sizeof(conversions[0]); ++i) {
        memcpy(conversion, standard_nat, sizeof(standard_nat) - 9);
        memcpy(conversion + sizeof(standard_nat) - 9,
               conversions[i].data, conversions[i].length);
        if (run(conversion, sizeof(standard_nat) - 9 + conversions[i].length,
                1024) != conversions[i].expected)
            return 114 + (int)i;
    }
    static const uint8_t aliased_successor_suffix[] = {
        0x82, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x0a, 0x00, 0x83, 0x0b, 0x00,
        0x82, 0x00, 0x61, 0x53, 0x83, 0x03, 0x83, 0x03, 0x82, 0x0a, 0x00, 0x82,
        0x02, 0x00, 0x83, 0x03, 0x83, 0x05, 0x82, 0x00, 0x00, 0x83, 0x05, 0x82,
        0x01, 0x00, 0x83, 0x0b, 0x00, 0x82, 0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f,
        0x83, 0x05, 0x82, 0x00, 0x01, 0x83, 0x13, 0x81, 0x00, 0x01, 0x83, 0x04,
        0x83, 0x03, 0x82, 0x0a, 0x00, 0x82, 0x02, 0x00, 0x83, 0x04, 0x83, 0x05,
        0x82, 0x00, 0x00, 0x83, 0x05, 0x82, 0x01, 0x00, 0x83, 0x0b, 0x00, 0x82,
        0x00, 0x64, 0x5a, 0x65, 0x72, 0x6f, 0x82, 0x00, 0x00,
    };
    uint8_t aliased_successor[sizeof(standard_nat) - 9 +
                              sizeof(aliased_successor_suffix)];
    memcpy(aliased_successor, standard_nat, sizeof(standard_nat) - 10);
    aliased_successor[sizeof(standard_nat) - 10] = 0x81;
    memcpy(aliased_successor + sizeof(standard_nat) - 9,
           aliased_successor_suffix, sizeof(aliased_successor_suffix));
    if (run(aliased_successor, sizeof(aliased_successor), 1024) != 257)
        return 121;
    uint8_t standard_max[sizeof(standard_nat) + 7];
    memcpy(standard_max, standard_nat, sizeof(standard_nat) - 2);
    standard_max[sizeof(standard_nat) - 2] = 0x1b;
    memset(standard_max + sizeof(standard_nat) - 1, 0xff, 8);
    if (run(standard_max, sizeof(standard_max), 128) != 257)
        return 66;
    standard_nat[15] = 1;
    if (run(standard_nat, sizeof(standard_nat), 128) != 2)
        return 67;
    standard_nat[15] = 2;
    static const uint8_t structural_suffix[] = {
        0x81, 0x83, 0x80, 0x82, 2, 0, 0x80,
        0x80, 0x82, 2, 1, 0x82, 2, 0
    };
    uint8_t structural[23 + sizeof(structural_suffix)];
    memcpy(structural, package, 23);
    memcpy(structural + 23, structural_suffix, sizeof(structural_suffix));
    if (run(structural, sizeof(structural), 128) != 257)
        return 79;
    standard_nat[34] = 'R';
    if (run(standard_nat, sizeof(standard_nat), 128) != 4)
        return 68;
    standard_nat[34] = 'N';
    standard_nat[54] = 2;
    if (run(standard_nat, sizeof(standard_nat), 128) != 2)
        return 69;
    standard_nat[54] = 0;
    standard_nat[sizeof(standard_nat) - 3] = 8;
    if (run(standard_nat, sizeof(standard_nat), 128) != 2)
        return 88;
    standard_nat[sizeof(standard_nat) - 3] = 0;
    standard_nat[54] = 1;
    if (run(standard_nat, sizeof(standard_nat), 128) != 1)
        return 70;
    standard_nat[54] = 0;
    uint8_t framed_nat[5 + sizeof(standard_nat) - 1];
    framed_nat[0] = 18;
    framed_nat[1] = 0x43;
    framed_nat[2] = 0x82;
    framed_nat[3] = 10;
    framed_nat[4] = 0;
    memcpy(framed_nat + 5, standard_nat + 1, sizeof(standard_nat) - 1);
    if (run(framed_nat, sizeof(framed_nat), 128) != 257)
        return 71;
    uint8_t switched[sizeof(standard_nat)];
    memcpy(switched, standard_nat, 24);
    memcpy(switched + 24, standard_nat + 37, 14);
    memcpy(switched + 38, standard_nat + 24, 13);
    memcpy(switched + 51, standard_nat + 51, sizeof(standard_nat) - 51);
    switched[54] = 1;
    if (run(switched, sizeof(switched), 128) != 257)
        return 72;
    memcpy(framed_nat + 5, switched + 1, sizeof(switched) - 1);
    if (run(framed_nat, sizeof(framed_nat), 128) != 257)
        return 73;
    framed_nat[4] = 1;
    if (run(framed_nat, sizeof(framed_nat), 128) != 1)
        return 74;
    static const struct {
        uint8_t bytes[10];
        size_t length;
        int expected;
    } literal_cases[] = {
        {{0x18, 23}, 2, 2},
        {{0x19, 0, 255}, 3, 2},
        {{0x19, 1, 0}, 3, 257},
        {{0x1a, 0, 0, 255, 255}, 5, 2},
        {{0x1a, 0, 1, 0, 0}, 5, 257},
        {{0x1b, 0, 0, 0, 0, 255, 255, 255, 255}, 9, 2},
        {{0x1b, 0, 0, 0, 1, 0, 0, 0, 0}, 9, 257},
        {{0x49}, 1, 2},
        {{0x48, 1, 0, 0, 0, 0, 0, 0, 0}, 9, 2},
        {{0x49, 0, 0, 0, 0, 0, 0, 0, 0, 1}, 10, 2},
        {{0x49, 1, 0, 0, 0, 0, 0, 0, 0, 0}, 10, 4},
    };
    uint8_t literal_packet[sizeof(standard_nat) + 8];
    size_t literal_prefix = sizeof(standard_nat) - 2;
    memcpy(literal_packet, standard_nat, literal_prefix);
    for (size_t i = 0; i < sizeof(literal_cases) / sizeof(literal_cases[0]); ++i) {
        memcpy(literal_packet + literal_prefix, literal_cases[i].bytes,
               literal_cases[i].length);
        if (run(literal_packet, literal_prefix + literal_cases[i].length,
                128) != literal_cases[i].expected)
            return 80 + (int)i;
    }
    static const uint8_t equality_claim_prefix[] = {
        0x83, 3, 0x83, 3, 0x82, 10, 0, 0x82, 2, 0,
        0x83, 3, 0x83, 5, 0x82, 0, 0, 0x83, 19, 0x81, 0, 1,
        0x83, 5, 0x82, 0, 1, 0x83, 19, 0x81, 0
    };
    static const uint8_t equality_evidence[] = {
        0x83, 4, 0x83, 3, 0x82, 10, 0, 0x82, 2, 0,
        0x83, 4, 0x83, 5, 0x82, 0, 0, 0x83, 19, 0x81, 0, 1,
        0x82, 0, 0
    };
    uint8_t equality[23 + 1 + 13 + 1 + sizeof(equality_claim_prefix)
                     + 1 + sizeof(equality_evidence)];
    size_t eq_used = 0;
    memcpy(equality, standard_nat, 23);
    eq_used += 23;
    equality[eq_used++] = 0x81;
    memcpy(equality + eq_used, standard_nat + 24, 13);
    eq_used += 13;
    equality[eq_used++] = 0x80;
    memcpy(equality + eq_used, equality_claim_prefix,
           sizeof(equality_claim_prefix));
    eq_used += sizeof(equality_claim_prefix);
    size_t number_offset = eq_used;
    equality[eq_used++] = 1;
    memcpy(equality + eq_used, equality_evidence,
           sizeof(equality_evidence));
    eq_used += sizeof(equality_evidence);
    if (run(equality, eq_used, 512) != 257)
        return 91;
    uint8_t unequal[sizeof(equality) + 8];
    memcpy(unequal, equality, number_offset);
    unequal[number_offset] = 0x1b;
    unequal[number_offset + 1] = 0;
    unequal[number_offset + 2] = 0;
    unequal[number_offset + 3] = 0;
    unequal[number_offset + 4] = 1;
    unequal[number_offset + 5] = 0;
    unequal[number_offset + 6] = 0;
    unequal[number_offset + 7] = 0;
    unequal[number_offset + 8] = 1;
    memcpy(unequal + number_offset + 9, equality + number_offset + 1,
           sizeof(equality_evidence));
    if (run(unequal, sizeof(unequal), 512) != 1)
        return 92;
    uint8_t tower[256];
    size_t used = 0;
    memcpy(tower, package, 24);
    used += 24;
    tower[used++] = 0x8d;
    static const uint8_t first_definition[] = {
        0x82, 0x82, 2, 1, 0x82, 2, 0
    };
    memcpy(tower + used, first_definition, sizeof(first_definition));
    used += sizeof(first_definition);
    for (uint8_t i = 1; i <= 12; ++i) {
        static const uint8_t next_definition[] = {
            0x82, 0x82, 2, 1, 0x83, 3,
            0x82, 1, 0, 0x82, 1, 0
        };
        memcpy(tower + used, next_definition, sizeof(next_definition));
        tower[used + 8] = i - 1;
        tower[used + 11] = i - 1;
        used += sizeof(next_definition);
    }
    static const uint8_t ending[] = {
        0x82, 1, 12, 0x83, 4, 0x82, 1, 11, 0x82, 0, 0
    };
    memcpy(tower + used, ending, sizeof(ending));
    used += sizeof(ending);
    if (run(tower, used, 1024) != 257 || run(tower, used, 8) != 3)
        return 53;
    // The first domain comparison caches Def 0 ~ Def 1; the result still
    // depends on both slots when the codomain compares another pair.
    for (int side = 0; side < 2; ++side) {
        uint8_t mismatch[128];
        size_t size = 24;
        memcpy(mismatch, package, size);
        mismatch[size++] = side ? 0x84 : 0x83;
        static const uint8_t definitions[] = {
            0x82, 0x82, 2, 1, 0x82, 2, 0,
            0x82, 0x82, 2, 1, 0x82, 2, 0,
            0x82, 0x82, 2, 1, 0x83, 3, 0x82, 2, 0, 0x82, 2, 0,
        };
        memcpy(mismatch + size, definitions, sizeof(definitions));
        size += sizeof(definitions);
        if (side) {
            static const uint8_t value[] = {
                0x82, 0x82, 1, 2, 0x83, 4, 0x82, 2, 0, 0x82, 0, 0,
            };
            memcpy(mismatch + size, value, sizeof(value));
            size += sizeof(value);
        }
        static const uint8_t claim[] = {
            0x83, 3, 0x82, 1, 1, 0x82, 1, 2,
        };
        memcpy(mismatch + size, claim, sizeof(claim));
        if (side)
            mismatch[size + 7] = 1;
        size += sizeof(claim);
        static const uint8_t evidence[] = {
            0x83, 4, 0x82, 1, 0, 0x82, 0, 0,
        };
        memcpy(mismatch + size, evidence, sizeof(evidence));
        if (side) {
            mismatch[size + 6] = 1;
            mismatch[size + 7] = 3;
        }
        size += sizeof(evidence);
        if (run(mismatch, size, 8192) != 1)
            return 223;
    }
    for (int bad = 0; bad < 2; ++bad) {
        uint8_t twins[4096];
        size_t size = 24;
        memcpy(twins, package, size);
        twins[size++] = 0x98;
        twins[size++] = 128;
        for (uint8_t i = 0; i < 128; ++i) {
            twins[size++] = 0x82;
            twins[size++] = 0x82;
            twins[size++] = 2;
            twins[size++] = 1;
            if (i < 2 && (i == 0 || !bad)) {
                twins[size++] = 0x82;
                twins[size++] = 2;
                twins[size++] = 0;
            } else if (i == 1) {
                static const uint8_t different[] = {
                    0x83, 3, 0x82, 2, 0, 0x82, 2, 0,
                };
                memcpy(twins + size, different, sizeof(different));
                size += sizeof(different);
            } else {
                twins[size++] = 0x83;
                twins[size++] = 3;
                size += write_def_ref(twins + size, i - 2);
                size += write_def_ref(twins + size, i - 2);
            }
        }
        size += write_def_ref(twins + size, 127);
        twins[size++] = 0x83;
        twins[size++] = 4;
        size += write_def_ref(twins + size, 124);
        twins[size++] = 0x82;
        twins[size++] = 0;
        twins[size++] = 0;
        if (run_with_scratch(twins, size, bad ? 65536 : 2048,
                             tower_scratch, 4194304) !=
            (bad ? 1 : 257))
            return 222;
        if (!bad &&
            run_with_scratch(twins, size, 1024, tower_scratch, 4194304) != 3)
            return 224;
    }
    return 0;
}
