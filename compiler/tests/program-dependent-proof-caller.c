// SPDX-License-Identifier: CC0-1.0
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int dependentProof(const uint8_t *, size_t, uint32_t, uint8_t *, size_t,
                          size_t *, uint64_t *, size_t);

static uint64_t scratch[1048577];

static int run(const uint8_t *input, size_t input_len, uint32_t allowance) {
    uint8_t output[8] = {0};
    size_t length = 0;
    scratch[1048576] = UINT64_C(0x1423b6e50ac9d778);
    int actual = dependentProof(input, input_len, allowance, output, sizeof(output),
                                &length, scratch, 1048576);
    if (length != 1 || scratch[1048576] != UINT64_C(0x1423b6e50ac9d778))
        return -1;
    if (actual == 0)
        return 256 + output[0];
    return actual == 4 ? output[0] : -1;
}

static int outcome(uint8_t mode, uint32_t allowance) {
    return run(&mode, 1, allowance);
}

int main(void) {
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
    if (run(with_let, sizeof(with_let), 64) != 4)
        return 40;
    uint8_t empty_array[] = {17, 0x80};
    if (run(empty_array, sizeof(empty_array), 64) != 2)
        return 41;
    package[15] = 0;
    if (run(package, sizeof(package), 64) != 2)
        return 42;
    package[15] = 8;
    if (run(package, sizeof(package), 64) != 2)
        return 43;
    package[15] = 3;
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
    if (run(tower, used, 1024) != 3)
        return 53;
    return 0;
}
