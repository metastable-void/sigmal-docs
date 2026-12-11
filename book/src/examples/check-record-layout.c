#include <stddef.h>
#include <stdint.h>

enum scalar { u8 = 1, u16 = 2, u32 = 4, u64 = 8 };
enum key { tag, length, flags, kind, code, key_count };

struct member {
    enum key key;
    enum scalar representation;
};

struct fact {
    enum key key;
    enum scalar representation;
    size_t offset;
};

static size_t round_up(size_t n, size_t alignment)
{
    return (n + alignment - 1) / alignment * alignment;
}

struct layout {
    size_t end, alignment;
};

static size_t place(struct layout *record, size_t size, size_t alignment)
{
    size_t offset = round_up(record->end, alignment);
    record->end = offset + size;
    if (record->alignment < alignment)
        record->alignment = alignment;
    return offset;
}

/* The two fixture profiles align each supported unsigned scalar to its size.
   At most key_count members of at most eight bytes enter this calculation. */
static int matches(const struct member *order, size_t count,
                   const struct fact *facts, size_t fact_count,
                   size_t size, size_t alignment)
{
    if (count == 0 || count > key_count || count != fact_count)
        return 0;
    unsigned seen = 0;
    struct layout record = {0, 1};
    for (size_t i = 0; i < count; ++i) {
        enum key k = order[i].key;
        if ((unsigned)k >= key_count || (seen & (1u << k)))
            return 0;
        seen |= 1u << k;
        size_t width = order[i].representation;
        if (width != 1 && width != 2 && width != 4 && width != 8)
            return 0;
        size_t offset = place(&record, width, width);
        size_t j = 0;
        while (j < fact_count && facts[j].key != k)
            ++j;
        if (j == fact_count || facts[j].offset != offset ||
            facts[j].representation != order[i].representation)
            return 0;
    }
    return size == round_up(record.end, record.alignment) && alignment == record.alignment;
}

struct Row { uint8_t tag; size_t count; uint16_t flags; };
struct CountFirst { size_t count; uint16_t flags; uint8_t tag; };
struct Dense { uint8_t tag; uint16_t flags; uint8_t kind; uint32_t code; };
struct Wide { uint8_t tag; uint64_t code; };
struct Envelope { uint8_t tag; struct Row row; uint8_t last; };
struct OtherRow { uint16_t flags; size_t count; uint8_t tag; };
struct OtherEnvelope { uint8_t tag; struct OtherRow row; uint8_t last; };

_Static_assert(_Generic(((struct Envelope *)0)->row, struct Row: 1, default: 0),
               "Envelope.row must have the declared C type");

/* Obtain the C member type and offset independently of the binding's table.
   The controlling expression of _Generic is unevaluated. */
#define FACT(T, m, k) { k, _Generic(((struct T *)0)->m, \
    unsigned char: sizeof(unsigned char), unsigned short: sizeof(unsigned short), \
    unsigned int: sizeof(unsigned int), unsigned long: sizeof(unsigned long), \
    unsigned long long: sizeof(unsigned long long)), offsetof(struct T, m) }
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
#define MATCH(T, order, facts) matches(order, COUNT(order), facts, COUNT(facts), \
                                       sizeof(struct T), _Alignof(struct T))

/* The caller has already checked Row's fields, size, and alignment. */
static int check_envelope(const struct member *row, size_t member_count)
{
    struct layout envelope = {0, 1};
    size_t tag_offset = place(&envelope, u8, u8);
    size_t row_offset = place(&envelope, sizeof(struct Row), _Alignof(struct Row));
    size_t last_offset = place(&envelope, u8, u8);
    size_t stride = round_up(envelope.end, envelope.alignment);
    if (tag_offset != offsetof(struct Envelope, tag) || row_offset != offsetof(struct Envelope, row) ||
        last_offset != offsetof(struct Envelope, last) || stride != sizeof(struct Envelope) ||
        envelope.alignment != _Alignof(struct Envelope))
        return 9;

    struct Envelope pair[2];
    const unsigned char *base = (const unsigned char *)&pair;
    size_t count_offset = stride + row_offset + offsetof(struct Row, count);
    int lp64 = PROFILE_WORD == u64;
    if (row_offset != (lp64 ? 8u : 4u) || last_offset != (lp64 ? 32u : 16u) ||
        stride != (lp64 ? 40u : 20u) || count_offset != (lp64 ? 56u : 28u))
        return 13;
    if (count_offset >= sizeof pair || base + count_offset != (const unsigned char *)&pair[1].row.count)
        return 10;

    /* The outer layout still fits when the nested tag and flags move. */
    const struct fact other[] = {
        FACT(OtherRow, flags, flags), FACT(OtherRow, count, length), FACT(OtherRow, tag, tag)
    };
    if (sizeof(struct OtherEnvelope) != stride || _Alignof(struct OtherEnvelope) != envelope.alignment ||
        offsetof(struct OtherEnvelope, tag) != tag_offset || offsetof(struct OtherEnvelope, row) != row_offset ||
        offsetof(struct OtherEnvelope, last) != last_offset)
        return 11;
    return matches(row, member_count, other, COUNT(other), sizeof(struct OtherRow), _Alignof(struct OtherRow))
        ? 12 : 0;
}

int check_layout(void)
{
    const struct member row[] = { {tag, u8}, {length, PROFILE_WORD}, {flags, u16} };
    struct fact fields[] = { FACT(Row, flags, flags), FACT(Row, count, length), FACT(Row, tag, tag) };
    if (!MATCH(Row, row, fields))
        return 1;
    int nested = check_envelope(row, COUNT(row));
    if (nested != 0)
        return nested;

    const struct member count_first[] = { {length, PROFILE_WORD}, {flags, u16}, {tag, u8} };
    const struct fact reordered[] = {
        FACT(CountFirst, flags, flags), FACT(CountFirst, count, length), FACT(CountFirst, tag, tag)
    };
    if (!MATCH(CountFirst, count_first, reordered) || MATCH(CountFirst, row, reordered))
        return 2;

    const struct member dense[] = { {tag, u8}, {flags, u16}, {kind, u8}, {code, u32} };
    struct fact dense_fields[] = {
        FACT(Dense, code, code), FACT(Dense, kind, kind), FACT(Dense, flags, flags), FACT(Dense, tag, tag)
    };
    const struct member wide[] = { {tag, u8}, {code, u64} };
    const struct fact wide_fields[] = { FACT(Wide, tag, tag), FACT(Wide, code, code) };
    if (!MATCH(Dense, dense, dense_fields) || !MATCH(Wide, wide, wide_fields))
        return 3;
    dense_fields[1].key = tag;
    dense_fields[3].key = kind;
    if (MATCH(Dense, dense, dense_fields))
        return 8;

    if (matches(row, COUNT(row), fields, COUNT(fields) - 1, sizeof(struct Row), _Alignof(struct Row)) ||
        matches(row, COUNT(row), fields, COUNT(fields), sizeof(struct Row) - 1, _Alignof(struct Row)) ||
        matches(row, COUNT(row), fields, COUNT(fields), sizeof(struct Row), 2 * _Alignof(struct Row)))
        return 4;
    fields[2].offset = 1;
    if (MATCH(Row, row, fields))
        return 5;
    fields[2].offset = 0;
    fields[2].key = flags;
    if (MATCH(Row, row, fields))
        return 6;
    fields[2].key = tag;
    fields[2].representation = u16;
    return MATCH(Row, row, fields) ? 7 : 0;
}

#ifdef NATIVE_CALLER
int main(void) { return check_layout(); }
#endif
