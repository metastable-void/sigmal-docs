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

/* The two fixture profiles align each supported unsigned scalar to its size.
   At most key_count members of at most eight bytes enter this calculation. */
static int matches(const struct member *order, size_t count,
                   const struct fact *facts, size_t fact_count,
                   size_t size, size_t alignment)
{
    if (count == 0 || count > key_count || count != fact_count)
        return 0;
    unsigned seen = 0;
    size_t end = 0, maximum = 1;
    for (size_t i = 0; i < count; ++i) {
        enum key k = order[i].key;
        if ((unsigned)k >= key_count || (seen & (1u << k)))
            return 0;
        seen |= 1u << k;
        size_t width = order[i].representation;
        if (width != 1 && width != 2 && width != 4 && width != 8)
            return 0;
        size_t offset = round_up(end, width);
        size_t j = 0;
        while (j < fact_count && facts[j].key != k)
            ++j;
        if (j == fact_count || facts[j].offset != offset ||
            facts[j].representation != order[i].representation)
            return 0;
        end = offset + width;
        if (maximum < width)
            maximum = width;
    }
    return size == round_up(end, maximum) && alignment == maximum;
}

struct Row { uint8_t tag; size_t count; uint16_t flags; };
struct CountFirst { size_t count; uint16_t flags; uint8_t tag; };
struct Dense { uint8_t tag; uint16_t flags; uint8_t kind; uint32_t code; };
struct Wide { uint8_t tag; uint64_t code; };

/* Obtain the C member type and offset independently of the binding's table.
   The controlling expression of _Generic is unevaluated. */
#define FACT(T, m, k) { k, _Generic(((struct T *)0)->m, \
    unsigned char: sizeof(unsigned char), unsigned short: sizeof(unsigned short), \
    unsigned int: sizeof(unsigned int), unsigned long: sizeof(unsigned long), \
    unsigned long long: sizeof(unsigned long long)), offsetof(struct T, m) }
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
#define MATCH(T, order, facts) matches(order, COUNT(order), facts, COUNT(facts), \
                                       sizeof(struct T), _Alignof(struct T))

int check_layout(void)
{
    const struct member row[] = { {tag, u8}, {length, PROFILE_WORD}, {flags, u16} };
    struct fact fields[] = { FACT(Row, flags, flags), FACT(Row, count, length), FACT(Row, tag, tag) };
    if (!MATCH(Row, row, fields))
        return 1;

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
