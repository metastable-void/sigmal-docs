//! Derives bit-field placement for x86-64 System V and the wasm32 Basic C ABI,
//! then prints a C file that compares each derived placement with the compiler's.
//! Usage: bit-field-layout [struct-count] [packed|big|packed-big|ms|packed-ms] > check-bit-fields.c
//! `packed` declares every struct with `__attribute__((packed))`. `big` counts each
//! bit from the high bit of byte 0, as a big-endian compiler fills a storage unit.

/// One member in declaration order. `bytes` is the size of the declared type.
#[derive(Clone, Copy)]
enum Member {
    Ordinary { bytes: u64 },
    Field { bytes: u64, width: u64, signed: bool, named: bool },
}

struct Layout {
    /// First bit and bit count of each member, counted from the struct's first byte.
    places: Vec<(u64, u64)>,
    size: u64,
    align: u64,
}

fn round_up(n: u64, unit: u64) -> u64 {
    n.div_ceil(unit) * unit
}

/// The rule under test. On both profiles each of these types is aligned to its size.
fn layout(members: &[Member], packed: bool) -> Layout {
    let (mut bit, mut align, mut places) = (0, 1, Vec::new());
    for &m in members {
        match m {
            Member::Ordinary { bytes } => {
                bit = round_up(bit, if packed { 8 } else { 8 * bytes });
                places.push((bit, 8 * bytes));
                bit += 8 * bytes;
                align = if packed { 1 } else { align.max(bytes) };
            }
            Member::Field { bytes, width, named, .. } => {
                let unit = 8 * bytes;
                // A zero width ends the current unit. A field that would cross
                // a boundary of its declared type starts at that boundary.
                // A packed struct keeps the first rule and drops the second.
                if width == 0 || !packed && bit / unit != (bit + width - 1) / unit {
                    bit = round_up(bit, unit);
                }
                places.push((bit, width));
                bit += width;
                if named && !packed {
                    align = if packed { 1 } else { align.max(bytes) };
                }
            }
        }
    }
    Layout { places, size: round_up(bit, 8 * align) / 8, align }
}

/// The Microsoft rule, used on Windows x64. A field joins the open storage unit only
/// when its declared type has the unit's size and the field fits in the bits left.
fn layout_ms(members: &[Member], packed: bool) -> Layout {
    // A packed struct keeps the size of each unit and gives it alignment one.
    let unit_align = |bytes: u64| if packed { 1 } else { bytes };
    let (mut bit, mut align, mut places) = (0, 1, Vec::new());
    let mut unit: Option<(u64, u64)> = None; // the open unit's size in bytes and its end bit
    for &m in members {
        let open = unit;
        match m {
            Member::Field { bytes, width, .. } if width > 0 => {
                if !matches!(open, Some((size, end)) if size == bytes && bit + width <= end) {
                    bit = round_up(open.map_or(bit, |u| u.1), 8 * unit_align(bytes));
                    unit = Some((bytes, bit + 8 * bytes));
                }
                places.push((bit, width));
                bit += width;
                align = align.max(unit_align(bytes));
            }
            // A zero width after an open unit closes it and aligns the next member and
            // the struct to the zero-width field's type. Anywhere else it does nothing.
            Member::Field { bytes, .. } => {
                if let Some((_, end)) = open {
                    bit = round_up(end, 8 * unit_align(bytes));
                    align = align.max(unit_align(bytes));
                }
                unit = None;
                places.push((bit, 0));
            }
            Member::Ordinary { bytes } => {
                bit = round_up(open.map_or(bit, |u| u.1), 8 * unit_align(bytes));
                unit = None;
                places.push((bit, 8 * bytes));
                bit += 8 * bytes;
                align = align.max(unit_align(bytes));
            }
        }
    }
    // In C, a struct with no storage still has four bytes under this rule.
    let size = round_up(unit.map_or(bit, |u| u.1), 8 * align) / 8;
    Layout { places, size: if size == 0 { 4 } else { size }, align }
}

fn mask(size: u64, first: u64, count: u64, big: bool) -> String {
    let mut bytes = vec![0u8; size as usize];
    for b in first..first + count {
        bytes[(b / 8) as usize] |= if big { 0x80 >> (b % 8) } else { 1 << (b % 8) };
    }
    bytes.iter().map(|b| format!("{b},")).collect()
}

fn c_type(bytes: u64, signed: bool) -> String {
    format!("{}int{}_t", if signed { "" } else { "u" }, 8 * bytes)
}

fn main() {
    let count: u64 = std::env::args().nth(1).map_or(600, |n| n.parse().unwrap());
    let mode = std::env::args().nth(2).unwrap_or_default();
    let (packed, big) = (mode.contains("packed"), mode.contains("big"));
    let mut state = 0x5167_6d61_6c00_0001u64;
    let mut next = |bound: u64| {
        // Knuth's MMIX generator. The high bits select the value.
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) % bound
    };
    println!("#include <stdint.h>\n");
    // Byte loops keep the caller free of library calls on a bare target.
    println!("typedef unsigned char byte;");
    println!("static void zero(void *v, unsigned n) {{ for (byte *p = v; n--;) *p++ = 0; }}");
    println!("static void copy(void *v, const byte *e, unsigned n) {{ for (byte *p = v; n--;) *p++ = *e++; }}");
    println!("static int same(const void *v, const byte *e, unsigned n) {{");
    println!("    for (const byte *p = v; n--;) if (*p++ != *e++) return 0;\n    return 1;\n}}\n");
    let mut calls = String::new();
    for s in 0..count {
        let members: Vec<Member> = (0..1 + next(7))
            .map(|_| {
                let bytes = 1 << next(4);
                match next(8) {
                    0 | 1 => Member::Ordinary { bytes },
                    2 => Member::Field { bytes, width: 0, signed: false, named: false },
                    3 => Member::Field { bytes, width: 1 + next(8 * bytes), signed: false, named: false },
                    k => Member::Field { bytes, width: 1 + next(8 * bytes), signed: k > 5, named: true },
                }
            })
            .collect();
        let l = if mode.contains("ms") { layout_ms(&members, packed) } else { layout(&members, packed) };
        println!("struct {}S{s} {{", if packed { "__attribute__((packed)) " } else { "" });
        for (i, m) in members.iter().enumerate() {
            match *m {
                Member::Ordinary { bytes } => println!("    {} m{i};", c_type(bytes, false)),
                Member::Field { bytes, width, signed, named } => {
                    let name = if named { format!("m{i}") } else { String::new() };
                    println!("    {} {name} : {width};", c_type(bytes, signed));
                }
            }
        }
        println!("}};");
        // GCC gives a struct without storage no bytes, so only a Windows target checks its size.
        let empty = mode.contains("ms") && l.places.iter().all(|p| p.1 == 0);
        if empty {
            println!("#ifdef _WIN32");
        }
        println!("_Static_assert(sizeof(struct S{s}) == {} && _Alignof(struct S{s}) == {}, \"S{s}\");", l.size, l.align);
        if empty {
            println!("#endif");
        }
        // One function per struct keeps each optimizer input small.
        let mut body = format!("static int check{s}(void)\n{{\n    struct S{s} v; (void)&v;\n");
        for (i, m) in members.iter().enumerate() {
            let (first, bits) = l.places[i];
            let (signed, named) = match *m {
                Member::Ordinary { .. } => (false, true),
                Member::Field { signed, named, .. } => (signed, named),
            };
            if !named {
                continue;
            }
            let ones = mask(l.size, first, bits, big);
            // Storing -1 sets every bit of the member and leaves its neighbors zero.
            body += &format!(
                "      {{ static const unsigned char e[] = {{{ones}}}; zero(&v, sizeof v); v.m{i} = -1;\n        if (!same(&v, e, sizeof v)) return {};",
                s + 1
            );
            if signed {
                // The top bit alone is the least value of a signed field.
                let top = mask(l.size, if big { first } else { first + bits - 1 }, 1, big);
                let least = format!("(-INT64_C({}) - 1)", (1u64 << (bits - 1)) - 1);
                body += &format!(
                    "\n        static const unsigned char t[] = {{{top}}}; copy(&v, t, sizeof v);\n        if (v.m{i} != {least}) return {};\n        zero(&v, sizeof v); v.m{i} = {least};\n        if (!same(&v, t, sizeof v)) return {};",
                    s + 1,
                    s + 1
                );
            }
            body += " }\n";
        }
        println!("{body}    return 0;\n}}");
        calls += &format!("    if ((r = check{s}())) return r;\n");
    }
    println!("\nint check_bit_fields(void)\n{{\n    int r;\n{calls}    return 0;\n}}\n");
    println!("#ifdef NATIVE_CALLER\nint main(void) {{ return check_bit_fields() != 0; }}\n#endif");
}
