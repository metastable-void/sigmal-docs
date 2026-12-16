//! Serializes record layouts and turns the decoded bytes into a C check.
//! Test with `rustc --edition=2021 --test layout-description.rs -o check-layout`.
//! As a program, `layout-description TARGET [shifted]` prints a C file. TARGET is x86_64,
//! wasm32, ppc64, win64, or aarch64, arm64-macos, or s390x, which differ in `long double`.
//! `shifted` moves one bit-field by a bit, which only the run-time check can see.
// shortcut: a union is checked at the top level only, and the big-endian check is
// folded by Clang rather than run; add nested-union masks and an emulator when needed.

include!("cbor-items.rs");

fn uint(item: &Item) -> Checked<u64> {
    match item {
        Uint(n) => Ok(*n),
        _ => Err("unsigned integer expected".into()),
    }
}

/// A leaf member: its C path, signedness, first bit in the object, width in bits,
/// its form (0 integer, 1 bit-field, 4 pointer, 5 floating point, 7 function pointer,
/// 8 flexible array), and the stride of a flexible array.
type Leaf = (String, bool, u64, u64, u64, u64);

const MAX_BYTES: u64 = u64::MAX / 8;
const ARRAY_ALLOWANCE: u64 = 4096;

/// A record paused while we check one member, including all its leaves.
struct Fields<'a> {
    rest: std::slice::Iter<'a, Item>,
    keys: Vec<&'a str>,
    union: bool,
    base: u64,
    size: u64,
    high: u64,
    first: usize,
    prefix: usize,
    before: Option<usize>,
}

fn fields(item: &Item, base: u64, room: u64, first: usize, prefix: usize) -> Checked<Fields<'_>> {
    let [Uint(kind @ (0 | 1)), Uint(size), Uint(align), members] = list(item)? else {
        return Err("record expected".into());
    };
    if !align.is_power_of_two() || size % align != 0 {
        return Err("size is not a multiple of a power-of-two alignment".into());
    }
    if *size > room {
        return Err("record ends past its enclosing object".into());
    }
    Ok(Fields {
        rest: list(members)?.iter(), keys: Vec::new(), union: *kind == 1,
        base, size: *size, high: 0, first, prefix, before: None,
    })
}

enum Step<'a> {
    Next(Fields<'a>),
    Elements { element: &'a Item, base: u64, stride: u64, index: u64, count: u64, prefix: usize },
    Discard(usize),
}

/// Walk one member or array element at a time, keeping a single path to the current leaf.
fn record(top: &Item, big: bool) -> Checked<Vec<Leaf>> {
    use Step::*;
    let mut pending = vec![Next(fields(top, 0, MAX_BYTES, 0, 0)?)];
    let mut leaves: Vec<Leaf> = Vec::new();
    let mut path = String::new();
    let mut left = ARRAY_ALLOWANCE;
    while let Some(step) = pending.pop() {
        let (element, base, stride) = match step {
            Next(mut record) => {
                // All leaves of the previous member are now present. A union may overlap.
                if let Some(before) = record.before {
                    let (earlier, new) = leaves[record.first..].split_at(before - record.first);
                    if !record.union && new.iter().any(|n| earlier.iter().any(|e| n.2 < e.2 + e.3 && e.2 < n.2 + n.3)) {
                        let key = record.keys.last().unwrap();
                        return Err(format!("member {key} overlaps an earlier member"));
                    }
                }
                let Some(member) = record.rest.next() else { continue };
                let [Text(key), Uint(offset), rep] = list(member)? else { return Err("member expected".into()) };
                if record.keys.contains(&key.as_str()) {
                    return Err("duplicate member key".into());
                }
                record.keys.push(key);
                if leaves[record.first..].last().is_some_and(|l| l.4 == 8) {
                    return Err("a member follows the flexible array".into());
                }
                let room = record.size.checked_sub(*offset).ok_or("member ends past its record")?;
                let base = record.base + offset;
                path.truncate(record.prefix);
                path += key;
                if let [Uint(8), Uint(stride), element] = list(rep)? {
                    if record.union || record.prefix != 0 {
                        return Err("a flexible array ends a top-level struct".into());
                    }
                    if *offset < record.high {
                        return Err("flexible array overlaps an earlier member".into());
                    }
                    leaves.push((path.clone(), false, base * 8, 0, 8, *stride));
                    record.before = None;
                    pending.push(Next(record));
                    pending.push(Discard(leaves.len()));
                    (element, 0, *stride)
                } else {
                    record.before = Some(leaves.len());
                    let (length, child) = representation(rep, base, room, &mut path, &mut leaves, big, &mut left)?;
                    if length > room {
                        return Err(format!("member {key} ends past its record"));
                    }
                    record.high = record.high.max(offset + length);
                    pending.push(Next(record));
                    pending.extend(child);
                    continue;
                }
            }
            Elements { element, base, stride, index, count, prefix } => {
                if count == 0 {
                    pending.push(Discard(leaves.len()));
                    (element, 0, stride)
                } else {
                    path.truncate(prefix);
                    path += &format!("[{index}]");
                    if index + 1 < count {
                        pending.push(Elements { element, base, stride, index: index + 1, count, prefix });
                    }
                    (element, base + index * stride, stride)
                }
            }
            Discard(start) => {
                // Empty and flexible arrays have no in-place element.
                leaves.truncate(start);
                continue;
            }
        };
        if stride > MAX_BYTES {
            return Err("stride exceeds the fixture's bit range, check incomplete".into());
        }
        let (length, child) = representation(element, base, stride, &mut path, &mut leaves, big, &mut left)?;
        if length > stride {
            return Err("array element exceeds its stride".into());
        }
        pending.extend(child);
    }
    Ok(leaves)
}

/// The head gives the size in bytes. Return any members or elements still to check.
fn representation<'a>(
    item: &'a Item, base: u64, room: u64, path: &mut String, leaves: &mut Vec<Leaf>, big: bool, left: &mut u64,
) -> Checked<(u64, Option<Step<'a>>)> {
    let item = match list(item)? {
        [Uint(6), inner] if matches!(list(inner)?, [Uint(0 | 1 | 4 | 5), ..]) => inner,
        _ => item,
    };
    match list(item)? {
        [Uint(2), Uint(count), Uint(stride), element] => {
            let bytes = count.checked_mul(*stride).filter(|n| *n <= room).ok_or("array ends past its record")?;
            *left = left.checked_sub(*count).ok_or("array expansion limit, check incomplete")?;
            Ok((bytes, Some(Step::Elements {
                element, base, stride: *stride, index: 0, count: *count, prefix: path.len(),
            })))
        }
        [Uint(3), inner] => {
            path.push('.');
            let nested = fields(inner, base, room, leaves.len(), path.len())?;
            Ok((nested.size, Some(Step::Next(nested))))
        }
        [Uint(8), ..] => Err("a flexible array must be a direct member".into()),
        _ => Ok((scalar(item, base, room, path, leaves, big)?, None)),
    }
}

fn scalar(
    item: &Item, base: u64, room: u64, path: &str, leaves: &mut Vec<Leaf>, big: bool,
) -> Checked<u64> {
    match list(item)? {
        [Uint(0), Uint(bytes @ (1 | 2 | 4 | 8)), Uint(signed @ (0 | 1))] => {
            leaves.push((path.into(), *signed == 1, base * 8, bytes * 8, 0, 0));
            Ok(*bytes)
        }
        [Uint(form @ (4 | 5 | 7)), Uint(bytes @ (4 | 8))] => {
            leaves.push((path.into(), *form == 5, base * 8, bytes * 8, *form, 0));
            Ok(*bytes)
        }
        // IEEE 754 binary128.
        [Uint(5), Uint(16)] => {
            leaves.push((path.into(), true, base * 8, 128, 5, 0));
            Ok(16)
        }
        // The x87 extended format: ten bytes of value, then padding up to `bytes`.
        [Uint(10), Uint(bytes @ (12 | 16))] if !big => {
            leaves.push((path.into(), true, base * 8, 80, 10, *bytes));
            Ok(*bytes)
        }
        [Uint(1), Uint(span), Uint(first), Uint(width), Uint(signed @ (0 | 1))] => {
            if *span > room || *width == 0 || *width > span * 8 || *first > span * 8 - width {
                return Err("bit-field leaves its span".into());
            }
            // Count object bits from the low bit of byte 0, or on a big-endian target from
            // the high bit of byte 0. Either way a field is one contiguous run.
            let first = if big { span * 8 - first - width } else { *first };
            leaves.push((path.into(), *signed == 1, base * 8 + first, *width, 1, 0));
            Ok(*span)
        }
        _ => Err("unknown representation".into()),
    }
}

struct Layout {
    target: String,
    big: bool,
    union: bool,
    size: u64,
    align: u64,
    leaves: Vec<Leaf>,
}

fn read(bytes: &[u8]) -> Checked<Layout> {
    let package = decode(bytes)?;
    let [Text(magic), Uint(1), Text(target), Uint(order @ (0 | 1)), top] = list(&package)? else {
        return Err("layout header expected".into());
    };
    if magic != "sigmal-layout" {
        return Err("layout header expected".into());
    }
    // Every nested byte range must fit before we convert its offsets to bits.
    if matches!(list(top)?, [_, Uint(size), ..] if *size > MAX_BYTES) {
        return Err("layout exceeds the fixture's bit range, check incomplete".into());
    }
    let leaves = record(top, *order == 1)?;
    let fields = list(top)?;
    Ok(Layout {
        target: target.clone(), big: *order == 1, union: fields[0] == Uint(1),
        size: uint(&fields[1])?, align: uint(&fields[2])?, leaves,
    })
}

/// Prints static assertions and one run-time check for a C type with this layout.
fn to_c(ty: &str, n: usize, layout: &Layout) -> String {
    let mask = |leaves: &[&Leaf]| -> Vec<u8> {
        let mut bytes = vec![0u8; layout.size as usize];
        for bit in leaves.iter().flat_map(|l| l.2..l.2 + l.3) {
            bytes[(bit / 8) as usize] |= if layout.big { 0x80 >> (bit % 8) } else { 1 << (bit % 8) };
        }
        bytes
    };
    let table = |bytes: Vec<u8>| bytes.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
    let mut c = format!(
        "_Static_assert(sizeof({ty}) == {} && _Alignof({ty}) == {}, \"{ty}\");\n",
        layout.size, layout.align
    );
    let mut body = String::new();
    for (i, leaf) in layout.leaves.iter().enumerate() {
        let (path, signed, first, width, form, stride) = leaf;
        if *form == 8 {
            c += &format!(
                "_Static_assert(offsetof({ty}, {path}) == {} && sizeof((({ty} *)0)->{path}[0]) == {stride}, \"{path}\");\n",
                first / 8
            );
            continue;
        }
        if *form != 1 {
            c += &format!(
                "_Static_assert(offsetof({ty}, {path}) == {} && sizeof((({ty} *)0)->{path}) == {}, \"{path}\");\n",
                first / 8, if *form == 10 { *stride } else { width / 8 }
            );
        }
        // The sign and exponent bytes of -1 tell the floating-point formats apart.
        let mut format = String::new();
        if matches!(form, 5 | 10) {
            let (at, bytes) = (first / 8, width / 8);
            let want: &[u8] = match (form, bytes) {
                (10, _) => &[0xbf, 0xff, 0x80],
                (_, 4) => &[0xbf, 0x80],
                (_, 8) => &[0xbf, 0xf0],
                _ => &[0xbf, 0xff],
            };
            for (k, byte) in want.iter().enumerate() {
                let index = if layout.big { at + k as u64 } else { at + bytes - 1 - k as u64 };
                format += &format!("if (p[{index}] != 0x{byte:02x}) return {};\n        ", n * 1000 + i * 2 + 2);
            }
        }
        // Other members stay zero. Padding bits may hold anything, so mask them away.
        let named = if layout.union { mask(&[leaf]) } else { mask(&layout.leaves.iter().collect::<Vec<_>>()) };
        // An integer or pointer of all ones sets every bit. A float of -1 sets some of them.
        let (store, test, expect) = match form {
            4 => ("(void *)(uintptr_t)-1", "!= 0", "field[i]"),
            5 | 10 => ("-1", "< 0", "(p[i] & field[i])"),
            _ => ("-1", if *signed { "< 0" } else { "> 0" }, "field[i]"),
        };
        // A function pointer of unknown type is filled through its bytes.
        let store = match form {
            7 => format!("for (unsigned i = 0; i < sizeof v.{path}; i++) ((unsigned char *)&v.{path})[i] = 0xff"),
            _ => format!("v.{path} = {store}"),
        };
        let test = if *form == 7 { "!= 0" } else { test };
        body += &format!(
            "    {{\n        {ty} v;\n        for (unsigned i = 0; i < sizeof v; i++) ((unsigned char *)&v)[i] = 0;\n        static const unsigned char named[] = {{ {} }}, field[] = {{ {} }};\n        \
             const unsigned char *p = (const unsigned char *)&v;\n        {store};\n        \
             if (!(v.{path} {test})) return {};\n        {format}\
             for (unsigned i = 0; i < sizeof v; i++) if ((p[i] & named[i]) != {expect}) return {};\n    }}\n",
            table(named), table(mask(&[leaf])), n * 1000 + i * 2 + 1, n * 1000 + i * 2 + 2
        );
    }
    c + &format!("static int check{n}(void) {{\n{body}    return 0;\n}}\n")
}

fn int(bytes: u64, signed: u64) -> Item {
    Array(vec![Uint(0), Uint(bytes), Uint(signed)])
}

fn make(kind: u64, size: u64, align: u64, members: Vec<(&str, u64, Item)>) -> Item {
    let members = members.into_iter().map(|(k, o, r)| Array(vec![Text(k.into()), Uint(o), r])).collect();
    Array(vec![Uint(kind), Uint(size), Uint(align), Array(members)])
}

const DECLARATIONS: &str = "#include <stddef.h>\n#include <stdint.h>\n\
struct Header { uint8_t tag; uint32_t len; };\n\
struct Sparse { unsigned int kind : 3; unsigned int : 4; unsigned int code : 9; unsigned char guard; };\n\
struct Flags { signed int delta : 5; unsigned int on : 1; };\n\
struct Wide { signed char c; unsigned long n; int16_t pair[3]; struct Header h; };\n\
union Cell { uint32_t word; uint8_t bytes[4]; };\n\
struct Node { const char *name; double weight; float scale; struct Node *next; };\n\
struct Reg { volatile uint32_t ready : 1; volatile uint32_t mode : 3; volatile uint32_t count : 12; uint8_t tail; };\n\
struct Frame { size_t used; uint8_t tag; uint8_t data[]; };\n\
struct Ops { int (*open)(const char *); void (*close)(int); };\n\
struct Precise { signed char tag; long double wide; };\n";

/// The serialized layouts of the declared types on one target.
fn layouts(name: &str, shifted: bool) -> Vec<(&'static str, Vec<u8>)> {
    // `long double` splits targets that agree on every other type here: its form and alignment.
    let (target, wide, wide_align) = match name {
        "x86_64" => (name, Array(vec![Uint(10), Uint(16)]), 16),
        "aarch64" => ("x86_64", Array(vec![Uint(5), Uint(16)]), 16),
        "arm64-macos" => ("x86_64", Array(vec![Uint(5), Uint(8)]), 8),
        "win64" => (name, Array(vec![Uint(5), Uint(8)]), 8),
        "s390x" => ("ppc64", Array(vec![Uint(5), Uint(16)]), 8),
        _ => (name, Array(vec![Uint(5), Uint(16)]), 16),
    };
    let wide_bytes = if wide_align == 8 && name != "s390x" { 8 } else { 16 };
    // `long` is four bytes on wasm32 and on Windows x64. A pointer is four bytes on wasm32 only.
    let long = if matches!(target, "wasm32" | "win64") { 4 } else { 8 };
    let word = if target == "wasm32" { 4 } else { 8 };
    // The Microsoft layout gives a bit-field group the whole size of its declared type.
    let after = if target == "win64" { 4 } else { 2 };
    // Fields are written with their little-endian first bit. A big-endian compiler
    // fills each group from its high bit, which mirrors the position in the span.
    let big = target == "ppc64";
    let field = |span: u64, first: u64, width: u64, signed: u64| {
        Array(vec![Uint(1), Uint(span), Uint(if big { span * 8 - first - width } else { first }), Uint(width), Uint(signed)])
    };
    let bits = |first, width, signed| field(2, first, width, signed);
    let header = || make(0, 8, 4, vec![("tag", 0, int(1, 0)), ("len", 4, int(4, 0))]);
    let code = if shifted { 6 } else { 7 };
    let records = vec![
        ("struct Header", header()),
        ("struct Sparse", make(0, 2 * after, 4, vec![("kind", 0, bits(0, 3, 0)), ("code", 0, bits(code, 9, 0)), ("guard", after, int(1, 0))])),
        ("struct Flags", make(0, 4, 4, vec![("delta", 0, field(1, 0, 5, 1)),
                                            ("on", 0, field(1, 5, 1, 0))])),
        ("struct Wide", make(0, 2 * long + 16, long, vec![
            ("c", 0, int(1, 1)),
            ("n", long, int(long, 0)),
            ("pair", 2 * long, Array(vec![Uint(2), Uint(3), Uint(2), int(2, 1)])),
            ("h", 2 * long + 8, Array(vec![Uint(3), header()])),
        ])),
        ("union Cell", make(1, 4, 4, vec![("word", 0, int(4, 0)), ("bytes", 0, Array(vec![Uint(2), Uint(4), Uint(1), int(1, 0)]))])),
        ("struct Frame", make(0, 2 * word, word, vec![
            ("used", 0, int(word, 0)),
            ("tag", word, int(1, 0)),
            ("data", word + 1, Array(vec![Uint(8), Uint(1), int(1, 0)])),
        ])),
        ("struct Ops", make(0, 2 * word, word, vec![
            ("open", 0, Array(vec![Uint(7), Uint(word)])),
            ("close", word, Array(vec![Uint(7), Uint(word)])),
        ])),
        ("struct Reg", make(0, 2 * after, 4, vec![
            ("ready", 0, Array(vec![Uint(6), bits(0, 1, 0)])),
            ("mode", 0, Array(vec![Uint(6), bits(1, 3, 0)])),
            ("count", 0, Array(vec![Uint(6), bits(4, 12, 0)])),
            ("tail", after, int(1, 0)),
        ])),
        ("struct Node", make(0, 16 + 2 * word, 8, vec![
            ("name", 0, Array(vec![Uint(4), Uint(word)])),
            ("weight", 8, Array(vec![Uint(5), Uint(8)])),
            ("scale", 16, Array(vec![Uint(5), Uint(4)])),
            ("next", 16 + word, Array(vec![Uint(4), Uint(word)])),
        ])),
        ("struct Precise", make(0, wide_align + wide_bytes, wide_align, vec![("tag", 0, int(1, 1)), ("wide", wide_align, wide)])),
    ];
    records.into_iter().map(|(ty, top)| {
        let mut bytes = Vec::new();
        encode(&Array(vec![Text("sigmal-layout".into()), Uint(1), Text(name.into()), Uint(u64::from(big)), top]), &mut bytes);
        (ty, bytes)
    }).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let target = args.get(1).map_or("x86_64", |t| t.as_str());
    let mut c = String::from(DECLARATIONS);
    let serialized = layouts(target, args.get(2).is_some_and(|a| a == "shifted"));
    for (n, (ty, bytes)) in serialized.iter().enumerate() {
        let layout = read(bytes).unwrap();
        assert_eq!(layout.target, target);
        c += &to_c(ty, n + 1, &layout);
    }
    let calls: String = (1..=serialized.len()).map(|n| format!("    if ((r = check{n}())) return r;\n")).collect();
    c += &format!("int check_layouts(void) {{\n    int r;\n{calls}    return 0;\n}}\n");
    println!("{c}#ifdef NATIVE_CALLER\nint main(void) {{ return check_layouts() != 0; }}\n#endif");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(top: Item) -> Checked<Layout> {
        let mut bytes = Vec::new();
        encode(&Array(vec![Text("sigmal-layout".into()), Uint(1), Text("x86_64".into()), Uint(0), top]), &mut bytes);
        read(&bytes)
    }

    #[test]
    fn the_declared_layouts_decode_to_their_leaves() {
        for target in ["x86_64", "wasm32"] {
            for (ty, bytes) in layouts(target, false) {
                let mut again = Vec::new();
                encode(&decode(&bytes).unwrap(), &mut again);
                assert_eq!(again, bytes, "{ty}");
                read(&bytes).unwrap();
            }
        }
        let wide = read(&layouts("x86_64", false)[3].1).unwrap();
        let paths: Vec<&str> = wide.leaves.iter().map(|l| l.0.as_str()).collect();
        assert_eq!(paths, ["c", "n", "pair[0]", "pair[1]", "pair[2]", "h.tag", "h.len"]);
        assert_eq!((wide.size, wide.align, wide.leaves[6].2), (32, 8, 28 * 8));
        assert_eq!(layouts("x86_64", false)[0].1.len(), 49);
    }

    #[test]
    fn packing_an_array_of_records() {
        let inner = make(0, 12, 4, vec![("tag", 0, int(1, 0)), ("word", 4, int(4, 0)), ("flags", 8, int(2, 0))]);
        let rows = Array(vec![Uint(2), Uint(2), Uint(12), Array(vec![Uint(3), inner])]);
        // Both Windows layouts in pragma-pack.c have the same inner description.
        for (offset, end, size, align, second) in [(1, 25, 26, 1, 17), (4, 28, 32, 4, 20)] {
            let outer = make(0, size, align, vec![
                ("tag", 0, int(1, 0)), ("row", offset, rows.clone()), ("end", end, int(1, 0)),
            ]);
            let mut bytes = Vec::new();
            encode(&Array(vec![Text("sigmal-layout".into()), Uint(1), Text("win64".into()), Uint(0), outer]), &mut bytes);
            let layout = read(&bytes).unwrap();
            let word = layout.leaves.iter().find(|l| l.0 == "row[1].word").unwrap();
            assert_eq!(word.2, second * 8);
        }
    }

    #[test]
    fn wide_floats_complex_numbers_and_vectors() {
        // The x87 format names ten of its sixteen bytes, and only on a little-endian target.
        let precise = read(&layouts("x86_64", false)[9].1).unwrap();
        assert_eq!((precise.size, precise.leaves[1].3, precise.leaves[1].5), (32, 80, 16));
        assert_eq!(read(&layouts("s390x", false)[9].1).unwrap().size, 24);
        assert!(check(make(0, 16, 16, vec![("x", 0, Array(vec![Uint(10), Uint(10)]))])).is_err());
        // `struct Wave` of complex-vector-layout.c: a complex double and four floats.
        let float = |bytes| Array(vec![Uint(5), Uint(bytes)]);
        let wave = check(make(0, 48, 16, vec![
            ("tag", 0, int(1, 1)),
            ("z", 8, Array(vec![Uint(2), Uint(2), Uint(8), float(8)])),
            ("v", 32, Array(vec![Uint(2), Uint(4), Uint(4), float(4)])),
        ])).unwrap();
        assert_eq!(wave.leaves.len(), 7);
    }

    #[test]
    fn layout_bounds() {
        let array = |n, stride, item| Array(vec![Uint(2), Uint(n), Uint(stride), item]);
        let tail = |stride| Array(vec![Uint(8), Uint(stride), int(1, 0)]);
        let field = |size, offset, item| make(0, size, 1, vec![("x", offset, item)]);
        let byte = int(1, 0);
        for (top, message) in [
            (field(8, u64::MAX, byte.clone()), "ends past"),
            (field(8, 0, Array(vec![Uint(1), Uint(1), Uint(u64::MAX), Uint(2), Uint(0)])), "span"),
            (field(8, 0, array(2, 1 << 63, byte.clone())), "ends past"),
            (field(8, 1, array(8, 1, byte.clone())), "ends past"),
            (field(8, 0, array(u64::MAX, 0, byte.clone())), "incomplete"),
            (field(4096, 0, array(2, 2048, array(2048, 1, byte.clone()))), "incomplete"),
            (field(8, 0, array(1, 1, tail(1))), "direct member"),
            (field(8, 0, array(0, 1, int(2, 0))), "stride"),
            (field(8, 0, tail(u64::MAX)), "incomplete"),
            (field(MAX_BYTES + 1, 0, byte.clone()), "incomplete"),
            (make(0, 8, 1, vec![("tag", 3, byte.clone()), ("data", 1, tail(1))]), "overlaps"),
        ] {
            let error = check(top).err().expect(message);
            assert!(error.contains(message), "{error}");
        }
        check(field(4096, 0, array(4096, 1, byte.clone()))).unwrap();
        let at_limit = check(field(MAX_BYTES, MAX_BYTES - 1, byte.clone())).unwrap();
        assert_eq!(at_limit.leaves[0].2, (MAX_BYTES - 1) * 8);
        check(make(0, 8, 4, vec![("tag", 3, byte), ("data", 4, tail(1))])).unwrap();
    }

    #[test]
    fn nested_arrays() {
        // The envelope, record, list of members, member and byte each use one array.
        let depth = DEPTH_LIMIT - 5;
        let nested = |count| {
            let mut rep = int(1, 0);
            for _ in 0..depth {
                rep = Array(vec![Uint(2), Uint(count), Uint(1), rep]);
            }
            rep
        };
        let top = |rep| make(0, 1, 1, vec![("x", 0, rep)]);
        let layout = check(top(nested(1))).unwrap();
        assert_eq!(layout.leaves, [(format!("x{}", "[0]".repeat(depth)), false, 0, 8, 0, 0)]);
        assert!(check(top(nested(0))).unwrap().leaves.is_empty());
        let extra = Array(vec![Uint(2), Uint(1), Uint(1), nested(1)]);
        assert!(check(top(extra)).err().unwrap().contains("incomplete"));
    }

    #[test]
    fn scratch_elements_do_not_occupy_the_record() {
        let pair = || Array(vec![Uint(3), make(0, 2, 1, vec![("a", 0, int(1, 0)), ("b", 1, int(1, 0))])]);
        let empty = Array(vec![Uint(2), Uint(0), Uint(2), pair()]);
        let tail = Array(vec![Uint(8), Uint(2), pair()]);
        let top = make(0, 1, 1, vec![("empty", 0, empty), ("tag", 0, int(1, 0)), ("tail", 1, tail)]);
        assert_eq!(check(top).unwrap().leaves, [
            ("tag".into(), false, 0, 8, 0, 0),
            ("tail".into(), false, 8, 0, 8, 2),
        ]);
    }

    #[test]
    fn overlap_in_the_innermost_record() {
        let mut top = make(0, 1, 1, vec![("a", 0, int(1, 0)), ("b", 0, int(1, 0))]);
        for _ in 0..(DEPTH_LIMIT - 5) / 4 {
            top = make(0, 1, 1, vec![("child", 0, Array(vec![Uint(3), top]))]);
        }
        assert_eq!(check(top).err().unwrap(), "member b overlaps an earlier member");
    }

    #[test]
    fn malformed_layouts() {
        let byte = |key, offset| (key, offset, int(1, 0));
        for (top, message) in [
            (make(0, 8, 4, vec![("tag", 0, int(4, 0)), ("len", 2, int(4, 0))]), "overlaps"),
            (make(0, 8, 4, vec![("len", 6, int(4, 0))]), "ends past"),
            (make(0, 6, 4, vec![byte("tag", 0)]), "multiple"),
            (make(0, 6, 3, vec![byte("tag", 0)]), "multiple"),
            (make(0, 4, 4, vec![byte("tag", 0), byte("tag", 1)]), "duplicate"),
            (make(0, 4, 4, vec![("f", 0, Array(vec![Uint(1), Uint(1), Uint(5), Uint(4), Uint(0)]))]), "span"),
            (make(0, 4, 4, vec![("a", 0, Array(vec![Uint(1), Uint(1), Uint(0), Uint(5), Uint(0)])),
                                ("b", 0, Array(vec![Uint(1), Uint(1), Uint(4), Uint(2), Uint(0)]))]), "overlaps"),
            (make(0, 4, 4, vec![("a", 0, Array(vec![Uint(2), Uint(2), Uint(1), int(2, 0)]))]), "stride"),
            (make(0, 4, 4, vec![("a", 0, int(3, 0))]), "unknown representation"),
            (make(0, 4, 4, vec![("d", 1, Array(vec![Uint(8), Uint(1), int(1, 0)])), byte("tag", 0)]), "follows the flexible"),
            (make(1, 4, 4, vec![("d", 1, Array(vec![Uint(8), Uint(1), int(1, 0)]))]), "top-level struct"),
            (make(0, 4, 4, vec![("w", 0, int(4, 0)), ("d", 2, Array(vec![Uint(8), Uint(1), int(1, 0)]))]), "overlaps"),
            (make(0, 4, 4, vec![("d", 0, Array(vec![Uint(8), Uint(1), int(2, 0)]))]), "stride"),
            (make(0, 4, 4, vec![("a", 0, Array(vec![Uint(6), Array(vec![Uint(2), Uint(2), Uint(1), int(1, 0)])]))]), "unknown representation"),
            (make(2, 4, 4, vec![]), "record expected"),
        ] {
            assert!(check(top).err().expect(message).contains(message), "{message}");
        }
        // The same two members are a valid union.
        check(make(1, 8, 4, vec![("tag", 0, int(4, 0)), ("len", 2, int(4, 0))])).unwrap();
    }
}
