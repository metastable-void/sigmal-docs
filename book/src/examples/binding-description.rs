//! Serializes the checksum bindings and checks linked artifacts against the decoded bytes.
//! Test with `rustc --edition=2021 --test binding-description.rs -o check-binding`.
//! `binding-description native [swapped]` prints a C caller that declares the
//! export from the description alone. `binding-description wasm FILE [wide]`
//! compares the description with the text `wasm-objdump -x` printed into FILE.
// shortcut: integer and data-pointer parameters with one grant per pointer;
// add records by value and callbacks when a binding fixture needs them.

include!("cbor-items.rs");

struct Binding {
    export: bool,
    target: String,
    name: String,
    module: Option<String>, // the import module of a Wasm import
    parameters: Vec<Item>,
    result: Item,
    memories: Vec<Option<String>>, // per grant: a named linear memory, or the pointer argument
}

fn scalar(rep: &Item, wasm: bool) -> Checked<String> {
    Ok(match list(rep)? {
        [Uint(0), Uint(bytes @ (4 | 8)), Uint(0 | 1)] if wasm => format!("i{}", bytes * 8),
        [Uint(0), Uint(bytes @ (1 | 2 | 4 | 8)), Uint(signed @ (0 | 1))] if !wasm => {
            format!("{}int{}_t", if *signed == 1 { "" } else { "u" }, bytes * 8)
        }
        [Uint(4), Uint(8), Uint(constant @ (0 | 1)), pointee] if !wasm => {
            format!("{}{} *", if *constant == 1 { "const " } else { "" }, scalar(pointee, false)?)
        }
        [Uint(5), Uint(bytes @ (4 | 8))] if wasm => format!("f{}", bytes * 8),
        [Uint(5), Uint(bytes @ (4 | 8))] => (if *bytes == 4 { "float" } else { "double" }).to_string(),
        // shortcut: a record by value holds integer and floating-point members and is
        // named after them; add nested records and the Wasm lowering with their rules.
        [Uint(3), record] if !wasm => format!("struct {}", by_value(record)?.0),
        [Uint(3), _] if wasm => single(rep)?.map_or("i32".to_string(), |scalar| scalar.0),
        _ => return Err("representation outside the target's calling convention".into()),
    })
}

/// The Wasm value type and size of a record that holds one scalar and nothing else.
/// Such a record is passed as that scalar. Every other record is passed by address.
fn single(rep: &Item) -> Checked<Option<(String, u64)>> {
    Ok(match list(rep)? {
        [Uint(0), Uint(bytes @ (4 | 8)), _] => Some((format!("i{}", bytes * 8), *bytes)),
        [Uint(5), Uint(bytes @ (4 | 8))] => Some((format!("f{}", bytes * 8), *bytes)),
        [Uint(2), Uint(1), _, element] => single(element)?,
        [Uint(3), record] => {
            let [Uint(0 | 1), Uint(size), _, members] = list(record)? else { return Err("record expected".into()) };
            match list(members)? {
                [member] => match list(member)? {
                    // An over-aligned member leaves padding, so the record is larger than its scalar.
                    [Text(_), Uint(0), rep] => single(rep)?.filter(|scalar| scalar.1 == *size),
                    _ => None,
                },
                _ => None,
            }
        }
        // shortcut: narrow integers and bit-fields are refused; add them with a fixture.
        [Uint(0 | 1), ..] => return Err("this member is not lowered here".into()),
        _ => None,
    })
}

/// The C name, declaration with layout assertions, and a sample value of a record passed by value.
fn by_value(record: &Item) -> Checked<(String, String, String)> {
    let [Uint(0), Uint(size), Uint(align), members] = list(record)? else {
        return Err("a struct is expected by value".into());
    };
    let (mut name, mut fields, mut asserts, mut values) = (String::from("R"), String::new(), String::new(), Vec::new());
    for (i, member) in list(members)?.iter().enumerate() {
        let [Text(_), Uint(offset), rep @ Array(form)] = list(member)? else { return Err("member expected".into()) };
        if !matches!(form[..], [Uint(0 | 5), ..]) {
            return Err("a record by value holds integers and floating-point numbers here".into());
        }
        let ty = scalar(rep, false)?;
        name += &format!("_{}", ty.trim_end_matches("_t"));
        fields += &format!(" {ty} m{i};");
        asserts += &format!(" && offsetof(struct NAME, m{i}) == {offset}");
        values.push(match ty.as_str() { "double" => "1.5", "float" => "2.0f", _ => "3" });
    }
    let declaration = format!(
        "struct NAME {{{fields} }};\n_Static_assert(sizeof(struct NAME) == {size} && _Alignof(struct NAME) == {align}{asserts}, \"NAME\");\n"
    );
    Ok((name.clone(), declaration.replace("NAME", &name), format!("(struct {name}){{{}}}", values.join(", "))))
}

fn read(bytes: &[u8]) -> Checked<Binding> {
    let package = decode(bytes)?;
    let [Text(magic), Uint(1), Uint(direction @ (0 | 1)), Text(endpoint), Text(target), Text(convention), Text(name), import_module, version, parameters, result, grants, Text(handler)] =
        list(&package)?
    else {
        return Err("binding header expected".into());
    };
    if magic != "sigmal-binding" || endpoint.is_empty() || name.is_empty() || handler.is_empty() {
        return Err("binding header expected".into());
    }
    let wasm = convention == "wasm";
    if !matches!((list(import_module)?, wasm, direction), ([], _, _) | ([Text(_)], true, 1)) {
        return Err("only a Wasm import names an import module".into());
    }
    if !matches!(list(version)?, [] | [Text(_)]) {
        return Err("version expected".into());
    }
    let parameters = list(parameters)?.to_vec();
    for rep in parameters.iter().chain([result]) {
        scalar(rep, wasm)?;
    }
    let mut memories = Vec::new();
    for grant in list(grants)? {
        // memory, start parameter, length parameter, bytes per unit, access, lifetime, empty-range rule
        let [memory, Uint(start), Uint(length), Uint(1..), Uint(0 | 1), Uint(0 | 1), Uint(0 | 1)] = list(grant)? else {
            return Err("grant expected".into());
        };
        let parameter = |i: &u64| parameters.get(*i as usize).ok_or("a grant names a missing parameter");
        let is_pointer = matches!(list(parameter(start)?)?, [Uint(4), ..]);
        if matches!(list(parameter(length)?)?, [Uint(4), ..]) {
            return Err("a grant length is not an integer".into());
        }
        memories.push(match (list(memory)?, is_pointer) {
            ([Uint(0)], true) => None,
            ([Uint(1), Text(memory)], false) if wasm => Some(memory.clone()),
            _ => return Err("a grant's memory does not match its start parameter".into()),
        });
    }
    // Every pointer needs a grant that says what the callee may access through it.
    for (i, rep) in parameters.iter().enumerate() {
        let granted = list(grants)?.iter().any(|g| list(g).is_ok_and(|g| g[1] == Uint(i as u64)));
        if matches!(list(rep)?, [Uint(4), ..]) && !granted {
            return Err("a pointer parameter has no grant".into());
        }
    }
    let module = match list(import_module)? {
        [Text(module)] => Some(module.clone()),
        _ => None,
    };
    Ok(Binding { export: *direction == 0, target: target.clone(), name: name.clone(), module, parameters, result: result.clone(), memories })
}

fn int(bytes: u64) -> Item {
    Array(vec![Uint(0), Uint(bytes), Uint(0)])
}

/// The checksum export of the binding chapter. `variant` selects a control.
fn checksum(wasm: bool, variant: &str) -> Vec<u8> {
    let text = |s: &str| Text(s.into());
    let pointer = Array(vec![Uint(4), Uint(8), Uint(1), int(1)]);
    let (target, convention, mut parameters, memory) = if wasm {
        ("wasm32-unknown-unknown", "wasm", vec![int(4), int(4)], Array(vec![Uint(1), text("memory")]))
    } else {
        ("x86_64-unknown-linux-gnu", "sysv", vec![pointer, int(8)], Array(vec![Uint(0)]))
    };
    let (start, length) = if variant == "swapped" { (1, 0) } else { (0, 1) };
    if variant == "swapped" {
        parameters.reverse();
    }
    let result = int(if variant == "wide" { 8 } else { 4 });
    // Read `length` bytes from `start` until return. An empty range is permitted.
    let grant = Array(vec![memory, Uint(start), Uint(length), Uint(1), Uint(0), Uint(0), Uint(1)]);
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(0), text("sum"), text(target), text(convention), text("checksum"),
        Array(vec![]), Array(vec![]), Array(parameters), result, Array(vec![grant]), text("readBytes"),
    ]);
    let mut bytes = Vec::new();
    encode(&binding, &mut bytes);
    bytes
}

/// A C caller for the export. The prototype comes from the description.
fn c_caller(b: &Binding, expected: &str) -> Checked<String> {
    let types = b.parameters.iter().map(|p| scalar(p, false)).collect::<Checked<Vec<_>>>()?;
    let (mut declarations, mut arguments) = (String::new(), Vec::new());
    for (parameter, ty) in b.parameters.iter().zip(&types) {
        arguments.push(match (list(parameter)?, ty.as_str()) {
            ([Uint(3), record], _) => {
                let (_, declaration, value) = by_value(record)?;
                if !declarations.contains(&declaration) {
                    declarations += &declaration;
                }
                value
            }
            (_, "double") => "1.5".into(),
            (_, "float") => "2.0f".into(),
            (_, t) if t.ends_with('*') => "data".into(),
            _ => "sizeof data".into(),
        });
    }
    Ok(format!(
        "#include <stddef.h>\n#include <stdint.h>\n{declarations}extern {} {}({});\nstatic const uint8_t data[] = {{17, 42, 255}};\n\
         int main(void) {{ (void)data; return {}({}) != {expected}; }}",
        scalar(&b.result, false)?, b.name, types.join(", "), b.name, arguments.join(", ")
    ))
}

/// Finds the export, its function, and that function's type in `wasm-objdump -x` text.
fn check_wasm(b: &Binding, dump: &str) -> Checked<()> {
    let after = |line: &str, key: &str| line.split_once(key).map(|(_, rest)| rest.to_string());
    let find = |prefix: String| dump.lines().map(str::trim).find(|l| l.starts_with(&prefix)).map(str::to_string);
    // An import line ends with its module and field. An export line ends with its quoted name.
    let suffix = match &b.module {
        Some(module) => format!("<- {module}.{}", b.name),
        None => format!("-> \"{}\"", b.name),
    };
    let export = dump.lines().find(|l| l.contains("- func[") && l.ends_with(&suffix));
    let function = export.and_then(|l| after(l, "func[")).and_then(|r| r.split(']').next().map(str::to_string));
    let function = function.ok_or(format!("no function named {} at this boundary", b.name))?;
    let signature = find(format!("- func[{function}] sig=")).and_then(|l| after(&l, "sig="));
    let signature = signature.and_then(|r| r.split(' ').next().map(str::to_string)).ok_or("function without a type")?;
    let found = find(format!("- type[{signature}] ")).and_then(|l| after(&l, "] ")).ok_or("missing type")?;
    let parameters = b.parameters.iter().map(|p| scalar(p, true)).collect::<Checked<Vec<_>>>()?;
    // A record result that is no lone scalar returns through a leading address parameter.
    let wanted = if matches!(list(&b.result)?, [Uint(3), ..]) && single(&b.result)?.is_none() {
        format!("({}) -> nil", [vec!["i32".to_string()], parameters].concat().join(", "))
    } else {
        format!("({}) -> {}", parameters.join(", "), scalar(&b.result, true)?)
    };
    if found != wanted {
        return Err(format!("{} has type {found}, and the binding says {wanted}", b.name));
    }
    for memory in b.memories.iter().flatten() {
        if !dump.lines().any(|l| l.contains("- memory[") && l.ends_with(&format!("-> \"{memory}\""))) {
            return Err(format!("no memory export named {memory}"));
        }
    }
    Ok(())
}

/// Imports that take a record by value: `area` in registers, `total` in memory.
/// `retyped` declares the second member as a `float` of the same size.
fn by_value_import(name: &str, variant: &str) -> Vec<u8> {
    let text = |s: &str| Text(s.into());
    let member = |key: &str, offset: u64, rep: Item| Array(vec![text(key), Uint(offset), rep]);
    let float = Array(vec![Uint(5), Uint(8)]);
    let (mut members, size, align, result) = if name == "area" {
        (vec![member("width", 0, int(4)), member("height", 4, int(4)), member("scale", 8, float.clone())], 16, 8, float)
    } else {
        (vec![member("a", 0, int(8)), member("b", 8, int(8)), member("c", 16, int(8))], 24, 8, int(8))
    };
    if variant == "retyped" {
        // The record keeps its offsets and its register classes. Only the bits of `height` change.
        members[1] = member("height", 4, Array(vec![Uint(5), Uint(4)]));
    }
    let record = Array(vec![Uint(3), Array(vec![Uint(0), Uint(size), Uint(align), Array(members)])]);
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(1), text("foreignRecord"), text("x86_64-unknown-linux-gnu"), text("sysv"), text(name),
        Array(vec![]), Array(vec![]), Array(vec![record]), result, Array(vec![]), text("recordEffect"),
    ]);
    let mut bytes = Vec::new();
    encode(&binding, &mut bytes);
    bytes
}

/// Wasm exports that take or return a record. `unpadded` describes the over-aligned
/// record of `al` without its padding.
fn wasm_record(name: &str, variant: &str) -> Checked<Vec<u8>> {
    let text = |s: &str| Text(s.into());
    let float = |bytes| Array(vec![Uint(5), Uint(bytes)]);
    let record = |size: u64, align: u64, members: Vec<Item>| {
        let members = members.into_iter().enumerate().map(|(i, rep)| {
            let offset = if i == 2 { 8 } else { 4 * i as u64 };
            Array(vec![text(&format!("m{i}")), Uint(offset), rep])
        });
        Array(vec![Uint(3), Array(vec![Uint(0), Uint(size), Uint(align), Array(members.collect())])])
    };
    let one = record(8, 8, vec![float(8)]);
    let size = record(16, 8, vec![int(4), int(4), float(8)]);
    let (parameter, result) = match name {
        "one" => (one, float(8)),
        "nest" => (record(8, 8, vec![one]), float(8)),
        "arr1" => (record(4, 4, vec![Array(vec![Uint(2), Uint(1), Uint(4), float(4)])]), float(4)),
        "two" => (record(8, 4, vec![int(4), int(4)]), int(4)),
        "size" => (size, float(8)),
        "al" => (record(if variant == "unpadded" { 8 } else { 16 }, 16, vec![float(8)]), float(8)),
        "rone" => (float(8), one),
        "rsize" => (int(4), size),
        _ => return Err("unknown record export".into()),
    };
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(0), text("recordExport"), text("wasm32-unknown-unknown"), text("wasm"), text(name),
        Array(vec![]), Array(vec![]), Array(vec![parameter]), result, Array(vec![]), text("recordHandler"),
    ]);
    let mut bytes = Vec::new();
    encode(&binding, &mut bytes);
    Ok(bytes)
}

/// An import of `double scale(double, float)`. `single` claims a `float` result.
fn scale(wasm: bool, variant: &str) -> Vec<u8> {
    let text = |s: &str| Text(s.into());
    let float = |bytes| Array(vec![Uint(5), Uint(bytes)]);
    let (target, convention, module) = if wasm {
        ("wasm32-unknown-unknown", "wasm", vec![text("env")])
    } else {
        ("x86_64-unknown-linux-gnu", "sysv", vec![])
    };
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(1), text("foreignScale"), text(target), text(convention), text("scale"),
        Array(module), Array(vec![]), Array(vec![float(8), float(4)]), float(if variant == "single" { 4 } else { 8 }),
        Array(vec![]), text("scaleEffect"),
    ]);
    let mut bytes = Vec::new();
    encode(&binding, &mut bytes);
    bytes
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let variant = |i: usize| args.get(i).map_or("", |a| a.as_str());
    match variant(1) {
        "native-scale" => println!("{}", c_caller(&read(&scale(false, variant(2))).unwrap(), "3.0").unwrap()),
        "native-area" => println!("{}", c_caller(&read(&by_value_import("area", variant(2))).unwrap(), "13.5").unwrap()),
        "native-total" => println!("{}", c_caller(&read(&by_value_import("total", "")).unwrap(), "9").unwrap()),
        "wasm-record" => {
            let binding = read(&wasm_record(variant(3), variant(4)).unwrap()).unwrap();
            if let Err(message) = check_wasm(&binding, &std::fs::read_to_string(variant(2)).unwrap()) {
                eprintln!("{message}");
                std::process::exit(1);
            }
        }
        "wasm-scale" => {
            let binding = read(&scale(true, variant(3))).unwrap();
            assert!(!binding.export);
            if let Err(message) = check_wasm(&binding, &std::fs::read_to_string(variant(2)).unwrap()) {
                eprintln!("{message}");
                std::process::exit(1);
            }
        }
        "native" => println!("{}", c_caller(&read(&checksum(false, variant(2))).unwrap(), "314").unwrap()),
        "wasm" => {
            let binding = read(&checksum(true, variant(3))).unwrap();
            assert!(binding.export && binding.target.starts_with("wasm32"));
            if let Err(message) = check_wasm(&binding, &std::fs::read_to_string(variant(2)).unwrap()) {
                eprintln!("{message}");
                std::process::exit(1);
            }
        }
        _ => panic!("usage: binding-description native [swapped] | wasm FILE [wide]"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_checksum_bindings() {
        for wasm in [false, true] {
            let bytes = checksum(wasm, "");
            let mut again = Vec::new();
            encode(&decode(&bytes).unwrap(), &mut again);
            assert_eq!(again, bytes);
            assert_eq!(read(&bytes).unwrap().memories.len(), 1);
        }
        assert_eq!(checksum(false, "").len(), 101);
        let caller = c_caller(&read(&checksum(false, "")).unwrap(), "314").unwrap();
        assert!(caller.contains("extern uint32_t checksum(const uint8_t *, uint64_t);"), "{caller}");
        let dump = " - type[0] (i32, i32) -> i32\n - func[0] sig=0 <checksum>\n - memory[0] -> \"memory\"\n - func[0] <checksum> -> \"checksum\"\n";
        check_wasm(&read(&checksum(true, "")).unwrap(), dump).unwrap();
        assert!(check_wasm(&read(&checksum(true, "wide")).unwrap(), dump).unwrap_err().contains("-> i64"));
        let renamed = dump.replace("\"memory\"", "\"mem\"");
        assert!(check_wasm(&read(&checksum(true, "")).unwrap(), &renamed).unwrap_err().contains("no memory export"));
    }

    /// Replaces one encoded item of the native binding and reads the result.
    fn patched(wasm: bool, from: &Item, to: &Item) -> Checked<Binding> {
        let (mut a, mut b, package) = (Vec::new(), Vec::new(), checksum(wasm, ""));
        encode(from, &mut a);
        encode(to, &mut b);
        let at = package.windows(a.len()).position(|w| w == a).unwrap();
        read(&[&package[..at], &b[..], &package[at + a.len()..]].concat())
    }

    #[test]
    fn malformed_bindings() {
        let grant = |memory: Item, start, length| Array(vec![memory, Uint(start), Uint(length), Uint(1), Uint(0), Uint(0), Uint(1)]);
        let (own, named) = (Array(vec![Uint(0)]), Array(vec![Uint(1), Text("memory".into())]));
        for (wasm, from, to, message) in [
            (false, grant(own.clone(), 0, 1), grant(own.clone(), 0, 2), "missing parameter"),
            (false, grant(own.clone(), 0, 1), grant(own.clone(), 1, 1), "does not match"),
            (false, grant(own.clone(), 0, 1), grant(own.clone(), 0, 0), "not an integer"),
            (false, grant(own.clone(), 0, 1), grant(named.clone(), 0, 1), "does not match"),
            (false, Array(vec![grant(own.clone(), 0, 1)]), Array(vec![]), "no grant"),
            (true, grant(named.clone(), 0, 1), grant(own.clone(), 0, 1), "does not match"),
            (true, int(4), int(2), "calling convention"),
            (false, Text("sum".into()), Text(String::new()), "header"),
            (false, Array(vec![]), Array(vec![Text("env".into())]), "import module"),
        ] {
            let error = patched(wasm, &from, &to).err().unwrap_or_else(|| panic!("{message} was accepted"));
            assert!(error.contains(message), "{message}: {error}");
        }
    }
}
