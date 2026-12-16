//! Serializes the checksum bindings and checks linked artifacts against the decoded bytes.
//! Test with `rustc --edition=2021 --test binding-description.rs -o check-binding`.
//! `binding-description native [swapped]` prints a C caller that declares the
//! export from the description alone. `binding-description wasm FILE [wide]`
//! compares the description with the text `wasm-objdump -x` printed into FILE.
// shortcut: a callback takes fixed scalar parameters, and its context and call
// times stay in the usage contract; add fields when a binding must carry them.

include!("cbor-items.rs");

struct Binding {
    export: bool,
    target: String,
    name: String,
    module: Option<String>, // the import module of a Wasm import
    version: Option<String>, // the symbol version an ELF import requires
    parameters: Vec<Item>,
    result: Item,
    memories: Vec<Option<String>>, // per grant: a named linear memory, or the pointer argument
}

fn scalar(rep: &Item, wasm: bool) -> Checked<String> {
    enum Step<'a> {
        Type(&'a Item),
        Pointer(bool),
        Callback(usize),
    }
    use Step::*;
    let mut pending = vec![Type(rep)];
    let mut types: Vec<String> = Vec::new();
    while let Some(step) = pending.pop() {
        let ty = match step {
            Pointer(constant) => {
                let pointee = types.pop().unwrap();
                format!("{}{pointee} *", if constant { "const " } else { "" })
            }
            Callback(start) => {
                let gives = types.pop().unwrap();
                let takes = types.split_off(start);
                if wasm { "i32".to_string() } else {
                    format!("{gives} (*)({})", if takes.is_empty() { "void".into() } else { takes.join(", ") })
                }
            }
            Type(rep) => match list(rep)? {
                [Uint(0), Uint(bytes @ (4 | 8)), Uint(0 | 1)] if wasm => format!("i{}", bytes * 8),
                [Uint(0), Uint(bytes @ (1 | 2 | 4 | 8)), Uint(signed @ (0 | 1))] if !wasm => {
                    format!("{}int{}_t", if *signed == 1 { "" } else { "u" }, bytes * 8)
                }
                [Uint(4), Uint(8), Uint(constant @ (0 | 1)), pointee] if !wasm => {
                    pending.extend([Pointer(*constant == 1), Type(pointee)]);
                    continue;
                }
                // A binary128 parameter is two 64-bit halves, low half first.
                [Uint(5), Uint(16)] if wasm => "i64, i64".to_string(),
                [Uint(10), Uint(16)] if !wasm => "long double".to_string(),
                [Uint(5), Uint(bytes @ (4 | 8))] if wasm => format!("f{}", bytes * 8),
                [Uint(5), Uint(bytes @ (4 | 8))] => (if *bytes == 4 { "float" } else { "double" }).to_string(),
                // shortcut: a record by value holds integer and floating-point members and is
                // named after them; add nested records and the Wasm lowering with their rules.
                [Uint(3), record] if !wasm => format!("struct {}", by_value(record)?.0),
                [Uint(3), _] if wasm => single(rep)?.map_or("i32".to_string(), |scalar| scalar.0),
                [Uint(9)] => return Err("an ellipsis belongs in the outer parameter list".into()),
                // A callback is a code address on the native target and a table index in Wasm.
                [Uint(7), Uint(bytes @ (4 | 8)), takes, gives] if (*bytes == 4) == wasm => {
                    // Visit parameters and the result even when the callback lowers to a table index.
                    pending.extend([Callback(types.len()), Type(gives)]);
                    pending.extend(list(takes)?.iter().rev().map(Type));
                    continue;
                }
                _ => return Err("representation outside the target's calling convention".into()),
            },
        };
        types.push(ty);
    }
    Ok(types.pop().unwrap())
}

/// The Wasm value type and size of a record that holds one scalar and nothing else.
/// Such a record is passed as that scalar. Every other record is passed by address.
fn single(mut rep: &Item) -> Checked<Option<(String, u64)>> {
    let mut sizes = Vec::new();
    loop {
        let scalar = match list(rep)? {
            [Uint(0), Uint(bytes @ (4 | 8)), _] => (format!("i{}", bytes * 8), *bytes),
            [Uint(5), Uint(bytes @ (4 | 8))] => (format!("f{}", bytes * 8), *bytes),
            [Uint(2), Uint(1), _, element] => {
                rep = element;
                continue;
            }
            [Uint(3), record] => {
                let [Uint(0 | 1), Uint(size), _, members] = list(record)? else { return Err("record expected".into()) };
                let [member] = list(members)? else { return Ok(None) };
                let [Text(_), Uint(0), inner] = list(member)? else { return Ok(None) };
                sizes.push(*size);
                rep = inner;
                continue;
            }
            // shortcut: narrow integers and bit-fields are refused; add them with a fixture.
            [Uint(0 | 1), ..] => return Err("this member is not lowered here".into()),
            _ => return Ok(None),
        };
        // An over-aligned member leaves padding in at least one enclosing record.
        return Ok(sizes.iter().all(|size| *size == scalar.1).then_some(scalar));
    }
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
    // shortcut: ELF targets are told by their system name; add a target table with more targets.
    let elf = !wasm && (target.contains("linux") || target.contains("freebsd"));
    let version = match list(version)? {
        [] => None,
        [Text(version)] if elf && !version.is_empty() => Some(version.clone()),
        [Text(_)] => return Err("only an ELF target binds a symbol version".into()),
        _ => return Err("version expected".into()),
    };
    let parameters = list(parameters)?.to_vec();
    // After the ellipsis every argument has the type the default promotions give it.
    let ellipsis = parameters.iter().position(|p| *p == Array(vec![Uint(9)]));
    for (i, rep) in parameters.iter().enumerate() {
        match ellipsis {
            Some(0) => return Err("a fixed parameter precedes the variable arguments".into()),
            Some(e) if i == e => continue,
            Some(e) if i > e && !matches!(list(rep)?, [Uint(0), Uint(4 | 8), _] | [Uint(5), Uint(8)] | [Uint(4), ..]) => {
                return Err("a variable argument has a promoted type".into());
            }
            _ => {}
        }
        scalar(rep, wasm)?;
    }
    scalar(result, wasm)?;
    let mut memories = Vec::new();
    for grant in list(grants)? {
        // memory, start parameter, length parameter, bytes per unit, access, lifetime, empty-range rule
        let [memory, Uint(start), Uint(length), Uint(1..), Uint(0 | 1), Uint(0 | 1), Uint(0 | 1)] = list(grant)? else {
            return Err("grant expected".into());
        };
        let parameter = |i: &u64| usize::try_from(*i).ok().and_then(|i| parameters.get(i))
            .ok_or("a grant names a missing parameter");
        let start = list(parameter(start)?)?;
        if !matches!(list(parameter(length)?)?, [Uint(0), ..]) {
            return Err("a grant length is not an integer".into());
        }
        memories.push(match (list(memory)?, start) {
            ([Uint(0)], [Uint(4), ..]) => None,
            ([Uint(1), Text(memory)], [Uint(0), ..]) if wasm => Some(memory.clone()),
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
    Ok(Binding { export: *direction == 0, target: target.clone(), name: name.clone(), module, version, parameters, result: result.clone(), memories })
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
    let parameter = |p: &Item| match list(p)? {
        [Uint(9)] => Ok("...".to_string()),
        _ => scalar(p, false),
    };
    let types = b.parameters.iter().map(parameter).collect::<Checked<Vec<_>>>()?;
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
            ([Uint(9)], _) => continue,
            // The callback adds one to its first argument.
            ([Uint(7), _, takes, gives], _) => {
                let takes = list(takes)?.iter().map(|p| scalar(p, false)).collect::<Checked<Vec<_>>>()?;
                let named: Vec<String> = takes.iter().enumerate().map(|(i, t)| format!("{t} a{i}")).collect();
                let (n, gives) = (arguments.len(), scalar(gives, false)?);
                let (named, value) = if named.is_empty() { ("void".to_string(), "1") } else { (named.join(", "), "a0 + 1") };
                declarations += &format!("static {gives} cb{n}({named}) {{ return ({gives})({value}); }}\n");
                format!("cb{n}")
            }
            (_, "long double") => "1.5L".into(),
            (_, "double") => "1.5".into(),
            (_, "float") => "2.0f".into(),
            (_, t) if t.ends_with('*') => "data".into(),
            // The cast matters after an ellipsis, where no prototype converts the value.
            (_, t) => format!("({t})sizeof data"),
        });
    }
    // An ELF assembler binds the reference to one version of the symbol.
    let symver = b.version.as_ref().map_or(String::new(), |v| format!("__asm__(\".symver {0},{0}@{v}\");\n", b.name));
    // The prototype ends at the ellipsis.
    let prototype = &types[..types.iter().position(|t| t == "...").map_or(types.len(), |e| e + 1)];
    let call = format!("{}({})", b.name, arguments.join(", "));
    // A record result is compared member by member with the comma-separated values.
    let test = match list(&b.result)? {
        [Uint(3), record] => {
            let (name, declaration, _) = by_value(record)?;
            if !declarations.contains(&declaration) {
                declarations += &declaration;
            }
            let same: Vec<String> = expected.split(',').enumerate().map(|(i, v)| format!("r.m{i} == {v}")).collect();
            format!("struct {name} r = {call}; return !({});", same.join(" && "))
        }
        _ => format!("return {call} != {expected};"),
    };
    Ok(format!(
        "#include <stddef.h>\n#include <stdint.h>\n{declarations}{symver}extern {} {}({});\nstatic const uint8_t data[] = {{17, 42, 255}};\n\
         int main(void) {{ (void)data; {test} }}",
        scalar(&b.result, false)?, b.name, prototype.join(", ")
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
    // The variable arguments travel in a buffer, and the callee receives its address.
    let fixed = b.parameters.iter().take_while(|p| **p != Array(vec![Uint(9)]));
    let mut parameters = fixed.map(|p| scalar(p, true)).collect::<Checked<Vec<_>>>()?;
    if parameters.len() < b.parameters.len() {
        parameters.push("i32".to_string());
    }
    // A record result that is no lone scalar, or a binary128 result, returns through a leading address parameter.
    let wanted = if matches!(list(&b.result)?, [Uint(3), ..] | [Uint(5), Uint(16)]) && single(&b.result)?.is_none() {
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
    let pair = |bytes: u64| {
        let part = || Array(vec![Uint(5), Uint(bytes)]);
        vec![member("re", 0, part()), member("im", bytes, part())]
    };
    let (mut members, mut size, mut align, result) = match name {
        "area" => (vec![member("width", 0, int(4)), member("height", 4, int(4)), member("scale", 8, float.clone())], 16, 8, float),
        // A complex number crosses as the record of its real and imaginary parts.
        "sum2" | "pair2" => (pair(8), 16, 8, float),
        "sumf" | "pairf" => (pair(4), 8, 4, Array(vec![Uint(5), Uint(4)])),
        "widen" => (vec![], 0, 1, float),
        _ => (vec![member("a", 0, int(8)), member("b", 8, int(8)), member("c", 16, int(8))], 24, 8, int(8)),
    };
    if variant == "doubled" {
        (members, size, align) = (pair(8), 16, 8);
    }
    if variant == "retyped" {
        // The record keeps its offsets and its register classes. Only the bits of `height` change.
        members[1] = member("height", 4, Array(vec![Uint(5), Uint(4)]));
    }
    let record = Array(vec![Uint(3), Array(vec![Uint(0), Uint(size), Uint(align), Array(members)])]);
    // The x87 `long double` is a scalar parameter of its own form.
    let x87 = || Array(vec![Uint(10), Uint(16)]);
    // `pair2` and `pairf` return the complex number, and `grow` returns the `long double`.
    let (record, result) = match name {
        "widen" => (x87(), result),
        "grow" => (x87(), x87()),
        "pair2" | "pairf" => (result, record),
        _ => (record, result),
    };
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
        "cd" => (Array(vec![Uint(3), Array(vec![Uint(0), Uint(16), Uint(8), Array(vec![
            Array(vec![text("re"), Uint(0), float(8)]), Array(vec![text("im"), Uint(8), float(8)]),
        ])])]), float(8)),
        "ld" => (float(16), float(16)),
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

/// `tally` takes variable arguments and `apply` takes a callback. `fixed` drops the
/// ellipsis, and `double` gives the callback a floating-point parameter.
fn extra(name: &str, wasm: bool, variant: &str) -> Vec<u8> {
    let text = |s: &str| Text(s.into());
    let signed = Array(vec![Uint(0), Uint(4), Uint(1)]);
    let float = |bytes| Array(vec![Uint(5), Uint(bytes)]);
    let (mut parameters, result) = if name == "tally" {
        (vec![float(4), signed.clone(), Array(vec![Uint(9)]), signed.clone(), float(8)], signed)
    } else {
        let argument = if variant == "double" { float(8) } else { int(4) };
        (vec![Array(vec![Uint(7), Uint(if wasm { 4 } else { 8 }), Array(vec![argument]), int(4)]), int(4)], int(4))
    };
    if variant == "fixed" {
        parameters.remove(2);
    }
    let export = name == "apply" && wasm;
    let (target, convention) = if wasm { ("wasm32-unknown-unknown", "wasm") } else { ("x86_64-unknown-linux-gnu", "sysv") };
    let module = if wasm && !export { vec![text("env")] } else { vec![] };
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(!export as u64), text("foreignExtra"), text(target), text(convention), text(name),
        Array(module), Array(vec![]), Array(parameters), result, Array(vec![]), text("extraEffect"),
    ]);
    let mut bytes = Vec::new();
    encode(&binding, &mut bytes);
    bytes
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
    let version = if variant.starts_with('V') { vec![text(variant)] } else { vec![] };
    let binding = Array(vec![
        text("sigmal-binding"), Uint(1), Uint(1), text("foreignScale"), text(target), text(convention), text("scale"),
        Array(module), Array(version), Array(vec![float(8), float(4)]), float(if variant == "single" { 4 } else { 8 }),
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
        "native-scale-version" => println!("{}", c_caller(&read(&scale(false, variant(2))).unwrap(), variant(3)).unwrap()),
        "native-area" => println!("{}", c_caller(&read(&by_value_import("area", variant(2))).unwrap(), "13.5").unwrap()),
        "native-total" => println!("{}", c_caller(&read(&by_value_import("total", "")).unwrap(), "9").unwrap()),
        "native-by-value" => println!("{}", c_caller(&read(&by_value_import(variant(2), variant(4))).unwrap(), variant(3)).unwrap()),
        "native-tally" => println!("{}", c_caller(&read(&extra("tally", false, "")).unwrap(), "2333").unwrap()),
        "native-apply" => println!("{}", c_caller(&read(&extra("apply", false, variant(2))).unwrap(), "8").unwrap()),
        "wasm-extra" => {
            let binding = read(&extra(variant(3), true, variant(4))).unwrap();
            if let Err(message) = check_wasm(&binding, &std::fs::read_to_string(variant(2)).unwrap()) {
                eprintln!("{message}");
                std::process::exit(1);
            }
        }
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

#[cfg(any(test, binding_positions_wasm))]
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
    fn a_symbol_version_needs_an_elf_target() {
        let caller = c_caller(&read(&scale(false, "V1")).unwrap(), "3.0").unwrap();
        assert!(caller.contains("__asm__(\".symver scale,scale@V1\");\nextern double scale(double, float);"), "{caller}");
        assert!(read(&scale(true, "V1")).err().unwrap().contains("only an ELF target"));
        // An empty module list and version list are the bytes 80 80. An empty version is 81 60.
        let package = scale(false, "");
        let at = package.windows(2).position(|w| w == [0x80, 0x80]).unwrap();
        assert!(read(&[&package[..=at], &[0x81, 0x60][..], &package[at + 2..]].concat()).is_err());
    }

    #[test]
    fn variable_arguments_and_callbacks() {
        let caller = c_caller(&read(&extra("tally", false, "")).unwrap(), "2333").unwrap();
        assert!(caller.contains("extern int32_t tally(float, int32_t, ...);"), "{caller}");
        let caller = c_caller(&read(&extra("apply", false, "")).unwrap(), "8").unwrap();
        assert!(caller.contains("extern uint32_t apply(uint32_t (*)(uint32_t), uint32_t);"), "{caller}");
        let (ellipsis, float) = (Array(vec![Uint(9)]), |bytes| Array(vec![Uint(5), Uint(bytes)]));
        for (from, to, message) in [
            (float(8), float(4), "promoted type"),
            (float(8), ellipsis.clone(), "promoted type"),
            (float(4), ellipsis, "fixed parameter precedes"),
        ] {
            let (mut a, mut b, package) = (Vec::new(), Vec::new(), extra("tally", false, ""));
            encode(&from, &mut a);
            encode(&to, &mut b);
            let at = package.windows(a.len()).position(|w| w == a).unwrap();
            let error = read(&[&package[..at], &b[..], &package[at + a.len()..]].concat()).err().expect(message);
            assert!(error.contains(message), "{message}: {error}");
        }
        // A native code address has eight bytes, and a Wasm table index four.
        assert!(read(&extra("apply", true, "")).is_ok());
        let narrow = extra("apply", true, "");
        let mut wide = narrow.clone();
        let at = wide.windows(2).position(|w| w == [7, 4]).unwrap();
        wide[at + 1] = 8;
        assert!(read(&wide).err().unwrap().contains("calling convention"));
    }

    #[cfg_attr(test, test)]
    #[cfg_attr(binding_positions_wasm, no_mangle)]
    fn grant_positions() {
        let grant = |i, j| Array(vec![Array(vec![Uint(1), Text("memory".into())]),
            Uint(i), Uint(j), Uint(1), Uint(0), Uint(0), Uint(1)]);
        let good = grant(0, 1);
        patched(true, &good, &good).unwrap();
        for bad in [grant(1 << 32, 1), grant(0, (1 << 32) + 1)] {
            let error = patched(true, &good, &bad).err().unwrap();
            assert_eq!(error, "a grant names a missing parameter");
        }
        let pair = |a, b| Array(vec![a, b]);
        let args = pair(int(4), int(4));
        let float = Array(vec![Uint(5), Uint(4)]);
        let start = patched(true, &args, &pair(float.clone(), int(4)));
        assert!(start.err().unwrap().contains("does not match"));
        let length = patched(true, &args, &pair(int(4), float));
        assert!(length.err().unwrap().contains("not an integer"));
    }

    #[test]
    fn ellipsis_is_not_a_type() {
        let dots = || Array(vec![Uint(9)]);
        for result in [
            dots(),
            Array(vec![Uint(4), Uint(8), Uint(0), dots()]),
            Array(vec![Uint(7), Uint(8), Array(vec![int(4)]), dots()]),
            Array(vec![Uint(7), Uint(8), Array(vec![int(4), dots()]), int(4)]),
        ] {
            assert!(patched(false, &int(4), &result).err().unwrap().contains("ellipsis"));
        }
    }

    #[test]
    fn nested_representations() {
        // Each callback adds one array for its type and one for its parameter list.
        let mut ty = int(4);
        for _ in 0..(DEPTH_LIMIT - 2) / 2 {
            ty = Array(vec![Uint(7), Uint(8), Array(vec![ty]), int(4)]);
        }
        let b = patched(false, &int(4), &ty).unwrap();
        assert_eq!(scalar(&b.result, false).unwrap().matches("(*)").count(), (DEPTH_LIMIT - 2) / 2);

        let mut pointer = int(4);
        let mut callback = int(4);
        for _ in 0..DEPTH_LIMIT - 2 {
            pointer = Array(vec![Uint(4), Uint(8), Uint(0), pointer]);
            callback = Array(vec![Uint(7), Uint(4), Array(vec![]), callback]);
        }
        assert_eq!(scalar(&pointer, false).unwrap().matches('*').count(), DEPTH_LIMIT - 2);
        assert_eq!(scalar(&callback, true).unwrap(), "i32");

        let mut rep = int(8);
        for _ in 0..DEPTH_LIMIT - 1 {
            rep = Array(vec![Uint(2), Uint(1), Uint(8), rep]);
        }
        assert_eq!(single(&rep).unwrap(), Some(("i64".into(), 8)));
    }

    #[test]
    fn padding_does_not_hide_an_unsupported_member() {
        let wrap = |size, ty| {
            let field = Array(vec![Text("x".into()), Uint(0), ty]);
            Array(vec![Uint(3), Array(vec![Uint(0), Uint(size), Uint(4), Array(vec![field])])])
        };
        let mut rep = int(2);
        for _ in 0..(DEPTH_LIMIT - 5) / 4 {
            rep = wrap(4, rep);
        }
        assert_eq!(single(&wrap(8, rep)).unwrap_err(), "this member is not lowered here");
        assert_eq!(single(&wrap(8, wrap(4, int(4)))).unwrap(), None);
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
