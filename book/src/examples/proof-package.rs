//! Reads and writes the portable proof package and checks its scopes.
//! Test with `rustc --edition=2021 --test proof-package.rs -o check-package`.
//! As a program it prints the closed identity package: hex by default, or the
//! term text of the Agda replay fixture with `--agda`.
// shortcut: `to_agda` prints only var, U, and app terms and assumes a family
// never refers to another family's constructors; extend it with the replay model.

#[derive(Clone, Debug, PartialEq)]
enum Item {
    Uint(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Item>),
}
use Item::{Array, Bytes, Text, Uint};

type Checked<T> = Result<T, String>;
const DEPTH_LIMIT: u32 = 4096;

fn encode(item: &Item, out: &mut Vec<u8>) {
    // Deterministic CBOR: the shortest head and a definite length.
    fn head(major: u8, n: u64, out: &mut Vec<u8>) {
        let bytes = n.to_be_bytes();
        let (info, tail): (u8, &[u8]) = match n {
            0..=23 => (n as u8, &[]),
            24..=0xff => (24, &bytes[7..]),
            0x100..=0xffff => (25, &bytes[6..]),
            0x1_0000..=0xffff_ffff => (26, &bytes[4..]),
            _ => (27, &bytes[..]),
        };
        out.push(major << 5 | info);
        out.extend_from_slice(tail);
    }
    match item {
        Uint(n) => head(0, *n, out),
        Bytes(b) => {
            head(2, b.len() as u64, out);
            out.extend_from_slice(b);
        }
        Text(t) => {
            head(3, t.len() as u64, out);
            out.extend_from_slice(t.as_bytes());
        }
        Array(items) => {
            head(4, items.len() as u64, out);
            items.iter().for_each(|i| encode(i, out));
        }
    }
}

fn decode(input: &[u8]) -> Checked<Item> {
    fn item(input: &mut &[u8], depth: u32) -> Checked<Item> {
        let mut take = |n: u64| -> Checked<&[u8]> {
            let n = usize::try_from(n).ok().filter(|n| *n <= input.len()).ok_or("truncated input")?;
            let (head, rest) = input.split_at(n);
            *input = rest;
            Ok(head)
        };
        let first = take(1)?[0];
        let n = match first & 31 {
            info @ 0..=23 => u64::from(info),
            info @ 24..=27 => {
                let width = 1usize << (info - 24);
                let mut bytes = [0u8; 8];
                bytes[8 - width..].copy_from_slice(take(width as u64)?);
                let n = u64::from_be_bytes(bytes);
                let least = [24, 0x100, 0x1_0000, 0x1_0000_0000][usize::from(info - 24)];
                if n < least {
                    return Err("an integer is not in its shortest form".into());
                }
                n
            }
            _ => return Err("indefinite or reserved length".into()),
        };
        Ok(match first >> 5 {
            0 => Uint(n),
            2 => Bytes(take(n)?.to_vec()),
            3 => Text(String::from_utf8(take(n)?.to_vec()).map_err(|_| "text is not UTF-8")?),
            4 if depth == DEPTH_LIMIT => return Err("nesting limit reached".into()),
            4 => Array((0..n).map(|_| item(input, depth + 1)).collect::<Checked<_>>()?),
            _ => return Err("unsupported major type".into()),
        })
    }
    let mut rest = input;
    let value = item(&mut rest, 0)?;
    if rest.is_empty() { Ok(value) } else { Err("trailing bytes".into()) }
}

/// What a term may refer to: families and definitions declared before it,
/// the constructor keys of those families, and its enclosing binders.
#[derive(Clone, Copy)]
struct Scope<'a> {
    families: &'a [Vec<Item>],
    visible: usize, // families that can be named; the last may lack constructors
    definitions: u64,
    locals: u64,
}

fn list(item: &Item) -> Checked<&[Item]> {
    match item {
        Array(items) => Ok(items),
        _ => Err("array expected".into()),
    }
}

fn key(item: &Item) -> Checked<&Item> {
    match list(item)? {
        [Uint(0), Text(_)] | [Uint(1), Uint(_)] | [Uint(2), Bytes(_)] | [Uint(3), Uint(_)] => Ok(item),
        _ => Err("malformed key".into()),
    }
}

fn keyed<'a>(entries: &'a Item) -> Checked<Vec<(&'a Item, &'a [Item])>> {
    let mut out: Vec<(&Item, &[Item])> = Vec::new();
    for entry in list(entries)? {
        let [k, rest @ ..] = list(entry)? else { return Err("keyed entry expected".into()) };
        if out.iter().any(|e| e.0 == k) {
            return Err("duplicate key".into());
        }
        out.push((key(k)?, rest));
    }
    Ok(out)
}

impl<'a> Scope<'a> {
    fn under(self, binders: u64) -> Self {
        Scope { locals: self.locals + binders, ..self }
    }

    fn family(self, n: &u64) -> Checked<usize> {
        usize::try_from(*n).ok().filter(|n| *n < self.visible).ok_or("family reference out of scope".into())
    }

    fn all(self, items: &Item) -> Checked<()> {
        list(items)?.iter().try_for_each(|t| self.term(t))
    }

    /// Each telescope entry is in scope for the entries after it.
    fn telescope(self, items: &Item) -> Checked<Self> {
        let items = list(items)?;
        for (i, t) in items.iter().enumerate() {
            self.under(i as u64).term(t)?;
        }
        Ok(self.under(items.len() as u64))
    }

    fn term(self, t: &Item) -> Checked<()> {
        match list(t)? {
            [Uint(0), Uint(i)] if *i < self.locals => Ok(()),
            [Uint(0), Uint(_)] => Err("variable out of scope".into()),
            [Uint(1), Uint(n)] if *n < self.definitions => Ok(()),
            [Uint(1), Uint(_)] => Err("definition reference out of scope".into()),
            [Uint(2), Uint(_)] | [Uint(13), Uint(_)] => Ok(()),
            [Uint(3 | 4), domain, body] => self.term(domain).and_then(|()| self.under(1).term(body)),
            [Uint(5), f, a] => self.term(f).and_then(|()| self.term(a)),
            [Uint(6), ty, value, body] => {
                self.term(ty)?;
                self.term(value)?;
                self.under(1).term(body)
            }
            [Uint(7), fields] => {
                for (i, (_, rest)) in keyed(fields)?.into_iter().enumerate() {
                    let [ty] = rest else { return Err("field type expected".into()) };
                    self.under(i as u64).term(ty)?;
                }
                Ok(())
            }
            [Uint(8), ty, fields] => {
                self.term(ty)?;
                for (_, rest) in keyed(fields)? {
                    let [value] = rest else { return Err("field value expected".into()) };
                    self.term(value)?;
                }
                Ok(())
            }
            [Uint(9), record, k] => key(k).and_then(|_| self.term(record)),
            [Uint(10), Uint(n)] => self.family(n).map(|_| ()),
            [Uint(11), Uint(n), k] => {
                let family = self.families.get(self.family(n)?).ok_or("constructors are not declared yet")?;
                let found = keyed(&family[2])?.iter().any(|c| c.0 == k);
                if found { Ok(()) } else { Err("unknown constructor key".into()) }
            }
            [Uint(12), Uint(n), Uint(_), parameters, motive, branches, indices, scrutinee] => {
                let family = self.families.get(self.family(n)?).ok_or("constructors are not declared yet")?;
                let (constructors, branches) = (keyed(&family[2])?, keyed(branches)?);
                // One branch for each constructor key of the family.
                if branches.len() != constructors.len() || !constructors.iter().all(|c| branches.iter().any(|b| b.0 == c.0)) {
                    return Err("branches do not match the constructors".into());
                }
                for (_, rest) in branches {
                    let [branch] = rest else { return Err("branch expected".into()) };
                    self.term(branch)?;
                }
                self.all(parameters)?;
                self.all(indices)?;
                self.term(motive).and_then(|()| self.term(scrutinee))
            }
            _ => Err("unknown term form".into()),
        }
    }
}

struct Package {
    families: Vec<Vec<Item>>,
    definitions: Vec<Vec<Item>>,
    claim: Item,
    evidence: Item,
}

fn read(bytes: &[u8]) -> Checked<Package> {
    let package = decode(bytes)?;
    let [Text(magic), Uint(1), Text(_profile), families, definitions, claim, evidence] = list(&package)? else {
        return Err("package header expected".into());
    };
    if magic != "sigmal-proof" {
        return Err("package header expected".into());
    }
    let mut seen: Vec<Vec<Item>> = Vec::new();
    for family in list(families)? {
        let [parameters, result, constructors] = list(family)? else { return Err("family expected".into()) };
        // The header sees earlier families. Constructor types also see this family.
        let header = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
        let inner = header.telescope(parameters)?;
        inner.term(result)?;
        let own = Scope { visible: seen.len() + 1, ..inner };
        for (_, rest) in keyed(constructors)? {
            let [fields, result] = rest else { return Err("constructor expected".into()) };
            own.telescope(fields)?.term(result)?;
        }
        seen.push(vec![parameters.clone(), result.clone(), constructors.clone()]);
    }
    let mut closed = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
    let mut bodies = Vec::new();
    for definition in list(definitions)? {
        // One item declares an opaque constant. Two items give its transparent body.
        let ([ty] | [ty, _]) = list(definition)? else { return Err("definition expected".into()) };
        closed.term(ty)?;
        list(definition)?[1..].iter().try_for_each(|body| closed.term(body))?;
        closed.definitions += 1;
        bodies.push(list(definition)?.to_vec());
    }
    closed.term(claim)?;
    closed.term(evidence)?;
    Ok(Package { families: seen, definitions: bodies, claim: claim.clone(), evidence: evidence.clone() })
}

fn node(form: u64, fields: Vec<Item>) -> Item {
    Array([vec![Uint(form)], fields].concat())
}

/// The package for `closed-identity.sigmal`.
fn closed_identity() -> Vec<u8> {
    let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
    let (var, universe) = (|i| node(0, vec![Uint(i)]), node(2, vec![Uint(0)]));
    let app = |f: Item, args: Vec<Item>| args.into_iter().fold(f, |f, a| node(5, vec![f, a]));
    let (unary, same, identity) = (node(10, vec![Uint(0)]), node(10, vec![Uint(1)]), node(1, vec![Uint(0)]));
    let zero = node(11, vec![Uint(0), text("Zero")]);
    let families = vec![
        Array(vec![Array(vec![]), universe.clone(), Array(vec![
            Array(vec![text("Zero"), Array(vec![]), unary.clone()]),
            Array(vec![text("Next"), Array(vec![unary.clone()]), unary.clone()]),
        ])]),
        Array(vec![Array(vec![universe.clone(), var(0), var(1)]), universe.clone(), Array(vec![
            Array(vec![text("Refl"), Array(vec![]), app(same.clone(), vec![var(2), var(1), var(1)])]),
        ])]),
    ];
    let definitions = vec![Array(vec![
        node(3, vec![universe.clone(), node(3, vec![var(0), var(1)])]),
        node(4, vec![universe.clone(), node(4, vec![var(0), var(0)])]),
    ])];
    let claim = app(same, vec![unary.clone(), app(identity, vec![unary.clone(), zero.clone()]), zero.clone()]);
    let evidence = app(node(11, vec![Uint(1), text("Refl")]), vec![unary, zero]);
    let package = Array(vec![
        Text("sigmal-proof".into()), Uint(1), Text("first".into()),
        Array(families), Array(definitions), claim, evidence,
    ]);
    let mut bytes = Vec::new();
    encode(&package, &mut bytes);
    bytes
}

/// Prints the package as the term text that the Agda replay fixture reads.
fn to_agda(p: &Package) -> Checked<String> {
    // Global slots in declaration order: each family, then its constructors, then the definitions.
    let mut slots: Vec<Item> = Vec::new();
    fn term(t: &Item, slots: &[Item], locals: u64) -> Checked<String> {
        let global = |wanted: &Item| -> Checked<String> {
            let level = slots.iter().position(|s| s == wanted).ok_or("reference without a slot")?;
            Ok(format!("(var {})", locals + (slots.len() - 1 - level) as u64))
        };
        Ok(match list(t)? {
            [Uint(0), Uint(i)] => format!("(var {i})"),
            [Uint(2), Uint(l)] => format!("(U {l})"),
            [Uint(5), f, a] => format!("(App {} {})", term(f, slots, locals)?, term(a, slots, locals)?),
            [Uint(1 | 10 | 11), ..] => global(t)?,
            _ => return Err("form without a replay spelling".into()),
        })
    }
    fn telescope(binders: &[Item], result: &Item, slots: &[Item], locals: u64) -> Checked<String> {
        Ok(match binders {
            [] => format!("(result {})", term(result, slots, locals)?),
            [first, rest @ ..] => format!("(bind {} {})", term(first, slots, locals)?, telescope(rest, result, slots, locals + 1)?),
        })
    }
    let mut declarations = String::new();
    for (n, family) in p.families.iter().enumerate() {
        let parameters = list(&family[0])?;
        let header = telescope(parameters, &family[1], &slots, 0)?;
        slots.push(node(10, vec![Uint(n as u64)]));
        let mut constructors = String::new();
        for (k, rest) in keyed(&family[2])? {
            let [Uint(0), Text(name)] = list(k)? else { return Err("text key expected".into()) };
            let fields = telescope(list(&rest[0])?, &rest[1], &slots, parameters.len() as u64)?;
            constructors += &format!("(keyed {name:?} {fields}) ∷ ");
        }
        for (k, _) in keyed(&family[2])? {
            slots.push(node(11, vec![Uint(n as u64), k.clone()]));
        }
        declarations += &format!("(decl {header} ({constructors}[])) ∷ ");
    }
    let (mut lets, mut close) = (String::new(), String::new());
    for (n, definition) in p.definitions.iter().enumerate() {
        let [ty, body] = &definition[..] else { return Err("opaque definition without a replay spelling".into()) };
        // Peel one product for each leading lambda to recover the annotated abstraction.
        let (mut binders, mut result, mut inner) = (Vec::new(), ty, body);
        while let ([Uint(3), domain, codomain], [Uint(4), _, next]) = (list(result)?, list(inner)?) {
            binders.push(domain.clone());
            (result, inner) = (codomain, next);
        }
        let signature = telescope(&binders, result, &slots, 0)?;
        let value = term(inner, &slots, binders.len() as u64)?;
        lets += &format!("(Let (signature {signature}) (abstraction {signature} {value}) ");
        close.push(')');
        slots.push(node(1, vec![Uint(n as u64)]));
    }
    let (claim, evidence) = (term(&p.claim, &slots, 0)?, term(&p.evidence, &slots, 0)?);
    Ok(format!("reading ({declarations}[]) {lets}(Let {claim} {evidence} (var 0)){close}"))
}

fn main() {
    let bytes = closed_identity();
    if std::env::args().any(|a| a == "--agda") {
        println!("{}", to_agda(&read(&bytes).unwrap()).unwrap());
    } else {
        println!("{}", bytes.iter().map(|b| format!("{b:02x}")).collect::<String>());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes(item: &Item) -> Vec<u8> {
        let mut out = Vec::new();
        encode(item, &mut out);
        out
    }

    #[test]
    fn one_encoding_for_each_value() {
        let package = closed_identity();
        let value = decode(&package).unwrap();
        assert_eq!(bytes(&value), package);
        assert_eq!(package.len(), 194);
        for n in [0, 23, 24, 255, 256, 65535, 65536, u64::from(u32::MAX), 1 << 32, u64::MAX] {
            assert_eq!(decode(&bytes(&Uint(n))), Ok(Uint(n)));
        }
        for (input, message) in [
            (&[0x18, 0x17][..], "shortest"),         // 23 in two bytes
            (&[0x19, 0x00, 0xff], "shortest"),       // 255 in three bytes
            (&[0x9f, 0x00, 0xff], "indefinite"),     // indefinite-length array
            (&[0x00, 0x00], "trailing"),
            (&[0x82, 0x00], "truncated"),
            (&[0x62, 0xc3, 0x28], "UTF-8"),
            (&[0xa0], "major type"),                 // a map
            (&[0xf6], "major type"),                 // null
            (&[0x20], "major type"),                 // a negative integer
        ] {
            assert!(decode(input).unwrap_err().contains(message), "{input:02x?}");
        }
    }

    /// Replaces the first occurrence of one encoded item inside the package.
    fn patched(from: &Item, to: &Item) -> Checked<Package> {
        let (package, from, to) = (closed_identity(), bytes(from), bytes(to));
        let at = package.windows(from.len()).position(|w| w == from).unwrap();
        let mut value = package[..at].to_vec();
        value.extend_from_slice(&to);
        value.extend_from_slice(&package[at + from.len()..]);
        // Whole items are exchanged, so the enclosing array lengths stay correct.
        read(&value)
    }

    #[test]
    fn scopes() {
        assert!(read(&closed_identity()).is_ok());
        let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
        let zero = node(11, vec![Uint(0), text("Zero")]);
        for (from, to, message) in [
            (zero.clone(), node(11, vec![Uint(0), text("Nil")]), "unknown constructor key"),
            (zero.clone(), node(11, vec![Uint(2), text("Zero")]), "family reference out of scope"),
            (zero.clone(), node(0, vec![Uint(0)]), "variable out of scope"),
            (node(1, vec![Uint(0)]), node(1, vec![Uint(1)]), "definition reference out of scope"),
            (zero.clone(), node(14, vec![Uint(0), text("Zero")]), "unknown term form"),
            (Uint(1), Uint(2), "package header"),
        ] {
            let error = patched(&from, &to).err().unwrap_or_else(|| panic!("{message} was accepted"));
            assert!(error.contains(message), "{message}: {error}");
        }
    }

    #[test]
    fn records_and_eliminators() {
        let families = closed_identity();
        let Array(mut package) = decode(&families).unwrap() else { unreachable!() };
        let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
        let (var, unary) = (|i| node(0, vec![Uint(i)]), node(10, vec![Uint(0)]));
        let entries = |items: Vec<(&str, Item)>| Array(items.into_iter().map(|(k, t)| Array(vec![text(k), t])).collect());
        let mut check = |claim: Item, evidence: Item| {
            (package[5], package[6]) = (claim, evidence);
            read(&bytes(&Array(package.clone()))).map(|_| ())
        };
        // A later field type can name an earlier field.
        let record = |second: Item| node(7, vec![entries(vec![("A", node(2, vec![Uint(0)])), ("x", second)])]);
        let zero = node(11, vec![Uint(0), text("Zero")]);
        assert_eq!(check(record(var(0)), zero.clone()), Ok(()));
        assert!(check(record(var(1)), zero.clone()).unwrap_err().contains("variable out of scope"));
        let twice = node(7, vec![entries(vec![("A", unary.clone()), ("A", unary.clone())])]);
        assert!(check(twice, zero.clone()).unwrap_err().contains("duplicate key"));
        let eliminate = |branches: Vec<(&str, Item)>| {
            node(12, vec![Uint(0), Uint(0), Array(vec![]), unary.clone(), entries(branches), Array(vec![]), zero.clone()])
        };
        assert_eq!(check(unary.clone(), eliminate(vec![("Next", zero.clone()), ("Zero", zero.clone())])), Ok(()));
        let missing = check(unary.clone(), eliminate(vec![("Zero", zero.clone())]));
        assert!(missing.unwrap_err().contains("branches do not match"));
    }
}
