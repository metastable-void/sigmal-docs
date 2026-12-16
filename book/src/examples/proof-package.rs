//! Reads and writes the portable proof package and checks its scopes.
//! Test with `rustc --edition=2021 --test proof-package.rs -o check-package`.
//! As a program it prints the closed identity package: hex by default, or the
//! input to the Agda replay fixture with `--agda`.

include!("cbor-items.rs");

/// What a term may refer to: families and definitions declared before it,
/// the constructor keys of those families, and its enclosing binders.
#[derive(Clone, Copy)]
struct Scope<'a> {
    families: &'a [Vec<Item>],
    visible: usize, // families that can be named; the last may lack constructors
    definitions: u64,
    locals: u64,
}

// Only naturals above 2^64 - 1 use a byte string, with no leading zero.
fn natural(n: &Item) -> bool {
    match n {
        Uint(_) => true,
        Bytes(b) => b.len() > 8 && b[0] != 0,
        _ => false,
    }
}

fn key(item: &Item) -> Checked<&Item> {
    match list(item)? {
        [Uint(0), Text(_)] | [Uint(2), Bytes(_)] | [Uint(3), Uint(_)] => Ok(item),
        [Uint(1), n] if natural(n) => Ok(item),
        _ => Err("malformed key".into()),
    }
}

/// Validates the payload of a compact literal against its carrier.
/// The profile owns the expansion, so a literal refers to nothing in the package.
fn literal(carrier: &Item, payload: &Item) -> Checked<()> {
    fn integer(i: &Item) -> Checked<(u64, &Item)> {
        match list(i)? {
            [Uint(case @ (0 | 1)), n] if natural(n) => Ok((*case, n)),
            _ => Err("integer payload expected".into()),
        }
    }
    let valid = match (list(carrier)?, payload) {
        ([Uint(0)], n) => natural(n),
        ([Uint(1)], i) => integer(i).is_ok(),
        ([Uint(2)], Array(pair)) => match &pair[..] {
            [p, Uint(q)] if *q > 0 => {
                let (case, n) = integer(p)?;
                let mut a = u128::from(*q);
                // Euclid needs only the remainder. Each byte step fits in 72 bits.
                let r = match n {
                    Uint(n) => u128::from(*n),
                    Bytes(digits) => digits.iter().fold(0u128, |r, &d| (256 * r + u128::from(d)) % a),
                    _ => unreachable!(),
                };
                let mut b = (r + u128::from(case)) % a; // the negative case denotes -(n + 1)
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                a == 1
            }
            _ => false,
        },
        ([Uint(3), Uint(bits @ (8 | 16 | 32 | 64)), Uint(0)], Uint(n)) => *bits == 64 || *n >> bits == 0,
        ([Uint(3), Uint(bits @ (8 | 16 | 32 | 64)), Uint(1)], i) => match list(i)? {
            [Uint(0 | 1), Uint(n)] => *n >> (bits - 1) == 0,
            _ => false,
        },
        ([Uint(4)], Text(_)) | ([Uint(5)], Bytes(_)) => true,
        ([Uint(6)], Bytes(b)) => b.last() == Some(&0) && !b[..b.len() - 1].contains(&0),
        ([Uint(7), Uint(bits @ (32 | 64))], Bytes(b)) => b.len() as u64 * 8 == *bits,
        _ => false,
    };
    if valid { Ok(()) } else { Err("the literal payload does not fit its carrier".into()) }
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

    /// Each telescope entry is in scope for the entries after it.
    fn telescope(self, items: &Item) -> Checked<Self> {
        let items = list(items)?;
        for (i, t) in items.iter().enumerate() {
            self.under(i as u64).term(t)?;
        }
        Ok(self.under(items.len() as u64))
    }

    fn declaration(self, family: &Item) -> Checked<()> {
        let [binders, result, constructors] = list(family)? else { return Err("family expected".into()) };
        // The header sees earlier families. Constructor types also see this family.
        let inner = self.telescope(binders)?;
        inner.term(result)?;
        let own = Scope { visible: self.visible + 1, ..inner };
        for (_, rest) in keyed(constructors)? {
            let [fields, result] = rest else { return Err("constructor expected".into()) };
            own.telescope(fields)?.term(result)?;
        }
        Ok(())
    }

    fn term(self, t: &Item) -> Checked<()> {
        let mut pending = vec![(self, t)];
        while let Some((scope, t)) = pending.pop() {
            match list(t)? {
                [Uint(0), Uint(i)] if *i < scope.locals => {}
                [Uint(0), Uint(_)] => return Err("variable out of scope".into()),
                [Uint(1), Uint(n)] if *n < scope.definitions => {}
                [Uint(1), Uint(_)] => return Err("definition reference out of scope".into()),
                [Uint(2), Uint(_)] | [Uint(13), Uint(_)] => {}
                [Uint(19), carrier, payload] => literal(carrier, payload)?,
                // Form 20 carries a level expression. Direct numeral levels use form 2.
                [Uint(20), level] => {
                    if matches!(list(level)?, [Uint(19), ..]) {
                        return Err("form 20 cannot wrap a compact literal".into());
                    }
                    pending.push((scope, level));
                }
                // Push children in reverse so we visit the domain before the body.
                [Uint(3 | 4), domain, body] => pending.extend([(scope.under(1), body), (scope, domain)]),
                [Uint(5), f, a] => pending.extend([(scope, a), (scope, f)]),
                [Uint(6), ty, value, body] => pending.extend([(scope.under(1), body), (scope, value), (scope, ty)]),
                [Uint(7), fields] => {
                    for (i, (_, rest)) in keyed(fields)?.into_iter().enumerate().rev() {
                        let [ty] = rest else { return Err("field type expected".into()) };
                        pending.push((scope.under(i as u64), ty));
                    }
                }
                [Uint(8), ty, fields] => {
                    for (_, rest) in keyed(fields)?.into_iter().rev() {
                        let [value] = rest else { return Err("field value expected".into()) };
                        pending.push((scope, value));
                    }
                    pending.push((scope, ty));
                }
                [Uint(9), record, k] => {
                    key(k)?;
                    pending.push((scope, record));
                }
                [Uint(18), zero, successor, Uint(_)] => match (list(zero)?, list(successor)?) {
                    ([Uint(11), ..], [Uint(11), ..]) => pending.extend([(scope, successor), (scope, zero)]),
                    _ => return Err("a numeral names two constructors".into()),
                },
                [Uint(10), Uint(n)] => { scope.family(n)?; }
                [Uint(11), Uint(n), k] => {
                    let family = scope.families.get(scope.family(n)?).ok_or("constructors are not declared yet")?;
                    if !keyed(&family[2])?.iter().any(|c| c.0 == k) {
                        return Err("unknown constructor key".into());
                    }
                }
                [Uint(12), Uint(n), Uint(_), parameters, motive, branches, indices, scrutinee] => {
                    let family = scope.families.get(scope.family(n)?).ok_or("constructors are not declared yet")?;
                    let (constructors, branches) = (keyed(&family[2])?, keyed(branches)?);
                    if branches.len() != constructors.len() || !constructors.iter().all(|c| branches.iter().any(|b| b.0 == c.0)) {
                        return Err("branches do not match the constructors".into());
                    }
                    pending.extend([(scope, scrutinee), (scope, motive)]);
                    pending.extend(list(indices)?.iter().rev().map(|t| (scope, t)));
                    pending.extend(list(parameters)?.iter().rev().map(|t| (scope, t)));
                    for (_, rest) in branches.into_iter().rev() {
                        let [branch] = rest else { return Err("branch expected".into()) };
                        pending.push((scope, branch));
                    }
                }
                _ => return Err("unknown term form".into()),
            }
        }
        Ok(())
    }
}

#[derive(Debug)]
struct Package {
    profile: String,
    families: Vec<Vec<Item>>,
    definitions: Vec<Vec<Item>>,
    claim: Item,
    evidence: Item,
}

fn read(bytes: &[u8]) -> Checked<Package> {
    check_package(&decode(bytes)?, &[])
}

struct Contents<'a> {
    profile: &'a str,
    imports: &'a [Item],
    families: &'a [Item],
    definitions: &'a [Item],
    claim: &'a Item,
    evidence: &'a Item,
}

fn contents(package: &Item) -> Checked<Contents<'_>> {
    let [Text(magic), Uint(1), Text(profile), imports, families, definitions, claim, evidence] = list(package)? else {
        return Err("package header expected".into());
    };
    if magic != "sigmal-proof" {
        return Err("package header expected".into());
    }
    Ok(Contents {
        profile, imports: list(imports)?, families: list(families)?,
        definitions: list(definitions)?, claim, evidence,
    })
}

fn check_package(package: &Item, import_terms: &[Item]) -> Checked<Package> {
    let Contents { profile, imports, families, definitions, claim, evidence } = contents(package)?;
    if !imports.is_empty() {
        return Err("link the imports first".into());
    }
    let mut seen: Vec<Vec<Item>> = Vec::new();
    for family in families {
        let header = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
        header.declaration(family)?;
        seen.push(list(family)?.to_vec());
    }
    let mut closed = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
    let mut bodies = Vec::new();
    for definition in definitions {
        // One item declares an opaque constant. Two items give its transparent body.
        let ([ty] | [ty, _]) = list(definition)? else { return Err("definition expected".into()) };
        closed.term(ty)?;
        list(definition)?[1..].iter().try_for_each(|body| closed.term(body))?;
        closed.definitions += 1;
        bodies.push(list(definition)?.to_vec());
    }
    for term in import_terms {
        closed.term(term)?;
    }
    closed.term(claim)?;
    closed.term(evidence)?;
    Ok(Package { profile: profile.to_owned(), families: seen, definitions: bodies, claim: claim.clone(), evidence: evidence.clone() })
}

// The fixture generators edit the fields of a known array.
fn unpack(mut item: Item) -> Vec<Item> {
    let Array(fields) = &mut item else { unreachable!() };
    std::mem::take(fields)
}

fn node(form: u64, mut fields: Vec<Item>) -> Item {
    fields.insert(0, Uint(form));
    Array(fields)
}

fn sha256(input: &[u8]) -> [u8; 32] {
    // FIPS 180-4 §§4.2.2 and 5.3.3. Use the exact words on every host.
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let blocks = input.chunks_exact(64);
    let rest = blocks.remainder();
    let mut padding = [0u8; 128];
    let end = if rest.len() < 56 { 64 } else { 128 };
    padding[..rest.len()].copy_from_slice(rest);
    padding[rest.len()] = 0x80;
    padding[end - 8..end].copy_from_slice(&(input.len() as u64 * 8).to_be_bytes());
    for block in blocks.chain(padding[..end].chunks_exact(64)) {
        let mut w = [0u32; 64];
        for (word, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
            *word = u32::from_be_bytes(bytes.try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let t1 = v[7].wrapping_add(s1).wrapping_add((v[4] & v[5]) ^ (!v[4] & v[6])).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let t2 = s0.wrapping_add((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            v.rotate_right(1);
            (v[0], v[4]) = (t1.wrapping_add(t2), v[4].wrapping_add(t1));
        }
        h.iter_mut().zip(v).for_each(|(h, v)| *h = h.wrapping_add(v));
    }
    let mut out = [0; 32];
    out.chunks_mut(4).zip(h).for_each(|(o, h)| o.copy_from_slice(&h.to_be_bytes()));
    out
}

/// Where one placed package's own families and definitions start, and how many it has.
#[derive(Clone, Copy)]
struct Base {
    family: u64,
    definition: u64,
    families: u64,
    definitions: u64,
}

type Digest = [u8; 32];

struct Frame {
    digest: Digest,
    package: Item,
    // One base per finished import, including repeated positions.
    bases: Vec<Base>,
}

enum Visit {
    Active,
    Placed(Base),
}

#[derive(Default)]
struct Linked {
    families: Vec<Item>,
    definitions: Vec<Item>,
    import_terms: Vec<Item>,
}

fn missing_site(slot: u64) -> String {
    format!("missing local site identity for slot {slot}, so replay is incomplete")
}

fn linked_key(k: &Item) -> Checked<()> {
    match list(key(k)?)? {
        [Uint(3), Uint(slot)] => Err(missing_site(*slot)),
        _ => Ok(()),
    }
}

/// Rewrites a term's own and imported references to positions in the linked lists.
fn relink(t: &Item, own: Base, imports: &[Base]) -> Checked<Item> {
    fn items(t: &mut Item) -> Checked<&mut [Item]> {
        match t {
            Array(fields) => Ok(fields),
            _ => Err("array expected".into()),
        }
    }
    fn entries<'a>(fields: &'a mut Item, pending: &mut Vec<&'a mut Item>) -> Checked<()> {
        for entry in items(fields)?.iter_mut().rev() {
            let [k, value] = items(entry)? else { return Err("keyed entry expected".into()) };
            linked_key(k)?;
            pending.push(value);
        }
        Ok(())
    }

    let mut result = t.clone();
    let mut pending = vec![&mut result];
    while let Some(term) = pending.pop() {
        let Array(fields) = term else { return Err("array expected".into()) };
        // Once we select a base, an imported reference has the same shape as a local one.
        let base = if let [Uint(form @ 14..=17), Uint(i), ..] = fields.as_slice() {
            let base = usize::try_from(*i).ok().and_then(|n| imports.get(n)).ok_or("import reference out of scope")?;
            fields[0] = Uint(match form { 14 => 10, 15 => 11, 16 => 1, _ => 12 });
            fields.remove(1);
            *base
        } else {
            own
        };
        match fields.as_mut_slice() {
            [Uint(0 | 2), _] | [Uint(19), ..] => {}
            [Uint(13), Uint(slot)] => return Err(missing_site(*slot)),
            [Uint(1), Uint(n)] if *n < base.definitions => *n += base.definition,
            [Uint(1 | 16), ..] => return Err("definition reference out of scope".into()),
            [Uint(3 | 4 | 5 | 6 | 20), rest @ ..] => pending.extend(rest.iter_mut().rev()),
            [Uint(7), fields] => entries(fields, &mut pending)?,
            [Uint(8), ty, fields] => {
                entries(fields, &mut pending)?;
                pending.push(ty);
            }
            [Uint(9), record, k] => {
                linked_key(k)?;
                pending.push(record);
            }
            [Uint(18), zero, successor, _] => pending.extend([successor, zero]),
            [Uint(form @ (10..=12)), Uint(n), rest @ ..] => {
                if *n >= base.families {
                    return Err("family reference out of scope".into());
                }
                *n += base.family;
                match (*form, rest) {
                    (10, []) => {}
                    (11, [k]) => linked_key(k)?,
                    (12, [_, parameters, motive, branches, indices, scrutinee]) => {
                        pending.push(scrutinee);
                        pending.extend(items(indices)?.iter_mut().rev());
                        entries(branches, &mut pending)?;
                        pending.push(motive);
                        pending.extend(items(parameters)?.iter_mut().rev());
                    }
                    (12, _) => return Err("eliminator expected".into()),
                    _ => return Err("unknown term form".into()),
                }
            }
            _ => return Err("unknown term form".into()),
        }
    }
    Ok(result)
}

impl Linked {
    fn append(&mut self, package: Contents<'_>, bases: &[Base]) -> Checked<(Base, Item, Item)> {
        let Contents { families, definitions, claim, evidence, .. } = package;
        let own = Base {
            family: self.families.len() as u64,
            definition: self.definitions.len() as u64,
            families: families.len() as u64,
            definitions: definitions.len() as u64,
        };
        let go = |t: &Item| relink(t, own, bases);
        let each = |items: &Item| Ok::<_, String>(Array(list(items)?.iter().map(go).collect::<Checked<_>>()?));
        for family in families {
            let [binders, result, constructors] = list(family)? else { return Err("family expected".into()) };
            let mut relinked = Vec::new();
            for constructor in list(constructors)? {
                let [k, fields, result] = list(constructor)? else { return Err("constructor expected".into()) };
                linked_key(k)?;
                relinked.push(Array(vec![k.clone(), each(fields)?, go(result)?]));
            }
            self.families.push(Array(vec![each(binders)?, go(result)?, Array(relinked)]));
        }
        for definition in definitions {
            self.definitions.push(each(definition)?);
        }
        Ok((own, go(claim)?, go(evidence)?))
    }
}

/// Joins a package and its transitive imports into one package without imports.
fn link(bytes: &[u8], resolve: &dyn Fn(&[u8]) -> Option<Vec<u8>>) -> Checked<Vec<u8>> {
    let root = decode(bytes)?;
    let profile = contents(&root)?.profile.to_owned();
    let digest = sha256(bytes);
    let mut frame = Frame { digest, package: root, bases: Vec::new() };
    let mut parents = Vec::new();
    let mut visits = std::collections::BTreeMap::from([(digest, Visit::Active)]);
    let mut linked = Linked::default();

    // Finish imports left to right. Only the current path is active.
    let (claim, evidence) = loop {
        let package = contents(&frame.package)?;
        if let Some(item) = package.imports.get(frame.bases.len()) {
            let Bytes(raw) = item else { return Err("import digest expected".into()) };
            let hash: Digest = raw.as_slice().try_into().map_err(|_| "expected a 32-byte import digest")?;
            match visits.get(&hash) {
                Some(Visit::Placed(base)) => frame.bases.push(*base),
                Some(Visit::Active) => return Err("cyclic package import".into()),
                None => {
                    let input = resolve(&hash).ok_or("an import is missing, so replay is incomplete")?;
                    if sha256(&input) != hash {
                        return Err("the import digest differs, so replay is incomplete".into());
                    }
                    let child = decode(&input)?;
                    if contents(&child)?.profile != profile {
                        return Err("an import names another kernel profile".into());
                    }
                    visits.insert(hash, Visit::Active);
                    parents.push(frame);
                    frame = Frame { digest: hash, package: child, bases: Vec::new() };
                }
            }
            continue;
        }
        let (base, claim, evidence) = linked.append(package, &frame.bases)?;
        visits.insert(frame.digest, Visit::Placed(base));
        let Some(parent) = parents.pop() else { break (claim, evidence) };
        frame = parent;
        frame.bases.push(base);
        linked.import_terms.extend([claim, evidence]);
    };
    let package = Array(vec![
        Text("sigmal-proof".into()), Uint(1), Text(profile), Array(vec![]),
        Array(linked.families), Array(linked.definitions), claim, evidence,
    ]);
    // The joined bytes omit import claims and evidence. Check them while we still have them.
    check_package(&package, &linked.import_terms)?;
    let mut out = Vec::new();
    encode(&package, &mut out);
    Ok(out)
}

/// The closed identity package with the numeral `n` in place of each `Zero` endpoint.
fn numeral_identity(n: u64) -> Vec<u8> {
    fn replace(item: &Item, from: &Item, to: &Item) -> Item {
        match item {
            _ if item == from => to.clone(),
            Array(items) => Array(items.iter().map(|i| replace(i, from, to)).collect()),
            _ => item.clone(),
        }
    }
    let mut package = unpack(decode(&closed_identity()).unwrap());
    let constructor = |name: &str| node(11, vec![Uint(0), Array(vec![Uint(0), Text(name.into())])]);
    let numeral = node(18, vec![constructor("Zero"), constructor("Next"), Uint(n)]);
    for part in &mut package[6..8] {
        *part = replace(part, &constructor("Zero"), &numeral);
    }
    let mut bytes = Vec::new();
    encode(&Array(package), &mut bytes);
    bytes
}

fn app(f: Item, args: Vec<Item>) -> Item {
    args.into_iter().fold(f, |f, a| node(5, vec![f, a]))
}

fn bytes(item: &Item) -> Vec<u8> {
    let mut out = Vec::new();
    encode(item, &mut out);
    out
}

/// The closed identity proof as a library package and a client that imports it.
fn split_identity() -> (Vec<u8>, Vec<u8>) {
    let mut library = unpack(decode(&closed_identity()).unwrap());
    // The library proves only that the first universe has a type.
    (library[6], library[7]) = (node(2, vec![Uint(1)]), node(2, vec![Uint(0)]));
    let mut base = Vec::new();
    encode(&Array(library), &mut base);
    let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
    let (unary, zero) = (node(14, vec![Uint(0), Uint(0)]), node(15, vec![Uint(0), Uint(0), text("Zero")]));
    let applied = app(node(16, vec![Uint(0), Uint(0)]), vec![unary.clone(), zero.clone()]);
    let claim = app(node(14, vec![Uint(0), Uint(1)]), vec![unary.clone(), applied, zero.clone()]);
    let evidence = app(node(15, vec![Uint(0), Uint(1), text("Refl")]), vec![unary, zero]);
    let package = Array(vec![
        Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(vec![Bytes(sha256(&base).to_vec())]),
        Array(vec![]), Array(vec![]), claim, evidence,
    ]);
    let mut client = Vec::new();
    encode(&package, &mut client);
    (base, client)
}

/// The package for `closed-identity.sigmal`.
fn closed_identity() -> Vec<u8> {
    identity_with_domain(0)
}

fn identity_with_domain(level: u64) -> Vec<u8> {
    let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
    let (var, universe) = (|i| node(0, vec![Uint(i)]), node(2, vec![Uint(0)]));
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
        node(4, vec![node(2, vec![Uint(level)]), node(4, vec![var(0), var(0)])]),
    ])];
    let claim = app(same, vec![unary.clone(), app(identity, vec![unary.clone(), zero.clone()]), zero.clone()]);
    let evidence = app(node(11, vec![Uint(1), text("Refl")]), vec![unary, zero]);
    let package = Array(vec![
        Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(vec![]),
        Array(families), Array(definitions), claim, evidence,
    ]);
    let mut bytes = Vec::new();
    encode(&package, &mut bytes);
    bytes
}

include!("agda-text.rs");

const EXPANSION_LIMIT: u64 = 65_536;
const PRINT_LIMIT: u64 = 4 * EXPANSION_LIMIT;
const PRINT_DEPTH: u32 = 128;
const PRINT_EXHAUSTED: &str = "term expansion limit, so replay is incomplete";

// Only package expressions go through the general lambda reconstruction step.
#[derive(Clone, Copy)]
enum Syntax { Core, Package, Tele }

fn agda_term(t: &Item, slots: &[Item], locals: u64) -> Checked<String> {
    render_term(t, slots, locals, Syntax::Core)
}

fn render_term(t: &Item, slots: &[Item], locals: u64, syntax: Syntax) -> Checked<String> {
    let mut left = PRINT_LIMIT;
    print_term(t, slots, locals, syntax, PRINT_DEPTH, &mut left)
}

fn print_term(
    t: &Item, slots: &[Item], locals: u64, syntax: Syntax, depth: u32, left: &mut u64,
) -> Checked<String> {
    enum Step<'a> {
        Emit(&'a Item, u64, u32),
        Close,
    }
    use Step::*;
    let prefix = if matches!(syntax, Syntax::Package) { "Wire." } else { "" };
    let mut pending = vec![Emit(t, locals, depth)];
    let mut out = String::new();
    while let Some(step) = pending.pop() {
        let Emit(t, locals, depth) = step else {
            out.push(')');
            continue;
        };
        let depth = depth.checked_sub(1).ok_or(PRINT_EXHAUSTED)?;
        let cost = match list(t)? {
            // One visit here, one per application, and the two constructor references.
            [Uint(18), _, _, Uint(n)] if *n <= EXPANSION_LIMIT => 3 + n,
            _ => 1,
        };
        *left = left.checked_sub(cost).ok_or(PRINT_EXHAUSTED)?;
        let global = |wanted: &Item| -> Checked<String> {
            let level = slots.iter().position(|key| key == wanted).ok_or("reference without a slot")?;
            if matches!(syntax, Syntax::Package) {
                return Ok(format!("(Wire.global {level})"));
            }
            Ok(format!("(var {})", locals + (slots.len() - 1 - level) as u64))
        };
        if !out.is_empty() { out.push(' '); }
        let child = |t| Emit(t, locals, depth);
        let under = |t| Emit(t, locals + 1, depth);
        match list(t)? {
            [Uint(0), Uint(i)] => out += &format!("({prefix}var {i})"),
            [Uint(2), Uint(l)] => out += &format!("({prefix}U {l})"),
            [Uint(3), domain, codomain] => {
                out += &format!("({prefix}Pi");
                pending.extend([Close, under(codomain), child(domain)]);
            }
            [Uint(4), domain, body] => match syntax {
                Syntax::Package => {
                    out += "(Wire.Lam";
                    pending.extend([Close, under(body), child(domain)]);
                }
                Syntax::Tele if list(body)? == [Uint(0), Uint(0)] => {
                    out += "(teleIdentity";
                    pending.extend([Close, child(domain)]);
                }
                _ => return Err("lambda outside the fixture, so replay is incomplete".into()),
            },
            [Uint(5), f, a] => {
                out += &format!("({prefix}App");
                pending.extend([Close, child(a), child(f)]);
            }
            [Uint(6), ty, value, body] => {
                out += &format!("({prefix}Let");
                pending.extend([Close, under(body), child(value), child(ty)]);
            }
            [Uint(1 | 10 | 11), ..] => out += &global(t)?,
            [Uint(18), zero, successor, Uint(n)] if *n <= EXPANSION_LIMIT => {
                if depth == 0 { return Err(PRINT_EXHAUSTED.into()); }
                let open = format!("({prefix}App {} ", global(successor)?);
                for _ in 0..*n { out += &open; }
                out += &global(zero)?;
                for _ in 0..*n { out.push(')'); }
            }
            [Uint(18), ..] => return Err("the numeral is too large to expand here, so replay is incomplete".into()),
            [Uint(19), ..] => return Err("the replay model has no carriers, so replay is incomplete".into()),
            [Uint(20), ..] => return Err("the replay model requires a numeral level, so replay is incomplete".into()),
            _ => return Err("form without a replay spelling, so replay is incomplete".into()),
        }
    }
    Ok(out)
}

// Tele's header follows Nat, Zero and S. The assumed split is [u | len].
fn scoped_level(input: &[u8]) -> Checked<Item> {
    let form = decode(input)?;
    let header = Scope { families: &[], visible: 0, definitions: 0, locals: 5 };
    header.term(&form)?;
    let [Uint(20), level] = list(&form)? else { return Err("term level expected".into()) };
    Ok(level.clone())
}

fn header_level(input: &[u8]) -> Checked<String> {
    agda_term(&scoped_level(input)?, &[], 5)
}

// Keep the compact payload until Agda resolves the carrier and expands the numeral.
fn level_fragment(t: &Item) -> Checked<String> {
    let mut out = String::new();
    let mut pending = vec![Some(t)];
    while let Some(step) = pending.pop() {
        let Some(t) = step else {
            out.push(')');
            continue;
        };
        if !out.is_empty() { out.push(' '); }
        match list(t)? {
            [Uint(5), f, a] => {
                out += "(H.apply";
                pending.extend([None, Some(a), Some(f)]);
            }
            [Uint(6), ty, value, body] => {
                out += "(H.bindAt";
                pending.extend([None, Some(body), Some(value), Some(ty)]);
            }
            [Uint(19), carrier, Uint(n)] if list(carrier)? == [Uint(0)] && *n <= EXPANSION_LIMIT =>
                out += &format!("(H.numeral {n})"),
            [Uint(19), ..] => return Err("literal outside the header fixture, so replay is incomplete".into()),
            _ => out += &format!("(H.ordinary {})", agda_term(t, &[], 0)?),
        }
    }
    Ok(out)
}

// An open family fragment. The ambient binders are Nat, Zero and S, oldest first.
fn tele(level: Item, carrier: Item, parameter: Item) -> Item {
    let name = |s: &str| Array(vec![Uint(0), Text(s.into())]);
    let var = |i| node(0, vec![Uint(i)]);
    let family = |a, n| app(node(10, vec![Uint(0)]), vec![a, n]);
    let end = Array(vec![name("End"), Array(vec![]), family(var(1), var(3))]);
    let fields = Array(vec![var(4), node(20, vec![carrier]), family(parameter, var(1))]);
    let more = Array(vec![name("More"), fields, family(var(4), app(var(5), vec![var(2)]))]);
    Array(vec![Array(vec![var(2), var(3)]), node(20, vec![level]), Array(vec![end, more])])
}

fn tele_fragment(input: &[u8]) -> Checked<String> {
    const OUTSIDE: &str = "outside the Tele template, so replay is incomplete";
    let family = decode(input)?;
    let ambient = Scope { families: &[], visible: 0, definitions: 0, locals: 3 };
    ambient.declaration(&family)?;
    let [header, result, constructors] = list(&family)? else { return Err(OUTSIDE.into()) };
    let entries = keyed(constructors)?;
    let fields = |name: &str| entries.iter().find(|(k, _)| {
        matches!(list(k), Ok([Uint(0), Text(s)]) if s == name)
    }).map(|(_, rest)| *rest).ok_or(OUTSIDE);
    let [end, empty] = fields("End")? else { return Err(OUTSIDE.into()) };
    let [more, next] = fields("More")? else { return Err(OUTSIDE.into()) };
    let [k, ty, tail] = list(more)? else { return Err(OUTSIDE.into()) };
    let [Uint(20), e] = list(result)? else { return Err(OUTSIDE.into()) };
    let [Uint(20), t] = list(ty)? else { return Err(OUTSIDE.into()) };
    let [Uint(5), partial, index] = list(tail)? else { return Err(OUTSIDE.into()) };
    let [Uint(5), head, p] = list(partial)? else { return Err(OUTSIDE.into()) };

    let var = |i| node(0, vec![Uint(i)]);
    let this = node(10, vec![Uint(0)]);
    if entries.len() != 2 || list(header)? != [var(2), var(3)] || !list(end)?.is_empty()
        || *empty != app(this.clone(), vec![var(1), var(3)]) || *k != var(4)
        || *head != this || *index != var(1)
        || *next != app(this, vec![var(4), app(var(5), vec![var(2)])])
    {
        return Err(OUTSIDE.into());
    }
    let child = match list(p)? {
        [Uint(6), Array(ty), value, body] if matches!(&ty[..], [Uint(20), _]) =>
            format!("(H.Tele.letAt {} {} {})", agda_term(&ty[1], &[], 7)?,
                agda_term(value, &[], 7)?, render_term(body, &[], 8, Syntax::Tele)?),
        _ => format!("(H.Tele.plain {})", render_term(p, &[], 7, Syntax::Tele)?),
    };
    Ok(format!("H.Tele.source {} {} {child}", agda_term(e, &[], 5)?, agda_term(t, &[], 6)?))
}

fn successor_level(i: u8) -> Checked<String> {
    header_level(&[0x82, 20, 0x83, 5, 0x82, 0, 2, 0x82, 0, i])
}

const MISSING_BODY: &str = "opaque definition supplies no evidence for closed replay under first";

fn telescope(binders: &[Item], result: &Item, slots: &[Item], locals: u64) -> Checked<String> {
    let mut out = String::new();
    for (i, ty) in binders.iter().enumerate() {
        out += &format!("(bind {} ", agda_term(ty, slots, locals + i as u64)?);
    }
    let result = agda_term(result, slots, locals + binders.len() as u64)?;
    Ok(format!("{out}(result {result}){}", ")".repeat(binders.len())))
}

fn agda_families(p: &Package) -> Checked<(String, Vec<Item>)> {
    if p.profile != "first" {
        return Err("unknown kernel profile, so replay is incomplete".into());
    }
    // Global slots in declaration order: each family, then its constructors, then the definitions.
    let mut slots = Vec::new();
    let mut declarations = String::new();
    for (n, family) in p.families.iter().enumerate() {
        let binders = list(&family[0])?;
        let header = telescope(binders, &family[1], &slots, 0)?;
        slots.push(node(10, vec![Uint(n as u64)]));
        let mut constructors = String::new();
        for (k, rest) in keyed(&family[2])? {
            let [Uint(0), Text(name)] = list(k)? else { return Err("text key expected".into()) };
            let fields = telescope(list(&rest[0])?, &rest[1], &slots, binders.len() as u64)?;
            constructors += &format!("(keyed {} {fields}) ∷ ", agda_text(name));
        }
        for (k, _) in keyed(&family[2])? {
            slots.push(node(11, vec![Uint(n as u64), k.clone()]));
        }
        declarations += &format!("(decl {header} ({constructors}[])) ∷ ");
    }
    Ok((declarations, slots))
}

/// Keep both parts of form 4. Agda infers the codomain under the written binder.
fn to_agda(p: &Package) -> Checked<String> {
    let (declarations, mut slots) = agda_families(p)?;
    let mut out = format!("Packages.package ({declarations}[]) ");
    let emit = |t: &Item, slots: &[Item]| render_term(t, slots, 0, Syntax::Package);
    for (n, definition) in p.definitions.iter().enumerate() {
        let [ty, body] = &definition[..] else { return Err(MISSING_BODY.into()) };
        out += &format!("(Wire.Let {} {} ", emit(ty, &slots)?, emit(body, &slots)?);
        slots.push(node(1, vec![Uint(n as u64)]));
    }
    let claim = emit(&p.claim, &slots)?;
    let evidence = emit(&p.evidence, &slots)?;
    Ok(format!("{out}(Wire.Let {claim} {evidence} (Wire.var 0)){}", ")".repeat(p.definitions.len())))
}

/// Literals a reader accepts, then literals it rejects.
fn literal_cases() -> (Vec<(Item, Item)>, Vec<(Item, Item)>) {
    let carrier = |parts: &[u64]| Array(parts.iter().map(|p| Uint(*p)).collect());
    let int = |case: u64, n: u64| Array(vec![Uint(case), Uint(n)]);
    let rat = |case: u64, p: u64, q: u64| Array(vec![int(case, p), Uint(q)]);
    let boundary = Bytes(vec![1, 0, 0, 0, 0, 0, 0, 0, 0]);
    let large_int = |case| Array(vec![Uint(case), boundary.clone()]);
    let half_power = |case| (carrier(&[2]), Array(vec![large_int(case), Uint(2)]));
    let float = Bytes(vec![0x7f, 0xc0, 0, 1]); // a NaN with a payload is a value
    let accepted = [
        (carrier(&[0]), Uint(4)),
        (carrier(&[0]), Uint(u64::MAX)),
        (carrier(&[0]), boundary.clone()), // 2^64
        (carrier(&[1]), int(0, 0)),
        (carrier(&[1]), int(1, u64::MAX)),
        (carrier(&[1]), large_int(1)),
        (carrier(&[1]), int(1, 0)),    // -1
        (carrier(&[2]), rat(0, 0, 1)), // zero has denominator 1
        (carrier(&[2]), rat(1, 2, 4)), // -3/4
        (carrier(&[3, 8, 0]), Uint(255)),
        (carrier(&[3, 8, 1]), int(1, 127)), // -128
        (carrier(&[3, 64, 0]), Uint(u64::MAX)),
        (carrier(&[4]), Text("\u{feff}é".into())),
        (carrier(&[5]), Bytes(vec![0x5c, 0x6e, 0])),
        (carrier(&[6]), Bytes(vec![0xff, 0])),
        (carrier(&[6]), Bytes(vec![0])),
        (carrier(&[7, 32]), float.clone()),
        half_power(1), // -(2^64 + 1) / 2
        (carrier(&[3, 8, 1]), int(0, 127)),
        (carrier(&[3, 16, 0]), Uint(256)),
        (carrier(&[3, 32, 0]), Uint(256)),
        (carrier(&[7, 64]), Bytes(vec![0x80, 0, 0, 0, 0, 0, 0, 0])), // negative zero
    ];
    let rejected = [
        (carrier(&[0]), Bytes(vec![0, 1, 0, 0, 0, 0, 0, 0, 0, 0])), // redundant zero before 2^64
        (carrier(&[0]), Bytes(vec![0xff; 8])),
        (carrier(&[1]), int(2, 0)),
        (carrier(&[1]), Array(vec![Uint(1)])),
        (carrier(&[1]), Array(vec![Uint(1), Bytes(vec![0xff; 8])])),
        (carrier(&[2]), rat(0, 2, 4)),
        (carrier(&[2]), rat(0, 0, 2)),
        (carrier(&[2]), rat(0, 1, 0)),
        (carrier(&[3, 8, 0]), Uint(256)),
        (carrier(&[3, 8, 1]), int(0, 128)),
        (carrier(&[3, 8, 1]), int(1, 128)),
        (carrier(&[3, 24, 0]), Uint(1)),
        (carrier(&[5]), Text("bytes".into())),
        (carrier(&[6]), Bytes(vec![])),
        (carrier(&[6]), Bytes(vec![0x41, 0, 0x42, 0])),
        (carrier(&[7, 64]), float),
        (carrier(&[8]), Uint(0)),
        half_power(0), // 2^64 / 2
    ];
    let mut accepted = accepted.to_vec();
    for width in [8, 16, 32, 64] {
        accepted.push((carrier(&[3, width, 1]), int(1, 0))); // -1 at each width
    }
    (accepted, rejected.to_vec())
}

/// An Agda module that asks the literal fixtures for the verdict this reader gave.
/// Rust alone checks malformed shapes that cannot reach a typed validator.
fn literal_checks() -> String {
    let nats = |b: &[u8]| b.iter().map(|b| format!("{b} ∷ ")).collect::<String>() + "[]";
    let natural = |n: &Item| match n {
        Uint(n) => Some(format!("N.small {n}")),
        Bytes(b) => Some(format!("N.large ({})", nats(b))),
        _ => None,
    };
    let check = |carrier: &Item, payload: &Item| -> Option<(String, &'static str)> {
        let mut proof = "refl";
        let expression = match (list(carrier).ok()?, payload) {
            ([Uint(0)], n) => format!("isJust ({})", natural(n)?),
            ([Uint(1)], Array(i)) => match &i[..] {
                [Uint(case), n] => format!("isJust (N.signedCase {case} ({}))", natural(n)?),
                _ => return None,
            },
            ([Uint(2)], Array(pair)) => match &pair[..] {
                [p, Uint(q)] => match list(p).ok()? {
                    [Uint(case @ (0 | 1)), Uint(n)] => format!("isJust (R.decode (R.{} {n}) {q})", if *case == 0 { "nonnegative" } else { "negative" }),
                    [Uint(case @ (0 | 1)), Bytes(digits)] => format!("B.check {} ({}) {q}", *case == 1, nats(digits)),
                    _ => return None,
                },
                _ => return None,
            },
            ([Uint(3), Uint(64), Uint(0)], Uint(n @ u64::MAX)) => {
                proof = "P.all-ones";
                format!("P.accepts 63 {n}")
            }
            ([Uint(3), Uint(w @ (8 | 16 | 32 | 64)), Uint(0)], Uint(n)) =>
                format!("isJust (W.readU {} (R.nonnegative {n}))", w - 1),
            ([Uint(3), Uint(w @ (8 | 16 | 32 | 64)), Uint(1)], Array(i)) => match &i[..] {
                [Uint(case @ (0 | 1)), Uint(n)] => {
                    let sign = if *case == 0 { "nonnegative" } else { "negative" };
                    let read = format!("W.readS {} (R.{sign} {n})", w - 1);
                    if *case == 1 && *n == 0 {
                        format!("P.hasBits ({read}) {}", u64::MAX >> (64 - w))
                    } else {
                        format!("isJust ({read})")
                    }
                }
                _ => return None,
            },
            ([Uint(7), Uint(w @ (32 | 64))], Bytes(b)) => {
                let read = format!("P.fromBytes W.binary{w} ({})", nats(b));
                if b.len() as u64 * 8 == *w {
                    let hex = b.iter().map(|d| format!("{d:02x}")).collect::<String>();
                    format!("P.hasBits ({read}) 0x{hex}")
                } else {
                    format!("isJust ({read})")
                }
            }
            ([Uint(4)], Text(t)) => format!("isJust (S.Text.replay ({}[]))", t.chars().map(|c| format!("{} ∷ ", c as u32)).collect::<String>()),
            ([Uint(5)], Bytes(b)) => format!("isJust (S.Bytes.replay ({}))", nats(b)),
            ([Uint(6)], Bytes(b)) => format!("cstring ({})", nats(b)),
            _ => return None,
        };
        Some((expression, proof))
    };
    let mut module = String::from(
        "{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}\n\nmodule PackageLiterals where\n\n\
         open import Agda.Builtin.Bool using (Bool; true; false)\nopen import Agda.Builtin.Equality using (_≡_; refl)\n\
         open import Agda.Builtin.List using (List; []; _∷_)\nopen import Agda.Builtin.Maybe using (Maybe; just; nothing)\n\
         open import Agda.Builtin.Nat using (Nat)\nimport RationalLiteral as R\nimport RationalBytes as B\nimport WordCarriers as W\nimport PackageWords as P\n\
         import IntegerProfile\nmodule N = IntegerProfile.Payload\n\
         import SequenceLiterals as S\nimport CStringLiteral as C\n\n\
         open P using (isJust)\n\n\
         cstring : List Nat → Bool\ncstring ns with S.Bytes.replay ns\n... | nothing = false\n... | just bytes = isJust (C.replay bytes)\n",
    );
    let (accepted, rejected) = literal_cases();
    for (n, (carrier, payload)) in accepted.iter().chain(&rejected).enumerate() {
        let verdict = literal(carrier, payload).is_ok();
        if let Some((expression, proof)) = check(carrier, payload) {
            module += &format!("\ncase{n} : {expression} ≡ {verdict}\ncase{n} = {proof}\n");
        } else {
            assert!(!verdict, "missing Agda case for {carrier:?} {payload:?}");
        }
    }
    let name = "\x001\x00ae\u{301}\"\\\t\u{7f}\u{10ffff}";
    let chars = name.chars().map(|c| format!("primNatToChar {} ∷ ", u32::from(c))).collect::<String>();
    module += &format!(
        "\nopen import Agda.Builtin.Char using (primNatToChar)\nopen import Agda.Builtin.String using (primStringToList)\n\
         spelling : primStringToList {} ≡ ({chars}[])\nspelling = refl\n", agda_text(name));
    module
}

// The root keeps its own claim and evidence, and every imported declaration.
fn import_checks() {
    let (base, client) = split_identity();
    let mut lib = unpack(decode(&base).unwrap());
    let mut root = unpack(decode(&client).unwrap());
    let pin = |root: &[Item], source: &[u8]| {
        let mut pinned = root.to_vec();
        pinned[3] = Array(vec![Bytes(sha256(source).to_vec())]);
        bytes(&Array(pinned))
    };
    let emit = |name: &str, input: &[u8]| {
        println!("  {name} = {}", to_agda(&read(input).unwrap()).unwrap());
    };

    // Same claim U 1. Replace the final witness U 0 by U 1.
    let mut wrong = lib.clone();
    wrong[7] = wrong[6].clone();
    let wrong = bytes(&Array(wrong));
    assert!(link(&client, &|_| Some(wrong.clone())).unwrap_err().contains("digest differs"));
    emit("badWitness", &link(&wrong, &|_| None).unwrap());
    let used = link(&pin(&root, &wrong), &|_| Some(wrong.clone())).unwrap();
    assert_eq!(used, closed_identity());

    // The client now proves U 0 : U 1 without mentioning identity.
    root[6..].clone_from_slice(&lib[6..]);
    let unused = |name, source: &[u8]| {
        let middle = pin(&root, source);
        let top = pin(&root, &middle);
        let resolve = |digest: &[u8]| [middle.as_slice(), source].into_iter()
            .find(|b| sha256(b) == digest).map(<[u8]>::to_vec);
        let joined = link(&middle, &resolve).unwrap();
        assert_eq!(joined, source);
        assert_eq!(link(&top, &resolve).unwrap(), joined);
        emit(name, &joined);
    };
    unused("unused", &base);
    let changed = unpack(decode(&identity_with_domain(1)).unwrap());
    // Use the definition's type and lambda directly, with no declarations in scope.
    for (name, package) in [("direct", &lib), ("wrongDomain", &changed)] {
        let mut bare = package[..4].to_vec();
        bare.extend([Array(vec![]), Array(vec![])]);
        let [definition] = list(&package[5]).unwrap() else { unreachable!() };
        bare.extend_from_slice(list(definition).unwrap());
        emit(name, &bytes(&Array(bare)));
    }
    let u = |n| node(2, vec![Uint(n)]);
    let def = |i| node(1, vec![Uint(i)]);
    let var = |i| node(0, vec![Uint(i)]);
    let [entry] = list(&lib[5]).unwrap() else { unreachable!() };
    let [ty, witness] = list(entry).unwrap() else { unreachable!() };
    let [other] = list(&changed[5]).unwrap() else { unreachable!() };
    let [_, wrong_domain] = list(other).unwrap() else { unreachable!() };
    let package = |definitions, claim, evidence| {
        let mut p = lib[..4].to_vec();
        p.extend([Array(vec![]), Array(definitions), claim, evidence]);
        bytes(&Array(p))
    };
    let lam = |a, b| node(4, vec![a, b]);
    let call = |f, a| node(5, vec![f, a]);
    let id = || lam(u(1), var(0));
    let arrow = || node(3, vec![u(0), u(0)]);
    emit("inlineId", &package(vec![], u(1), call(id(), u(0))));
    emit("badArgument", &package(vec![], u(1), call(lam(u(0), var(0)), u(0))));
    emit("discarded", &package(vec![], u(1), call(lam(u(1), u(0)), call(u(0), u(0)))));
    emit("dependent", &package(vec![], arrow(), call(lam(u(1), lam(var(0), var(0))), u(0))));
    emit("computed", &package(vec![], call(id(), arrow()), lam(u(0), var(0))));
    let local_ty = node(6, vec![u(1), arrow(),
        node(6, vec![var(0), lam(u(0), var(0)), var(0)])]);
    emit("localType", &package(vec![], arrow(), local_ty));

    emit("passed", &package(vec![], arrow(), call(lam(arrow(), var(0)), lam(u(0), var(0)))));
    emit("badBodyType", &package(vec![], arrow(), lam(u(0), call(var(0), var(0)))));
    emit("badBinder", &package(vec![], u(1), lam(call(u(0), u(0)), u(0))));
    let bound = node(6, vec![u(1), u(0), node(6, vec![var(0), var(1), var(0)])]);
    emit("localResult", &package(vec![], arrow(), lam(u(0), bound)));

    let function = node(6, vec![call(id(), arrow()), lam(u(0), var(0)), call(var(0), var(1))]);
    emit("bodyCall", &package(vec![], arrow(), lam(u(0), function)));

    // T and F are both types in U 1. The result refers to one of them under two binders.
    for (name, result, index) in [("firstType", 0, 1), ("nextType", 1, 1), ("secondValue", 1, 0)] {
        let defs = vec![Array(vec![u(1), u(0)]), Array(vec![u(1), arrow()])];
        let claim = node(3, vec![def(0), node(3, vec![def(1), def(result)])]);
        emit(name, &package(defs, claim, lam(def(0), lam(def(1), var(index)))));
    }

    let aliases = |i| vec![Array(vec![u(i), ty.clone()]), Array(vec![u(1), def(0)])];
    emit("aliasChain", &package(aliases(1), def(1), witness.clone()));
    emit("badAlias", &package(aliases(0), def(1), witness.clone()));
    emit("badLambda", &package(aliases(1), def(1), wrong_domain.clone()));

    // An alias can hide the product of a definition or a local initializer too.
    let mut defs = aliases(1);
    defs.push(Array(vec![def(1), witness.clone()]));
    emit("defined", &package(defs, def(1), def(2)));
    let local = node(6, vec![def(1), witness.clone(), var(0)]);
    emit("localProof", &package(aliases(1), def(1), local));
    let outer = node(3, vec![u(0), def(1)]);
    let wrapped = node(4, vec![u(0), witness.clone()]);
    emit("nested", &package(aliases(1), outer, wrapped));

    // An earlier import shifts both the referenced alias and its target by one slot.
    let first = package(vec![Array(vec![u(1), u(0)])], u(1), u(0));
    let second = package(aliases(1), u(1), u(0));
    let sources = [&first, &second];
    let mut client = lib[..3].to_vec();
    client.push(Array(sources.iter().map(|p| Bytes(sha256(p).to_vec())).collect()));
    client.extend([Array(vec![]), Array(vec![]), node(16, vec![Uint(1), Uint(1)]), witness.clone()]);
    let linked = link(&bytes(&Array(client)), &|hash| sources.into_iter()
        .find(|p| sha256(p) == hash).cloned()).unwrap();
    emit("linkedAlias", &linked);

    let mut constant = lib[..4].to_vec();
    constant.extend([Array(vec![]), Array(vec![]), node(3, vec![u(0), u(1)]), node(4, vec![u(1), u(0)])]);
    emit("unusedDomain", &bytes(&Array(constant)));

    lib[5] = changed[5].clone();
    unused("badBody", &bytes(&Array(lib)));
}

// Pass a local definition to the imported theorem, then check the joined claim.
fn premise_clients(producer: &[u8]) {
    let family = |i| node(14, vec![Uint(0), Uint(i)]);
    let ctor = |i, k: &str| node(15, vec![Uint(0), Uint(i), node(0, vec![Text(k.into())])]);
    let zero = ctor(0, "Zero");
    let one = app(ctor(0, "Next"), vec![zero.clone()]);
    let p = |n| app(family(1), vec![family(0), zero.clone(), n]);
    let constant = node(4, vec![family(0), app(ctor(1, "Refl"), vec![family(0), zero.clone()])]);
    let arrow = |n| node(3, vec![family(0), p(n)]);
    for (name, n, h) in [
        ("zeroUse", zero.clone(), vec![arrow(zero.clone()), constant.clone()]),
        ("oneUse", one.clone(), vec![arrow(zero.clone()), constant]),
        ("opaque", one.clone(), vec![arrow(one)]),
    ] {
        let evidence = app(node(16, vec![Uint(0), Uint(0)]), vec![n.clone(), node(1, vec![Uint(0)])]);
        let mut bytes = Vec::new();
        encode(&Array(vec![
            Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(vec![Bytes(sha256(producer).to_vec())]),
            Array(vec![]), Array(vec![Array(h)]), p(n), evidence,
        ]), &mut bytes);
        let joined = link(&bytes, &|_| Some(producer.to_vec())).unwrap();
        let result = to_agda(&read(&joined).unwrap());
        if name == "opaque" {
            assert_eq!(result.unwrap_err(), MISSING_BODY);
        } else {
            println!("  {name} = {}", result.unwrap());
        }
    }
}

#[path = "proof-records.rs"]
mod records;
#[path = "proof-sites.rs"]
mod sites;

fn main() {
    if std::env::args().any(|a| a == "--site-checks") {
        return sites::checks();
    }
    if std::env::args().any(|a| a == "--import-checks") {
        return import_checks();
    }
    if std::env::args().any(|a| a == "--record-checks") {
        return records::checks();
    }
    let mut bytes = closed_identity();
    if std::env::args().any(|a| a == "--linked") {
        // Start from the client package and fetch its import by digest.
        let (base, client) = split_identity();
        bytes = link(&client, &|digest| (sha256(&base)[..] == digest[..]).then(|| base.clone())).unwrap();
    }
    if std::env::args().any(|a| a == "--one") {
        bytes = numeral_identity(1);
    }
    if std::env::args().any(|a| a == "--changed-domain") {
        bytes = identity_with_domain(1);
    }
    if std::env::args().any(|a| a == "--premise-checks") {
        // P n = Same Unary Zero n. Export (n : Unary) -> (Unary -> P n) -> P n.
        let mut package = unpack(decode(&closed_identity()).unwrap());
        let var = |i| node(0, vec![Uint(i)]);
        let unary = node(10, vec![Uint(0)]);
        let zero = node(11, vec![Uint(0), node(0, vec![Text("Zero".into())])]);
        let p = |n| app(node(10, vec![Uint(1)]), vec![unary.clone(), zero.clone(), n]);
        let premise = node(3, vec![unary.clone(), p(var(1))]);
        let ty = node(3, vec![unary.clone(), node(3, vec![premise.clone(), p(var(1))])]);
        let call = node(5, vec![var(0), zero.clone()]);
        for (name, domain, result, claim) in [
            ("given", premise.clone(), call.clone(), ty.clone()),
            ("function", premise.clone(), var(0), ty.clone()),
            ("guessed", premise.clone(), package[7].clone(), ty.clone()),
            ("narrowed", node(3, vec![unary.clone(), p(zero.clone())]), call.clone(), ty.clone()),
            ("omitted", premise, call, node(3, vec![unary.clone(), p(var(0))])),
        ] {
            let body = node(4, vec![unary.clone(), node(4, vec![domain, result])]);
            package[5] = Array(vec![Array(vec![ty.clone(), body])]);
            package[6] = claim;
            package[7] = node(1, vec![Uint(0)]);
            let mut input = Vec::new();
            encode(&Array(package.clone()), &mut input);
            println!("  {name} = {}", to_agda(&read(&input).unwrap()).unwrap());
            if name == "given" { premise_clients(&input); }
        }
        return;
    }
    if std::env::args().any(|a| a == "--level-checks") {
        let last = decode(&[0x82, 2, 0x1b, 255, 255, 255, 255, 255, 255, 255, 255]).unwrap();
        println!("  lastDirect = {}", agda_term(&last, &[], 0).unwrap());
        for (name, i) in [("atParameter", 1), ("atIndex", 0), ("atFunction", 2), ("atZero", 3)] {
            println!("  {name} = {}", successor_level(i).unwrap());
        }
        // let x : Nat = value in S arg. Only arg and the successor lie under x.
        for (name, value, arg) in [("ignoreIndex", 0, 2), ("useIndex", 0, 0), ("ignoreFunction", 2, 2)] {
            let input = [0x82, 20, 0x84, 6, 0x82, 0, 4, 0x82, 0, value, 0x83, 5, 0x82, 0, 3, 0x82, 0, arg];
            println!("  {name} = {}", header_level(&input).unwrap());
        }
        let var = |i| node(0, vec![Uint(i)]);
        let compact = |n| node(19, vec![Array(vec![Uint(0)]), Uint(n)]);
        let app = |i, t| node(5, vec![var(i), t]);
        for (name, term) in [
            ("inValue", node(6, vec![var(4), compact(1), app(3, var(0))])),
            ("explicitOne", node(6, vec![var(4), app(2, var(3)), app(3, var(0))])),
            ("inBody", node(6, vec![var(4), compact(0), compact(2)])),
            ("inCall", app(2, compact(1))),
            ("wrongAnnotation", node(6, vec![node(2, vec![Uint(0)]), compact(1), app(3, var(2))])),
        ] {
            let mut input = Vec::new();
            encode(&node(20, vec![term]), &mut input);
            let level = scoped_level(&input).unwrap();
            println!("  {name} = {}", level_fragment(&level).unwrap());
        }
        // No package declaration supplies Nat. Only the body sees the local type X.
        let universe = |k| node(2, vec![Uint(k)]);
        for (name, annotation, claim) in [("closed", 1, 3), ("badLocal", 0, 3), ("tooHigh", 1, 4)] {
            let level = node(6, vec![universe(annotation), universe(0), compact(2)]);
            let mut input = Vec::new();
            encode(&Array(vec![
                Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(vec![]),
                Array(vec![]), Array(vec![]), universe(claim), node(20, vec![level]),
            ]), &mut input);
            let p = read(&input).unwrap();
            assert_eq!(p.profile, "first");
            assert!(p.families.is_empty() && p.definitions.is_empty());
            let [Uint(20), level] = list(&p.evidence).unwrap() else { unreachable!() };
            println!("  {name}Claim = {}", agda_term(&p.claim, &[], 0).unwrap());
            println!("  {name}Level = {}", level_fragment(level).unwrap());
        }
        // The family arrives before the split. Under k, u is slot 2 and len is slot 1.
        let e = || app(2, var(1));
        let discard = |x| node(6, vec![var(5), x, var(3)]);
        let bind_id = |domain, body| node(6, vec![
            node(3, vec![var(0), var(1)]), node(4, vec![domain, var(0)]), var(body),
        ]);
        let let_at = |s, value, body| node(6, vec![node(20, vec![s]), value, body]);
        let alias = |s, body| let_at(s, var(0), body);
        let arrow = |a, b| node(3, vec![a, b]);
        let endo = |i| arrow(var(i), var(i + 1));
        let small = || node(2, vec![Uint(0)]);
        let fixed_use = || node(6, vec![small(), var(0), var(5)]);
        let bind_a = |level, body| node(6, vec![node(2, vec![Uint(level)]), var(0), var(body)]);
        for (name, family) in [
            ("tele", tele(e(), var(2), var(3))),
            ("teleZero", tele(e(), var(4), var(3))),
            ("teleLen", tele(e(), var(1), var(3))),
            ("teleLocal", tele(e(), var(0), var(3))),
            ("teleTail", tele(e(), var(2), var(1))),
            ("teleReset", tele(e(), var(2), var(5))),
            ("teleNext", tele(e(), var(2), app(4, var(3)))),
            ("teleReduce", tele(e(), var(2), node(6, vec![var(6), var(2), var(4)]))),
            ("teleA", tele(e(), var(4), bind_a(0, 4))),
            ("teleLetA", tele(e(), node(6, vec![var(5), var(1), var(5)]), bind_a(0, 4))),
            ("teleReturnLen", tele(e(), var(4), bind_a(0, 3))),
            ("teleLargeA", tele(app(2, e()), app(3, var(4)), bind_a(1, 4))),
            ("teleMisreadA", tele(app(2, e()), app(3, var(4)), bind_a(0, 4))),
            ("teleOpenA", tele(e(), var(2), bind_a(0, 4))),
            ("teleAlias", tele(e(), var(2), alias(var(3), var(4)))),
            ("teleAliasId", tele(e(), var(2), alias(var(3), bind_id(var(1), 5)))),
            ("teleAliasBadId", tele(e(), var(2), alias(var(3), bind_id(var(7), 5)))),
            ("teleAliasFixed", tele(e(), var(4), alias(var(5), var(4)))),
            ("teleAliasHigh", tele(app(2, e()), app(3, var(2)), alias(app(4, var(3)), var(4)))),
            ("teleAliasBad", tele(e(), var(2), alias(var(4), var(4)))),
            ("teleAliasLen", tele(e(), var(2), alias(var(3), var(3)))),
            ("teleAliasZero", tele(e(), var(2), alias(var(5), var(4)))),
            ("teleAliasNext", tele(e(), var(2), alias(app(4, var(3)), var(4)))),
            ("teleAliasLet", tele(e(), var(2), alias(node(6, vec![var(6), var(2), var(4)]), var(4)))),
            ("teleEndo", tele(e(), var(2), let_at(var(3), endo(0), bind_id(endo(1), 5)))),
            ("teleEndoLen", tele(e(), var(2), let_at(var(3), endo(0), bind_id(endo(1), 4)))),
            ("teleEndoFixed", tele(e(), var(4), let_at(var(5), endo(0), fixed_use()))),
            ("teleEndoOpen", tele(e(), var(2), let_at(var(3), endo(0), fixed_use()))),
            ("teleCapture", tele(e(), var(2), let_at(var(3), arrow(var(0), var(0)), var(4)))),
            ("teleFromNat", tele(e(), var(2), let_at(var(3), arrow(var(6), var(1)), var(4)))),
            ("teleToNat", tele(e(), var(2), let_at(var(3), arrow(var(0), var(7)), var(4)))),
            ("teleToSort", tele(e(), var(2), let_at(var(3), arrow(var(0), small()), var(4)))),
            ("teleRaised", tele(app(2, e()), app(3, var(2)),
                let_at(app(4, var(3)), arrow(var(0), small()), var(4)))),
            ("teleId", tele(e(), var(2), bind_id(var(0), 4))),
            ("teleIdLen", tele(e(), var(2), bind_id(var(0), 3))),
            ("teleIdWrong", tele(e(), var(4), bind_id(var(6), 4))),
            ("teleNotNat", tele(e(), var(5), var(3))),
            ("teleHigh", tele(e(), app(3, var(2)), var(3))),
            ("teleDrop", tele(e(), discard(var(1)), var(3))),
            ("teleWrong", tele(e(), discard(var(3)), var(3))),
            ("teleSmall", tele(app(2, var(3)), var(2), var(3))),
        ] {
            let mut input = Vec::new();
            encode(&family, &mut input);
            println!("  {name} = {}", tele_fragment(&input).unwrap());
        }
        return;
    }
    if std::env::args().any(|a| a == "--literal-checks") {
        return print!("{}", literal_checks());
    }
    if std::env::args().any(|a| a == "--agda") {
        println!("{}", to_agda(&read(&bytes).unwrap()).unwrap());
    } else {
        println!("{}", bytes.iter().map(|b| format!("{b:02x}")).collect::<String>());
    }
}

#[cfg(any(test, proof_positions_wasm))]
mod tests {
    use super::*;

    #[test]
    fn one_encoding_for_each_value() {
        let package = closed_identity();
        let value = decode(&package).unwrap();
        assert_eq!(bytes(&value), package);
        assert_eq!(package.len(), 195);
        for n in [0, 23, 24, 255, 256, 65535, 65536, u64::from(u32::MAX), 1 << 32, u64::MAX] {
            assert_eq!(decode(&bytes(&Uint(n))), Ok(Uint(n)));
        }
        assert_eq!(bytes(&Uint(u64::MAX)), [0x1b, 255, 255, 255, 255, 255, 255, 255, 255]);
        assert_eq!(bytes(&Bytes(vec![1, 0, 0, 0, 0, 0, 0, 0, 0])), [0x49, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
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
    #[cfg(test)]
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
    fn spelling_of_constructor_keys() {
        for (name, expected) in [
            ("", ""),
            ("=#", "=#"),
            ("\x001", r"\x0\x31"),
            ("\x00a", r"\x0\x61"),
            ("\x01", r"\x1"),
            ("e\u{301}", r"\x65\x301"),
            ("é", r"\xe9"),
            ("\"\\", r"\x22\x5c"),
        ] {
            let package = patched(&Text("Next".into()), &Text(name.into())).unwrap();
            let output = to_agda(&package).unwrap();
            assert!(output.contains(&format!("(keyed \"{expected}\" ")), "{output}");
        }
    }

    #[cfg_attr(test, test)]
    #[cfg_attr(proof_positions_wasm, no_mangle)]
    fn direct_evidence_under_a_binder() {
        let mut p = unpack(decode(&closed_identity()).unwrap());
        let unary = node(10, vec![Uint(0)]);
        let zero = node(11, vec![Uint(0), node(0, vec![Text("Zero".into())])]);
        p[6] = node(3, vec![unary.clone(), unary.clone()]);
        p[7] = node(4, vec![unary.clone(), zero]);
        let printed = to_agda(&read(&bytes(&Array(p.clone()))).unwrap()).unwrap();
        // The declaration slots stay fixed even under binders.
        assert!(printed.ends_with("(Wire.Let (Wire.Pi (Wire.global 0) (Wire.global 0)) (Wire.Lam (Wire.global 0) (Wire.global 1)) (Wire.var 0)))"));
        // An alias adds a slot. Its product never becomes part of the lambda.
        let ty = std::mem::replace(&mut p[6], node(1, vec![Uint(1)]));
        let Array(ds) = &mut p[5] else { unreachable!() };
        ds.push(Array(vec![node(2, vec![Uint(0)]), ty]));
        let aliased = to_agda(&read(&bytes(&Array(p.clone()))).unwrap()).unwrap();
        assert!(aliased.ends_with("(Wire.Let (Wire.global 6) (Wire.Lam (Wire.global 0) (Wire.global 1)) (Wire.var 0))))"));

        // A type mismatch still reaches the checker.
        p[7] = node(4, vec![unary, p[7].clone()]);
        let nested = to_agda(&read(&bytes(&Array(p))).unwrap()).unwrap();
        assert!(nested.contains("(Wire.Lam (Wire.global 0) (Wire.Lam (Wire.global 0) (Wire.global 1)))"));
    }

    #[test]
    fn lambdas_share_the_print_limit() {
        let u = node(2, vec![Uint(1)]);
        let id = node(4, vec![u.clone(), node(0, vec![Uint(0)])]);
        let call = app(id, vec![u]);
        let render = |depth, mut left| print_term(&call, &[], 0, Syntax::Package, depth, &mut left);
        assert_eq!(render(3, 5).unwrap(), "(Wire.App (Wire.Lam (Wire.U 1) (Wire.var 0)) (Wire.U 1))");
        assert_eq!(render(3, 4).unwrap_err(), PRINT_EXHAUSTED);
        assert_eq!(render(2, 5).unwrap_err(), PRINT_EXHAUSTED);
    }

    #[test]
    fn repeated_type_references_stay_shared() {
        let u = |n| node(2, vec![Uint(n)]);
        let def = |i| node(1, vec![Uint(i)]);
        let mut definitions = vec![Array(vec![u(1), u(0)])];
        for i in 0..40 {
            definitions.push(Array(vec![u(1), node(3, vec![def(i), def(i)])]));
        }
        let id = node(4, vec![def(39), node(0, vec![Uint(0)])]);
        let input = bytes(&Array(vec![
            Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(vec![]),
            Array(vec![]), Array(definitions), def(40), id,
        ]));
        assert_eq!(input.len(), 557);
        let printed = to_agda(&read(&input).unwrap()).unwrap();
        assert_eq!(printed.matches("Wire.Pi").count(), 40);
        assert_eq!(printed.matches("Wire.global").count(), 82);
    }

    #[test]
    fn numerals() {
        let whole = to_agda(&read(&closed_identity()).unwrap()).unwrap();
        assert_eq!(to_agda(&read(&numeral_identity(0)).unwrap()).unwrap(), whole);
        let three = to_agda(&read(&numeral_identity(3)).unwrap()).unwrap();
        assert!(three.ends_with("(Wire.App (Wire.global 2) (Wire.App (Wire.global 2) (Wire.App (Wire.global 2) (Wire.global 1))))) (Wire.var 0)))"), "{three}");
        let limit = to_agda(&read(&numeral_identity(65_536)).unwrap()).unwrap();
        assert_eq!(limit.len(), whole.len() + 3 * 65_536 * "(Wire.App (Wire.global 2) )".len());
        let over = read(&numeral_identity(65_537)).unwrap();
        assert!(to_agda(&over).unwrap_err().contains("incomplete"));
        // A large numeral stays small in the package. This reader does not expand it.
        let large = numeral_identity(u64::MAX);
        assert_eq!(large.len(), numeral_identity(3).len() + 3 * 8);
        assert!(to_agda(&read(&large).unwrap()).unwrap_err().contains("incomplete"));
        let mut package = unpack(decode(&closed_identity()).unwrap());
        let unary = node(10, vec![Uint(0)]);
        package[7] = node(18, vec![unary.clone(), unary, Uint(1)]);
        assert!(read(&bytes(&Array(package))).unwrap_err().contains("two constructors"));
    }

    // Reading validates the evidence's encoding and scope without checking its type.
    #[cfg(test)]
    fn with_evidence(term: Item) -> Checked<Package> {
        let mut package = unpack(decode(&closed_identity()).unwrap());
        package[7] = term.clone();
        let parsed = read(&bytes(&Array(package)))?;
        assert_eq!(bytes(&parsed.evidence), bytes(&term));
        Ok(parsed)
    }

    #[test]
    fn compact_literals() {
        let (accepted, rejected) = literal_cases();
        let with = |c: &Item, p: &Item| with_evidence(node(19, vec![c.clone(), p.clone()]));
        for (c, p) in &accepted {
            let package = with(c, p).unwrap_or_else(|e| panic!("{c:?} {p:?}: {e}"));
            assert!(to_agda(&package).unwrap_err().contains("incomplete"));
        }
        for (c, p) in &rejected {
            assert!(with(c, p).is_err(), "{c:?} {p:?} was accepted");
        }
        let zero = node(19, vec![Array(vec![Uint(0)]), Uint(0)]);
        let bad = node(5, vec![zero, node(0, vec![Uint(0)])]);
        assert_eq!(with_evidence(bad).unwrap_err(), "variable out of scope");
    }

    #[test]
    fn canonical_rationals_across_the_integer_boundary() {
        let rat = |case, n, q| {
            let payload = Array(vec![Array(vec![Uint(case), n]), Uint(q)]);
            with_evidence(node(19, vec![Array(vec![Uint(2)]), payload])).is_ok()
        };
        assert!(!rat(1, Uint(u64::MAX), 2)); // -(2^64) / 2
        let first = Bytes(vec![1, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(!rat(0, first.clone(), 2));
        assert!(rat(1, first, 2)); // -(2^64 + 1) / 2
        let multiple = Bytes(vec![1, 0, 0, 0, 0, 0, 0, 0, 5]); // 2^64 + 5 is divisible by 7
        assert!(!rat(0, multiple.clone(), 7));
        assert!(rat(1, multiple, 7));
        for size in [16, 32, 1024] {
            // 2^(8*size) - 1 is divisible by 2^64 - 1. Its successor is coprime.
            let digits = Bytes(vec![0xff; size]);
            assert!(!rat(0, digits.clone(), u64::MAX));
            assert!(rat(1, digits, u64::MAX));
        }
        let mut previous = vec![0xff; 16];
        previous[15] = 0xfe;
        assert!(!rat(1, Bytes(previous), u64::MAX)); // -(2^128 - 1)
        assert!(rat(0, Bytes(vec![7; 17]), 1));
        assert!(!rat(0, Bytes(vec![0; 9]), 1));
        assert!(!rat(1, Bytes(vec![1; 8]), 1));
        assert!(!rat(1, Bytes(vec![1; 9]), 0));
    }

    #[test]
    fn a_large_natural_number_key() {
        let natural = |b: Vec<u8>| Array(vec![Uint(1), Bytes(b)]);
        assert!(key(&natural(vec![1, 0, 0, 0, 0, 0, 0, 0, 0])).is_ok());
        assert!(key(&natural(vec![0, 1, 0, 0, 0, 0, 0, 0, 0])).is_err());
        assert!(key(&natural(vec![1; 8])).is_err());
        assert!(key(&Array(vec![Uint(1), Uint(u64::MAX)])).is_ok());
    }

    #[test]
    fn a_level_that_is_a_term() {
        let (unary, bound) = (node(10, vec![Uint(0)]), node(20, vec![node(0, vec![Uint(0)])]));
        // The binder supplies scope. Only a type checker can tell whether it supplies Nat.
        assert!(with_evidence(node(4, vec![unary, bound.clone()])).is_ok());
        let zero = node(11, vec![Uint(0), Array(vec![Uint(0), Text("Zero".into())])]);
        let closed = with_evidence(node(20, vec![zero])).unwrap();
        assert!(to_agda(&closed).unwrap_err().contains("requires a numeral level"));
        assert!(with_evidence(bound).unwrap_err().contains("variable out of scope"));
        assert!(with_evidence(node(2, vec![Uint(u64::MAX)])).is_ok());
        let large = Bytes(vec![1, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(with_evidence(node(2, vec![large.clone()])).is_err());
        for n in [Uint(1), large] {
            let literal = node(19, vec![Array(vec![Uint(0)]), n]);
            assert!(with_evidence(literal.clone()).is_ok());
            assert!(with_evidence(node(20, vec![literal])).unwrap_err().contains("cannot wrap a compact literal"));
        }
    }

    #[test]
    fn package_levels_cannot_name_the_profile_slots() {
        let two = node(19, vec![Array(vec![Uint(0)]), Uint(2)]);
        let binding = |ty, value, body| node(20, vec![node(6, vec![ty, value, body])]);
        let u = |k| node(2, vec![Uint(k)]);
        // The header fixture has five extra variables. A package has none.
        let escaped = binding(u(1), u(0), node(0, vec![Uint(1)]));
        assert!(scoped_level(&bytes(&escaped)).is_ok());
        assert_eq!(with_evidence(escaped).unwrap_err(), "variable out of scope");

        // Declaring Unary leaves the tag unchanged. Naming Unary takes a separate reference.
        let fragment = |term| {
            let p = with_evidence(term).unwrap();
            let [Uint(20), level] = list(&p.evidence).unwrap() else { unreachable!() };
            level_fragment(level)
        };
        assert_eq!(fragment(binding(u(1), u(0), two.clone())).unwrap(),
                   "(H.bindAt (H.ordinary (U 1)) (H.ordinary (U 0)) (H.numeral 2))");
        let unary = node(10, vec![Uint(0)]);
        assert_eq!(fragment(binding(unary, two.clone(), two)).unwrap_err(), "reference without a slot");
    }

    #[test]
    fn level_scope_before_the_parameter_split() {
        for i in 0..5 {
            assert_eq!(successor_level(i).unwrap(), format!("(App (var 2) (var {i}))"));
        }
        assert!(successor_level(5).unwrap_err().contains("variable out of scope"));
        // A valid Int, or a Nat beyond this fixture's budget, is not a small Nat.
        for literal in [
            node(19, vec![Array(vec![Uint(1)]), Array(vec![Uint(0), Uint(1)])]),
            node(19, vec![Array(vec![Uint(0)]), Uint(EXPANSION_LIMIT + 1)]),
        ] {
            let mut input = Vec::new();
            encode(&node(20, vec![node(5, vec![node(0, vec![Uint(2)]), literal])]), &mut input);
            assert!(level_fragment(&scoped_level(&input).unwrap()).unwrap_err().contains("incomplete"));
        }

        // The same global reference gains a slot only in the body.
        let global = node(10, vec![Uint(0)]);
        let binding = node(6, vec![node(2, vec![Uint(0)]), global.clone(), global.clone()]);
        assert_eq!(agda_term(&binding, &[global], 2).unwrap(), "(Let (U 0) (var 2) (var 3))");
    }

    #[test]
    fn nested_initializer_domains() {
        let g = node(10, vec![Uint(0)]);
        let x = node(0, vec![Uint(0)]);
        let value = node(4, vec![g.clone(), node(4, vec![x, g.clone()])]);
        assert_eq!(render_term(&value, &[g], 2, Syntax::Package).unwrap(),
            "(Wire.Lam (Wire.global 0) (Wire.Lam (Wire.var 0) (Wire.global 0)))");
        assert!(render_term(&value, &[], 2, Syntax::Tele).unwrap_err().contains("incomplete"));
    }

    #[test]
    fn tele_constructor_scopes() {
        let var = |i| node(0, vec![Uint(i)]);
        let example = |t, p| tele(app(var(2), vec![var(1)]), t, p);
        let read = |f: Item| tele_fragment(&bytes(&f));
        let example_u = example(var(2), var(3));
        let expected = read(example_u.clone()).unwrap();
        let mut trailing = bytes(&example_u);
        trailing.push(0);
        assert!(tele_fragment(&trailing).is_err());

        let head = node(10, vec![Uint(0)]);
        assert!(read(tele(head, var(2), var(3))).unwrap_err().contains("family reference out of scope"));
        let own = node(11, vec![Uint(0), node(0, vec![Text("End".into())])]);
        assert!(read(example(own, var(3))).unwrap_err().contains("constructors are not declared yet"));
        assert!(read(example(var(6), var(3))).unwrap_err().contains("variable out of scope"));
        assert!(read(example(var(2), var(7))).unwrap_err().contains("variable out of scope"));
        // The initializer sees the original slots. Only the body sees the new alias.
        let local = |s, v, body| example(var(2), node(6, vec![node(20, vec![s]), v, body]));
        assert!(read(local(var(7), var(0), var(4))).unwrap_err().contains("variable out of scope"));
        assert!(read(local(var(3), var(0), var(7))).is_ok());
        assert!(read(local(var(3), var(7), var(4))).unwrap_err().contains("variable out of scope"));
        let arrow = node(3, vec![var(0), var(1)]);
        assert!(read(local(var(3), arrow, var(4))).unwrap()
            .ends_with("(H.Tele.letAt (var 3) (Pi (var 0) (var 1)) (var 4))"));
        let mut family = unpack(example_u);
        let Array(constructors) = &mut family[2] else { unreachable!() };
        let entries = |cs| Array(vec![Array(vec![var(2), var(3)]), node(20, vec![var(1)]), Array(cs)]);
        let end = constructors[0].clone();
        assert!(read(entries(vec![end.clone()])).unwrap_err().contains("outside the Tele template"));
        assert!(read(entries(vec![end.clone(), end])).unwrap_err().contains("duplicate key"));
        constructors.reverse();
        assert_eq!(read(Array(family.clone())).unwrap(), expected);

        // The tail's second argument is k (1). Slot 2 names the header index.
        let Array(constructors) = &mut family[2] else { unreachable!() };
        let Array(more) = &mut constructors[0] else { unreachable!() };
        let Array(fields) = &mut more[1] else { unreachable!() };
        let Array(tail) = &mut fields[2] else { unreachable!() };
        tail[2] = var(2);
        assert!(read(Array(family)).unwrap_err().contains("outside the Tele template"));
    }

    #[cfg(test)]
    fn hex(digest: Digest) -> String {
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn package_bytes(
        imports: &[&[u8]], families: Vec<Item>, definitions: Vec<Item>, claim: Item, proof: Item,
    ) -> Vec<u8> {
        let digests = imports.iter().map(|p| Bytes(sha256(p).to_vec())).collect();
        bytes(&Array(vec![
            Text("sigmal-proof".into()), Uint(1), Text("first".into()), Array(digests),
            Array(families), Array(definitions), claim, proof,
        ]))
    }

    #[test]
    fn joined_positions_follow_the_import_lists() {
        let key = |s: &str| node(0, vec![Text(s.into())]);
        let u = |i| node(2, vec![Uint(i)]);
        let def = |i| node(1, vec![Uint(i)]);
        let family = |i| node(10, vec![Uint(i)]);
        let single = |name, i| {
            let ctor = Array(vec![key(name), Array(vec![]), family(i)]);
            Array(vec![Array(vec![]), u(0), Array(vec![ctor])])
        };
        let imported = |i| node(14, vec![Uint(i), Uint(0)]);
        let value = |i, n| node(16, vec![Uint(i), Uint(n)]);
        let seed = Array(vec![family(0), node(11, vec![Uint(0), key("Seed")])]);
        let ty = Array(vec![u(1), u(0)]);
        let common = package_bytes(&[], vec![single("Seed", 0)], vec![seed.clone()], u(1), u(0));
        let side = package_bytes(&[], vec![], vec![ty.clone()], u(1), u(0));
        let left = package_bytes(&[&common, &side], vec![single("L", 0)],
            vec![Array(vec![imported(0), value(0, 0)])], u(1), u(0));
        let right = package_bytes(&[&side, &common], vec![single("R", 0)], vec![
            Array(vec![u(1), value(0, 0)]),
            Array(vec![imported(1), node(15, vec![Uint(1), Uint(0), key("Seed")])]),
        ], u(1), u(0));

        let sources = [&right, &common, &side, &left];
        let reads = std::cell::Cell::new(0);
        let resolve = |hash: &[u8]| {
            reads.set(reads.get() + 1);
            sources.into_iter().find(|p| sha256(p) == hash).cloned()
        };
        let root = |imports: &[&[u8]], right, left| package_bytes(imports, vec![],
            vec![Array(vec![imported(3), value(left, 0)])], imported(3), value(right, 1));
        let alias = |i| Array(vec![u(1), def(i)]);
        let copy = |i| Array(vec![family(0), def(i)]);

        // Common, Side, Left, Right, root. Both occurrences of Left name the same definition.
        let a: &[&[u8]] = &[&left, &right, &left, &common];
        let expected = package_bytes(&[], vec![single("Seed", 0), single("L", 1), single("R", 2)],
            vec![seed.clone(), ty.clone(), copy(0), alias(1), seed.clone(), copy(2)], family(0), def(4));
        assert_eq!(hex(sha256(&expected)), "0010e4835e8dbd54bebfc22e4836a341b55178579f297bc66c099f3df6179f4d");
        for position in [0, 2] {
            assert_eq!(link(&root(a, 1, position), &resolve).unwrap(), expected);
            assert_eq!(reads.replace(0), 4);
        }
        assert_eq!(link(&expected, &|_| unreachable!()).unwrap(), expected);
        assert_eq!(link(&root(a, 1, 4), &resolve).unwrap_err(), "import reference out of scope");

        // Side, Common, Right, Left, root. Side contributes no family.
        let b = root(&[&right, &left, &left, &common], 0, 2);
        let reversed = package_bytes(&[], vec![single("Seed", 0), single("R", 1), single("L", 2)],
            vec![ty, seed.clone(), alias(0), seed, copy(1), copy(4)], family(0), def(3));
        assert_eq!(hex(sha256(&reversed)), "a6ef5d6818b0d1fb832b5a4aa60f41bba473c7f64f28e77cc440056645041d00");
        assert_eq!(link(&b, &resolve).unwrap(), reversed);
    }

    #[test]
    fn family_fields_precede_all_definitions() {
        let u = |i| node(2, vec![Uint(i)]);
        let ty = Array(vec![u(1), u(0)]);
        let library = package_bytes(&[], vec![], vec![ty.clone()], u(1), u(0));
        let family = |field| {
            let key = node(0, vec![Text("Make".into())]);
            let make = Array(vec![key, Array(vec![field]), node(10, vec![Uint(0)])]);
            vec![Array(vec![Array(vec![]), u(0), Array(vec![make])])]
        };
        let own = package_bytes(&[], family(node(1, vec![Uint(0)])), vec![ty], u(1), u(0));
        let client = |t| package_bytes(&[&library], family(t), vec![], u(1), u(0));
        let resolve = |_: &[u8]| Some(library.clone());
        let imported = client(node(16, vec![Uint(0), Uint(0)]));
        assert_eq!(read(&own).unwrap_err(), "definition reference out of scope");
        assert_eq!(link(&imported, &resolve).unwrap_err(), "definition reference out of scope");
        link(&client(u(0)), &resolve).unwrap();
    }

    #[cfg_attr(test, test)]
    #[cfg_attr(proof_positions_wasm, no_mangle)]
    fn nested_package() {
        // The outer package and innermost reference each use one array.
        let u = |i| node(2, vec![Uint(i)]);
        let defs = || vec![Array(vec![u(1), u(0)])];
        let library = package_bytes(&[], vec![], defs(), u(1), u(0));
        let nested = |mut body| {
            for _ in 0..DEPTH_LIMIT - 2 {
                body = node(6, vec![u(1), u(0), body]);
            }
            body
        };
        let reference = node(16, vec![Uint(0), Uint(0)]);
        let root = package_bytes(&[&library], vec![], vec![], u(1), nested(reference));
        let joined = link(&root, &|_| Some(library.clone())).unwrap();
        let expected = package_bytes(&[], vec![], defs(), u(1), nested(node(1, vec![Uint(0)])));
        assert_eq!(joined, expected);
        assert_eq!(to_agda(&read(&joined).unwrap()).unwrap_err(), PRINT_EXHAUSTED);

        // Across all those binders the oldest local is still in scope.
        let local = |i| package_bytes(&[], vec![], vec![], u(1), nested(node(0, vec![Uint(i)])));
        let count = (DEPTH_LIMIT - 2) as u64;
        read(&local(count - 1)).unwrap();
        assert_eq!(read(&local(count)).unwrap_err(), "variable out of scope");
        assert_eq!(level_fragment(&nested(u(0))).unwrap().matches("H.bindAt").count(), count as usize);
    }

    #[test]
    fn array_nesting_and_lengths() {
        let mut input = vec![0x81; DEPTH_LIMIT];
        input.push(0);
        assert_eq!(bytes(&decode(&input).unwrap()), input);
        input.pop();
        *input.last_mut().unwrap() = 0x80;
        assert_eq!(bytes(&decode(&input).unwrap()), input);
        input.insert(0, 0x81);
        assert!(decode(&input).unwrap_err().contains("incomplete"));

        // A malformed last item still has a complete, deeply nested sibling to drop.
        input.remove(0);
        input[0] = 0x82;
        input.push(0xff);
        assert!(decode(&input).unwrap_err().contains("reserved"));
        let mut huge = vec![0x9b];
        huge.extend_from_slice(&u64::MAX.to_be_bytes());
        assert_eq!(decode(&huge).unwrap_err(), "truncated input");
    }

    #[test]
    fn malformed_import_before_scope_checking() {
        // The linker sees the malformed variable before checking its index.
        let mut index = Uint(0);
        for _ in 0..DEPTH_LIMIT - 2 {
            index = Array(vec![index]);
        }
        let u = |i| node(2, vec![Uint(i)]);
        let bad = package_bytes(&[], vec![], vec![], node(0, vec![index]), u(0));
        let root = package_bytes(&[&bad], vec![], vec![], u(1), u(0));
        assert_eq!(link(&root, &|_| Some(bad.clone())).unwrap_err(), "unknown term form");
    }

    #[test]
    fn flat_telescope() {
        let slot = node(1, vec![Uint(0)]);
        let fields = vec![slot.clone(); 8192];
        let printed = telescope(&fields, &slot, std::slice::from_ref(&slot), 3).unwrap();
        assert!(printed.starts_with("(bind (var 3) (bind (var 4) "));
        assert!(printed.ends_with(&format!("(result (var 8195)){}", ")".repeat(fields.len()))));
    }

    #[test]
    fn long_chain_of_shallow_packages() {
        let kind = || node(2, vec![Uint(1)]);
        let small = || node(2, vec![Uint(0)]);
        let mut packages = std::collections::BTreeMap::new();
        let leaf = package_bytes(&[], vec![], vec![], kind(), small());
        let mut root = leaf.clone();
        for _ in 0..4096 {
            let parent = package_bytes(&[&root], vec![], vec![], kind(), small());
            packages.insert(sha256(&root), root);
            root = parent;
        }
        assert_eq!(link(&root, &|k| packages.get(k).cloned()).unwrap(), leaf);
    }

    #[test]
    fn linking_by_digest() {
        assert_eq!(hex(sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let sample = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(hex(sha256(sample)), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        let (base, client) = split_identity();
        // Pin the encoding independently of the client built by split_identity.
        assert_eq!(base.len(), 132);
        assert_eq!(hex(sha256(&base)), "1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18");
        let store = |packages: Vec<Vec<u8>>| move |digest: &[u8]| packages.iter().find(|p| sha256(p)[..] == digest[..]).cloned();
        assert!(read(&client).unwrap_err().contains("link the imports"));
        // The linked client replays as the same term as the single package.
        let linked = link(&client, &store(vec![base.clone()])).unwrap();
        let whole = to_agda(&read(&closed_identity()).unwrap()).unwrap();
        assert_eq!(to_agda(&read(&linked).unwrap()).unwrap(), whole);
        assert!(link(&client, &store(vec![])).unwrap_err().contains("replay is incomplete"));
        // Only the client's claim survives linking, but the digest covers the entire library.
        let mut other = unpack(decode(&base).unwrap());
        (other[6], other[7]) = (node(2, vec![Uint(2)]), node(2, vec![Uint(1)]));
        let other = bytes(&Array(other));
        assert!(link(&client, &|_| Some(other.clone())).unwrap_err().contains("digest differs"));
        let mut updated = unpack(decode(&client).unwrap());
        updated[3] = Array(vec![Bytes(sha256(&other).to_vec())]);
        assert_eq!(link(&bytes(&Array(updated)), &store(vec![other])).unwrap(), linked);

        // A library that makes identity opaque has another digest.
        let changed: Vec<u8> = {
            let mut p = unpack(decode(&base).unwrap());
            let Array(defs) = &mut p[5] else { unreachable!() };
            defs[0] = Array(vec![list(&defs[0]).unwrap()[0].clone()]);
            bytes(&Array(p))
        };
        assert!(read(&changed).is_ok());
        assert!(link(&client, &store(vec![changed.clone()])).unwrap_err().contains("replay is incomplete"));
        assert!(link(&client, &|_| Some(changed.clone())).unwrap_err().contains("replay is incomplete"));
        // Two packages that import the library share one copy of its families.
        let importing = |imports: &[&[u8]], claim, evidence|
            package_bytes(imports, vec![], vec![], claim, evidence);
        let (kind, small) = (node(2, vec![Uint(1)]), node(2, vec![Uint(0)]));
        let unary = |i| node(14, vec![Uint(i), Uint(0)]);
        // Link against the new digest. The second client would check with just
        // the signature if the printer silently trusted the missing body.
        let mut repinned = unpack(decode(&client).unwrap());
        repinned[3] = Array(vec![Bytes(sha256(&changed).to_vec())]);
        let f = node(16, vec![Uint(0), Uint(0)]);
        let z = node(15, vec![Uint(0), Uint(0), node(0, vec![Text("Zero".into())])]);
        let use_id = importing(&[&changed], unary(0), node(5, vec![node(5, vec![f, unary(0)]), z]));
        let unused = importing(&[&changed], small.clone(), unary(0));
        let via = importing(&[&use_id], kind.clone(), small.clone());
        let resolve = store(vec![changed, use_id.clone()]);
        for root in [bytes(&Array(repinned)), use_id, unused, via] {
            let joined = read(&link(&root, &resolve).unwrap()).unwrap();
            assert_eq!(to_agda(&joined).unwrap_err(), "opaque definition supplies no evidence for closed replay under first");
        }
        // A malformed claim or evidence fails the same scope check in a dependency.
        for (i, term) in [
            (6, node(0, vec![Uint(0)])),
            (7, node(11, vec![Uint(0), node(0, vec![Text("Missing".into())])])),
            (7, node(19, vec![Array(vec![Uint(6)]), Bytes(vec![1])])),
            (7, node(12, vec![Uint(0), Uint(0), Array(vec![]), small.clone(), Array(vec![]), Array(vec![]), small.clone()])),
        ] {
            let mut library = unpack(decode(&base).unwrap());
            library[i] = term;
            let bad = bytes(&Array(library));
            let reason = read(&bad).unwrap_err();
            let mid = importing(&[&bad], small.clone(), unary(0));
            let top = importing(&[&mid, &base], small.clone(), unary(1));
            let resolve = store(vec![base.clone(), bad, mid.clone()]);
            assert_eq!(link(&mid, &resolve).unwrap_err(), reason);
            assert_eq!(link(&top, &resolve).unwrap_err(), reason);
        }
        // A sibling's family occupies slot zero in the joined list only.
        let sibling = importing(&[], small.clone(), node(10, vec![Uint(0)]));
        let root = importing(&[&base, &sibling], small.clone(), unary(0));
        assert!(link(&root, &store(vec![base.clone(), sibling])).unwrap_err().contains("family reference"));
        let left = importing(&[&base], small.clone(), unary(0));
        let top = importing(&[&left, &client, &base], small.clone(), unary(2));
        let all = store(vec![base.clone(), client.clone(), left.clone()]);
        let diamond = read(&link(&top, &all).unwrap()).unwrap();
        assert_eq!((diamond.families.len(), diamond.definitions.len()), (2, 1));
        assert_eq!(diamond.evidence, node(10, vec![Uint(0)]));
        // An import supplies its own declarations only.
        for (claim, evidence, message) in [
            (small.clone(), unary(0), "family reference out of scope"),
            (small.clone(), unary(3), "import reference out of scope"),
            (small.clone(), node(16, vec![Uint(0), Uint(0)]), "definition reference out of scope"),
            (small.clone(), node(16, vec![Uint(2), Uint(1)]), "definition reference out of scope"),
        ] {
            let package = importing(&[&left, &client, &base], claim, evidence);
            assert!(link(&package, &all).unwrap_err().contains(message), "{message}");
        }
        let other = bytes(&Array(vec![Text("sigmal-proof".into()), Uint(1), Text("second".into()), Array(vec![]),
                                      Array(vec![]), Array(vec![]), kind.clone(), small.clone()]));
        let mixed = importing(&[&other], kind, small);
        assert!(link(&mixed, &store(vec![other.clone()])).unwrap_err().contains("another kernel profile"));
    }

    #[cfg(proof_positions_wasm)]
    const _: () = assert!(usize::BITS == 32);

    #[cfg_attr(test, test)]
    #[cfg_attr(proof_positions_wasm, no_mangle)]
    fn profile_and_import_positions() {
        let (base, client) = split_identity();
        let mut p = unpack(decode(&client).unwrap());
        let from_base = |_: &[u8]| Some(base.clone());
        assert_eq!(link(&client, &from_base).unwrap(), closed_identity());
        p[2] = Text(String::new());
        assert!(link(&bytes(&Array(p.clone())), &from_base).unwrap_err().contains("another kernel profile"));
        p[2] = Text("first".into());

        // Each oversized value would name the valid case if narrowed to 32 bits.
        p[7] = node(14, vec![Uint(0), Uint(0)]);
        link(&bytes(&Array(p.clone())), &from_base).unwrap();
        p[7] = node(14, vec![Uint(1 << 32), Uint(0)]);
        assert_eq!(link(&bytes(&Array(p.clone())), &from_base).unwrap_err(), "import reference out of scope");

        let mut own = unpack(decode(&base).unwrap());
        own[7] = node(10, vec![Uint(0)]);
        read(&bytes(&Array(own.clone()))).unwrap();
        own[7] = node(10, vec![Uint(1 << 32)]);
        assert_eq!(read(&bytes(&Array(own))).unwrap_err(), "family reference out of scope");

        let digest = sha256(&base);
        let mut oversized = vec![0x5b]; // Byte string with an eight-byte length.
        oversized.extend_from_slice(&((1u64 << 32) + 32).to_be_bytes());
        oversized.extend_from_slice(&digest);
        assert_eq!(decode(&oversized).unwrap_err(), "truncated input");

        p[3] = Array(vec![Bytes(vec![0; 31])]);
        assert!(link(&bytes(&Array(p)), &|_| panic!("invalid digest reached resolver")).unwrap_err().contains("digest"));
    }

    #[test]
    fn replay_requires_the_named_profile() {
        let mut p = unpack(decode(&closed_identity()).unwrap());
        p[2] = Text("second".into());
        let other = read(&bytes(&Array(p))).unwrap();
        assert!(to_agda(&other).unwrap_err().contains("profile"));
    }

    #[test]
    fn site_numbers_alone_cannot_identify_local_symbols() {
        let (base, client) = split_identity();
        let mut p = unpack(decode(&client).unwrap());
        let local = Array(vec![Uint(3), Uint(42)]);
        let field = Array(vec![local.clone(), node(2, vec![Uint(0)])]);
        let family = node(14, vec![Uint(0), Uint(0)]);
        for term in [
            node(13, vec![Uint(42)]),
            node(7, vec![Array(vec![field])]),
            node(9, vec![family, local.clone()]),
            node(15, vec![Uint(0), Uint(0), local]),
        ] {
            p[7] = term;
            assert_eq!(link(&bytes(&Array(p.clone())), &|_| Some(base.clone())).unwrap_err(),
                       "missing local site identity for slot 42, so replay is incomplete");
        }
    }

    #[test]
    fn records_and_eliminators() {
        let families = closed_identity();
        let mut package = unpack(decode(&families).unwrap());
        let text = |s: &str| Array(vec![Uint(0), Text(s.into())]);
        let (var, unary) = (|i| node(0, vec![Uint(i)]), node(10, vec![Uint(0)]));
        let entries = |items: Vec<(&str, Item)>| Array(items.into_iter().map(|(k, t)| Array(vec![text(k), t])).collect());
        let mut check = |claim: Item, evidence: Item| {
            (package[6], package[7]) = (claim, evidence);
            read(&bytes(&Array(package.clone()))).map(|_| ())
        };
        // A later field type can name an earlier field.
        let record = |second: Item| node(7, vec![entries(vec![("A", node(2, vec![Uint(0)])), ("x", second)])]);
        let zero = node(11, vec![Uint(0), text("Zero")]);
        assert_eq!(check(record(var(0)), zero.clone()), Ok(()));
        assert!(check(record(var(1)), zero.clone()).unwrap_err().contains("variable out of scope"));
        // The same slot in a literal needs a surrounding binder.
        let pair = node(8, vec![record(var(0)), entries(vec![("A", unary.clone()), ("x", var(0))])]);
        assert!(check(record(var(0)), pair.clone()).unwrap_err().contains("variable out of scope"));
        let bound = node(6, vec![unary.clone(), zero.clone(), pair]);
        assert_eq!(check(record(var(0)), bound), Ok(()));
        let twice = node(7, vec![entries(vec![("A", unary.clone()), ("A", unary.clone())])]);
        assert!(check(twice, zero.clone()).unwrap_err().contains("duplicate key"));
        let lam = |body| node(4, vec![unary.clone(), body]);
        let eliminate = |branches: Vec<(&str, Item)>| {
            node(12, vec![Uint(0), Uint(0), Array(vec![]), lam(unary.clone()), entries(branches), Array(vec![]), zero.clone()])
        };
        // Only the branch lambdas introduce the child and its recursive result.
        let step = |body| eliminate(vec![("Next", body), ("Zero", zero.clone())]);
        assert_eq!(check(unary.clone(), step(lam(lam(var(1))))), Ok(()));
        assert!(check(unary.clone(), step(var(0))).unwrap_err().contains("variable out of scope"));
        let missing = check(unary.clone(), eliminate(vec![("Zero", zero.clone())]));
        assert!(missing.unwrap_err().contains("branches do not match"));
    }
}
