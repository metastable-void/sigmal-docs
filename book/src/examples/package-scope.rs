extern crate alloc;
use alloc::collections::BTreeSet;

/// What a term may refer to: families and definitions declared before it,
/// the constructor keys of those families, and its enclosing binders.
#[derive(Clone, Copy)]
struct Scope<'a> {
    families: &'a [BTreeSet<&'a Item>],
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

fn keyed(entries: &Item) -> Checked<Vec<(&Item, &[Item])>> {
    let mut seen = BTreeSet::new();
    let mut out: Vec<(&Item, &[Item])> = Vec::new();
    for entry in list(entries)? {
        let [k, rest @ ..] = list(entry)? else { return Err("keyed entry expected".into()) };
        if !seen.insert(key(k)?) {
            return Err("duplicate key".into());
        }
        out.push((k, rest));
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

    fn declaration(self, family: &Item) -> Checked<BTreeSet<&Item>> {
        let [binders, result, constructors] = list(family)? else { return Err("family expected".into()) };
        // The header sees earlier families. Constructor types also see this family.
        let inner = self.telescope(binders)?;
        inner.term(result)?;
        let own = Scope { visible: self.visible + 1, ..inner };
        let mut keys = BTreeSet::new();
        for (k, rest) in keyed(constructors)? {
            keys.insert(k);
            let [fields, result] = rest else { return Err("constructor expected".into()) };
            own.telescope(fields)?.term(result)?;
        }
        Ok(keys)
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
                    if !family.contains(key(k)?) {
                        return Err("unknown constructor key".into());
                    }
                }
                [Uint(12), Uint(n), Uint(_), parameters, motive, branches, indices, scrutinee] => {
                    let family = scope.families.get(scope.family(n)?).ok_or("constructors are not declared yet")?;
                    let branches = keyed(branches)?;
                    if branches.len() != family.len() || branches.iter().any(|b| !family.contains(b.0)) {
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

pub(crate) struct Contents<'a> {
    pub(crate) profile: &'a str,
    pub(crate) imports: &'a [Item],
    pub(crate) families: &'a [Item],
    pub(crate) definitions: &'a [Item],
    pub(crate) claim: &'a Item,
    pub(crate) evidence: &'a Item,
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

fn validate<'a>(package: &'a Item, import_terms: &[Item]) -> Checked<Contents<'a>> {
    let input = contents(package)?;
    let Contents { imports, families, definitions, claim, evidence, .. } = input;
    if !imports.is_empty() {
        return Err("link the imports first".into());
    }
    let mut seen = Vec::new();
    for family in families {
        let header = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
        seen.push(header.declaration(family)?);
    }
    let mut closed = Scope { families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
    for definition in definitions {
        // One item declares an opaque constant. Two items give its transparent body.
        let ([ty] | [ty, _]) = list(definition)? else { return Err("definition expected".into()) };
        closed.term(ty)?;
        list(definition)?[1..].iter().try_for_each(|body| closed.term(body))?;
        closed.definitions += 1;
    }
    for term in import_terms {
        closed.term(term)?;
    }
    closed.term(claim)?;
    closed.term(evidence)?;
    Ok(input)
}
