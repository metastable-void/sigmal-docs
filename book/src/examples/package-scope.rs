extern crate alloc;
use alloc::collections::BTreeSet;

enum ConstructorKeys<'a> {
    Declared(BTreeSet<&'a Item>),
    Profile(&'static [&'static str]),
}

impl ConstructorKeys<'_> {
    fn contains(&self, k: &Item) -> bool {
        match self {
            Self::Declared(keys) => keys.contains(k),
            Self::Profile(names) => matches!(list(k), Ok([Uint(0), Text(s)]) if names.contains(&s.as_str())),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Declared(keys) => keys.len(),
            Self::Profile(names) => names.len(),
        }
    }
}

/// What a term may refer to: families and definitions declared before it,
/// the constructor keys of those families, and its enclosing binders.
#[derive(Clone, Copy)]
struct Scope<'a> {
    families: &'a [ConstructorKeys<'a>],
    visible: usize, // families that can be named; the last may lack constructors
    definitions: u64,
    locals: u64,
    first_version: u64,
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
        [Uint(4), Uint(_)] => Ok(item),
        _ => Err("malformed key".into()),
    }
}

fn scoped_key<'a>(item: &'a Item, scope: Scope<'_>, open: bool) -> Checked<&'a Item> {
    match list(key(item)?)? {
        [Uint(4), Uint(i)] if !open || scope.first_version < 7 || *i >= scope.locals => {
            Err("open key out of scope".into())
        }
        _ => Ok(item),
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

fn scoped_keyed<'a>(entries: &'a Item, scope: Scope<'_>, open: bool) -> Checked<Vec<(&'a Item, &'a [Item])>> {
    let mut seen = BTreeSet::new();
    let mut out: Vec<(&Item, &[Item])> = Vec::new();
    for entry in list(entries)? {
        let [k, rest @ ..] = list(entry)? else { return Err("keyed entry expected".into()) };
        if !seen.insert(scoped_key(k, scope, open)?) {
            return Err("duplicate key".into());
        }
        out.push((k, rest));
    }
    if open && out.len() > 1 && out.iter().any(|(key, _)| matches!(list(key), Ok([Uint(4), _]))) {
        return Err("open key needs a single field".into());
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
        for (k, rest) in scoped_keyed(constructors, own, false)? {
            keys.insert(k);
            let [fields, result] = rest else { return Err("constructor expected".into()) };
            own.telescope(fields)?.term(result)?;
        }
        Ok(keys)
    }

    fn term(self, t: &Item) -> Checked<()> {
        let mut pending = vec![(self, t, false)];
        while let Some((scope, t, level)) = pending.pop() {
            if level {
                match list(t)? {
                    [Uint(26), term] => pending.push((scope, term, false)),
                    [Uint(27), Uint(n), base] if *n > 0 => pending.push((scope, base, true)),
                    [Uint(28), a, b] => pending.extend([(scope, b, true), (scope, a, true)]),
                    [Uint(29), domain, body] =>
                        pending.extend([(scope.under(1), body, true), (scope, domain, false)]),
                    _ => return Err("unknown level form".into()),
                }
                continue;
            }
            match list(t)? {
                [Uint(0), Uint(i)] if *i < scope.locals => {}
                [Uint(0), Uint(_)] => return Err("variable out of scope".into()),
                [Uint(1), Uint(n)] if *n < scope.definitions => {}
                [Uint(1), Uint(_)] => return Err("definition reference out of scope".into()),
                [Uint(2), Uint(_)] | [Uint(13), Uint(_)] => {}
                [Uint(19), carrier, payload] => literal(carrier, payload)?,
                [Uint(21), Text(name)] if scope.first_version >= 3 &&
                    (SYMBOL_FUNCTIONS.contains(&name.as_str()) ||
                     CASTS.iter().any(|(n, _, _)| n == name) || word_operation(name).is_some()) => {}
                [Uint(25), level] if scope.first_version >= 6 => pending.push((scope, level, true)),
                [Uint(22 | 23), brand, row] if scope.first_version >= 4 =>
                    pending.extend([(scope, row, false), (scope, brand, false)]),
                [Uint(24), subject, motive, arm] if scope.first_version >= 4 =>
                    pending.extend([(scope, arm, false), (scope, motive, false), (scope, subject, false)]),
                // Form 20 carries a level expression. Direct numeral levels use form 2.
                [Uint(20), level] => {
                    if matches!(list(level)?, [Uint(19), ..]) {
                        return Err("form 20 cannot wrap a compact literal".into());
                    }
                    pending.push((scope, level, false));
                }
                // Push children in reverse so we visit the domain before the body.
                [Uint(3 | 4), domain, body] => pending.extend([(scope.under(1), body, false), (scope, domain, false)]),
                [Uint(5), f, a] => pending.extend([(scope, a, false), (scope, f, false)]),
                [Uint(6), ty, value, body] => pending.extend([(scope.under(1), body, false), (scope, value, false), (scope, ty, false)]),
                [Uint(7), fields] => {
                    for (i, (_, rest)) in scoped_keyed(fields, scope, true)?.into_iter().enumerate().rev() {
                        let [ty] = rest else { return Err("field type expected".into()) };
                        pending.push((scope.under(i as u64), ty, false));
                    }
                }
                [Uint(8), ty, fields] => {
                    for (_, rest) in scoped_keyed(fields, scope, true)?.into_iter().rev() {
                        let [value] = rest else { return Err("field value expected".into()) };
                        pending.push((scope, value, false));
                    }
                    pending.push((scope, ty, false));
                }
                [Uint(9), record, k] => {
                    scoped_key(k, scope, true)?;
                    pending.push((scope, record, false));
                }
                [Uint(18), zero, successor, Uint(_)] => match (list(zero)?, list(successor)?) {
                    ([Uint(11), ..], [Uint(11), ..]) => pending.extend([(scope, successor, false), (scope, zero, false)]),
                    _ => return Err("a numeral names two constructors".into()),
                },
                [Uint(10), Uint(n)] => { scope.family(n)?; }
                [Uint(11), Uint(n), k] => {
                    let family = scope.families.get(scope.family(n)?).ok_or("constructors are not declared yet")?;
                    if !family.contains(scoped_key(k, scope, false)?) {
                        return Err("unknown constructor key".into());
                    }
                }
                [Uint(12), Uint(n), rest @ ..] => {
                    let (parameters, motive, branches, indices, scrutinee) = match rest {
                        [Uint(_), parameters, motive, branches, indices, scrutinee] =>
                            (parameters, motive, branches, indices, scrutinee),
                        [parameters, motive, branches, indices, scrutinee]
                            if scope.first_version >= 5 =>
                            (parameters, motive, branches, indices, scrutinee),
                        _ => return Err("unknown term form".into()),
                    };
                    let family = scope.families.get(scope.family(n)?).ok_or("constructors are not declared yet")?;
                    let branches = scoped_keyed(branches, scope, false)?;
                    if matches!(family, ConstructorKeys::Profile([])) {
                        return Err("this profile family has no public eliminator".into());
                    }
                    if branches.len() != family.len() || branches.iter().any(|b| !family.contains(b.0)) {
                        return Err("branches do not match the constructors".into());
                    }
                    pending.extend([(scope, scrutinee, false), (scope, motive, false)]);
                    pending.extend(list(indices)?.iter().rev().map(|t| (scope, t, false)));
                    pending.extend(list(parameters)?.iter().rev().map(|t| (scope, t, false)));
                    for (_, rest) in branches.into_iter().rev() {
                        let [branch] = rest else { return Err("branch expected".into()) };
                        pending.push((scope, branch, false));
                    }
                }
                _ => return Err("unknown term form".into()),
            }
        }
        Ok(())
    }
}

pub(crate) struct Contents<'a> {
    pub(crate) version: u64,
    pub(crate) profile: &'a str,
    pub(crate) imports: &'a [Item],
    pub(crate) sites: &'a [Item],
    pub(crate) families: &'a [Item],
    pub(crate) definitions: &'a [Item],
    pub(crate) claim: &'a Item,
    pub(crate) evidence: &'a Item,
}

#[derive(Clone, Copy)]
pub(crate) enum ProfileFamily {
    Nat, Bool, Unit, Sym, Int, Rat, Text, ByteString, CString, Fin, List, Scalar, Holds,
    Result, BoundsError, Vec, Option,
    U8, U16, U32, U64, I8, I16, I32, I64, Float32, Float64,
}

pub(crate) const SYMBOL_FUNCTIONS: [&str; 3] = ["TextSym", "NatSym", "BytesSym"];

pub(crate) fn word_operation(name: &str) -> Option<(Op, ProfileFamily)> {
    use ProfileFamily::*;
    for role in [U8, U16, U32, U64, I8, I16, I32, I64] {
        for op in Op::ALL {
            let (prefix, suffix) = op.spelling(role.name());
            if name.strip_prefix(prefix) == Some(suffix) {
                return Some((op, role));
            }
        }
    }
    None
}

// The first profile fixes both endpoints. A package supplies only the name.
pub(crate) const CASTS: [(&str, ProfileFamily, ProfileFamily); 21] = {
    use ProfileFamily::*;
    [
        ("widenI8", I8, I32),
        ("widenI16", I16, I32),
        ("widenI32", I32, I64),
        ("toBitsI8", I8, U8),
        ("fromBitsI8", U8, I8),
        ("toBitsI16", I16, U16),
        ("fromBitsI16", U16, I16),
        ("toBitsI32", I32, U32),
        ("fromBitsI32", U32, I32),
        ("toBitsI64", I64, U64),
        ("fromBitsI64", U64, I64),
        ("widen", U8, U32),
        ("lowByte", U32, U8),
        ("widen16", U16, U32),
        ("low16", U32, U16),
        ("widenWord", U32, U64),
        ("lowWord", U64, U32),
        ("toBits", Float32, U32),
        ("fromBits", U32, Float32),
        ("toBits64", Float64, U64),
        ("fromBits64", U64, Float64),
    ]
};

impl ProfileFamily {
    pub(crate) const ALL: [Self; 27] = [
        Self::Nat, Self::Bool, Self::Unit, Self::Sym,
        Self::Int, Self::Rat, Self::Text, Self::ByteString, Self::CString,
        Self::Fin, Self::List, Self::Scalar, Self::Holds, Self::Result, Self::BoundsError,
        Self::Vec, Self::Option,
        Self::U8, Self::U16, Self::U32, Self::U64,
        Self::I8, Self::I16, Self::I32, Self::I64,
        Self::Float32, Self::Float64,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Nat => "Nat", Self::Bool => "Bool", Self::Unit => "Unit", Self::Sym => "Sym",
            Self::Int => "Int", Self::Rat => "Rat", Self::Text => "Text",
            Self::ByteString => "ByteString", Self::CString => "CString",
            Self::Fin => "Fin", Self::List => "List", Self::Scalar => "Scalar", Self::Holds => "Holds",
            Self::Result => "Result", Self::BoundsError => "BoundsError",
            Self::Vec => "Vec", Self::Option => "Option",
            Self::U8 => "U8", Self::U16 => "U16", Self::U32 => "U32", Self::U64 => "U64",
            Self::I8 => "I8", Self::I16 => "I16", Self::I32 => "I32", Self::I64 => "I64",
            Self::Float32 => "Float32", Self::Float64 => "Float64",
        }
    }

    fn keys(self) -> &'static [&'static str] {
        match self {
            Self::Nat => &["S", "Zero"], Self::Bool => &["False", "True"], Self::Unit => &["unit"],
            Self::Int => &["NegativeStep", "Nonnegative"], Self::Rat => &["Make"],
            Self::Text | Self::ByteString => &["Wrap"], Self::CString => &["End", "More"],
            Self::Fin => &["First", "Next"], Self::List | Self::Vec => &["Cons", "Nil"],
            Self::Option => &["None", "Some"],
            Self::Scalar => &["Make"], Self::Holds => &["Yes"],
            Self::Result => &["Err", "Ok"], Self::BoundsError => &["OutOfBounds"],
            _ => &[], // Private representation. Only type references are public.
        }
    }
}

impl Contents<'_> {
    // Check against the declaring package before any import changes its slot.
    pub(crate) fn profile_family(&self, family: &Item) -> Checked<Option<ProfileFamily>> {
        let [Text(tag), Text(name)] = list(family)? else { return Ok(None) };
        if self.version < 2 || self.profile != "first" || tag != "profile" {
            return Err("invalid profile family reference".into());
        }
        ProfileFamily::ALL.into_iter().find(|role| role.name() == name)
            .map(Some).ok_or_else(|| "unknown profile family".into())
    }
}

fn contents(package: &Item) -> Checked<Contents<'_>> {
    let fields = list(package)?;
    let (magic, version, profile, imports, sites, families, definitions, claim, evidence) =
        match fields {
            [Text(magic), Uint(version @ 1..=7), Text(profile), imports, families, definitions, claim, evidence] =>
                (magic, version, profile, imports, &[][..], families, definitions, claim, evidence),
            [Text(magic), Uint(version @ 8..=9), Text(profile), imports, sites, families, definitions, claim, evidence] =>
                (magic, version, profile, imports, list(sites)?, families, definitions, claim, evidence),
            _ => return Err("package header expected".into()),
        };
    if magic != "sigmal-proof" {
        return Err("package header expected".into());
    }
    let imports = list(imports)?;
    if *version >= 8 && !imports.is_empty() {
        return Err("local-site package cannot import by digest".into());
    }
    Ok(Contents {
        version: *version, profile, imports, families: list(families)?,
        sites, definitions: list(definitions)?, claim, evidence,
    })
}

fn validate<'a>(package: &'a Item, import_terms: &[Item]) -> Checked<Contents<'a>> {
    let input = contents(package)?;
    let Contents { imports, sites, families, definitions, claim, evidence, .. } = input;
    if !imports.is_empty() {
        return Err("link the imports first".into());
    }
    if input.version >= 8 {
        let mut paths = BTreeSet::new();
        if sites.is_empty() {
            return Err("site package needs local sites".into());
        }
        for site in sites {
            let (owner, path) = match site {
                Bytes(path) => (None, path),
                Array(fields) if input.version >= 9 => match fields.as_slice() {
                    [Text(id), Bytes(hash), Bytes(path)] if !id.is_empty() && hash.len() == 32 =>
                        (Some(id.as_str()), path),
                    _ => return Err("foreign site reference expected".into()),
                },
                _ => return Err("local site path expected".into()),
            };
            if path.len() <= b"sigmal-local-site-v10".len()
                || !path.starts_with(b"sigmal-local-site-v10")
                || path[b"sigmal-local-site-v10".len()] != 0
                || !paths.insert((owner, path))
            {
                return Err("invalid or duplicate local site path".into());
            }
        }
    }
    let first_version = if input.profile == "first" { input.version } else { 0 };
    let mut seen = Vec::new();
    for family in families {
        let header = Scope { first_version, families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
        seen.push(match input.profile_family(family)? {
            Some(role) => ConstructorKeys::Profile(role.keys()),
            None => ConstructorKeys::Declared(header.declaration(family)?),
        });
    }
    let mut closed = Scope { first_version, families: &seen, visible: seen.len(), definitions: 0, locals: 0 };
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
