/// Where one placed package's own families and definitions start, and how many it has.
#[derive(Clone, Copy)]
struct Base {
    version: u64,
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

enum LinkError {
    Invalid(String),
    Site(u64),
    Mismatch(Digest),
}

type Linking<T> = Result<T, LinkError>;

impl From<String> for LinkError {
    fn from(message: String) -> Self { Self::Invalid(message) }
}

impl From<&str> for LinkError {
    fn from(message: &str) -> Self { Self::Invalid(message.into()) }
}

impl From<LinkError> for String {
    fn from(error: LinkError) -> Self {
        match error {
            LinkError::Invalid(message) => message,
            LinkError::Site(slot) => missing_site(slot),
            LinkError::Mismatch(hash) => format!("the import digest differs, so replay is incomplete (expected {})", digest_text(&hash)),
        }
    }
}

fn digest_text(hash: &Digest) -> String {
    use core::fmt::Write;
    let mut text = String::with_capacity(64);
    for byte in hash {
        write!(text, "{byte:02x}").unwrap();
    }
    text
}

fn linked_key(k: &Item) -> Linking<()> {
    match list(key(k)?)? {
        [Uint(3), Uint(slot)] => Err(LinkError::Site(*slot)),
        _ => Ok(()),
    }
}

/// Rewrites a term's own and imported references to positions in the linked lists.
fn relink(t: &Item, own: Base, imports: &[Base]) -> Linking<Item> {
    fn items(t: &mut Item) -> Linking<&mut [Item]> {
        match t {
            Array(fields) => Ok(fields),
            _ => Err("array expected".into()),
        }
    }
    fn entries<'a>(fields: &'a mut Item, pending: &mut Vec<&'a mut Item>) -> Linking<()> {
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
            // Check each term against its own version before joining it to a newer client.
            [Uint(21), Text(_)] if own.version >= 3 => {}
            [Uint(22..=24), rest @ ..] => {
                if own.version < 4 { return Err("unknown term form".into()); }
                pending.extend(rest.iter_mut().rev());
            }
            [Uint(25 | 26), child] => {
                if own.version < 6 { return Err("unknown term form".into()); }
                pending.push(child);
            }
            [Uint(27), Uint(_), child] => {
                if own.version < 6 { return Err("unknown term form".into()); }
                pending.push(child);
            }
            [Uint(28 | 29), a, b] => {
                if own.version < 6 { return Err("unknown term form".into()); }
                pending.extend([b, a]);
            }
            [Uint(13), Uint(slot)] => return Err(LinkError::Site(*slot)),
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
                    (12, rest) => {
                        let (parameters, motive, branches, indices, scrutinee) = match rest {
                            [_, parameters, motive, branches, indices, scrutinee] =>
                                (parameters, motive, branches, indices, scrutinee),
                            [parameters, motive, branches, indices, scrutinee]
                                if own.version >= 5 =>
                                (parameters, motive, branches, indices, scrutinee),
                            _ => return Err("eliminator expected".into()),
                        };
                        pending.push(scrutinee);
                        pending.extend(items(indices)?.iter_mut().rev());
                        entries(branches, &mut pending)?;
                        pending.push(motive);
                        pending.extend(items(parameters)?.iter_mut().rev());
                    }
                    _ => return Err("unknown term form".into()),
                }
            }
            _ => return Err("unknown term form".into()),
        }
    }
    Ok(result)
}

impl Linked {
    fn append(&mut self, package: Contents<'_>, bases: &[Base]) -> Linking<(Base, Item, Item)> {
        let Contents { families, definitions, claim, evidence, .. } = package;
        let own = Base {
            version: package.version,
            family: self.families.len() as u64,
            definition: self.definitions.len() as u64,
            families: families.len() as u64,
            definitions: definitions.len() as u64,
        };
        let go = |t: &Item| relink(t, own, bases);
        let each = |items: &Item| Ok::<_, LinkError>(Array(list(items)?.iter().map(go).collect::<Linking<_>>()?));
        for family in families {
            if package.profile_family(family)?.is_some() {
                self.families.push(family.clone());
                continue;
            }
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

pub(crate) struct Joined {
    package: Item,
    import_terms: Vec<Item>,
}

impl Joined {
    pub(crate) fn scoped(&self) -> Checked<Contents<'_>> {
        // Imported judgments leave the package after the scope check.
        validate(&self.package, &self.import_terms)
    }
}

/// A link has its own placement table. A provider failure goes back to
/// the caller unchanged, even when a dependency requested the input.
fn join<E: From<LinkError>>(
    bytes: &[u8],
    root: Item,
    mut resolve: impl FnMut(&Digest) -> Result<Vec<u8>, E>,
) -> Result<Joined, E> {
    let header = contents(&root).map_err(LinkError::from)?;
    let version = header.version;
    let profile = header.profile.to_owned();
    let digest = sha256(bytes);
    let mut frame = Frame { digest, package: root, bases: Vec::new() };
    let mut parents = Vec::new();
    let mut visits = alloc::collections::BTreeMap::from([(digest, Visit::Active)]);
    let mut linked = Linked::default();

    // Finish imports left to right. Only the current path is active.
    let (claim, evidence) = loop {
        let package = contents(&frame.package).map_err(LinkError::from)?;
        if let Some(item) = package.imports.get(frame.bases.len()) {
            let Bytes(raw) = item else { return Err(LinkError::from("import digest expected").into()) };
            let hash: Digest = raw.as_slice().try_into().map_err(|_| LinkError::from("expected a 32-byte import digest"))?;
            let compatible = |child: u64| {
                if child > package.version { Err(LinkError::from("an import requires a newer package version")) }
                else { Ok(()) }
            };
            match visits.get(&hash) {
                Some(Visit::Placed(base)) => {
                    compatible(base.version)?;
                    frame.bases.push(*base);
                }
                Some(Visit::Active) => return Err(LinkError::from("cyclic package import").into()),
                None => {
                    let input = resolve(&hash)?;
                    if sha256(&input) != hash {
                        return Err(LinkError::Mismatch(hash).into());
                    }
                    let child = decode(&input).map_err(LinkError::from)?;
                    let imported = contents(&child).map_err(LinkError::from)?;
                    compatible(imported.version)?;
                    if imported.profile != profile {
                        return Err(LinkError::from("an import names another kernel profile").into());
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
        Text("sigmal-proof".into()), Uint(version), Text(profile), Array(vec![]),
        Array(linked.families), Array(linked.definitions), claim, evidence,
    ]);
    Ok(Joined { package, import_terms: linked.import_terms })
}
