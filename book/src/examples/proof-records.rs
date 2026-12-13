//! Linked calls to a projection function with a record argument.
use super::*;

const OUTSIDE: &str = "outside the record projection fixture, so replay is incomplete";

fn record(t: &Item) -> Checked<&Item> {
    match list(t)? {
        [Uint(7), row] => Ok(row),
        _ => Err(OUTSIDE.into()),
    }
}

// Keep the declared fields, both lambda annotations and the actual record.
// The Agda fixture decides their types and compares the rows by key.
fn render(p: &Package) -> Checked<String> {
    let (declarations, slots) = agda_families(p)?;
    if p.definitions.iter().any(|d| d.len() == 1) {
        return Err(MISSING_BODY.into());
    }
    let [definition] = &p.definitions[..] else { return Err(OUTSIDE.into()) };
    let [ty, body] = &definition[..] else { return Err(OUTSIDE.into()) };
    let ([Uint(3), domain, c], [Uint(4), written, b]) = (list(ty)?, list(body)?) else {
        return Err(OUTSIDE.into());
    };
    let ([Uint(3), row, result], [Uint(4), annotation, projection]) = (list(c)?, list(b)?) else {
        return Err(OUTSIDE.into());
    };
    let [Uint(9), receiver, selected] = list(projection)? else { return Err(OUTSIDE.into()) };
    let [Uint(5), prefix, literal] = list(&p.evidence)? else { return Err(OUTSIDE.into()) };
    let [Uint(5), f, n] = list(prefix)? else { return Err(OUTSIDE.into()) };
    let [Uint(8), actual, entries] = list(literal)? else { return Err(OUTSIDE.into()) };
    if list(receiver)? != [Uint(0), Uint(0)] || list(f)? != [Uint(1), Uint(0)] {
        return Err(OUTSIDE.into());
    }

    // Intern complete tagged keys once across the joined package. Slot 0
    // denotes the selected key, even when a different key comes first.
    let mut keys = vec![selected];
    let term = |t, depth| agda_term(t, &slots, depth);
    let mut fields = |items, depth, telescope| -> Checked<String> {
        let mut out = String::new();
        for (i, (k, rest)) in keyed(items)?.into_iter().enumerate() {
            let [t] = rest else { return Err(OUTSIDE.into()) };
            let slot = keys.iter().position(|s| *s == k).unwrap_or_else(|| {
                keys.push(k);
                keys.len() - 1
            });
            let value = term(t, if telescope { depth + i as u64 } else { depth })?;
            out += &format!("labelled {slot} {value} ∷ ");
        }
        Ok(format!("({out}[])"))
    };
    Ok(format!(
        "use ({declarations}[]) refl (R.selects {} {} {} {} {} 0) {} {} {} {}",
        term(domain, 0)?,
        fields(record(row)?, 1, true)?,
        term(result, 2)?,
        term(written, 0)?,
        fields(record(annotation)?, 1, true)?,
        term(n, 0)?,
        fields(record(actual)?, 0, true)?,
        fields(entries, 0, false)?,
        term(&p.claim, 0)?
    ))
}

fn label(s: &str) -> Item {
    node(0, vec![Text(s.into())])
}

fn field(k: Item, t: Item) -> Item {
    Array(vec![k, t])
}

fn row(k: Item, t: Item) -> Item {
    node(7, vec![Array(vec![field(k, t)])])
}

pub(super) fn checks() {
    let (base, root) = split_identity();
    let Array(mut library) = decode(&base).unwrap() else { unreachable!() };
    let Array(mut client) = decode(&root).unwrap() else { unreachable!() };
    let var = |i| node(0, vec![Uint(i)]);
    let n = node(10, vec![Uint(0)]);
    let z = node(11, vec![Uint(0), label("Zero")]);
    let p = |i| app(node(10, vec![Uint(1)]), vec![n.clone(), z.clone(), var(i)]);
    let tag = label("zero");
    let facts = row(tag.clone(), p(0));
    let ty = node(3, vec![n.clone(), node(3, vec![facts.clone(), p(1)])]);
    let read_zero = node(9, vec![var(0), tag.clone()]);

    let imported = |i| node(14, vec![Uint(0), Uint(i)]);
    let ctor = |k| node(15, vec![Uint(0), Uint(0), label(k)]);
    let zero = ctor("Zero");
    let one = app(ctor("Next"), vec![zero.clone()]);
    let claim = |v| app(imported(1), vec![imported(0), zero.clone(), v]);
    let witness = client[7].clone(); // Refl Unary Zero from the original client
    let values = Array(vec![field(tag.clone(), witness.clone())]);
    let expected = row(tag.clone(), claim(zero.clone()));
    let required = row(tag.clone(), claim(one.clone()));
    let mut check = |(ty, annotation, projection): (&Item, &Item, &Item),
                     arg: &Item, actual: &Item, entries: &Item, goal, definitions|
     -> Checked<String> {
        let body = node(4, vec![n.clone(), node(4, vec![annotation.clone(), projection.clone()])]);
        library[5] = Array(vec![Array(vec![ty.clone(), body])]);
        let mut bytes = Vec::new();
        encode(&Array(library.clone()), &mut bytes);
        client[3] = Array(vec![Bytes(sha256(&bytes).to_vec())]);
        client[5] = Array(definitions);
        client[6] = goal;
        let literal = node(8, vec![actual.clone(), entries.clone()]);
        client[7] = app(node(16, vec![Uint(0), Uint(0)]), vec![arg.clone(), literal]);
        let mut request = Vec::new();
        encode(&Array(client.clone()), &mut request);
        let joined = link(&request, &|_| Some(bytes.clone()))?;
        render(&read(&joined)?)
    };
    let normal = (&ty, &facts, &read_zero);
    let wrong_key = node(9, vec![var(0), label("Zero")]);
    let byte_key = Array(vec![field(node(2, vec![Bytes(b"zero".to_vec())]), witness.clone())]);
    let extra = Array(vec![field(tag.clone(), witness.clone()), field(label("extra"), witness.clone())]);
    for (name, producer, arg, actual, entries, endpoint) in [
        ("valid", normal, &zero, &expected, &values, &zero),
        ("falseProof", normal, &one, &required, &values, &one),
        ("changedClaim", normal, &zero, &expected, &values, &one),
        ("wrongKey", (&ty, &facts, &wrong_key), &zero, &expected, &values, &zero),
        ("wrongAnnotation", (&ty, &row(label("other"), p(0)), &read_zero), &zero, &expected, &values, &zero),
        ("byteKey", normal, &zero, &expected, &byte_key, &zero),
        ("extraField", normal, &zero, &expected, &extra, &zero),
    ] {
        let out = check(producer, arg, actual, entries, claim(endpoint.clone()), vec![]);
        println!("  {name} = {}", out.unwrap());
    }

    let opaque = Array(vec![field(tag.clone(), node(1, vec![Uint(0)]))]);
    let signature = Array(vec![claim(one.clone())]);
    let missing = check(normal, &one, &required, &opaque, claim(one.clone()), vec![signature]);
    assert_eq!(missing.unwrap_err(), MISSING_BODY);
    let whole = check((&ty, &facts, &var(0)), &zero, &expected, &values, claim(zero.clone()), vec![]);
    assert_eq!(whole.unwrap_err(), OUTSIDE);
    // An unsupported initializer still matters when the body projects a different field.
    let third = Array(vec![
        field(label("zero"), witness.clone()),
        field(label("extra"), witness.clone()),
        field(label("more"), node(4, vec![imported(0), var(0)])),
    ]);
    assert!(check(normal, &zero, &expected, &third, claim(zero.clone()), vec![]).unwrap_err().contains("incomplete"));
    let duplicate = Array(vec![field(tag.clone(), witness.clone()), field(tag.clone(), witness.clone())]);
    assert_eq!(check(normal, &zero, &expected, &duplicate, claim(zero.clone()), vec![]).unwrap_err(), "duplicate key");

    // In the second field type, var 0 denotes a. In the result type, var 1 denotes n.
    let fields = |carrier, proof| node(7, vec![Array(vec![
        field(label("a"), carrier), field(tag.clone(), proof),
    ])]);
    let dependent = fields(n.clone(), p(0));
    let client_row = fields(imported(0), claim(var(0)));
    let read_a = node(9, vec![var(0), label("a")]);
    let reader = |result| node(3, vec![n.clone(), node(3, vec![dependent.clone(), result])]);
    for (name, a, body, result, goal) in [
        ("reversed", &zero, &read_a, n.clone(), imported(0)),
        ("unusedProof", &one, &read_a, n.clone(), imported(0)),
        ("wrongEndpoint", &zero, &read_zero, p(1), claim(zero.clone())),
    ] {
        let entries = Array(vec![field(tag.clone(), witness.clone()), field(label("a"), a.clone())]);
        let d = reader(result);
        let out = check((&d, &dependent, body), &zero, &client_row, &entries, goal, vec![]);
        println!("  {name} = {}", out.unwrap());
    }
}
