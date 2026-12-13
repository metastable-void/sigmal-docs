//! Local field names behind imports. Only the fixed declarations below can be pinned.
use super::*;

fn u(i: u64) -> Item {
    node(2, vec![Uint(i)])
}
fn local(slot: u64) -> Item {
    node(3, vec![Uint(slot)])
}
fn arrow(a: Item, b: Item) -> Item {
    node(3, vec![a, b])
}
fn identity(domain: Item) -> Item {
    node(4, vec![domain, node(0, vec![Uint(0)])])
}
fn record(key: Item) -> Item {
    node(7, vec![Array(vec![Array(vec![key, u(0)])])])
}
fn export(body: Item) -> Item {
    Array(vec![u(1), body])
}

fn package(inputs: &[&[u8]], definitions: Vec<Item>, claim: Item, evidence: Item) -> Vec<u8> {
    let imports = inputs.iter().map(|input| Bytes(sha256(input).to_vec())).collect();
    bytes(&Array(vec![
        Text("sigmal-proof".into()),
        Uint(1),
        Text("first".into()),
        Array(imports),
        Array(vec![]),
        Array(definitions),
        claim,
        evidence,
    ]))
}

fn library(slots: [u64; 2]) -> Vec<u8> {
    package(&[], slots.map(|s| export(record(local(s)))).to_vec(), u(1), u(0))
}

fn forwarding(input: &[u8], index: u64) -> Vec<u8> {
    let imported = node(16, vec![Uint(0), Uint(index)]);
    package(&[input], vec![export(imported)], u(1), u(0))
}

fn client(left: &[u8], right: &[u8]) -> Vec<u8> {
    let first = node(16, vec![Uint(0), Uint(0)]);
    let second = node(16, vec![Uint(1), Uint(0)]);
    package(&[left, right], vec![], arrow(first.clone(), second), identity(first))
}

// Each fixed owner introduces one site in the same normalized template.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Origin {
    unit: u32,
    owner: u8,
}

#[derive(Debug)]
struct Pinned<'a> {
    wire: &'a [u8],
    exports: Vec<Origin>,
}

impl<'a> Pinned<'a> {
    // The resolver pins the logical unit and the two owners' slot assignments.
    // Re-encoding checks every byte, including the profile, claim and evidence.
    fn leaf(wire: &'a [u8], unit: u32, slots: [u64; 2]) -> Checked<Self> {
        if slots[0] == slots[1] {
            return Err("two introductions share a slot".into());
        }
        if wire != library(slots) {
            return Err("library differs from its pin".into());
        }
        Ok(Self { wire, exports: vec![Origin { unit, owner: 0 }, Origin { unit, owner: 1 }] })
    }

    fn forward(wire: &'a [u8], dependency: &Pinned<'_>, index: u64) -> Checked<Self> {
        let site = usize::try_from(index)
            .ok()
            .and_then(|i| dependency.exports.get(i))
            .ok_or("no such export")?;
        if wire != forwarding(dependency.wire, index) {
            return Err("forwarder differs from its pin".into());
        }
        Ok(Self { wire, exports: vec![*site] })
    }
}

fn resolve(wire: &[u8], left: &Pinned<'_>, right: &Pinned<'_>) -> Checked<[Origin; 2]> {
    if wire != client(left.wire, right.wire) {
        return Err("client differs from its pin".into());
    }
    Ok([left.exports[0], right.exports[0]])
}

pub(super) fn checks() {
    let lib = library([0, 1]);
    let alias = library([7, 5]);
    let a = Pinned::leaf(&lib, 3, [0, 1]).unwrap();
    let b = Pinned::leaf(&lib, 4, [0, 1]).unwrap();
    let again = Pinned::leaf(&alias, 3, [7, 5]).unwrap();
    let forward = forwarding(&lib, 0);
    let other = forwarding(&lib, 1);
    let fa = Pinned::forward(&forward, &a, 0).unwrap();
    let fb = Pinned::forward(&forward, &b, 0).unwrap();
    let second = Pinned::forward(&other, &a, 1).unwrap();
    let root = client(&forward, &forward);
    for (case, wire, left, right) in [
        ("samePath", root.clone(), &fa, &fa),
        ("differentUnits", root, &fa, &fb),
        ("direct", client(&forward, &lib), &fa, &a),
        ("renumbered", client(&forward, &alias), &fa, &again),
        ("differentOwners", client(&forward, &other), &fa, &second),
    ] {
        let [x, y] = resolve(&wire, left, right).unwrap();
        println!(
            "  {case} = compareSites (site {} {}) (site {} {})",
            x.unit, x.owner, y.unit, y.owner
        );
    }
}

#[test]
fn repeated_forwarding_keeps_the_original_owner() {
    let lib = library([9, 2]);
    read(&lib).unwrap();
    let leaf = Pinned::leaf(&lib, 3, [9, 2]).unwrap();
    let first = forwarding(&lib, 1);
    let via = Pinned::forward(&first, &leaf, 1).unwrap();
    let second = forwarding(&first, 0);
    let twice = Pinned::forward(&second, &via, 0).unwrap();
    let root = client(&second, &lib);
    let actual = resolve(&root, &twice, &leaf).unwrap();
    assert_eq!(actual, [Origin { unit: 3, owner: 1 }, Origin { unit: 3, owner: 0 }]);

    let unpinned = link(&root, &|digest| {
        [&second, &first, &lib].into_iter().find(|p| sha256(p) == digest).cloned()
    });
    assert_eq!(unpinned.unwrap_err(), missing_site(9));
}

#[test]
fn reject_stale_bindings() {
    let lib = library([0, 1]);
    let a = Pinned::leaf(&lib, 3, [0, 1]).unwrap();
    assert_eq!(Pinned::leaf(&lib, 3, [1, 0]).unwrap_err(), "library differs from its pin");
    assert_eq!(
        Pinned::leaf(&library([0, 0]), 3, [0, 0]).unwrap_err(),
        "two introductions share a slot"
    );
    let forward = forwarding(&lib, 0);
    let fa = Pinned::forward(&forward, &a, 0).unwrap();
    assert_eq!(Pinned::forward(&forward, &a, 1).unwrap_err(), "forwarder differs from its pin");
    assert_eq!(Pinned::forward(&forward, &fa, 0).unwrap_err(), "forwarder differs from its pin");
    assert_eq!(Pinned::forward(&forward, &fa, u64::MAX).unwrap_err(), "no such export");
    assert_eq!(
        resolve(&client(&lib, &forward), &fa, &a).unwrap_err(),
        "client differs from its pin"
    );
}

#[test]
fn forwarding_a_type_keeps_its_local_key_dependency() {
    let def = |i| node(1, vec![Uint(i)]);
    let leaf = |key, n| {
        let p = package(&[], vec![export(record(key))], u(n + 1), u(n));
        read(&p).unwrap();
        p
    };
    let forward = |p: &[u8]| forwarding(p, 0);
    let compare = |first: &[u8], second: &[u8]| {
        let middle = forward(first);
        let client = client(&middle, second);
        link(&client, &|digest| {
            [middle.as_slice(), first, second]
                .into_iter()
                .find(|p| sha256(p) == digest)
                .map(<[u8]>::to_vec)
        })
    };
    // Different final claims keep the leaf packages distinct even for equal keys.
    let link_types = |a, b| compare(&leaf(a, 0), &leaf(b, 1));
    let text = || node(0, vec![Text("x".into())]);
    assert_eq!(link_types(local(0), local(0)).unwrap_err(), missing_site(0));
    assert_eq!(link_types(local(7), text()).unwrap_err(), missing_site(7));
    assert_eq!(link_types(text(), local(u64::MAX)).unwrap_err(), missing_site(u64::MAX));

    let linked = read(&link_types(text(), text()).unwrap()).unwrap();
    assert_eq!(linked.definitions.len(), 3);
    assert_eq!(linked.definitions[1][1], def(0));
    assert_eq!(linked.claim, arrow(def(1), def(2)));
    assert_eq!(linked.evidence, identity(def(1)));

    // The second path reaches the same bytes directly or through an identical forwarder.
    let branded = leaf(local(0), 0);
    for second in [&branded, &forward(&branded)] {
        assert_eq!(compare(&branded, second).unwrap_err(), missing_site(0));
    }
    let plain = leaf(text(), 0);
    for (second, target) in [(&plain, 0), (&forward(&plain), 1)] {
        let shared = read(&compare(&plain, second).unwrap()).unwrap();
        assert_eq!(shared.definitions.len(), 2);
        assert_eq!(shared.definitions[1][1], def(0));
        assert_eq!(shared.claim, arrow(def(1), def(target)));
        assert_eq!(shared.evidence, identity(def(1)));
    }
}
