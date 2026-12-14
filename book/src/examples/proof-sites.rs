//! Local field names in a pinned graph of one-field types and transparent re-exports.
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

// The resolver fixes declaration order here. Every owner has the same template and one binder.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Origin {
    unit: u32,
    owner: usize,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Source {
    Here,
    Via(u64, u64), // import position and exported definition
}
use Source::{Here, Via};

#[derive(PartialEq)]
struct Plan {
    imports: Vec<u32>,
    sources: Vec<Source>,
}

struct View<'a> {
    unit: u32,
    wire: &'a [u8],
    exports: Vec<Origin>,
}

#[derive(Default)]
struct Snapshot<'a> {
    plans: std::collections::BTreeMap<u32, Plan>,
    done: Vec<View<'a>>,
}

impl<'a> Snapshot<'a> {
    fn get(&self, index: usize) -> Checked<&View<'a>> {
        self.done.get(index).ok_or_else(|| "missing pinned dependency, so replay is incomplete".into())
    }

    // The independent source pin distinguishes a fresh site from a re-export in a private slot.
    fn add(
        &mut self,
        wire: &'a [u8],
        unit: u32,
        imports: &[usize],
        definitions: &[(Source, Option<u64>)],
    ) -> Checked<usize> {
        let parents = imports.iter().map(|i| self.get(*i)).collect::<Checked<Vec<_>>>()?;
        let plan = Plan {
            imports: parents.iter().map(|p| p.unit).collect(),
            sources: definitions.iter().map(|(s, _)| *s).collect(),
        };
        if self.plans.get(&unit).is_some_and(|old| *old != plan) {
            return Err("conflicting pins for one logical unit".into());
        }

        let mut slots = std::collections::BTreeMap::new();
        let mut bodies = Vec::new();
        let mut exports = Vec::new();
        for (owner, &(source, slot)) in definitions.iter().enumerate() {
            let site = match source {
                Here => Origin { unit, owner },
                Via(i, n) => {
                    let parent = usize::try_from(i).ok().and_then(|j| parents.get(j)).ok_or("no such import")?;
                    *usize::try_from(n).ok().and_then(|j| parent.exports.get(j)).ok_or("no such export")?
                }
            };
            let body = if let Some(slot) = slot {
                if slots.insert(slot, site).is_some_and(|old| old != site) {
                    return Err("one slot has two origins".into());
                }
                record(local(slot))
            } else if let Via(i, n) = source {
                node(16, vec![Uint(i), Uint(n)])
            } else {
                return Err("missing introduction slot, so replay is incomplete".into());
            };
            bodies.push(export(body));
            exports.push(site);
        }
        let inputs: Vec<_> = parents.iter().map(|p| p.wire).collect();
        if wire != package(&inputs, bodies, u(1), u(0)) {
            return Err("package differs from its pin".into());
        }
        let index = self.done.len();
        self.plans.entry(unit).or_insert(plan);
        self.done.push(View { unit, wire, exports });
        Ok(index)
    }

    fn compare(&self, wire: &[u8], a: usize, b: usize) -> Checked<[Origin; 2]> {
        let (left, right) = (self.get(a)?, self.get(b)?);
        if wire != client(left.wire, right.wire) {
            return Err("client differs from its pin".into());
        }
        Ok([*left.exports.first().ok_or("no such export")?, *right.exports.first().ok_or("no such export")?])
    }
}

pub(super) fn checks() {
    let lib = library([0, 1]);
    let alias = library([7, 5]);
    let forward = forwarding(&lib, 0);
    let other = forwarding(&lib, 1);
    let root = client(&forward, &forward);
    let pair = package(&[&forward, &forward], vec![export(record(local(8))), export(record(local(3)))], u(1), u(0));
    let last = forwarding(&pair, 1);

    let mut pins = Snapshot::default();
    let a = pins.add(&lib, 3, &[], &[(Here, Some(0)), (Here, Some(1))]).unwrap();
    let b = pins.add(&lib, 4, &[], &[(Here, Some(0)), (Here, Some(1))]).unwrap();
    let again = pins.add(&alias, 3, &[], &[(Here, Some(7)), (Here, Some(5))]).unwrap();
    let fa = pins.add(&forward, 5, &[a], &[(Via(0, 0), None)]).unwrap();
    let fb = pins.add(&forward, 6, &[b], &[(Via(0, 0), None)]).unwrap();
    let second = pins.add(&other, 7, &[a], &[(Via(0, 1), None)]).unwrap();
    let both = pins.add(&pair, 8, &[fa, fb], &[(Via(0, 0), Some(8)), (Via(1, 0), Some(3))]).unwrap();
    let selected = pins.add(&last, 9, &[both], &[(Via(0, 1), None)]).unwrap();
    for (case, wire, left, right) in [
        ("samePath", root.clone(), fa, fa),
        ("differentUnits", root, fa, fb),
        ("direct", client(&forward, &lib), fa, a),
        ("renumbered", client(&forward, &alias), fa, again),
        ("differentOwners", client(&forward, &other), fa, second),
        ("repackedFirst", client(&pair, &lib), both, a),
        ("repackedSecond", client(&last, &lib), selected, b),
        ("repackedApart", client(&pair, &last), both, selected),
    ] {
        let [x, y] = pins.compare(&wire, left, right).unwrap();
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
    let first = forwarding(&lib, 1);
    let second = forwarding(&first, 0);
    let root = client(&second, &lib);
    let mut pins = Snapshot::default();
    let leaf = pins.add(&lib, 3, &[], &[(Here, Some(9)), (Here, Some(2))]).unwrap();
    let via = pins.add(&first, 4, &[leaf], &[(Via(0, 1), None)]).unwrap();
    let twice = pins.add(&second, 5, &[via], &[(Via(0, 0), None)]).unwrap();
    let actual = pins.compare(&root, twice, leaf).unwrap();
    assert_eq!(actual, [Origin { unit: 3, owner: 1 }, Origin { unit: 3, owner: 0 }]);

    let unpinned = link(&root, &|digest| {
        [&second, &first, &lib].into_iter().find(|p| sha256(p) == digest).cloned()
    });
    assert_eq!(unpinned.unwrap_err(), missing_site(9));
}

#[test]
fn reject_stale_bindings() {
    let lib = library([0, 1]);
    let forward = forwarding(&lib, 0);
    let mut pins = Snapshot::default();
    let a = pins.add(&lib, 3, &[], &[(Here, Some(0)), (Here, Some(1))]).unwrap();
    let swapped = [(Here, Some(1)), (Here, Some(0))];
    assert_eq!(pins.add(&lib, 3, &[], &swapped).unwrap_err(), "package differs from its pin");
    assert_eq!(
        pins.add(&lib, 5, &[], &[(Here, None)]).unwrap_err(),
        "missing introduction slot, so replay is incomplete"
    );
    let duplicate = library([0, 0]);
    assert_eq!(
        pins.add(&duplicate, 3, &[], &[(Here, Some(0)); 2]).unwrap_err(),
        "one slot has two origins"
    );
    let first = [(Via(0, 0), None)];
    let fa = pins.add(&forward, 4, &[a], &first).unwrap();
    assert_eq!(pins.add(&forward, 5, &[a], &[(Via(0, 1), None)]).unwrap_err(), "package differs from its pin");
    assert_eq!(pins.add(&forward, 5, &[fa], &first).unwrap_err(), "package differs from its pin");
    assert_eq!(pins.add(&forward, 5, &[a], &[(Via(0, u64::MAX), None)]).unwrap_err(), "no such export");
    assert_eq!(pins.add(&forward, 5, &[a], &[(Via(u64::MAX, 0), None)]).unwrap_err(), "no such import");
    assert_eq!(
        pins.compare(&client(&lib, &forward), fa, a).unwrap_err(),
        "client differs from its pin"
    );
}

#[test]
fn a_shared_forwarder_must_have_one_dependency() {
    let lib = library([0, 1]);
    let forward = forwarding(&lib, 0);
    let mut pins = Snapshot::default();
    let sites = [(Here, Some(0)), (Here, Some(1))];
    let a = pins.add(&lib, 3, &[], &sites).unwrap();
    let b = pins.add(&lib, 4, &[], &sites).unwrap();
    let first = [(Via(0, 0), None)];
    let fa = pins.add(&forward, 5, &[a], &first).unwrap();
    assert_eq!(pins.add(&forward, 5, &[b], &first).unwrap_err(), "conflicting pins for one logical unit");
    let fb = pins.add(&forward, 6, &[b], &first).unwrap();
    let [x, y] = pins.compare(&client(&forward, &forward), fa, fb).unwrap();
    assert_ne!(x, y);
}

#[test]
fn different_dependencies_can_export_the_same_site() {
    let lib = library([0, 1]);
    let forward = forwarding(&lib, 0);
    let twice = forwarding(&forward, 0);
    let mut pins = Snapshot::default();
    let first = [(Via(0, 0), None)];
    assert_eq!(
        pins.add(&forward, 5, &[0], &first).unwrap_err(),
        "missing pinned dependency, so replay is incomplete"
    );
    let a = pins.add(&lib, 3, &[], &[(Here, Some(0)), (Here, Some(1))]).unwrap();
    let x = pins.add(&forward, 5, &[a], &first).unwrap();
    let y = pins.add(&forward, 6, &[a], &first).unwrap();
    assert_eq!(pins.done[x].exports, pins.done[y].exports);
    pins.add(&twice, 7, &[x], &first).unwrap();
    assert_eq!(pins.add(&twice, 7, &[y], &first).unwrap_err(), "conflicting pins for one logical unit");
}

#[test]
fn a_repacked_key_hides_the_selected_definition() {
    let lib = library([0, 1]);
    let packed = package(&[&lib], vec![export(record(local(7)))], u(1), u(0));
    let root = client(&lib, &packed);

    // Keep the bytes, logical units and dependency edges fixed across snapshots.
    for selected in [0, 1] {
        let mut pins = Snapshot::default();
        let a = pins.add(&lib, 3, &[], &[(Here, Some(0)), (Here, Some(1))]).unwrap();
        let b = pins.add(&packed, 4, &[a], &[(Via(0, selected), Some(7))]).unwrap();
        let [left, right] = pins.compare(&root, a, b).unwrap();
        assert_eq!(left == right, selected == 0);
        assert_eq!(
            pins.add(&packed, 4, &[a], &[(Via(0, 1 - selected), Some(7))]).unwrap_err(),
            "conflicting pins for one logical unit"
        );

        // The equivalent direct re-export carries the selection in its body.
        let direct = forwarding(&lib, selected);
        let c = pins.add(&direct, 4, &[a], &[(Via(0, selected), None)]).unwrap();
        assert_eq!(pins.compare(&client(&lib, &direct), a, c).unwrap(), [left, right]);
    }
}

#[test]
fn a_slot_can_be_shared_only_for_one_origin() {
    let lib = library([0, 1]);
    let fields = |i| package(&[&lib, &lib], vec![export(record(local(7))), export(record(local(i)))], u(1), u(0));
    let same = fields(7);
    let split = fields(8);
    let mut pins = Snapshot::default();
    let sites = [(Here, Some(0)), (Here, Some(1))];
    let a = pins.add(&lib, 3, &[], &sites).unwrap();
    let b = pins.add(&lib, 4, &[], &sites).unwrap();
    let shape = |i| [(Via(0, 0), Some(7)), (Via(1, 0), Some(i))];
    assert_eq!(pins.add(&same, 5, &[a, b], &shape(7)).unwrap_err(), "one slot has two origins");
    pins.add(&split, 5, &[a, b], &shape(8)).unwrap();
    let swap = [(Via(1, 0), Some(7)), (Via(0, 0), Some(8))];
    assert_eq!(pins.add(&split, 5, &[a, b], &swap).unwrap_err(), "conflicting pins for one logical unit");
    let paired = pins.add(&same, 6, &[a, a], &shape(7)).unwrap();
    let aliases = pins.add(&split, 6, &[a, a], &shape(8)).unwrap();
    assert_eq!(pins.done[paired].exports, pins.done[aliases].exports);
    assert_eq!(pins.done[paired].exports, [Origin { unit: 3, owner: 0 }; 2]);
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
