// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use sigmal::Lookup;

const SITES: &[u8] = include_bytes!("../../../book/src/examples/nominal-sites.sigmal");

fn export(source: &[u8]) -> Vec<u8> {
    Compiler::new()
        .check(source)
        .unwrap()
        .into_interface()
        .unwrap()
}

fn judgment(interface: &[u8]) -> Item {
    edit(&mut decode(interface).unwrap(), &[4]).clone()
}

#[test]
fn pinned_producer_shares_one_introduction_and_keeps_its_twins_apart() {
    let saved = export(SITES);
    let reformatted = export(&[b":: reformatted\n ".as_slice(), SITES].concat());
    assert_eq!(saved, reformatted);
    assert_eq!(judgment(&saved), judgment(&reformatted));
    let mut c = Compiler::new();
    for id in ["src", "copy"] {
        c.add_unit(id, SITES).unwrap();
        c.add_interface(id, saved.as_slice()).unwrap();
    }
    c.add_unit("iface", b".src").unwrap();
    c.add_unit(
        "made",
        br"
        s : .src.shared.first = &{ value = 5; };
        a : .src.separate.first = &{ value = 7; };
        b : .src.separate.second = &{ value = 11; };
        &{ shared = s; first = a; second = b; }",
    )
    .unwrap();
    let read = br"Nat = .std.core.Nat; &{
        shared = \ (x : .iface.shared.second) -> Nat = x.value;
        first = \ (x : .iface.separate.first) -> Nat = x.value;
        second = \ (x : .iface.separate.second) -> Nat = x.value;
    }";
    let reader = c.check(read).unwrap().into_interface().unwrap();
    c.add_unit("read", read).unwrap();
    c.add_interface("read", reader).unwrap();
    for (field, n) in [("shared", 5), ("first", 7), ("second", 11)] {
        let client = format!(".read.{field} (.made.{field})");
        assert_eq!(c.check(client.as_bytes()).unwrap().as_nat(), Some(n));
    }
    for bad in [
        ".read.first (.made.second)",
        ".read.first (.made.shared)",
        "x : .copy.shared.first = .made.shared; x",
    ] {
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn a_saved_interface_accepts_token_equivalent_source() {
    let original = b"k = @{}; &{ key = k; @{ k } = 42; }";
    let reformatted = b":: prefix\n k\t= @{}; :: middle\n &{ key = k; @{ k } = 42; }";
    let saved = export(original);
    assert_eq!(saved, export(reformatted));
    let mut c = Compiler::new();
    c.add_unit("p", reformatted).unwrap();
    c.add_interface("p", saved.clone()).unwrap();
    assert_eq!(c.check(b".p.@{ .p.key }").unwrap().as_nat(), Some(42));

    let mut old = decode(&saved).unwrap();
    *edit(&mut old, &[1]) = Uint(2);
    let mut old_bytes = Vec::new();
    encode(&old, &mut old_bytes);
    let mut c = Compiler::new();
    c.add_unit("p", original).unwrap();
    c.add_interface("p", old_bytes).unwrap();
    assert_eq!(c.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn independent_public_fields_keep_their_sites_when_reordered() {
    let original = b"&{ left = &@{} {}; right = &@{} {}; }";
    let reordered = b"&{ right = &@{} {}; left = &@{} {}; }";
    let saved = export(original);
    let fresh = export(reordered);
    assert_eq!(saved, fresh);
    assert_eq!(judgment(&saved), judgment(&fresh));
    assert_ne!(
        judgment(&saved),
        judgment(&export(b"&{ left = &@{} {}; right = left; }"))
    );

    let mut compiler = Compiler::new();
    compiler.add_unit("p", reordered).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
    compiler
        .check(b"x : .p.left = &{}; y : .p.left = x; y")
        .unwrap();
    assert_eq!(
        compiler
            .check(b"x : .p.left = &{}; y : .p.right = x; y")
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );

    let nested = b"&{ group = &{ left = &@{} {}; right = &@{} {}; }; }";
    let nested_reordered = b"&{ group = &{ right = &@{} {}; left = &@{} {}; }; }";
    assert_eq!(
        judgment(&export(nested)),
        judgment(&export(nested_reordered))
    );

    let reads_sibling = b"z = 9; &{ z = 7; a = z; }";
    let reads_outer = b"z = 9; &{ a = z; z = 7; }";
    assert_ne!(export(reads_sibling), export(reads_outer));
}

#[test]
fn a_local_owner_key_keeps_its_path_when_an_entry_becomes_a_unit() {
    let source = b"key = @{}; r = &{ @{ key } = { s = @{}; s }; }; &{ key = key; r = r; }";
    let saved = export(source);
    let mut compiler = Compiler::new();
    for unit in ["p", "q"] {
        compiler.add_unit(unit, source).unwrap();
        compiler.add_interface(unit, saved.as_slice()).unwrap();
    }
    compiler.check(b".p.r.@{ .p.key }").unwrap();
    compiler.check(b".q.r.@{ .q.key }").unwrap();
    compiler
        .check(b"&{ @{ .p.r.@{ .p.key } } = 1; @{ .q.r.@{ .q.key } } = 2; }")
        .unwrap();
}

#[test]
fn dependent_record_fields_keep_their_binder_order_in_an_interface() {
    let source = b"R = &{ z : $ { 0 }; a : z; }; p : R = &{ z = .std.core.Nat; a = 7; }; p";
    let saved = export(source);
    let mut compiler = Compiler::new();
    compiler.add_unit("p", source).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p.a").unwrap().as_nat(), Some(7));

    let mixed = b"R = &{ z : $ { 0 }; y : z; a : .std.core.Nat; }; p : R = &{ z = .std.core.Nat; y = 7; a = 8; }; p";
    let saved = export(mixed);
    let mut compiler = Compiler::new();
    compiler.add_unit("p", mixed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p.y").unwrap().as_nat(), Some(7));
}

#[test]
fn local_key_and_symbol_share_a_slot_and_the_resolver_budget() {
    let src = br"k = @{}; &{ key = k; @{ k } = 42; }";
    let saved = export(src);
    let mut c = Compiler::new();
    assert_eq!(*edit(&mut decode(&saved).unwrap(), &[3]), Uint(1));
    let limit = 2 * "row".len() + src.len() + saved.len();
    c.add_interface("row", saved).unwrap();
    for budget in [limit, limit - 1] {
        c.limits.resolver_bytes = budget;
        let mut reads = 0;
        let result = c.check_with(b".a.@{ .b.key }", None, |query, offer| match query {
            Lookup::Text("a" | "b") => offer(b"row"),
            Lookup::Read("row") => {
                reads += 1;
                offer(src)
            }
            _ => panic!("{query:?}"),
        });
        assert_eq!(reads, 1);
        if budget == limit {
            assert_eq!(result.unwrap().as_nat(), Some(42));
        } else {
            assert_eq!(result.unwrap_err().kind, ErrorKind::Limit);
        }
    }
}

#[test]
fn loading_a_dependency_first_cannot_renumber_constructors_or_arms() {
    let producer = br"E = #{ @{ .a }; @{ .b }; @{ .c }; Other; };
        &{ t = E; x = E.@{ .a };
           read = \ (x : E) -> .std.core.Nat = ^ x {
               @{ .a } => 7; @{ .b } => 11; @{ .c } => 13; Other => 0;
           };
        }";
    let mut c = Compiler::new();
    for id in ["a", "b", "c"] {
        c.add_unit(id, b"k = @{}; k").unwrap();
    }
    let saved = c.check(producer).unwrap().into_interface().unwrap();
    c.add_unit("p", producer).unwrap();
    c.add_interface("p", saved.as_slice()).unwrap();
    for first in ["_ = .a;", "_ = .b; _ = .c;", "_ = .c; _ = .b;"] {
        let unit = format!("{first} .p");
        assert_eq!(
            judgment(&c.check(unit.as_bytes()).unwrap().into_interface().unwrap()),
            judgment(&saved)
        );
        let client = format!("{first} .p.read (.p.x)");
        assert_eq!(c.check(client.as_bytes()).unwrap().as_nat(), Some(7));
    }
}

#[test]
fn sites_in_labels_binders_and_arms_are_checked_against_source() {
    for source in [
        r"k = @{}; T = &{ @{ k } : .std.core.Nat; }; \ (r : T) -> .std.core.Nat = r.@{ k }",
        r"k = @{}; E = #{ @{ k }; Other; }; \ (x : E) -> .std.core.Nat = ^ x { @{ k } => 9; Other => 1; }",
        r"\ (A : $ { 0 }) -> $ { 0 } = &@{} { v : A; }",
        r"X = #@{} { Nil; Cons : X -> X; }; X.Cons X.Nil",
    ] {
        let src = source.as_bytes();
        let mut c = Compiler::new();
        let result = c.check(src).unwrap_or_else(|e| panic!("{e}: {source}"));
        let proof = result.into_proof_package().unwrap();
        let mut portable = Compiler::new();
        portable.add_portable_package("p", proof).unwrap();
        portable.check(b".p").unwrap();
        let saved = c
            .check(src)
            .unwrap()
            .into_interface()
            .unwrap_or_else(|e| panic!("{e}: {source}"));
        c.add_unit("p", src).unwrap();
        c.add_interface("p", saved).unwrap();
        c.check(b".p").unwrap();
    }
}

#[test]
fn the_interface_records_sharing_but_the_source_supplies_the_sites() {
    let one = b"T = &@{} {}; &{ a = T; b = T; }";
    let two = b"&{ a = &@{} {}; b = &@{} {}; }";
    let mut c = Compiler::new();
    c.add_unit("q", one).unwrap();
    let forwarded = c.check(b".q").unwrap().into_interface().unwrap();
    assert_eq!(judgment(&forwarded), judgment(&export(one)));
    assert_ne!(judgment(&forwarded), judgment(&export(two)));
    for (source, other) in [
        (one.as_slice(), two.as_slice()),
        (two.as_slice(), one.as_slice()),
    ] {
        let mut c = Compiler::new();
        c.add_unit("p", source).unwrap();
        c.add_interface("p", export(other)).unwrap();
        assert_eq!(c.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn verification_uses_the_remaining_steps_even_without_local_keys() {
    let mut c = Compiler::new();
    let source = b"$ { 0 }";
    let saved = export(source);
    c.add_unit("p", source).unwrap();
    c.limits.steps = saved.len();
    c.check(b".p").unwrap();
    c.add_interface("p", saved).unwrap();
    let err = c.check(b".p").unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    assert_eq!(err.unit.as_deref(), Some("p (interface)"));
}

#[test]
fn interfaces_cannot_substitute_for_proofs_or_choose_a_site() {
    let src = b"a = @{}; b = @{}; &{ x = a; y = b; }";
    let saved = export(src);
    let mut envelope = decode(&saved).unwrap();
    assert_eq!(*edit(&mut envelope, &[3]), Uint(2));
    let Bytes(proof) = edit(&mut envelope, &[4]) else {
        panic!()
    };
    let mut c = Compiler::new();
    let claim = b"&{ x : .std.core.Sym; y : .std.core.Sym; }";
    assert_eq!(
        c.replay(proof, claim).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert!(c.replay(&saved, claim).is_err());
    let mut terms = decode(proof).unwrap();
    for (field, slot) in [(0, 1), (1, 0)] {
        *edit(&mut terms, &[7, 2, field, 1, 1]) = Uint(slot);
    }
    *proof = bytes(&terms);
    c.add_interface("p", bytes(&envelope)).unwrap();
    assert!(c.add_evidence("p", saved).is_err());
    assert!(c.check(b".p").is_err());
    c.add_unit("p", src).unwrap();
    c.check(b"0").unwrap();
    let err = c.check(b"_ = .p; 42").unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("p (interface)"));
    assert_eq!(err.kind, ErrorKind::Invalid);
}

#[test]
fn direct_sites_survive_unrelated_siblings_and_binding_order() {
    let original = b"a = @{}; b = @{}; &{ x = a; y = b; }";
    let saved = export(original);
    for source in [
        b"a = @{}; b = @{}; n = 0; &{ x = a; y = b; }".as_slice(),
        b"c = @{}; a = @{}; b = @{}; &{ x = a; y = b; }",
        b"b = @{}; a = @{}; &{ x = a; y = b; }",
    ] {
        assert_eq!(saved, export(source));
        let mut compiler = Compiler::new();
        for id in ["p", "q"] {
            compiler.add_unit(id, source).unwrap();
            compiler.add_interface(id, saved.as_slice()).unwrap();
        }
        compiler.check(b".p").unwrap();
        assert_eq!(
            compiler
                .check(b"x : &@ @{ .p.x } {} = &{}; y : &@ @{ .q.x } {} = x; y")
                .unwrap_err()
                .kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn named_owner_sites_use_the_checked_owner() {
    let source = b"a = { s = @{}; s }; &{ x = a; }";
    let sibling = b"a = { s = @{}; s }; n = 0; &{ x = a; }";
    let saved = export(source);
    assert_eq!(saved, export(sibling));
    assert_eq!(saved, export(b"n = 0; a = { s = @{}; s }; &{ x = a; }"));
    assert_eq!(
        saved,
        export(b"a = { s = @{}; ignored = 0; s }; &{ x = a; }")
    );
    let mut compiler = Compiler::new();
    compiler
        .add_unit("p", b"n = 0; a = { s = @{}; s }; &{ x = a; }")
        .unwrap();
    compiler.add_interface("p", saved.as_slice()).unwrap();
    compiler.check(b".p").unwrap();

    let dependent = b"n = 0; a = { s = @{}; &{ s = s; m = n; } }; a.s";
    let changed = b"n = 1; a = { s = @{}; &{ s = s; m = n; } }; a.s";
    assert_eq!(judgment(&export(dependent)), judgment(&export(changed)));
    assert_ne!(export(dependent), export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", export(dependent)).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let swapped = b"a = { s = @{}; t = @{}; u = @{}; &{ s = s; y = t; z = u; } }; a.s";
    let swapped_changed = b"a = { s = @{}; t = @{}; u = @{}; &{ s = s; y = u; z = t; } }; a.s";
    assert_eq!(
        judgment(&export(swapped)),
        judgment(&export(swapped_changed))
    );
    assert_ne!(export(swapped), export(swapped_changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", swapped_changed).unwrap();
    compiler.add_interface("p", export(swapped)).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let shadowed = b"a = { a = @{}; a }; a";
    assert_eq!(export(shadowed), export(b"a = { a = @{}; a }; n = 0; a"));
    assert_eq!(
        export(shadowed),
        export(b"a = { a = @{}; ignored = 0; a }; a")
    );

    let profile = b"id = { s = @{}; ignored = 0; s }; &{ ... } = .std.core.prelude; id";
    let changed = b"id = { s = @{}; s }; &{ ... } = .std.core.prelude; id";
    assert_eq!(export(profile), export(changed));

    let original = b"n = 0; a = { s = @{}; r = &{ s = s; m = n; }; r.s }; a";
    let changed = b"n = 1; a = { s = @{}; r = &{ s = s; m = n; }; r.s }; a";
    assert_eq!(export(original), export(changed));
}

#[test]
fn named_owner_evidence_follows_sites_from_other_owners() {
    let original =
        b"b = { t = @{}; &{ t = t; m = 0; } }; a = { s = @{}; &{ s = s; k = b.t; } }; a.s";
    let changed =
        b"b = { t = @{}; &{ t = t; m = 1; } }; a = { s = @{}; &{ s = s; k = b.t; } }; a.s";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let original =
        b"&{ ... } = &{ t = { u = @{}; u }; m = 0; }; a = { s = @{}; &{ s = s; k = t; } }; a.s";
    let changed =
        b"&{ ... } = &{ t = { u = @{}; u }; m = 1; }; a = { s = @{}; &{ s = s; k = t; } }; a.s";
    assert_eq!(judgment(&export(original)), judgment(&export(changed)));
    assert_ne!(export(original), export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", export(original)).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn imported_anonymous_site_uses_its_pinned_dependency() {
    let dependency = b"&{ x = { s = @{}; s }; }";
    let mut original = Compiler::new();
    original.add_unit("d", dependency).unwrap();
    let saved = original.check(b".d.x").unwrap().into_interface().unwrap();
    let mut edited = Compiler::new();
    edited.add_unit("d", dependency).unwrap();
    assert_eq!(
        saved,
        edited
            .check(b"unused = 0; .d.x")
            .unwrap()
            .into_interface()
            .unwrap()
    );
    edited.add_unit("p", b"unused = 0; .d.x").unwrap();
    edited.add_interface("p", saved).unwrap();
    edited.check(b".p").unwrap();

    let mut original = Compiler::new();
    original
        .add_unit("d", b"&{ x = { s = @{}; &{ s = s; m = 0; } }; }")
        .unwrap();
    let saved = original.check(b".d.x.s").unwrap().into_interface().unwrap();
    let mut changed = Compiler::new();
    changed
        .add_unit("d", b"&{ x = { s = @{}; &{ s = s; m = 1; } }; }")
        .unwrap();
    let fresh = changed.check(b".d.x.s").unwrap().into_interface().unwrap();
    assert_eq!(judgment(&saved), judgment(&fresh));
    assert_ne!(saved, fresh);
    changed.add_unit("p", b".d.x.s").unwrap();
    changed.add_interface("p", saved).unwrap();
    assert_eq!(changed.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn imported_erased_owner_uses_the_dependency_snapshot() {
    let dependency = b"n = 0; &{ z = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }";
    let mut original = Compiler::new();
    original.add_unit("d", dependency).unwrap();
    let saved = original.check(b".d.z").unwrap().into_interface().unwrap();

    let mut sibling = Compiler::new();
    sibling.add_unit("d", dependency).unwrap();
    let source = b"unused = 0; .d.z";
    assert_eq!(
        saved,
        sibling.check(source).unwrap().into_interface().unwrap()
    );
    sibling.add_unit("p", source).unwrap();
    sibling.add_interface("p", saved.clone()).unwrap();
    sibling.check(b".p").unwrap();

    let mut changed = Compiler::new();
    changed
        .add_unit(
            "d",
            b"n = 1; &{ z = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }",
        )
        .unwrap();
    assert_eq!(
        judgment(&saved),
        judgment(&changed.check(b".d.z").unwrap().into_interface().unwrap())
    );
    changed.add_unit("p", source).unwrap();
    changed.add_interface("p", saved).unwrap();
    assert_eq!(changed.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let mut original = Compiler::new();
    original.add_unit("d", dependency).unwrap();
    original.add_unit("middle", b".d.z").unwrap();
    let saved = original
        .check(b".middle")
        .unwrap()
        .into_interface()
        .unwrap();
    let mut changed = Compiler::new();
    changed
        .add_unit(
            "d",
            b"n = 1; &{ z = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }",
        )
        .unwrap();
    changed.add_unit("middle", b".d.z").unwrap();
    assert_eq!(
        judgment(&saved),
        judgment(&changed.check(b".middle").unwrap().into_interface().unwrap())
    );
    changed.add_unit("p", b".middle").unwrap();
    changed.add_interface("p", saved).unwrap();
    assert_eq!(changed.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let mixed =
        b"n = 0; &{ imported = .d.z; own = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }";
    let edited =
        b"n = 1; &{ imported = .d.z; own = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }";
    let mut original = Compiler::new();
    original.add_unit("d", dependency).unwrap();
    let saved = original.check(mixed).unwrap().into_interface().unwrap();
    let mut changed = Compiler::new();
    changed.add_unit("d", dependency).unwrap();
    assert_eq!(
        judgment(&saved),
        judgment(&changed.check(edited).unwrap().into_interface().unwrap())
    );
    changed.add_unit("p", edited).unwrap();
    changed.add_interface("p", saved).unwrap();
    assert_eq!(changed.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn swapping_imported_erased_sites_changes_the_interface() {
    let dependency = b"&{ z = (&{ x = { s = @{}; &{ s = s; } }; }).x.s; w = (&{ x = { s = @{}; &{ s = s; } }; }).x.s; }";
    for (original, swapped) in [
        (
            b"&{ a = .d.z; b = .d.w; }".as_slice(),
            b"&{ a = .d.w; b = .d.z; }".as_slice(),
        ),
        (
            b"a = { s = @{}; &{ s = s; k = .d.z; } }; a.s".as_slice(),
            b"a = { s = @{}; &{ s = s; k = .d.w; } }; a.s".as_slice(),
        ),
    ] {
        let mut before = Compiler::new();
        before.add_unit("d", dependency).unwrap();
        let saved = before.check(original).unwrap().into_interface().unwrap();
        let mut after = Compiler::new();
        after.add_unit("d", dependency).unwrap();
        let fresh = after.check(swapped).unwrap().into_interface().unwrap();
        assert_eq!(judgment(&saved), judgment(&fresh));
        assert_ne!(saved, fresh);
        after.add_unit("p", swapped).unwrap();
        after.add_interface("p", saved).unwrap();
        assert_eq!(after.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn many_sites_in_one_owner_share_the_owner_check() {
    let mut source = String::from("a = { ");
    for i in 0..210 {
        source.push_str(&format!("s{i} = @{{}}; "));
    }
    source.push_str("&{ ");
    for i in 0..210 {
        source.push_str(&format!("s{i} = s{i}; "));
    }
    source.push_str("} }; a");
    let saved = export(source.as_bytes());
    let sibling = format!("u = 0; {source}");
    assert_eq!(saved, export(sibling.as_bytes()));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling.as_bytes()).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn an_import_after_an_owner_changes_the_dependency_transcript() {
    let source = b"a = { s = @{}; s }; a";
    let later_import = b"a = { s = @{}; s }; u = .q; a";
    let saved = export(source);
    let mut compiler = Compiler::new();
    compiler.add_unit("q", b"0").unwrap();
    let changed = compiler
        .check(later_import)
        .unwrap()
        .into_interface()
        .unwrap();
    assert_ne!(saved, changed);
}

#[test]
fn text_named_fields_in_anonymous_results_keep_their_sites() {
    let source = b"&{ x = { s = @{}; s }; }";
    let sibling = b"n = 0; &{ x = { s = @{}; s }; }";
    let saved = export(source);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved.clone()).unwrap();
    compiler.check(b".p").unwrap();

    let changed = b"&{ x = { t = @{}; t }; }";
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let original =
        b"b = { t = @{}; &{ t = t; m = 0; } }; &{ x = { s = @{}; &{ s = s; k = b.t; } }; }";
    let changed =
        b"b = { t = @{}; &{ t = t; m = 1; } }; &{ x = { s = @{}; &{ s = s; k = b.t; } }; }";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let projected = b"n = 0; (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s";
    let changed = b"n = 1; (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s";
    assert_eq!(judgment(&export(projected)), judgment(&export(changed)));
    assert_ne!(export(projected), export(changed));

    let projected = b"n = 0; &{ z = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }";
    let changed = b"n = 1; &{ z = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; }";
    assert_eq!(judgment(&export(projected)), judgment(&export(changed)));
    assert_ne!(export(projected), export(changed));
}

#[test]
fn a_local_key_inside_a_site_path_pins_its_owner() {
    let original = b"k = { s = @{}; &{ s = s; m = 0; } }; &{ x = (&{ @{ k.s } = { t = @{}; t }; }).@{ k.s }; }";
    let changed = b"k = { s = @{}; &{ s = s; m = 1; } }; &{ x = (&{ @{ k.s } = { t = @{}; t }; }).@{ k.s }; }";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let original = b"n = 0; a = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; a";
    let changed = b"n = 1; a = (&{ x = { s = @{}; &{ s = s; m = n; } }; }).x.s; a";
    assert_eq!(judgment(&export(original)), judgment(&export(changed)));
    assert_ne!(export(original), export(changed));
}

#[test]
fn erased_intermediate_owners_use_exact_tokens() {
    for (original, changed) in [
        (
            b"n = 0; &{ z = { r = &{ x = { s = @{}; &{ s = s; m = n; } }; }; r.x.s }; }".as_slice(),
            b"n = 1; &{ z = { r = &{ x = { s = @{}; &{ s = s; m = n; } }; }; r.x.s }; }".as_slice(),
        ),
        (
            b"n = 0; a = { &{ s; } = { t = @{}; &{ s = t; m = n; } }; s }; a".as_slice(),
            b"n = 1; a = { &{ s; } = { t = @{}; &{ s = t; m = n; } }; s }; a".as_slice(),
        ),
    ] {
        let saved = export(original);
        assert_eq!(judgment(&saved), judgment(&export(changed)));
        assert_ne!(saved, export(changed));
        let mut compiler = Compiler::new();
        compiler.add_unit("p", changed).unwrap();
        compiler.add_interface("p", saved).unwrap();
        assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn named_record_field_owner_survives_siblings_and_pins_its_value() {
    let original = b"a = { r = &{ x = { s = @{}; s }; m = 0; }; r.x }; a";
    let sibling = b"u = 0; a = { r = &{ m = 0; x = { s = @{}; s }; }; r.x }; a";
    let saved = export(original);
    assert_eq!(saved, export(sibling));
    let computed =
        b"a = { r = &{ @{ .std.core.TextSym \"x\" } = { s = @{}; s }; m = 0; }; r.x }; a";
    assert_eq!(saved, export(computed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved.clone()).unwrap();
    compiler.check(b".p").unwrap();

    let changed = b"a = { r = &{ x = { s = @{}; s }; m = 1; }; r.x }; a";
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved.clone()).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let renamed = b"a = { r = &{ y = { s = @{}; s }; m = 0; }; r.y }; a";
    assert_ne!(saved, export(renamed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", renamed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let two_sites = b"a = { r = &{ x = { s = @{}; s }; y = { t = @{}; t }; }; r.x }; a";
    let reordered = b"a = { r = &{ y = { t = @{}; t }; x = { s = @{}; s }; }; r.x }; a";
    assert_eq!(judgment(&export(two_sites)), judgment(&export(reordered)));
    assert_ne!(export(two_sites), export(reordered));

    let nested =
        b"n = 0; a = { r = &{ g = &{ x = { s = @{}; &{ s = s; m = n; } }; }; }; r.g.x.s }; a";
    let nested_changed =
        b"n = 1; a = { r = &{ g = &{ x = { s = @{}; &{ s = s; m = n; } }; }; }; r.g.x.s }; a";
    let nested_saved = export(nested);
    assert_eq!(judgment(&nested_saved), judgment(&export(nested_changed)));
    assert_ne!(nested_saved, export(nested_changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", nested_changed).unwrap();
    compiler.add_interface("p", nested_saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let original = b"n = 0; a = { r = &{ x = { s = @{}; &{ s = s; m = n; } }; }; r.x.s }; a";
    let changed = b"n = 1; a = { r = &{ x = { s = @{}; &{ s = s; m = n; } }; }; r.x.s }; a";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn nested_named_owners_survive_a_sibling_but_pin_captured_values() {
    let source = b"a = { r = { s = @{}; &{ s = s; m = 0; } }; r.s }; a";
    let sibling = b"u = 0; a = { r = { s = @{}; &{ s = s; m = 0; } }; r.s }; a";
    let saved = export(source);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();

    let original = b"n = 0; a = { r = { s = @{}; &{ s = s; m = n; } }; r.s }; a";
    let changed = b"n = 1; a = { r = { s = @{}; &{ s = s; m = n; } }; r.s }; a";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let discarded = b"n = 0; a = { r = { s = @{}; m = n; s }; r }; a";
    let changed_discarded = b"n = 1; a = { r = { s = @{}; m = n; s }; r }; a";
    assert_eq!(export(discarded), export(changed_discarded));
}

#[test]
fn nested_named_nominal_owners_survive_a_sibling_but_pin_captured_values() {
    for nominal in ["&@{} { v : .std.core.Nat; }", "#@{} { A; B; }"] {
        let source = format!("n = 0; a = {{ T = {nominal}; &{{ T = T; hidden = n; }} }}; a.T");
        let sibling = format!(
            "n = 0; unrelated = 42; a = {{ T = {nominal}; ignored = 0; &{{ T = T; hidden = n; }} }}; a.T"
        );
        let changed = format!("n = 1; a = {{ T = {nominal}; &{{ T = T; hidden = n; }} }}; a.T");
        let saved = export(source.as_bytes());
        assert_eq!(saved, export(sibling.as_bytes()));
        let mut compiler = Compiler::new();
        compiler.add_unit("p", sibling.as_bytes()).unwrap();
        compiler.add_interface("p", saved.clone()).unwrap();
        compiler.check(b".p").unwrap();

        assert_eq!(judgment(&saved), judgment(&export(changed.as_bytes())));
        assert_ne!(saved, export(changed.as_bytes()));
        let mut compiler = Compiler::new();
        compiler.add_unit("p", changed.as_bytes()).unwrap();
        compiler.add_interface("p", saved).unwrap();
        assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn one_named_owner_can_pin_two_nominal_sites() {
    let source = b"a = { T = &@{} {}; U = #@{} { A; B; }; &{ T = T; U = U; } }; a";
    let sibling = b"unused = 0; a = { T = &@{} {}; U = #@{} { A; B; }; &{ T = T; U = U; } }; a";
    let saved = export(source);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();

    let original = b"a = { S = &@{} {}; T = &@{} {}; U = &@{} {}; &{ s = S; y = T; z = U; } }; a.s";
    let swapped = b"a = { S = &@{} {}; T = &@{} {}; U = &@{} {}; &{ s = S; y = U; z = T; } }; a.s";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(swapped)));
    assert_ne!(saved, export(swapped));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", swapped).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn an_erased_middle_owner_still_uses_exact_tokens() {
    let original = b"n = 0; a = { b = { T = &@{} {}; &{ T = T; m = n; } }; b.T }; a";
    let changed = b"n = 1; a = { b = { T = &@{} {}; &{ T = T; m = n; } }; b.T }; a";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn a_terminal_nominal_site_in_a_result_field_pins_its_captured_value() {
    let original = b"n = 0; &{ x = { T = &@{} {}; &{ T = T; m = n; } }; }";
    let sibling = b"n = 0; unused = 7; &{ x = { T = &@{} {}; &{ T = T; m = n; } }; }";
    let changed = b"n = 1; &{ x = { T = &@{} {}; &{ T = T; m = n; } }; }";
    let saved = export(original);
    assert_eq!(saved, export(sibling));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let projected = b"n = 0; (&{ x = { T = &@{} {}; &{ T = T; m = n; } }; }).x.T";
    let edited = b"n = 1; (&{ x = { T = &@{} {}; &{ T = T; m = n; } }; }).x.T";
    assert_eq!(judgment(&export(projected)), judgment(&export(edited)));
    assert_ne!(export(projected), export(edited));
}

#[test]
fn a_long_nominal_owner_chain_uses_exact_tokens() {
    let mut source = String::new();
    for i in 0..82 {
        if i == 0 {
            source.push_str("a0 = { T = &@{} {}; &{ T = T; } }; ");
        } else {
            source.push_str(&format!(
                "a{i} = {{ T = &@{{}} {{}}; &{{ T = T; k = a{}.T; }} }}; ",
                i - 1
            ));
        }
    }
    source.push_str("a81.T");
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let saved = checked.into_interface().unwrap();
    let mut compiler = Compiler::new();
    compiler.add_unit("p", source.as_bytes()).unwrap();
    compiler.add_interface("p", saved.clone()).unwrap();
    compiler.check(b".p").unwrap();
    let sibling = format!("unused = 0; {source}");
    assert_eq!(judgment(&saved), judgment(&export(sibling.as_bytes())));
    assert_ne!(saved, export(sibling.as_bytes()));
}

#[test]
fn owner_replay_exhaustion_never_changes_an_interface_verdict() {
    let source = b"R = &@{} { value : .std.core.Nat; }; &{ R = R; }";
    let saved = export(source);
    let checks_at = |nodes| {
        let mut compiler = Compiler::new();
        compiler.limits.nodes = nodes;
        compiler.check(source).is_ok()
    };
    let mut lower = 0;
    let mut upper = Compiler::new().limits.nodes;
    assert!(checks_at(upper));
    while upper - lower > 1 {
        let middle = lower + (upper - lower) / 2;
        if checks_at(middle) {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    let mut exhausted = false;
    for nodes in upper..upper + 16 {
        let mut compiler = Compiler::new();
        compiler.limits.nodes = nodes;
        let checked = compiler.check(source).unwrap();
        match checked.into_interface() {
            Ok(bytes) => assert!(
                bytes == saved,
                "node allowance {nodes} changed the interface"
            ),
            Err(error) => {
                assert_eq!(error.kind, ErrorKind::Limit);
                exhausted = true;
            }
        }
    }
    assert!(exhausted);
    let mut compiler = Compiler::new();
    compiler.add_unit("p", source).unwrap();
    compiler.add_interface("p", &saved).unwrap();
    for nodes in upper..upper + 16 {
        compiler.limits.nodes = nodes;
        match compiler.check(b".p") {
            Ok(_) => {}
            Err(error) => assert_eq!(error.kind, ErrorKind::Limit),
        }
    }

    let checks_at = |steps| {
        let mut compiler = Compiler::new();
        compiler.limits.steps = steps;
        compiler.check(source).is_ok()
    };
    let mut lower = 0;
    let mut upper = Compiler::new().limits.steps;
    assert!(checks_at(upper));
    while upper - lower > 1 {
        let middle = lower + (upper - lower) / 2;
        if checks_at(middle) {
            upper = middle;
        } else {
            lower = middle;
        }
    }
    let mut exhausted = false;
    for steps in upper..upper + 16 {
        let mut compiler = Compiler::new();
        compiler.limits.steps = steps;
        let checked = compiler.check(source).unwrap();
        match checked.into_interface() {
            Ok(bytes) => assert!(
                bytes == saved,
                "step allowance {steps} changed the interface"
            ),
            Err(error) => {
                assert_eq!(error.kind, ErrorKind::Limit);
                exhausted = true;
            }
        }
    }
    assert!(exhausted);
}

#[test]
fn fixed_owner_depth_does_not_block_interface_export() {
    let mut source = String::from("x0 = 0; ");
    for i in 1..=81 {
        source.push_str(&format!("x{i} = &{{ a = x{}; }}; ", i - 1));
    }
    source.push_str("a = { T = &@{} { v : .std.core.Nat; }; &{ T = T; hidden = x81; } }; a.T");
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let saved = export(source.as_bytes());
            let mut compiler = Compiler::new();
            compiler.add_unit("p", source.as_bytes()).unwrap();
            compiler.add_interface("p", &saved).unwrap();
            compiler.check(b".p").unwrap();
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deep_record_export_reaches_the_kernel_limit_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut source = String::from("x0 = 0; ");
            for i in 1..=79 {
                source.push_str(&format!("x{i} = &{{ a = x{}; }}; ", i - 1));
            }
            source.push_str("x79");
            let saved = export(source.as_bytes());
            let mut compiler = Compiler::new();
            compiler.add_unit("p", source.as_bytes()).unwrap();
            compiler.add_interface("p", saved).unwrap();
            compiler.check(b".p").unwrap();

            source.truncate(source.len() - "x79".len());
            source.push_str("x80 = &{ a = x79; }; x80");
            let error = Compiler::new()
                .check(source.as_bytes())
                .unwrap()
                .into_interface()
                .unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            assert_eq!(error.message, "normalization depth limit exceeded");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deep_constructor_export_reaches_the_kernel_limit_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut source =
                String::from("X = #@{} { Nil; A : X -> X; B : X -> X; }; x0 = X.Nil; ");
            for i in 1..=78 {
                let constructor = if i % 2 == 0 { "B" } else { "A" };
                source.push_str(&format!("x{i} = X.{constructor} x{}; ", i - 1));
            }
            source.push_str("x78");
            let saved = export(source.as_bytes());
            let mut compiler = Compiler::new();
            compiler.add_unit("p", source.as_bytes()).unwrap();
            compiler.add_interface("p", saved).unwrap();
            compiler.check(b".p").unwrap();

            source.truncate(source.len() - "x78".len());
            source.push_str("x79 = X.A x78; x79");
            let error = Compiler::new()
                .check(source.as_bytes())
                .unwrap()
                .into_interface()
                .unwrap_err();
            assert_eq!(error.kind, ErrorKind::Limit);
            assert_eq!(error.message, "normalization depth limit exceeded");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn generic_owner_site_survives_a_later_sibling() {
    let make = br#"&{ ... } = .std.core.prelude;
        make = \ (K : Sym) -> &{ @{ K } : Sym; } =
            &{ @{ K } = { s = @{}; s }; };"#;
    let rest = br#"a = make (TextSym "a"); b = make (TextSym "b");
        &{ x = a.a; y = b.b; }"#;
    let original = [make.as_slice(), rest].concat();
    let sibling = [make.as_slice(), b"unused = 0; ", rest].concat();
    let saved = export(&original);
    assert_eq!(*edit(&mut decode(&saved).unwrap(), &[3]), Uint(1));
    assert_eq!(saved, export(&sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", &sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn nominal_owner_sites_survive_a_later_sibling() {
    let source = b"R = &@{} { value : .std.core.Nat; }; E = #@{} { A; B; }; &{ R = R; E = E; }";
    let sibling =
        b"R = &@{} { value : .std.core.Nat; }; E = #@{} { A; B; }; unused = 0; &{ R = R; E = E; }";
    let saved = export(source);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn annotated_owner_site_survives_an_unrelated_sibling() {
    let original = b"x : &@{} { value : .std.core.Nat; } = &{ value = 7; }; x";
    let sibling = b"unused = 0; x : &@{} { value : .std.core.Nat; } = &{ value = 7; }; x";
    let saved = export(original);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn annotated_record_field_site_survives_an_unrelated_sibling() {
    let original = b"x : &{ a : &@{} { value : .std.core.Nat; }; } = &{ a = &{ value = 7; }; }; x";
    let sibling =
        b"unused = 0; x : &{ a : &@{} { value : .std.core.Nat; }; } = &{ a = &{ value = 7; }; }; x";
    let saved = export(original);
    assert_eq!(saved, export(sibling));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn annotated_record_field_site_rejects_a_changed_owner() {
    let original = b"n = 0; x : &{ a : &@{} { value : .std.core.Nat; }; m : .std.core.Nat; } = &{ a = &{ value = 7; }; m = n; }; x.a";
    let saved = export(original);
    assert_eq!(
        saved,
        export(&[b"unused = 0; ".as_slice(), original].concat())
    );
    for changed in [
        b"n = 1; x : &{ a : &@{} { value : .std.core.Nat; }; m : .std.core.Nat; } = &{ a = &{ value = 7; }; m = n; }; x.a".as_slice(),
        b"n = 0; x : &{ a : &@{} { value : .std.core.Nat; }; m : .std.core.Int; } = &{ a = &{ value = 7; }; m = 0; }; x.a",
    ] {
        assert_eq!(judgment(&saved), judgment(&export(changed)));
        assert_ne!(saved, export(changed));
        let mut compiler = Compiler::new();
        compiler.add_unit("p", changed).unwrap();
        compiler.add_interface("p", saved.clone()).unwrap();
        assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn projected_annotation_field_stays_on_exact_source_evidence() {
    let original = b"n = 0; x : &{ a : (&{ T = &@{} { value : .std.core.Nat; }; m = n; }).T; } = &{ a = &{ value = 7; }; }; x";
    let changed = b"n = 1; x : &{ a : (&{ T = &@{} { value : .std.core.Nat; }; m = n; }).T; } = &{ a = &{ value = 7; }; }; x";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn independent_annotated_owners_keep_their_sites_when_reordered() {
    let x = b"x : &@{} { value : .std.core.Nat; } = &{ value = 1; }; ";
    let y = b"y : &@{} { value : .std.core.Nat; } = &{ value = 2; }; ";
    let result = b"&{ x = x; y = y; }";
    let original = [x.as_slice(), y, result].concat();
    let reordered = [y.as_slice(), x, result].concat();
    let saved = export(&original);
    assert_eq!(saved, export(&reordered));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", &reordered).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn discarded_annotation_binding_does_not_change_the_nominal_owner() {
    let original = b"n = 0; x : { m = n; &@{} { value : .std.core.Nat; } } = &{ value = 7; }; x";
    let changed = b"n = 1; x : { m = n; &@{} { value : .std.core.Nat; } } = &{ value = 7; }; x";
    let saved = export(original);
    assert_eq!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    compiler.check(b".p").unwrap();
}

#[test]
fn annotated_owner_evidence_does_not_hide_a_changed_value() {
    let original = b"x : &@{} { value : .std.core.Nat; } = &{ value = 7; }; x";
    let changed = b"x : &@{} { value : .std.core.Nat; } = &{ value = 8; }; x";
    let saved = export(original);
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn erased_record_inside_an_annotation_stays_on_exact_source_evidence() {
    let original =
        b"n = 0; x : (&{ T = &@{} { value : .std.core.Nat; }; m = n; }).T = &{ value = 7; }; x";
    let changed =
        b"n = 1; x : (&{ T = &@{} { value : .std.core.Nat; }; m = n; }).T = &{ value = 7; }; x";
    let saved = export(original);
    assert_eq!(judgment(&saved), judgment(&export(changed)));
    assert_ne!(saved, export(changed));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", changed).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn expensive_annotation_owner_falls_back_to_exact_source_evidence() {
    let text = "a".repeat(300);
    let source = format!(
        "t = \"{text}\"; x : &@{{}} {{ a : .std.core.Text; b : .std.core.Text; c : .std.core.Text; d : .std.core.Text; }} = &{{ a = t; b = t; c = t; d = t; }}; typeOf = \\ (A : $ {{ 0 }}) (_ : A) -> $ {{ 0 }} = A; typeOf _ x"
    );
    let mut compiler = Compiler::new();
    compiler.limits.source_bytes = 1024;
    let saved = compiler
        .check(source.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let mut reader = Compiler::new();
    reader.limits.source_bytes = 1024;
    reader.add_unit("p", source.as_bytes()).unwrap();
    reader.add_interface("p", saved).unwrap();
    reader.check(b".p").unwrap();
}

#[test]
fn interface_verification_keeps_byte_cap_exhaustion_incomplete() {
    let text = "a".repeat(300);
    let source = format!(
        "t = \"{text}\"; x : &@{{}} {{ a : .std.core.Text; b : .std.core.Text; c : .std.core.Text; d : .std.core.Text; }} = &{{ a = t; b = t; c = t; d = t; }}; typeOf = \\ (A : $ {{ 0 }}) (_ : A) -> $ {{ 0 }} = A; typeOf _ x"
    );
    let generous = export(source.as_bytes());
    let mut bounded = Compiler::new();
    bounded.limits.source_bytes = 1024;
    let exact = bounded
        .check(source.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    assert_ne!(generous, exact);
    let mut reader = Compiler::new();
    reader.add_unit("p", source.as_bytes()).unwrap();
    reader.add_interface("p", &exact).unwrap();
    reader.check(b".p").unwrap();

    let mut bounded = Compiler::new();
    bounded.limits.source_bytes = 1024;
    bounded.add_unit("p", source.as_bytes()).unwrap();
    bounded.add_interface("p", &generous).unwrap();
    assert_eq!(bounded.check(b".p").unwrap_err().kind, ErrorKind::Limit);
}

#[test]
fn site_free_pure_interfaces_survive_unrelated_siblings() {
    let original = b"x = 1; x";
    let sibling = b"unrelated = 0; x = 1; x";
    let saved = export(original);
    assert_eq!(saved, export(sibling));
    assert_ne!(saved, export(b"x = 2; x"));
    let mut compiler = Compiler::new();
    compiler.add_unit("p", sibling).unwrap();
    compiler.add_interface("p", saved).unwrap();
    assert_eq!(compiler.check(b".p").unwrap().as_nat(), Some(1));
}

#[test]
fn callers_contracts_do_not_change_a_producers_interface_class() {
    let mut compiler = Compiler::new();
    compiler.add_unit("p", b"k = @{}; unused = 0; k").unwrap();
    compiler.add_interface("p", export(b"k = @{}; k")).unwrap();
    compiler
        .check(
            br"&{ ... } = .std.ownership; H = .machine.U32;
               pass = \ (h : H) -> H = h;
               _ (Contract 0 (H -> H) pass) = transfer H pass;
               .p",
        )
        .unwrap();
}

#[test]
fn saved_interface_rejects_a_change_to_private_site_owners() {
    let original = b"a = @{}; b = @{}; &{ x = a; y = b; }";
    let swapped = b"a = @{}; b = @{}; &{ x = b; y = a; }";
    let mut compiler = Compiler::new();
    compiler.add_unit("p", swapped).unwrap();
    compiler.add_interface("p", export(original)).unwrap();
    match compiler.check(b".p") {
        Err(error) => assert_eq!(
            (error.kind, error.unit.as_deref()),
            (ErrorKind::Invalid, Some("p (interface)"))
        ),
        Ok(_) => panic!("the changed source was accepted with the old interface"),
    }
}

#[test]
fn saved_interface_checks_a_reexported_sites_source() {
    let original = b"a = @{}; b = @{}; &{ x = a; y = b; }";
    let swapped = b"a = @{}; b = @{}; &{ x = b; y = a; }";
    let root = b".middle";
    let mut before = Compiler::new();
    before.add_unit("d", original).unwrap();
    before.add_unit("middle", b".d.x").unwrap();
    let saved = before.check(root).unwrap().into_interface().unwrap();

    let mut after = Compiler::new();
    after.add_unit("d", swapped).unwrap();
    after.add_unit("middle", b".d.x").unwrap();
    assert_eq!(
        judgment(&saved),
        judgment(&after.check(root).unwrap().into_interface().unwrap())
    );
    after.add_unit("p", root).unwrap();
    after.add_interface("p", saved).unwrap();
    assert_eq!(after.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn saved_interface_checks_the_resolved_dependency_id() {
    let dependency = b"k = @{}; k";
    let root = b".d";
    let saved = Compiler::new()
        .check_with(root, None, |query, offer| match query {
            Lookup::Text("d") => offer(b"first"),
            Lookup::Read("first") => offer(dependency),
            _ => panic!("{query:?}"),
        })
        .unwrap()
        .into_interface()
        .unwrap();
    let fresh = Compiler::new()
        .check_with(root, None, |query, offer| match query {
            Lookup::Text("d") => offer(b"second"),
            Lookup::Read("second") => offer(dependency),
            _ => panic!("{query:?}"),
        })
        .unwrap()
        .into_interface()
        .unwrap();
    assert_eq!(judgment(&saved), judgment(&fresh));
    assert_ne!(saved, fresh);

    let mut compiler = Compiler::new();
    compiler.add_interface("p", saved).unwrap();
    let error = compiler
        .check_with(b".p", None, |query, offer| match query {
            Lookup::Text("p") => offer(b"p"),
            Lookup::Read("p") => offer(root),
            Lookup::Text("d") => offer(b"second"),
            Lookup::Read("second") => offer(dependency),
            _ => panic!("{query:?}"),
        })
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(error.unit.as_deref(), Some("p (interface)"));
}

#[test]
fn saved_interface_checks_attached_claim_evidence() {
    let root = b"_ = .d; 0";
    let proof = |n: &[u8]| {
        Compiler::new()
            .check(n)
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let mut before = Compiler::new();
    before.add_unit("d", b".std.core.Nat").unwrap();
    before.add_evidence("d", proof(b"0")).unwrap();
    let saved = before.check(root).unwrap().into_interface().unwrap();

    let mut after = Compiler::new();
    after.add_unit("d", b".std.core.Nat").unwrap();
    after.add_evidence("d", proof(b"1")).unwrap();
    assert_eq!(
        judgment(&saved),
        judgment(&after.check(root).unwrap().into_interface().unwrap())
    );
    after.add_unit("p", root).unwrap();
    after.add_interface("p", saved).unwrap();
    assert_eq!(after.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}

#[test]
fn old_interface_envelopes_do_not_verify() {
    let source = b"k = @{}; k";
    let mut old = decode(&export(source)).unwrap();
    *edit(&mut old, &[1]) = Uint(5);
    let mut compiler = Compiler::new();
    compiler.add_unit("p", source).unwrap();
    compiler.add_interface("p", bytes(&old)).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);

    let mut envelope = decode(&export(source)).unwrap();
    let Array(ref mut fields) = envelope else {
        panic!()
    };
    fields[1] = Uint(1);
    fields.remove(2);
    let mut compiler = Compiler::new();
    compiler.add_unit("p", source).unwrap();
    compiler.add_interface("p", bytes(&envelope)).unwrap();
    assert_eq!(compiler.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
}
