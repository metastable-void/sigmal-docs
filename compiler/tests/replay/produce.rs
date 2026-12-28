// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

const SOURCE: &[u8] = include_bytes!("../../../book/src/examples/closed-identity.sigmal");

#[test]
fn long_closed_byte_list_round_trips_as_a_proof() {
    use std::fmt::Write;
    let mut source =
        String::from("&{ List; bytes; } = .std.core; &{ U8; } = .machine; bytes.toList b\"");
    for _ in 0..4 {
        for byte in 0..=255u8 {
            write!(source, "\\x{byte:02x}").unwrap();
        }
    }
    source.push('"');
    let proof = round_trip(
        &source,
        "&{ List; } = .std.core; &{ U8; } = .machine; List U8",
    );
    let package = decode(&proof).unwrap();
    let fields = list(&package).unwrap();
    assert_eq!(fields[1], Uint(2));
    assert_eq!(list(&fields[5]).unwrap().len(), 33);
    assert_eq!(fields[7], Array(vec![Uint(1), Uint(32)]));
    for (length, definitions) in [(31, 0), (32, 2), (33, 3)] {
        let shorter = format!(
            "&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine; bytes.toList b\"{}\"",
            "A".repeat(length)
        );
        let package = round_trip(
            &shorter,
            "&{ List; } = .std.core; &{ U8; } = .machine; List U8",
        );
        assert_eq!(
            list(&list(&decode(&package).unwrap()).unwrap()[5])
                .unwrap()
                .len(),
            definitions
        );
    }
    let saved = Compiler::new()
        .check(source.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let mut consumer = Compiler::new();
    consumer.add_unit("p", source.as_bytes()).unwrap();
    consumer.add_interface("p", saved).unwrap();
    assert_eq!(
        consumer.check(b".p").unwrap().into_proof_package().unwrap(),
        proof
    );
}

#[test]
fn long_closed_byte_list_library_uses_checked_definitions() {
    for (length, count) in [(31, 1), (32, 3), (40, 4), (48, 4), (128, 6), (1024, 34)] {
        let source = format!(
            "&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine; bytes.toList b\"{}\"",
            "A".repeat(length)
        );
        let library = Compiler::new()
            .check(source.as_bytes())
            .unwrap()
            .into_proof_library()
            .unwrap();
        let package = decode(&library).unwrap();
        let fields = list(&package).unwrap();
        assert_eq!(list(&fields[5]).unwrap().len(), count);
        assert_eq!(fields[7], Array(vec![Uint(1), Uint((count - 1) as u64)]));
    }
}

#[test]
fn repeated_long_byte_list_in_equality_replays() {
    let mut prefix = String::from(
        r#"&{ List; bytes; } = .std.core; &{ U8; } = .machine;
            Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
            xs = bytes.toList b""#,
    );
    prefix.push_str(&"A".repeat(1024));
    prefix.push_str("\"; ");
    let proof = round_trip(
        &format!("{prefix} Eq.Refl (List U8) xs"),
        &format!("{prefix} Eq (List U8) xs xs"),
    );
    assert_eq!(
        list(&list(&decode(&proof).unwrap()).unwrap()[5])
            .unwrap()
            .len(),
        33
    );
    let literal = format!("(bytes.toList b\"{}\")", "A".repeat(1024));
    let pre = r"&{ List; bytes; } = .std.core; &{ U8; } = .machine;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };";
    let source =
        format!("{pre} p : Eq (List U8) {literal} {literal} = Eq.Refl (List U8) {literal}; p");
    let claim = format!("{pre} Eq (List U8) {literal} {literal}");
    let proof = round_trip(&source, &claim);
    assert_eq!(
        list(&list(&decode(&proof).unwrap()).unwrap()[5])
            .unwrap()
            .len(),
        33
    );
}

#[test]
fn equal_byte_lists_share_the_same_proof_definition() {
    let pre = "&{ List; bytes; } = .std.core; &{ U8; } = .machine;";
    let literal = format!("bytes.toList b\"{}\"", "A".repeat(32));
    let shared = format!("{pre} xs = {literal}; &{{ a = xs; b = xs; }}");
    let separate = format!("{pre} &{{ a = {literal}; b = {literal}; }}");
    let shared = Compiler::new()
        .check(shared.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let separate = Compiler::new()
        .check(separate.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(shared, separate);
}

#[test]
fn family_with_closed_byte_list_does_not_insert_definitions() {
    let contents = "A".repeat(32);
    let source = format!(
        r#"&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine;
            Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
            xs = bytes.toList b"{contents}";
            T = #{{ Keep(p : Eq (List U8) xs xs); }}; T"#
    );
    let package = Compiler::new()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert!(
        list(&list(&decode(&package).unwrap()).unwrap()[5])
            .unwrap()
            .is_empty()
    );
    let cached_source = format!("{}&{{ a = xs; t = T; }}", source.strip_suffix('T').unwrap());
    let package = Compiler::new()
        .check(cached_source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(
        list(&list(&decode(&package).unwrap()).unwrap()[5])
            .unwrap()
            .len(),
        2
    );
    for length in [40, 48, 128] {
        let longer = source.replace(&contents, &"A".repeat(length));
        let result = Compiler::new()
            .check(longer.as_bytes())
            .unwrap()
            .into_proof_package();
        if length == 40 {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err().kind, ErrorKind::Limit);
        }
    }
}

#[test]
fn a_variable_head_can_precede_a_chunked_byte_tail() {
    for length in [46, 47, 100] {
        let source = format!(
            r#"&{{ List; bytes; }} = .std.core; &{{ U8; }} = .machine;
               \ (x : U8) -> List U8 = List.Cons U8 x (bytes.toList b"{}")"#,
            "A".repeat(length)
        );
        round_trip(
            &source,
            "&{ List; } = .std.core; &{ U8; } = .machine; U8 -> List U8",
        );
    }
}

pub(super) fn round_trip(source: &str, claim: &str) -> Vec<u8> {
    let bytes = Compiler::new()
        .check(source.as_bytes())
        .unwrap()
        .into_proof_package()
        .unwrap();
    let verified = Compiler::new().replay(&bytes, claim.as_bytes()).unwrap();
    assert_eq!(verified.into_proof_package().unwrap(), bytes);
    bytes
}

#[test]
fn symbolic_and_wide_motive_levels_export() {
    let examples: [&[u8]; 3] = [
        include_bytes!("../../../book/src/examples/level-telescope.sigmal"),
        br"Nat = .std.core.Nat; Bool = .std.core.Bool;
            \ (u : Nat) (v : Nat) (A : $ { u }) (B : $ { v })
              (g : A -> B) (b : Bool) -> A -> B =
                ^ b { True => g; False => g; }",
        br"Bool = .std.core.Bool;
            \ (A : $ { 0x1_0000_0000_0000_0000 }) (b : Bool)
              -> $ { 0x1_0000_0000_0000_0000 } =
                ^ b { False => A; True => A; }",
    ];
    for source in examples {
        let proof = Compiler::new()
            .check(source)
            .unwrap()
            .into_proof_package()
            .unwrap();
        assert_eq!(*edit(&mut decode(&proof).unwrap(), &[1]), Uint(5));
    }
}

#[test]
fn a_joint_natural_level_replays_without_exchanging_arguments() {
    let prefix = "Nat = .std.core.Nat;
        f = \\ (i : Nat) (j : Nat) -> Nat = ^ i { Zero => 0; S _ => j; };";
    let term = "\\ (i : Nat) (j : Nat) -> $ { Nat.S (f i j) } = $ { f i j }";
    let source = format!("{prefix} {term}");
    let claim = format!("{prefix} \\ (i : Nat) (j : Nat) -> $ {{ Nat.S (f i j) }}");
    let proof = round_trip(&source, &claim);
    let swapped = claim.replace("f i j", "f j i");
    assert_eq!(
        Compiler::new()
            .replay(&proof, swapped.as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );

    let partial = format!("{prefix} T = {term}; T 0");
    round_trip(&partial, "Nat = .std.core.Nat; \\ (j : Nat) -> $ { 1 }");
    round_trip(
        &partial.replace("T 0", "T 1"),
        "Nat = .std.core.Nat; \\ (j : Nat) -> $ { Nat.S j }",
    );
}

#[test]
fn source_and_linked_evidence_export_the_same_reduced_judgment() {
    let c = Compiler::new();
    let proof = c.check(SOURCE).unwrap().into_proof_package().unwrap();
    let client = include_bytes!("../../../book/src/examples/identity-client.cbor");
    let library = include_bytes!("../../../book/src/examples/identity-library.cbor");
    let linked = c
        .replay_with(client, CLAIM, |_, offer| offer(library))
        .unwrap();
    assert_eq!(linked.into_proof_package().unwrap(), proof);
    let p = decode(&proof).unwrap();
    let root = list(&p).unwrap();
    assert!(list(&root[3]).unwrap().is_empty());
    assert_eq!(list(&root[4]).unwrap().len(), 2);
    assert!(list(&root[5]).unwrap().is_empty());
    c.replay(&proof, CLAIM).unwrap();
    let other = std::str::from_utf8(CLAIM).unwrap().replace(
        "Unary.Zero Unary.Zero",
        "Unary.Zero (Unary.Next Unary.Zero)",
    );
    reject(&p, other.as_bytes(), ErrorKind::Invalid, "requested type");
}

#[test]
fn the_package_records_which_parameter_is_returned() {
    let first = r"\ (A : $ { 0 }) (x : A) (y : A) -> A = x";
    let second = r"\ (A : $ { 0 }) (x : A) (y : A) -> A = y";
    let ty = r"\ (A : $ { 0 }) -> A -> A -> A";
    let expected = package(
        pi(universe(0), pi(var(0), pi(var(1), var(2)))),
        lam(universe(0), lam(var(0), lam(var(1), var(1)))),
    );
    assert_eq!(round_trip(first, ty), bytes(&expected));
    assert_ne!(round_trip(second, ty), bytes(&expected));
    let renamed = first.replace('x', "other");
    assert_eq!(round_trip(&renamed, ty), bytes(&expected));
}

#[test]
fn later_constructor_dependencies_precede_recursive_self_references() {
    let types = "N = #{ Z; S : N -> N; }; Tree = #{ Branch(t : Tree); Leaf(x : N); };";
    let p = round_trip(
        &format!("{types} Tree.Branch (Tree.Leaf N.Z)"),
        &format!("{types} Tree"),
    );
    let mut p = decode(&p).unwrap();
    assert_eq!(*edit(&mut p, &[4, 1, 2, 0, 1, 0]), family(1));
    assert_eq!(*edit(&mut p, &[4, 1, 2, 1, 1, 0]), family(0));
    *edit(&mut p, &[4, 1, 2, 0, 1, 0]) = family(0);
    assert_eq!(
        Compiler::new()
            .replay(&bytes(&p), format!("{types} Tree").as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn annotations_survive_reordered_fields_projections_and_constructor_arguments() {
    let row = "R = &{ A : $ { 0 }; x : A; };";
    round_trip(
        &format!("{row} B = #{{ T; F; }}; p : R = &{{ x = B.T; A = B; }}; p"),
        &format!("{row} R"),
    );
    round_trip(
        &format!(r"{row} \ (r : R) -> r.A = r.x"),
        &format!(r"{row} \ (r : R) -> r.A"),
    );
    let family = r"K : $ { 1 } = #{ Keep(f : \ (A : $ { 0 }) -> A -> A); };";
    round_trip(
        &format!(r"{family} K.Keep (\ (A : $ {{ 0 }}) (x : A) -> A = x)"),
        &format!("{family} K"),
    );
}

#[test]
fn a_shared_match_type_replays_with_the_same_open_arm_bodies() {
    let types = "V = #{ Off; On; }; T = #{ Absent; Here(x : V); };";
    let claim = format!("{types} V -> T -> V");
    let choice = "^ t { Absent => keep _ _; Here x => keep _ x; }";
    let source = format!(
        r"{types}
        keep = \ (A : $ {{ 0 }}) (x : A) -> A = x;
        \ (fallback : V) (t : T) -> V = {{
            _ (V) = fallback;
            v = {choice};
            v
        }}"
    );
    let direct = format!(
        r"{types} \ (fallback : V) (t : T) -> V = ^ t {{ Here x => x; Absent => fallback; }}"
    );
    let expected = round_trip(&direct, &claim);
    assert_eq!(round_trip(&source, &claim), expected);
    let swapped = source.replace(
        "Absent => keep _ _; Here x => keep _ x;",
        "Here x => keep _ x; Absent => keep _ _;",
    );
    assert_eq!(round_trip(&swapped, &claim), expected);
    let nested = source.replace(choice, &format!("keep _ ({choice})"));
    assert_eq!(round_trip(&nested, &claim), expected);
    assert_ne!(
        round_trip(&source.replace("_ (V) = fallback", "_ (V) = V.Off"), &claim),
        expected
    );
}

#[test]
fn a_plain_match_binds_the_child_before_its_unused_answer() {
    let source = r"N = #{ Z; S(k : N); }; \ (n : N) -> N = ^ n { Z => N.Z; S k => k; }";
    let claim = "N = #{ Z; S(k : N); }; N -> N";
    let proof = round_trip(source, claim);
    let mut p = decode(&proof).unwrap();
    let branch = &[7, 2, 5, 0, 1];
    assert_eq!(
        *edit(&mut p, branch),
        lam(family(0), lam(family(0), var(1)))
    );
    // The wire reader still requires a complete, well-typed branch.
    *edit(&mut p, branch) = lam(family(0), var(0));
    reject(&p, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
    *edit(&mut p, branch) = lam(family(0), lam(universe(0), var(1)));
    reject(&p, claim.as_bytes(), ErrorKind::Invalid, "wrong type");

    // Specializing a recursive branch can erase the last use of its answer.
    let choose = r"N = #{ Z; S(k : N); };
        B = #{ Yes; No; };
        choose = \ (b : B) (n : N) -> N = ^ n {
            Z => N.Z;
            S k => ^ b { Yes => choose b k; No => k; };
        };
        choose B.No";
    assert_eq!(proof, round_trip(choose, claim));
    assert_ne!(proof, round_trip(&choose.replace("B.No", "B.Yes"), claim));
}

#[test]
fn the_checked_claim_distinguishes_a_child_from_its_recursive_answer() {
    let source = include_str!("../../../book/src/examples/predecessor-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/predecessor-claim.sigmal");
    let proof = round_trip(source, claim);
    let p = decode(&proof).unwrap();
    let wrong = claim.replace("=> k;", "=> N.Zero;");
    reject(&p, wrong.as_bytes(), ErrorKind::Invalid, "requested type");
    let wrong = claim.replace(
        r"\ (n : N) -> Step n (^ n { Zero => N.Zero; Next k => k; })",
        r"rec = \ (n : N) -> N = ^ n { Zero => N.Zero; Next k => rec k; };
          \ (n : N) -> Step n (rec n)",
    );
    reject(&p, wrong.as_bytes(), ErrorKind::Invalid, "requested type");
}

#[test]
fn restored_answers_follow_all_fields_and_precede_the_result_function() {
    let decl = r"T = \ (A : $ { 0 }) -> $ { 0 } = #{
        Leaf;
        Pair(left : T A)(tag : A)(right : T A);
    };";
    let src = format!(
        r"{decl}
        \ (A : $ {{ 0 }}) (t : T A) -> A -> T A = ^ t {{
            Leaf => \ (_ : A) -> T A = (T A).Leaf;
            Pair x tag y => \ (z : A) -> T A = (T A).Pair y z x;
        }}"
    );
    let claim = format!(r"{decl} \ (A : $ {{ 0 }}) -> T A -> A -> T A");
    round_trip(&src, &claim);
    // A record containing several recursive children supplies just one
    // hypothesis. The other field supplies a function of recursive answers.
    let decl = r"T = #{ Leaf; Branch(pair : &{ x : T; y : T; })(f : &{} -> T); };";
    let src = format!(
        r"{decl} \ (t : T) -> T = ^ t {{
        Leaf => t; Branch pair f => T.Branch (&{{ x = f (&{{}}); y = pair.x; }}) f;
    }}"
    );
    round_trip(&src, &format!("{decl} T -> T"));
}

#[test]
fn induction_replays_with_both_indices_and_a_recursive_hypothesis() {
    let standard = round_trip(
        include_str!("../../../book/src/examples/zero-left.sigmal"),
        include_str!("../../../book/src/examples/zero-left-claim.sigmal"),
    );
    // The same proof works over a separate structural carrier.
    let proof = include_str!("../../../book/src/examples/zero-left.sigmal")
        .replace(".std.core.Nat", "#{ Zero; S(n : Nat); }")
        .replace("add 0", "add Nat.Zero")
        .replace("Refl 0;", "Refl Nat.Zero;");
    let declarations = proof.split_once("congS =").unwrap().0;
    let claim = format!(r"{declarations} \ (n : Nat) -> Eq (add Nat.Zero n) n");
    let bytes = round_trip(&proof, &claim);
    assert_eq!(*edit(&mut decode(&bytes).unwrap(), &[1]), Uint(1));
    reject(
        &decode(&standard).unwrap(),
        claim.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
    reject(
        &decode(&bytes).unwrap(),
        include_bytes!("../../../book/src/examples/zero-left-claim.sigmal"),
        ErrorKind::Invalid,
        "requested type",
    );
    let wrong = claim.replace(" n) n", " n) Nat.Zero");
    reject(
        &decode(&bytes).unwrap(),
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn standard_families_keep_their_checked_identities() {
    let natural = profile_package("Nat", family(0), a![Uint(19), a![Uint(0)], Uint(42)]);
    assert_eq!(round_trip("42", ".std.core.Nat"), bytes(&natural));
    assert_eq!(
        round_trip("{}", ".std.core.Unit"),
        bytes(&profile_package("Unit", family(0), ctor("unit")))
    );
    assert_eq!(
        round_trip(".std.core.Bool.True", ".std.core.Bool"),
        bytes(&profile_package("Bool", family(0), ctor("True")))
    );
    round_trip("340282366920938463463374607431768211463", ".std.core.Nat");
    round_trip(".std.core.Nat", "$ { 0 }");
    round_trip(".std.core.Nat.S", "N = .std.core.Nat; N -> N");
    round_trip(
        r"N = .std.core.Nat; \ (n : N) -> N = N.S (N.S n)",
        "N = .std.core.Nat; N -> N",
    );
    round_trip(
        include_str!("../../../book/src/examples/level-identity.sigmal"),
        r"\ (u : .std.core.Nat) (A : $ { u }) -> A -> A",
    );
    round_trip(
        r"B = .std.core.Bool; \ (b : B) -> B = ^ b { True => B.False; False => B.True; }",
        "B = .std.core.Bool; B -> B",
    );
    round_trip(
        r"U = .std.core.Unit; \ (u : U) -> U = ^ u { unit => {}; }",
        "U = .std.core.Unit; U -> U",
    );
    // Even the exact profile source, resolved as a user unit, has its own sites.
    let mut c = Compiler::new();
    c.add_unit(
        "copy",
        include_bytes!("../../../book/src/examples/nat-profile.sigmal"),
    )
    .unwrap();
    let error = c.replay(&bytes(&natural), b".copy.T").unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("requested type"));
    let copy = b"Nat = #{ Zero; S(n : Nat); }; Nat";
    reject(&natural, copy, ErrorKind::Invalid, "requested type");
    reject(
        &profile_package("Bool", family(0), ctor("False")),
        b"#{ False; True; }",
        ErrorKind::Invalid,
        "requested type",
    );
    reject(
        &profile_package("Unit", family(0), ctor("unit")),
        b"#{ unit; }",
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn profile_references_cannot_supply_or_modify_a_declaration() {
    let p = profile_package("Nat", universe(1), universe(0));
    for (path, replacement, reason) in [
        (&[1][..], Uint(1), "invalid profile"),
        (&[1][..], Uint(8), "package header"),
        (&[4, 0, 0][..], Text("library".into()), "invalid profile"),
        (&[4, 0, 1][..], Text("nat".into()), "unknown profile"),
        (&[4, 0, 1][..], Text("Integer".into()), "unknown profile"),
        (
            &[4, 0][..],
            a![Text("profile".into()), Text("Nat".into()), a![]],
            "array expected",
        ),
    ] {
        let mut malformed = p.clone();
        *edit(&mut malformed, path) = replacement;
        reject(&malformed, b"$ { 1 }", ErrorKind::Invalid, reason);
    }
    for (name, reason) in [("True", "unknown constructor"), ("S", "wrong type")] {
        reject(
            &profile_package("Nat", family(0), ctor(name)),
            b".std.core.Nat",
            ErrorKind::Invalid,
            reason,
        );
    }
    let mut p = profile_package("Nat", family(0), ctor("Zero"));
    Compiler::new()
        .replay(&bytes(&p), b".std.core.Nat")
        .unwrap();
    *edit(&mut p, &[4, 0, 1]) = Text("Bool".into());
    reject(
        &p,
        b".std.core.Bool",
        ErrorKind::Invalid,
        "unknown constructor",
    );
}

#[test]
fn replay_checks_each_field_at_its_own_selector_arguments() {
    let src = include_str!("../../../book/src/examples/grid-level.sigmal");
    let (_, rest) = src.split_once("forward = ").unwrap();
    let (signature, _) = rest.split_once(" = p;").unwrap();
    let structural = signature.replace("&@ Grid ", "&");
    for row in [signature, &structural] {
        let claim = format!("Nat = .std.core.Nat; {row}");
        let proof = round_trip(&format!("{claim} = p"), &claim);
        let wrong = claim.replacen("level row column", "level column row", 1);
        let e = Compiler::new()
            .replay(&proof, wrong.as_bytes())
            .unwrap_err();
        assert_eq!(e.kind, ErrorKind::Invalid);
        assert!(e.message.contains("requested type"));
    }
}

#[test]
fn replay_recomputes_the_offset_from_the_proved_function() {
    let claim = include_str!("../../../book/src/examples/wide-offset-claim.sigmal");
    let src = include_bytes!("../../../book/src/examples/wide-offset-proof.sigmal");
    let mut producer = Compiler::new();
    producer.add_unit("claim", claim.as_bytes()).unwrap();
    let package = producer.check(src).unwrap().into_proof_package().unwrap();
    Compiler::new().replay(&package, claim.as_bytes()).unwrap();

    let mut p = decode(&package).unwrap();
    let wrong = claim.replace("_0002;", "_0003;");
    reject(&p, wrong.as_bytes(), ErrorKind::Invalid, "requested type");
    // Alter the step in the evidence alone. Its innermost argument is
    // the recursive answer (slot 0), next to the predecessor (slot 1).
    let body = &[7, 2, 0, 1, 2, 2, 5, 0, 1, 2, 2];
    let next = |x| app(ctor("S"), x);
    assert_eq!(*edit(&mut p, body), next(next(next(var(0)))));
    for changed in [next(next(var(0))), next(next(next(var(1))))] {
        *edit(&mut p, body) = changed;
        reject(&p, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
    }
}

#[test]
fn a_closed_chain_names_its_own_constructors_without_importing_nat() {
    let types = r"Nat = .std.core.Nat;
        Depth = #{ Step(d : Depth); Stop; Other; };
        Eq = \ (x : Depth) (y : Depth) -> $ { 0 } = #{ Refl : Eq x x; };
        depth = \ (n : Nat) -> Depth = ^ n {
            Zero => Depth.Stop;
            S k => Depth.Step (depth k);
        };";
    let claim = format!("{types} Eq (depth 4096) (depth 4096)");
    let proof = round_trip(&format!("{types} Eq.Refl (depth 4096)"), &claim);
    let mut p = decode(&proof).unwrap();
    assert_eq!(*edit(&mut p, &[1]), Uint(1));
    let value = &[7, 2];
    assert_eq!(
        *edit(&mut p, value),
        a![Uint(18), ctor("Stop"), ctor("Step"), Uint(4096)]
    );
    for (i, other) in [(1, ctor("Other")), (3, Uint(4095))] {
        let mut changed = p.clone();
        *edit(edit(&mut changed, value), &[i]) = other;
        reject(&changed, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
    }
    // Each written Step can have a distinct term number. An intervening
    // application of a different constructor must end the run.
    let mix = "T = #{ A(t : T); B(t : T); Z; };";
    let proof = round_trip(
        &format!("{mix} T.A (T.A (T.B (T.B T.Z)))"),
        &format!("{mix} T"),
    );
    let mut p = decode(&proof).unwrap();
    let inner = a![Uint(18), ctor("Z"), ctor("B"), Uint(2)];
    assert_eq!(*edit(&mut p, &[7]), app(ctor("A"), app(ctor("A"), inner)));
}

#[test]
fn a_page_advance_replays_at_every_start_and_checks_the_hypothesis() {
    let src = include_str!("../../../book/src/examples/page-advance-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/page-advance-claim.sigmal");
    let proof = round_trip(src, claim);
    assert_eq!(proof.len(), 280);
    let mut p = decode(&proof).unwrap();
    let wrong = claim.replace("4096", "4095");
    reject(&p, wrong.as_bytes(), ErrorKind::Invalid, "requested type");

    // In the proof alone replace S(answer) by S(predecessor).
    let step = &[7, 2, 2, 5, 0, 1, 2, 2, 2];
    assert_eq!(*edit(&mut p, step), var(0));
    *edit(&mut p, step) = var(1);
    reject(&p, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
}

#[test]
fn a_successor_run_keeps_the_base_in_its_original_scope() {
    let types = r"Nat = .std.core.Nat;
        R = &{ start : Nat; };
        advance = \ (x : Nat) (n : Nat) -> Nat = ^ n {
            Zero => x;
            S k => Nat.S (Nat.S (advance x k));
        };";
    let claim = format!("{types} R -> Nat -> Nat");
    for count in [0, 1, 3, 4, 5, 257] {
        let src = format!(r"{types} \ (r : R) (x : Nat) -> Nat = advance r.start {count}");
        let proof = round_trip(&src, &claim);
        let mut p = decode(&proof).unwrap();
        let body = edit(&mut p, &[7, 2, 2]);
        let base = a![Uint(9), var(1), key("start")];
        if count < 4 {
            let expected = (0..2 * count).fold(base, |v, _| app(ctor("S"), v));
            assert_eq!(*body, expected);
        } else {
            assert_eq!(*edit(body, &[0]), Uint(12));
            assert_eq!(*edit(body, &[5, 1, 1]), base);
            assert_eq!(*edit(body, &[7, 2]), Uint(2 * count));
            let counter = &[7, 2, 2, 7, 2];
            for (n, reason) in [(150_000, "term limit"), (u64::MAX, "step limit")] {
                *edit(&mut p, counter) = Uint(n);
                reject(&p, claim.as_bytes(), ErrorKind::Limit, reason);
            }
        }
    }
}

#[test]
fn levels_and_natural_keys_keep_every_bit() {
    round_trip("$ { 18446744073709551615 }", "$ { 18446744073709551616 }");
    round_trip(
        "$ { 340282366920938463463374607431768211463 }",
        "$ { 340282366920938463463374607431768211464 }",
    );
    let keys = r#"&{ ... } = .std.core.prelude;
    big = NatSym 340282366920938463463374607431768211463;
    raw = BytesSym b"\x01\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\x07";"#;
    round_trip(
        &format!("{keys} &{{ @{{ big }} = &{{}}; @{{ raw }} = &{{}}; }}"),
        &format!("{keys} &{{ @{{ raw }} : &{{}}; @{{ big }} : &{{}}; }}"),
    );
}

#[test]
fn a_local_list_and_an_explicit_list_export_the_same_recursor() {
    let source = include_str!("../../../book/src/examples/captured-list.sigmal");
    let claim = include_str!("../../../book/src/examples/captured-list-claim.sigmal");
    let proof = round_trip(source, claim);
    // The local declaration becomes a single family with A as its parameter.
    let mut packet = decode(&proof).unwrap();
    assert_eq!(list(edit(&mut packet, &[4])).unwrap().len(), 1);
    assert_eq!(*edit(&mut packet, &[4, 0, 0]), a![universe(0)]);
    let explicit = r"List = \ (A : $ { 0 }) -> $ { 0 } = #{
        More(x : A)(rest : List A);
        Empty;
    };
    copy = \ (A : $ { 0 }) (xs : List A) -> List A = ^ xs {
        More x rest => (List A).More x (copy A rest);
        Empty => (List A).Empty;
    };
    copy";
    assert_eq!(proof, round_trip(explicit, claim));
    let wrong = claim.replace("Empty;", "Other;");
    reject(
        &packet,
        wrong.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn captures_include_type_dependencies_and_exclude_shadowing_names() {
    let bytes = round_trip(
        r"\ (A : $ { 0 }) (x : A) (P : A -> $ { 0 }) (A : $ { 0 }) -> $ { 0 } = {
            T = #{ Box(v : P x); }; T
        }",
        r"\ (A : $ { 0 }) -> A -> (A -> $ { 0 }) -> $ { 0 } -> $ { 0 }",
    );
    // P x needs the original A through the domains of P and x.
    let mut p = decode(&bytes).unwrap();
    assert_eq!(
        *edit(&mut p, &[4, 0, 0]),
        a![universe(0), var(0), pi(var(1), universe(0))]
    );
    assert_eq!(*edit(&mut p, &[4, 0, 2, 0, 1, 0]), app(var(0), var(1)));
    round_trip(
        r"make = \ (A : $ { 0 }) -> $ { 0 } = { X = #{ Pack; }; X };
          \ (A : $ { 0 }) -> make A = (make A).Pack",
        r"G = #{ Pack; }; $ { 0 } -> G",
    );
}

#[test]
fn a_long_chain_of_captured_types_replays_against_a_written_product() {
    let mut params = String::from("(A : $ { 0 })");
    let mut args = String::from("A");
    let mut ty = String::from("A");
    for i in 0..12 {
        params.push_str(&format!(" (x{i} : {ty}) (P{i} : {ty} -> $ {{ 0 }})"));
        args.push_str(&format!(" x{i} P{i}"));
        ty = format!("P{i} x{i}");
    }
    let header = format!(r"\ {params} -> $ {{ 0 }} = ");
    let outer = format!(r"\ {params} (v : {ty}) -> ");
    let local = format!(
        "make = {header}{{ T = #{{ Pack(x : {ty}); }}; T }}; {outer}make {args} = (make {args}).Pack v"
    );
    let claim = format!("Box = {header}#{{ Pack(x : {ty}); }}; {outer}Box {args}");
    round_trip(&local, &claim);
}

#[test]
fn captured_parameters_precede_an_index_and_reach_the_constructor() {
    round_trip(
        r"make = \ (A : $ { 0 }) (x : A) -> (A -> $ { 0 }) = {
            At = \ (i : A) -> $ { 0 } = #{ Here : At x; }; At
        };
        mk = \ (A : $ { 0 }) (x : A) -> make A x x = (make A x).Here;
        mk",
        r"At = \ (A : $ { 0 }) (x : A) (i : A) -> $ { 0 } = #{ Here : At A x x; };
        \ (A : $ { 0 }) (x : A) -> At A x x",
    );
}

#[test]
fn records_and_patterns_can_supply_the_captured_variable() {
    round_trip(
        r"\ (A : $ { 0 }) (x : A) -> &{ T : $ { 0 }; value : T; } = {
            T = #{ Pack(x : A); };
            &{ T = T; value = T.Pack x; }
        }",
        r"\ (A : $ { 0 }) -> A -> &{ T : $ { 0 }; value : T; }",
    );
    round_trip(
        r"Wrap : $ { 1 } = #{ P(A : $ { 0 }); };
        unpack = \ (r : Wrap) -> $ { 0 } = ^ r { P B => { X = #{ Store(x : B); }; X }; };
        unpack",
        r"C : $ { 1 } = #{ P(U : $ { 0 }); }; C -> $ { 0 }",
    );
    round_trip(
        r"R = &{ A : $ { 0 }; x : A; T : #{ K(x : A); }; }; R",
        r"$ { 1 }",
    );
}

#[test]
fn a_stuck_child_keeps_the_original_record_of_hypotheses() {
    let tree = "T = #{ Tip; Fork(p : &{ left : T; right : T; }); };";
    let read = format!(
        r"{tree}
        read = \ (t : T) -> T = ^ t {{
            Tip => T.Tip;
            Fork p => read p.left;
        }};"
    );
    let claim = format!("{tree} T -> T");
    let direct = round_trip(&format!("{read} read"), &claim);
    let wrapped = format!(
        r"{read}
        \ (t : T) -> T = read (T.Fork (&{{ left = t; right = T.Tip; }}))"
    );
    assert_eq!(round_trip(&wrapped, &claim), direct);
    assert_ne!(
        round_trip(&wrapped.replace("p.left", "p.right"), &claim),
        direct
    );
}

#[test]
fn a_branch_supplied_later_gets_one_complete_answer_record() {
    let tree = "T = #{ A; B; Pair(p : &{ left : T; right : T; }); };";
    let claim = format!("{tree} T");
    let expected = round_trip(&format!("{tree} T.B"), &claim);
    let mut p = decode(&expected).unwrap();
    let row = a![
        Uint(7),
        a![a![key("left"), family(0)], a![key("right"), family(0)]]
    ];
    let fields = a![
        Uint(8),
        row.clone(),
        a![a![key("left"), ctor("A")], a![key("right"), ctor("B")]]
    ];
    // Flip each leaf. The left field is A and its recursive answer is B.
    let arms = a![
        a![key("A"), ctor("B")],
        a![key("B"), ctor("A")],
        a![key("Pair"), var(0)]
    ];
    let fold = a![
        Uint(12),
        Uint(0),
        Uint(0),
        a![],
        lam(family(0), family(0)),
        arms,
        a![],
        app(ctor("Pair"), fields)
    ];
    let handler = pi(row.clone(), pi(row.clone(), family(0)));
    let left = lam(row.clone(), lam(row, a![Uint(9), var(0), key("left")]));
    *edit(&mut p, &[7]) = app(lam(handler, fold), left);
    let checked = Compiler::new()
        .replay(&bytes(&p), claim.as_bytes())
        .unwrap();
    assert_eq!(checked.into_proof_package().unwrap(), expected);
}

#[test]
fn a_local_family_can_capture_a_recursive_answer() {
    round_trip(
        r"N = #{ Z; S(x : N); };
        f = \ (n : N) -> $ { 0 } = ^ n {
            Z => N;
            S k => { T = #{ Put(x : f k); }; T };
        };
        f",
        r"N = #{ Z; S(x : N); }; N -> $ { 0 }",
    );
    round_trip(
        r"T = #{ Leaf; Put(d : &{ x : T; run : &{} -> T; }); };
        go = \ (t : T) -> $ { 0 } = ^ t {
           Leaf => T;
           Put d => { C = #{ Pair(l : go d.x)(r : go (d.run (&{}))); }; C };
        };
        go",
        r"T = #{ Leaf; Put(d : &{ x : T; run : &{} -> T; }); }; T -> $ { 0 }",
    );
}

#[test]
fn nested_motives_recover_domains_for_records_and_lambdas() {
    let pre = r"&{ Nat; Bool; Vec; } = .std.core;
Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
Pack = &{ n : Nat; xs : Vec Nat n; };
p : Pack = &{ n = 0; xs = Vec.Nil Nat; };
f = \ (x : Nat) -> Nat = x;
Law = &{ rec : Eq Pack p p; fun : Eq (Nat -> Nat) f f; };";
    let source = r"proof : Law = &{ rec = Eq.Refl Pack p; fun = Eq.Refl (Nat -> Nat) f; };
\ (b : Bool) -> Nat -> Law = ^ b {
    True => \ (_ : Nat) -> Law = proof;
    False => \ (_ : Nat) -> Law = proof;
}";
    round_trip(
        &format!("{pre} {source}"),
        &format!("{pre} Bool -> Nat -> Law"),
    );
}

#[test]
fn missing_evidence_and_resource_exhaustion_cannot_yield_bytes() {
    let mut c = Compiler::new();
    let e = c
        .check(b".machine.foldBytes")
        .unwrap()
        .into_proof_package()
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::Unsupported);
    c.add_unit("owner", b"k = @{}; k").unwrap();
    let e = c
        .check(b".owner")
        .unwrap()
        .into_proof_package()
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::Unsupported);
    let ty = b"$ { 0 }";
    let len = c.check(ty).unwrap().into_proof_package().unwrap().len();
    c.limits.source_bytes = len;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap().len(),
        len
    );
    c.limits.source_bytes -= 1;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap_err().kind,
        ErrorKind::Limit
    );
    c.limits.source_bytes = len;
    c.limits.steps = len;
    assert_eq!(
        c.check(ty).unwrap().into_proof_package().unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn inferred_universe_bound_exports() {
    for source in [
        include_str!("../../../book/src/examples/twice-claim.sigmal"),
        "T = \\ (n : .std.core.Nat) (A : $ { n }) (f : A -> A) (x : A) -> A; &{ t = T; }",
        "T = \\ (B : $ { 1 }) (n : .std.core.Nat) (A : $ { n }) -> A; &{ t = T; }",
    ] {
        let proof = Compiler::new()
            .check(source.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap();
        assert_eq!(*edit(&mut decode(&proof).unwrap(), &[1]), Uint(6));
    }
}
