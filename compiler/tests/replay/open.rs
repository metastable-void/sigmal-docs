// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::produce::round_trip;
use super::*;

const CORE: &str = "&{ ... } = .std.core;";

fn check(src: &str, claim: &str) -> Vec<u8> {
    round_trip(&format!("{CORE} {src}"), &format!("{CORE} {claim}"))
}

#[test]
fn an_open_gcd_exports_the_ordinary_recursor() {
    let ty = "Nat -> Nat -> Nat";
    let ordinary = check("gcd", ty);
    for source in [
        r"\ (a : Nat) -> Nat -> Nat = gcd a",
        r"\ (a : Nat) (b : Nat) -> Nat = gcd a b",
    ] {
        assert_eq!(check(source, ty), ordinary);
    }
    check("gcd 15", "Nat -> Nat");
    for (expr, ty) in [("p", "Int"), ("q", "Nat"), ("Rat.Make p q h", "Rat")] {
        check(
            &format!(r"\ (r : Rat) -> {ty} = ^ r {{ Make(p, q, h) => {expr}; }}"),
            &format!("Rat -> {ty}"),
        );
    }
}

#[test]
fn the_constructor_still_requires_a_positive_reduced_denominator() {
    let claim = r"Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
mag = \ (i : Int) -> Nat = ^ i { Nonnegative(n) => n; NegativeStep(n) => Nat.S n; };
one = \ (n : Nat) -> Bool = ^ n {
    Zero => Bool.False; S(k) => ^ k { Zero => Bool.True; S(_) => Bool.False; };
};
valid = \ (p : Int) (q : Nat) -> Bool = ^ q {
    Zero => Bool.False; S(_) => one (gcd (mag p) q);
};
\ (p : Int) (q : Nat) -> Eq Bool (valid p q) Bool.True -> Rat";
    let mut package = decode(&check("Rat.Make", claim)).unwrap();
    // Replace Eq Bool (valid p q) Bool.True with Eq Bool Bool.True Bool.True
    // in the claim, leaving the evidence as the actual constructor.
    let premise = edit(&mut package, &[6, 2, 2, 1]);
    let yes = edit(premise, &[2]).clone();
    *edit(premise, &[1, 2]) = yes;
    let forged = claim.replace("(valid p q)", "Bool.True");
    reject(
        &package,
        format!("{CORE} {forged}").as_bytes(),
        ErrorKind::Invalid,
        "wrong type",
    );
}

#[test]
fn checked_dependencies_keep_their_public_domains() {
    for (expr, claim) in [
        ("List", "$ { 0 } -> $ { 0 }"),
        ("Option", "$ { 0 } -> $ { 0 }"),
        ("Option.Some Nat", "Nat -> Option Nat"),
        ("list.head", r"\ (A : $ { 0 }) -> List A -> Option A"),
        ("Vec", "$ { 0 } -> Nat -> $ { 0 }"),
        (
            "Vec.Cons Nat",
            r"\ (n : Nat) -> Nat -> Vec Nat n -> Vec Nat (Nat.S n)",
        ),
        (
            "list.toVec",
            r"\ (A : $ { 0 }) (xs : List A) -> Vec A (list.length A xs)",
        ),
        (
            "lookup",
            r"\ (A : $ { 0 }) (n : Nat) -> Vec A n -> Fin n -> A",
        ),
        ("Fin", "Nat -> $ { 0 }"),
        ("Holds", "Bool -> $ { 0 }"),
        ("Scalar", "$ { 0 }"),
        ("Holds.Yes", "Holds Bool.True"),
        ("List.Cons", r"\ (A : $ { 0 }) -> A -> List A -> List A"),
        ("Fin.First", r"\ (k : Nat) -> Fin (Nat.S k)"),
        (
            "Scalar.Make",
            r"\ (n : Nat) -> Holds (validScalar n) -> Scalar",
        ),
        (
            r"\ (s : Scalar) -> Nat = ^ s { Make(n,h) => n; }",
            "Scalar -> Nat",
        ),
        (
            r"\ (s : Text) -> List Scalar = s.scalars",
            "Text -> List Scalar",
        ),
        (
            r"\ (s : ByteString) -> List (Fin 256) = s.octets",
            "ByteString -> List (Fin 256)",
        ),
    ] {
        check(expr, claim);
    }

    let other = format!(
        r"{CORE} Other = \ (n : Nat) -> $ {{ 0 }} = #@{{}} {{
        First : \ (k : Nat) -> Other (Nat.S k);
        Next : \ (k : Nat) -> Other k -> Other (Nat.S k);
    }}; Other 1"
    );
    let p = check("Fin.First 0", "Fin 1");
    reject(
        &decode(&p).unwrap(),
        other.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn match_parameters_and_indices_remain_explicit() {
    let list = r"\ (xs : List Nat) -> Nat = ^ xs { Nil => 0; Cons(x, _) => x; }";
    let mut p = decode(&check(list, "List Nat -> Nat")).unwrap();
    let arm = edit(&mut p, &[7, 2]);
    assert_eq!(super::list(edit(arm, &[3])).unwrap().len(), 1);
    assert_eq!(*edit(arm, &[6]), a![]);
    *edit(arm, &[3]) = a![];
    reject(
        &p,
        format!("{CORE} List Nat -> Nat").as_bytes(),
        ErrorKind::Invalid,
        "family parameters",
    );

    let fin = r"\ (n : Nat) (i : Fin n) -> Nat = ^ i { First(_) => 0; Next(_, _) => 1; }";
    let ty = r"\ (n : Nat) -> Fin n -> Nat";
    let mut p = decode(&check(fin, ty)).unwrap();
    let arm = edit(&mut p, &[7, 2, 2]);
    assert_eq!(*edit(arm, &[3]), a![]);
    assert_eq!(*edit(arm, &[6]), a![var(1)]);
    *edit(arm, &[6]) = a![];
    reject(
        &p,
        format!("{CORE} {ty}").as_bytes(),
        ErrorKind::Invalid,
        "missing family indices",
    );
}

#[test]
fn a_vector_match_has_an_element_parameter_and_a_length_index() {
    let count = r"\ (n : Nat) (v : Vec Nat n) -> Nat = ^ v {
        Nil => 0;
        Cons(k, _, _) => Nat.S k;
    }";
    let ty = r"\ (n : Nat) -> Vec Nat n -> Nat";
    let mut p = decode(&check(count, ty)).unwrap();
    assert_eq!(*edit(&mut p, &[1]), Uint(2));
    let arm = edit(&mut p, &[7, 2, 2]);
    assert_eq!(*edit(arm, &[3]), a![family(0)]);
    assert_eq!(*edit(arm, &[6]), a![var(1)]);
    *edit(arm, &[3]) = a![family(0), var(1)];
    *edit(arm, &[6]) = a![];
    reject(
        &p,
        format!("{CORE} {ty}").as_bytes(),
        ErrorKind::Invalid,
        "family parameters",
    );

    // Nil and Cons also belong to List. The shared keys do not identify the family.
    let mut p = decode(&check("Vec.Nil Nat", "Vec Nat 0")).unwrap();
    let Array(slots) = edit(&mut p, &[4]) else {
        unreachable!()
    };
    let list = slots.len() as u64;
    slots.push(a![Text("profile".into()), Text("List".into())]);
    *edit(&mut p, &[7, 1, 1]) = Uint(list);
    reject(
        &p,
        format!("{CORE} Vec Nat 0").as_bytes(),
        ErrorKind::Invalid,
        "wrong type",
    );
}

#[test]
fn standard_collection_types_keep_their_brand_and_indices() {
    // The requested universe gives the reader no reason to open .std.core.
    round_trip(".std.core.Vec (#{ X; }) 18446744073709551616", "$ { 0 }");
    round_trip(".std.core.Option (#{ X; })", "$ { 0 }");
    let p = decode(&check("Vec.Nil Nat", "Vec Nat 0")).unwrap();
    let copy = include_str!("../../../book/src/examples/vector-family.sigmal");
    for wrong in [
        format!("{CORE} Vec Nat 1"),
        format!("V = {{ {copy} }}; V (.std.core.Nat) 0"),
    ] {
        reject(&p, wrong.as_bytes(), ErrorKind::Invalid, "requested type");
    }
    let p = decode(&check("Option.Some Nat 42", "Option Nat")).unwrap();
    reject(
        &p,
        br"Copy = \ (A : $ { 0 }) -> $ { 0 } = #@{} { None; Some(x : A); }; Copy (.std.core.Nat)",
        ErrorKind::Invalid,
        "requested type",
    );
    reject(
        &profile_package("Packed", family(0), ctor("Wrap")),
        b"$ { 0 }",
        ErrorKind::Invalid,
        "unknown profile family",
    );
}

#[test]
fn a_reader_can_check_the_byte_vector_equation_at_an_unknown_length() {
    let proof = include_str!("../../../book/src/examples/byte-string-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/byte-string-claim.sigmal");
    let mut package = decode(&round_trip(proof, claim)).unwrap();
    for wrong in [claim.replace("toU8 x", "0"), claim.replace(r"\0", "")] {
        reject(
            &package,
            wrong.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
    // The octet conversion still contains wrapAdd8.
    assert_eq!(*edit(&mut package, &[1]), Uint(3));
    *edit(&mut package, &[1]) = Uint(2);
    reject(
        &package,
        claim.as_bytes(),
        ErrorKind::Invalid,
        "unknown term form",
    );
}

#[test]
fn the_lengths_and_both_conversion_directions_survive_replay() {
    let proof = include_str!("../../../book/src/examples/list-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/list-claim.sigmal");
    let package = decode(&round_trip(proof, claim)).unwrap();
    for wrong in [
        claim.replace("(step b x)", "b"),
        claim.replace("xs)) xs;", "xs)) (List.Nil A);"),
    ] {
        assert_ne!(wrong, claim);
        reject(
            &package,
            wrong.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
}

#[test]
fn moving_the_position_while_preserving_its_bound_invalidates_the_proof() {
    let src = include_str!("../../../book/src/examples/last-byte-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/last-byte-claim.sigmal");
    let mut package = decode(&round_trip(src, claim)).unwrap();
    // Both position 0 255 and position 1 254 have type Fin 256.
    let position = edit(&mut package, &[7, 2]);
    assert_eq!(*edit(position, &[1, 2, 2]), Uint(0));
    assert_eq!(*edit(position, &[2, 2]), Uint(255));
    *edit(position, &[1, 2, 2]) = Uint(1);
    *edit(position, &[2, 2]) = Uint(254);
    reject(&package, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
}

#[test]
fn a_high_bit_cannot_move_a_position_while_preserving_the_bound() {
    let src = include_str!("../../../book/src/examples/last-position-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/last-position-claim.sigmal");
    let mut package = decode(&round_trip(src, claim)).unwrap();
    // Move 2^256 from the index to the base. Both values inhabit Fin (2^257).
    let position = edit(&mut package, &[7, 2]);
    let mut top = vec![0xff; 33];
    top[0] = 1;
    assert_eq!(*edit(position, &[2, 2]), Bytes(top));
    let mut base = vec![0; 33];
    base[0] = 1;
    *edit(position, &[1, 2, 2]) = Bytes(base);
    *edit(position, &[2, 2]) = Bytes(vec![0xff; 32]);
    reject(&package, claim.as_bytes(), ErrorKind::Invalid, "wrong type");
}

#[test]
fn a_fresh_reader_checks_the_encoder_for_all_inputs() {
    let mut c = Compiler::new();
    let claim = include_str!("../../../book/src/examples/encoder-claim.sigmal");
    let proof = include_bytes!("../../../book/src/examples/encoder-proof.sigmal");
    c.add_unit(
        "wire",
        include_bytes!("../../../book/src/examples/c-string.sigmal"),
    )
    .unwrap();
    c.add_unit("contract", claim.as_bytes()).unwrap();
    let bytes = c.check(proof).unwrap().into_proof_package().unwrap();
    let verified = Compiler::new().replay(&bytes, claim.as_bytes()).unwrap();
    assert_eq!(verified.into_proof_package().unwrap(), bytes);
    for wrong in [
        claim.replace("cons (Fin.First 255) (List.Nil Octet)", "List.Nil Octet"),
        claim.replace("cons (Fin.Next 255 i)", "cons (Fin.First 255)"),
    ] {
        reject(
            &decode(&bytes).unwrap(),
            wrong.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
}

#[test]
fn index_results_preserve_their_tag_and_both_parameter_types() {
    let src = include_str!("../../../book/src/examples/index-range-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/index-range-claim.sigmal");
    let package = decode(&round_trip(src, claim)).unwrap();
    for bad in [
        claim.replace("outside : Eq miss miss", "outside : Eq hit hit"),
        claim.replace("inside : Eq hit hit", "inside : Eq miss miss"),
        claim.replace(
            "Fin.Next (Nat.S before) (last before)",
            "Fin.First (Nat.S before)",
        ),
    ] {
        reject(
            &package,
            bad.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }

    check("BoundsError.OutOfBounds", "BoundsError");
    check("Result", "$ { 0 } -> $ { 0 } -> $ { 0 }");
    check("Result.Ok Nat Bool 42", "Result Nat Bool");
    check("Result.Err Nat Bool Bool.False", "Result Nat Bool");
    let read = r"\ (r : Result Nat BoundsError) -> Nat = ^ r { Ok(x) => x; Err(_) => 0; }";
    let ty = "Result Nat BoundsError -> Nat";
    let mut p = decode(&check(read, ty)).unwrap();
    let arm = edit(&mut p, &[7, 2]);
    let params = edit(arm, &[3]);
    assert_eq!(super::list(params).unwrap().len(), 2);
    *params = a![edit(params, &[0]).clone()];
    reject(
        &p,
        format!("{CORE} {ty}").as_bytes(),
        ErrorKind::Invalid,
        "family parameters",
    );
}

#[test]
fn a_reader_can_load_index_types_without_opening_the_prelude() {
    round_trip(
        ".std.core.Result (.std.core.Nat) (.std.core.BoundsError)",
        "$ { 0 }",
    );
    let ty = r"\ (n : Nat) -> Nat -> Result (Fin n) BoundsError";
    let bytes = check("checkIndex", ty);
    assert_eq!(
        check(
            r"\ (n : Nat) -> Nat -> Result (Fin n) BoundsError = checkIndex n",
            ty
        ),
        bytes
    );
    // With n unknown, the match on n returns a function. The kernel lacks
    // function eta, so adding a second lambda changes the normal form.
    assert_ne!(
        check(
            r"\ (n : Nat) (i : Nat) -> Result (Fin n) BoundsError = checkIndex n i",
            ty
        ),
        bytes
    );
    let copy = r"Copy = #@{} { OutOfBounds; }; Copy";
    let p = check("BoundsError.OutOfBounds", "BoundsError");
    reject(
        &decode(&p).unwrap(),
        copy.as_bytes(),
        ErrorKind::Invalid,
        "requested type",
    );
}

#[test]
fn index_laws_replay_without_the_producers_local_bindings() {
    let claim = include_str!("../../../book/src/examples/index-laws-claim.sigmal");
    let proof = include_bytes!("../../../book/src/examples/index-laws-proof.sigmal");
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "laws",
            include_bytes!("../../../book/src/examples/vector-lookup-proof.sigmal"),
        )
        .unwrap();
    let bytes = compiler.check(proof).unwrap().into_proof_package().unwrap();
    let reader = Compiler::new();
    let checked = reader.replay(&bytes, claim.as_bytes()).unwrap();
    reader
        .replay(&checked.into_proof_package().unwrap(), claim.as_bytes())
        .unwrap();
    for bad in [
        claim.replace("(rank n i)", "0"),
        claim.replace("(add extra n)", "extra"),
    ] {
        reject(
            &decode(&bytes).unwrap(),
            bad.as_bytes(),
            ErrorKind::Invalid,
            "requested type",
        );
    }
}

#[test]
fn a_saved_reader_exports_the_ordinary_match() {
    let pair = "xs = Vec.Cons Nat 1 17 (Vec.Cons Nat 0 25 (Vec.Nil Nat));";
    let reader = |body: &str| check(&format!("{pair} {body}"), "Fin 2 -> Nat");
    let at = r"
        at = \ (n : Nat) (v : Vec Nat n) -> Fin n -> Nat =
            ^ v : (\ (j : Nat) (_ : Vec Nat j) -> $ { 0 } = Fin j -> Nat) {
                Nil => \ (i : Fin 0) -> Nat = ^ i {};
                Cons(k, x, tail) => \ (i : Fin (Nat.S k)) -> Nat = ^ i {
                    First(_) => x;
                    Next(_, prev) => at k tail prev;
                };
            };";
    let ordinary = reader(&format!("{at} at 2 xs"));
    for body in [
        "lookup Nat 2 xs",
        "at = lookup Nat; two = at 2; two xs",
        r"\ (i : Fin 2) -> Nat = lookup Nat 2 xs i",
    ] {
        assert_eq!(reader(body), ordinary);
    }

    // The ordinary proof fits just below the depth limit. Suspending the
    // reader on the closed suffix must not add more levels to the proof.
    let capture = |name: &str| {
        check(
            &format!(
                r"{pair} {at}
                \ (x : Nat) (y : Nat) (_ : Vec Nat 2) -> Fin 7 -> Nat =
                {name} 7 (Vec.Cons Nat 6 x (Vec.Cons Nat 5 (Nat.S x)
                    (Vec.Cons Nat 4 12 (Vec.Cons Nat 3 y (Vec.Cons Nat 2 x xs)))))"
            ),
            "Nat -> Nat -> Vec Nat 2 -> Fin 7 -> Nat",
        )
    };
    assert_eq!(capture("lookup Nat"), capture("at"));

    let call = "A = Nat -> Nat; xs = Vec.Cons A 0 Nat.S (Vec.Nil A);
                lookup A _ xs (Fin.First 0) 41";
    assert_eq!(check(call, "Nat"), check("42", "Nat"));
}

#[test]
fn a_checked_lookup_keeps_its_signature_and_its_body() {
    let ty = r"\ (A : $ { 0 }) (n : Nat) -> Vec A n -> Fin n -> A";
    let first = r"\ (A : $ { 0 }) (n : Nat) (xs : Vec A n) -> Fin n -> A =
        ^ xs : (\ (j : Nat) (_ : Vec A j) -> $ { 0 } = Fin j -> A) {
            Nil => \ (i : Fin 0) -> A = ^ i {};
            Cons(k, x, _) => \ (_ : Fin (Nat.S k)) -> A = x;
        }";
    let mut c = Compiler::new();
    for (name, body) in [("read", "lookup"), ("first", first)] {
        c.add_unit(name, format!("{CORE} {ty}").as_bytes()).unwrap();
        c.add_evidence(name, check(body, ty)).unwrap();
    }
    let pair = r#"U8 = .machine.U8; xs = bytes.toVec b"\x11\x19";"#;
    for (name, want) in [("read", 25), ("first", 17)] {
        let src = format!("{CORE} {pair} .{name} U8 _ xs (Fin.Next 1 (Fin.First 0))");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u8(), Some(want));
    }
    c.limits.nodes = 32_768;
    let src = format!(
        r#"{CORE} xs = bytes.toVec b"{}*"; .read (.machine.U8) _ xs (Fin.First 4095)"#,
        "a".repeat(4095)
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_u8(), Some(b'a'));
}

#[test]
fn a_pending_index_exports_the_checked_function_and_the_bound() {
    for n in [
        "3",
        "2048",
        "65536",
        "0x1_00000000_00000000_00000000_00000000",
    ] {
        let ty = format!("Nat -> Result (Fin {n}) BoundsError");
        for expr in [
            format!("checkIndex {n}"),
            format!(r"\ (i : Nat) -> Result (Fin {n}) BoundsError = checkIndex {n} i"),
        ] {
            let proof = check(&expr, &ty);
            assert!(proof.len() < 1024);
            reject(
                &decode(&proof).unwrap(),
                format!("{CORE} Nat -> Result (Fin (Nat.S {n})) BoundsError").as_bytes(),
                ErrorKind::Invalid,
                "requested type",
            );
        }
    }
    let ty = "Nat -> Result (Fin 65536) BoundsError";
    let mut p = decode(&check("checkIndex 65536", ty)).unwrap();
    let f = edit(&mut p, &[7]);
    assert_eq!(*edit(f, &[0]), Uint(5));
    assert_eq!(*edit(f, &[1, 0]), Uint(4));
    assert_eq!(*edit(f, &[2, 2]), Uint(65536));
    *edit(f, &[2, 2]) = Uint(65535);
    reject(
        &p,
        format!("{CORE} {ty}").as_bytes(),
        ErrorKind::Invalid,
        "wrong type",
    );
}

#[test]
fn a_function_with_the_same_index_signature_keeps_its_own_body() {
    let def = r"\ (n : Nat) -> Nat -> Result (Fin n) BoundsError =
        ^ n : (\ (j : Nat) -> $ { 0 } = Nat -> Result (Fin j) BoundsError) {
        Zero => \ (_ : Nat) -> Result (Fin 0) BoundsError =
            Result.Err (Fin 0) BoundsError BoundsError.OutOfBounds;
        S(k) => \ (_ : Nat) -> Result (Fin (Nat.S k)) BoundsError =
            Result.Ok (Fin (Nat.S k)) BoundsError (Fin.First k);
    }";
    let ty = r"\ (n : Nat) -> Nat -> Result (Fin n) BoundsError";
    let mut p = decode(&check(def, ty)).unwrap();
    // Apply the function in the package. This one returns First even
    // when the requested index is exactly the length.
    let expected = "Result (Fin 4) BoundsError";
    let always_first = check("Result.Ok (Fin 4) BoundsError (Fin.First 3)", expected);
    let mut result = decode(&check("checkIndex 4", &format!("Nat -> {expected}"))).unwrap();
    assert_eq!(edit(&mut p, &[4]), edit(&mut result, &[4]));
    *edit(&mut result, &[6]) = edit(&mut result, &[6, 2]).clone();
    let f = edit(&mut p, &[7]).clone();
    let four = a![Uint(19), a![Uint(0)], Uint(4)];
    *edit(&mut result, &[7]) = app(app(f, four.clone()), four);
    let read = Compiler::new()
        .replay(&bytes(&result), format!("{CORE} {expected}").as_bytes())
        .unwrap();
    assert_eq!(read.into_proof_package().unwrap(), always_first);
}

#[test]
fn the_page_checker_must_agree_with_both_equations() {
    let source = include_str!("../../../book/src/examples/page-index-proof.sigmal");
    let claim = include_str!("../../../book/src/examples/page-index-claim.sigmal");
    let p = decode(&round_trip(source, claim)).unwrap();
    for bad in [
        claim.replace("Fin.Next 65535 p", "Fin.First 65535"),
        claim.replace(
            "Zero => Result.Ok (Fin 65536) BoundsError (Fin.First 65535)",
            "Zero => Result.Err (Fin 65536) BoundsError BoundsError.OutOfBounds",
        ),
    ] {
        reject(&p, bad.as_bytes(), ErrorKind::Invalid, "requested type");
    }
}

#[test]
fn a_large_bound_waits_for_an_open_request() {
    for request in ["Nat.S i", "g i"] {
        let result = "Result (Fin 65536) BoundsError";
        let expr =
            format!(r"\ (g : Nat -> Nat) (i : Nat) -> {result} = checkIndex 65536 ({request})");
        check(&expr, &format!("(Nat -> Nat) -> Nat -> {result}"));
        for n in [0, 65534, 65535, 65536] {
            let source = format!("apply = {expr}; apply Nat.S {n}");
            let direct = format!("checkIndex 65536 {}", n + 1);
            assert_eq!(check(&source, result), check(&direct, result));
        }
    }
}
