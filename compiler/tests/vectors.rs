// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const RIGHT: &str = include_str!("../../book/src/examples/fold-right.sigmal");
const LEFT: &str = include_str!("../../book/src/examples/fold-left.sigmal");
const DIGITS: &str = include_str!("../../book/src/examples/fold-digits.sigmal");

fn vectors() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit(
        "vector",
        include_bytes!("../../book/src/examples/vector-family.sigmal"),
    )
    .unwrap();
    c.add_unit("left", LEFT.as_bytes()).unwrap();
    c.add_unit("right", RIGHT.as_bytes()).unwrap();
    c.add_unit("digits", DIGITS.as_bytes()).unwrap();
    c
}

fn reject(src: &str) {
    let e = vectors().check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{src}\n{e}");
    assert!(e.span.end > e.span.start && e.span.end <= src.len(), "{e}");
}

#[test]
fn deep_vector_equality_checks_the_last_element_after_substitution() {
    let src = include_str!("../../book/src/examples/deep-vector.sigmal");
    let mut c = vectors();
    c.check(src.as_bytes()).unwrap();
    reject(&src.replace("fill 42 4095", "fill 43 4095"));
    c.limits.nodes = 16_384;
    let e = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Limit);
    assert!(e.message.contains("term limit"));
}

#[test]
fn long_vector_products_agree_with_the_structural_power() {
    let src = include_str!("../../book/src/examples/join-block.sigmal");
    let c = vectors();
    for width in [0, 1, 256, 1024, 4096] {
        let body = src.replace("width = 256", &format!("width = {width}"));
        let unit = c.check(body.as_bytes()).unwrap();
        let ir = unit.llvm_ir("joinBlock", 2).unwrap();
        let factor = 257u32.wrapping_pow(width);
        assert!(ir.contains(&format!("mul i32 %arg0, {factor}")));
        assert_eq!(ir.matches("mul i32").count(), 1);
        assert_eq!(ir.matches("add i32").count(), 1);
        assert!(!ir.contains("call ") && !ir.contains("br "));
    }
    reject(&src.replace("k 257 (fill k)", "k 258 (fill k)"));
    reject(&src.replace("Eq.Refl (product width)", "Eq.Refl (product 255)"));
    c.check(
        src.replace("Eq.Refl (product width)", "same width")
            .as_bytes(),
    )
    .unwrap();
}

#[test]
fn the_two_book_folds_keep_argument_order() {
    let c = vectors();
    for (x, y) in [(0, 0), (4, 2), (9, 8), (u32::MAX, 1)] {
        let src = format!(".digits {x} {y}");
        let checked = c.check(src.as_bytes()).unwrap();
        assert_eq!(checked.as_u32(), Some(x.wrapping_mul(10).wrapping_add(y)));
    }
    let ir = c
        .check(DIGITS.as_bytes())
        .unwrap()
        .llvm_ir("append", 2)
        .unwrap();
    assert_eq!(ir.matches("mul i32").count(), 1);
    assert!(ir.contains("add i32") && !ir.contains("call "));
    let source = r"V = .vector;
        W = .machine.U32;
        minus = .machine.wrapSub;
        nil = V.Nil W;
        cons = V.Cons W;
        xs = cons 1 7 (cons 0 2 nil);
        ";
    for (expr, value) in [
        (".right W W minus 1 2 xs", 6),
        (".left W W minus 2 xs 1", 1u32.wrapping_sub(9)),
        (".left W W minus 0 nil 42", 42),
        (".right W W minus 42 0 nil", 42),
    ] {
        let checked = c.check(format!("{source} {expr}").as_bytes()).unwrap();
        assert_eq!(checked.as_u32(), Some(value), "{expr}");
    }
}

#[test]
fn indices_and_their_children_travel_together() {
    for bad in [
        "n xs",
        "n tail",
        "k xs",
        "(Nat.S k) tail",
        "k ((Vec A).Nil)",
    ] {
        reject(&RIGHT.replace("seed k tail", &format!("seed {bad}")));
    }
    reject(&LEFT.replace("step _ tail", "step n xs"));
    reject(&RIGHT.replace(
        "fold A B step seed k tail",
        "fold A B step (step x seed) k tail",
    ));
    let alias = RIGHT.replace(
        "step x (fold A B step seed k tail)",
        "{ m = k; rest = tail; step x (fold A B step seed m rest) }",
    );
    vectors().check(alias.as_bytes()).unwrap();
}

#[test]
fn a_child_keeps_its_index_in_an_open_recursive_result() {
    let src = r"Nat = .std.core.Nat;
        V = .vector;
        Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
        walk = \ (n : Nat) (xs : V Nat n) -> Nat = ^ xs {
            Nil => n;
            Cons(k, _, tail) => walk k tail;
        };
        step = \ (k : Nat) (tail : V Nat k) ->
            Eq (walk (Nat.S k) (V.Cons Nat k 42 tail)) (walk k tail)
            = Eq.Refl (walk k tail);
        walk 1 (V.Cons Nat 0 7 (V.Nil Nat))";
    assert_eq!(vectors().check(src.as_bytes()).unwrap().as_nat(), Some(0));
    reject(&src.replace("walk k tail;", "walk n tail;"));
    reject(&src.replace("walk k tail;", "walk (Nat.S k) xs;"));
    reject(&src.replace("walk k tail;", "walk 0 (V.Nil Nat);"));
}

#[test]
fn a_child_can_shadow_the_header_index_and_subject() {
    let renamed = RIGHT
        .replace("Cons(k, x, tail)", "Cons(n, x, xs)")
        .replace("seed k tail", "seed n xs");
    vectors().check(renamed.as_bytes()).unwrap();
    let discarded = RIGHT.replace(
        "step x (fold A B step seed k tail)",
        "{ _ = fold A B step seed n xs; seed }",
    );
    reject(&discarded);
}

#[test]
fn a_specialized_length_cannot_pick_up_an_outer_fold() {
    let src = r"N = .std.core.Nat;
        V = .vector;
        f = \ (n : N) (xs : V N (N.S n)) -> N = 99;
        { f = \ (n : N) (xs : V N (N.S n)) -> N = ^ xs {
            Nil => 0; Cons(_, _, _) => f n xs;
        }; f }";
    let c = vectors();
    assert_eq!(
        c.check(src.as_bytes()).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    c.check(src.replace("=> f n xs", "=> n").as_bytes())
        .unwrap();
}

#[test]
fn two_indices_change_together_in_a_recursive_arm() {
    let src = r"N = .std.core.Nat;
        Grid = \ (i : N) (j : N) -> $ { 0 } = #{
            Start : Grid 0 1;
            Turn : \ (x : N) (y : N) (tail : Grid x y) -> Grid y (N.S x);
        };
        walk = \ (i : N) (j : N) (g : Grid i j) -> N = ^ g {
            Start => j;
            Turn(x, y, tail) => walk x y tail;
        };
        walk 1 2 (Grid.Turn 1 1 (Grid.Turn 0 1 Grid.Start))";
    assert_eq!(vectors().check(src.as_bytes()).unwrap().as_nat(), Some(1));
    let inferred = src.replace(
        "Turn(x, y, tail) => walk x y tail",
        "Turn(_, _, tail) => walk _ _ tail",
    );
    assert_eq!(
        vectors().check(inferred.as_bytes()).unwrap().as_nat(),
        Some(1)
    );
    reject(&inferred.replace("walk _ _ tail", "walk _ _ g"));
    reject(&src.replace("walk x y tail", "walk y x tail"));
    reject(&src.replace("walk x y tail", "walk i j g"));
    reject(&src.replace("walk x y tail", "walk x y g"));

    let copy = src
        .replace("-> N = ^ g", "-> Grid i j = ^ g")
        .replace("Start => j", "Start => Grid.Start")
        .replace("=> walk x y tail", "=> Grid.Turn x y (walk _ _ tail)");
    vectors().check(copy.as_bytes()).unwrap();
    reject(&copy.replace("Grid.Turn x y", "Grid.Turn y x"));
    reject(&copy.replace("walk _ _ tail", "walk i j g"));
}

#[test]
fn the_motive_uses_family_order_even_when_the_call_reverses_the_indices() {
    let family = r"N = .std.core.Nat;
        Grid = \ (i : N) (j : N) -> $ { 0 } = #{
            Start : Grid 0 1;
            Turn : \ (x : N) (y : N) (tail : Grid x y) -> Grid y (N.S x);
        };";
    let copy = r"copy = \ (j : N) (keep : N) (i : N) (g : Grid i j) -> Grid i j = ^ g {
            Start => Grid.Start;
            Turn(x, y, tail) => Grid.Turn x y (copy y keep x tail);
        }; copy";
    let source = [family, copy].concat();
    let proof = |src: &str| {
        Compiler::new()
            .check(src.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let package = proof(&source);
    let explicit = source.replace(
        "^ g {",
        r"^ g : (\ (a : N) (b : N) (_ : Grid a b) -> $ { 0 } = Grid a b) {",
    );
    assert_eq!(package, proof(&explicit));
    assert_eq!(
        package,
        proof(&source.replace("y keep x tail", "_ keep _ tail"))
    );
    let claim = [
        family,
        r"\ (j : N) (_ : N) (i : N) (_ : Grid i j) -> Grid i j",
    ]
    .concat();
    Compiler::new().replay(&package, claim.as_bytes()).unwrap();
    reject(&source.replace("y keep x tail", "x keep y tail"));
    reject(&source.replace("y keep x tail", "j keep i g"));
    let changed = source.replace("y keep x tail", "y (N.S keep) x tail");
    let err = Compiler::new().check(changed.as_bytes()).unwrap_err();
    assert_eq!(err.message, "recursive call changes a fixed argument");
    assert_eq!(&changed[err.span], "(N.S keep)");
}

#[test]
fn a_fold_cannot_abstract_repeated_indices_or_dependent_fixed_arguments() {
    let repeated = r"N = .std.core.Nat;
        D = \ (i : N) (j : N) -> $ { 0 } = #{
            End : D 0 0;
            Next : \ (k : N) -> D k k -> D (N.S k) (N.S k);
        };
        f = \ (i : N) (d : D i i) -> N = ^ d {
            End => 0; Next(k, t) => f k t;
        }; f";
    let dependent = r"N = .std.core.Nat; V = .vector;
        f = \ (n : N) (ys : V N n) (xs : V N n) -> N = ^ xs {
            Nil => 0; Cons(k, _, t) => f k t t;
        }; f";
    let uniform = r"N = .std.core.Nat; V = .vector;
        f = \ (n : N) (xs : V (V N n) n) -> N = ^ xs {
            Nil => 0; Cons(_, _, _) => f n xs;
        }; f";
    for (source, call) in [
        (repeated, "f k t"),
        (dependent, "f k t t"),
        (uniform, "f n xs"),
    ] {
        let c = vectors();
        let err = c.check(source.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
        assert_eq!(&source[err.span], call);
        c.check(source.replace(call, "0").as_bytes()).unwrap();
    }
}

#[test]
fn mapping_changes_the_element_type_and_preserves_the_length() {
    let inferred = include_str!("../../book/src/examples/vector-map.sigmal");
    let explicit = inferred
        .replace(
            "^ xs {",
            r"^ xs : (\ (k : Nat) (_ : Vec A k) -> $ { 0 } = Vec B k) {",
        )
        .replace("map _ _ f _ tail", "map A B f k tail");
    let client = include_str!("../../book/src/examples/map-add-two.sigmal");
    let direct = Compiler::new()
        .check(include_bytes!("../../book/src/examples/add-two.sigmal"))
        .unwrap()
        .llvm_ir("addTwo", 1)
        .unwrap();
    for source in [inferred, &explicit] {
        let mut c = vectors();
        c.add_unit("map", source.as_bytes()).unwrap();
        c.add_unit("addTwo", client.as_bytes()).unwrap();
        for input in [0, 40, u32::MAX] {
            let checked = c.check(format!(".addTwo {input}").as_bytes()).unwrap();
            assert_eq!(checked.as_u32(), Some(input.wrapping_add(2)));
        }
        let checked = c.check(client.as_bytes()).unwrap();
        assert_eq!(checked.llvm_ir("addTwo", 1).unwrap(), direct);
        assert_eq!(
            c.check(
                client
                    .replace("ys : Vec U32 2", "ys : Vec U32 0")
                    .as_bytes()
            )
            .unwrap_err()
            .kind,
            ErrorKind::Invalid
        );
        reject(&source.replace("B k (f x)", "B n (f x)"));
    }
    reject(&explicit.replace("(map A B f k tail)", "(Vec.Nil B)"));
    reject(&explicit.replace("map A B f k tail", "map A B f (Nat.S k) tail"));
    reject(&explicit.replace("= Vec B k)", "= Vec A k)"));
    reject(&inferred.replace("map _ _ f _ tail", "map _ _ f _ xs"));
}

#[test]
fn mapping_a_constructor_reduces_even_with_an_unknown_tail() {
    let mut c = vectors();
    c.add_unit(
        "map",
        include_bytes!("../../book/src/examples/vector-map.sigmal"),
    )
    .unwrap();
    let src = r"N = .std.core.Nat;
    V = .vector;
    Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
    step = \ (k : N) (x : N) (tail : V N k) ->
        Eq (V N (N.S k))
           (.map N N N.S (N.S k) (V.Cons N k x tail))
           (V.Cons N k (N.S x) (.map N N N.S k tail))
        = Eq.Refl (V N (N.S k)) (V.Cons N k (N.S x) (.map N N N.S k tail));
    step";
    c.check(src.as_bytes()).unwrap();
    let bad = src.replace("V.Cons N k x tail", "V.Cons N k (N.S x) tail");
    assert_eq!(
        c.check(bad.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn recursive_calls_infer_the_child_index_before_defaults() {
    let right = RIGHT.replace("fold A B step seed k tail", "fold _ _ step seed _ tail");
    let mut c = vectors();
    for short in [LEFT, right.as_str()] {
        let shadowed = short.replace("Vec = .vector;", "Vec = .vector; _ (Nat) = 99;");
        for source in [short, shadowed.as_str()] {
            c.check(source.as_bytes()).unwrap();
            reject(&source.replace("_ tail", "_ xs"));
            reject(&source.replace("_ tail", "_ (Vec.Nil A)"));
        }
    }
    // Naming the tail length A hides the parameter's spelling but must
    // not make the type itself unavailable to argument inference.
    c.check(
        LEFT.replace("Cons(_, x, tail)", "Cons(A, x, tail)")
            .as_bytes(),
    )
    .unwrap();
    reject(&LEFT.replace("Cons(_, x, tail)", "Cons(B, x, tail)"));
    let explicit = LEFT
        .replace("Cons(_, x, tail)", "Cons(k, x, tail)")
        .replace("foldFrom _ _ step _ tail", "foldFrom A B step k tail");
    c.add_unit("explicit", explicit.as_bytes()).unwrap();
    c.add_unit("rightShort", right.as_bytes()).unwrap();
    let expanded = DIGITS.replace(".left ", ".explicit ");
    let emit = |source: &str| {
        c.check(source.as_bytes())
            .unwrap()
            .llvm_ir("append", 2)
            .unwrap()
    };
    assert_eq!(emit(DIGITS), emit(&expanded));
    let right_digits = DIGITS.replace(
        ".left U32 U32 append 2 (cons 1 x (cons 0 y nil)) 0",
        ".rightShort U32 U32 append 0 2 (cons 1 x (cons 0 y nil))",
    );
    for (src, expected) in [(DIGITS, 42), (&right_digits, 60)] {
        assert_eq!(
            c.check(format!("{{ {src} }} 4 2").as_bytes())
                .unwrap()
                .as_u32(),
            Some(expected)
        );
    }
}

#[test]
fn a_hole_cannot_bypass_the_termination_check() {
    let src = RIGHT.replace("fold A B step seed k tail", "fold A B step seed _ tail");
    reject(&src.replace("seed _ tail", "(step x seed) _ tail"));
    reject(&src.replace("seed _ tail", "seed _ xs"));
    reject(&src.replace("seed _ tail", "seed _ (Vec.Nil A)"));
    reject(&src.replace("seed _ tail", "seed _"));
    reject(&src.replace(
        "step x (fold A B step seed _ tail)",
        "{ _ = fold _ _ step seed _ xs; seed }",
    ));
    let child = src.replace(
        "step x (fold A B step seed _ tail)",
        "{ _ (Vec A k) = tail; step x (fold A B step seed k _) }",
    );
    vectors().check(child.as_bytes()).unwrap();
    reject(
        &child
            .replace("Vec A k) = tail", "Vec A n) = xs")
            .replace("seed k _", "seed n _"),
    );
}

const REVERSE: &str = include_str!("../../book/src/examples/vector-reverse.sigmal");

#[test]
fn reverse_grows_the_accumulator_and_keeps_the_tail_as_the_child() {
    let mut c = vectors();
    c.add_unit("revInto", REVERSE.as_bytes()).unwrap();
    let proof = include_str!("../../book/src/examples/vector-reverse-proof.sigmal");
    c.check(proof.as_bytes()).unwrap();
    // Dropping the previous accumulator is well typed but loses the suffix.
    let wrong = proof.replace("List.Cons A x acc;", "List.Cons A x (List.Nil A);");
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );

    let reverse = include_bytes!("../../book/src/examples/reverse-digits.sigmal");
    let original = c
        .check(DIGITS.as_bytes())
        .unwrap()
        .llvm_ir("append", 2)
        .unwrap();
    assert_eq!(
        c.check(reverse).unwrap().llvm_ir("append", 2).unwrap(),
        original
    );
    let call = "revInto A k tail (S m) (Vec.Cons A m x acc)";
    for bad in [
        "revInto A n xs (S m) (Vec.Cons A m x acc)",
        "revInto A k tail m (Vec.Cons A m x acc)",
        "revInto A k tail (S m) acc",
        "revInto A k tail m acc",
        "revInto A m acc (S k) (Vec.Cons A k x tail)",
        "{ _ = revInto A k; revInto A k tail (S m) (Vec.Cons A m x acc) }",
    ] {
        reject(&REVERSE.replace(call, bad));
    }
    let inferred = REVERSE.replace("revInto A k tail (S m)", "revInto _ _ tail _");
    c.check(inferred.as_bytes()).unwrap();
    let partial = REVERSE.replace(
        "revInto A k tail (S m) (Vec.Cons A m x acc)",
        "{ go = revInto A k tail; go (S m) (Vec.Cons A m x acc) }",
    );
    c.check(partial.as_bytes()).unwrap();
}

#[test]
fn a_second_vector_is_specialized_at_the_first_vectors_length() {
    let zip = r"N = .std.core.Nat;
V = .vector;
zip = \ (n : N) (xs : V N n) (ys : V N n) -> N = ^ xs {
    Nil => 0;
    Cons(k, _, rest) => {
        Cons(_, y, tail) = ys;
        ^ y { Zero => zip k rest tail; S(_) => y; }
    };
};
nil = V.Nil N;
cons = V.Cons N;
zip 2 (cons 1 1 (cons 0 2 nil)) (cons 1 0 (cons 0 42 nil))";
    assert_eq!(vectors().check(zip.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&zip.replace("zip k rest tail", "zip k tail rest"));
    reject(&zip.replace("zip k rest tail", "zip k rest ys"));
    reject(&zip.replace("zip k rest tail", "zip n xs ys"));
    let annotated = zip.replace("^ xs {", r"^ xs : (\ (i : N) (_ : V N i) -> $ { 0 } = N) {");
    assert_eq!(
        vectors().check(annotated.as_bytes()).unwrap().as_nat(),
        Some(42)
    );
    reject(&annotated.replace("zip k rest tail", "zip k tail rest"));
    // Without a recursive call ys stays at its original length. Its
    // standalone Cons binding then has no justification.
    reject(&annotated.replace("zip k rest tail", "0"));
}

#[test]
fn grouped_and_explicit_accumulators_export_the_same_open_proof() {
    // Structural families let the independent reader check every binder
    // without needing evidence about the standard library's brand.
    let header = r"Nat = #{ Zero; S : Nat -> Nat; };
S = Nat.S;
Vec = \ (A : $ { 0 }) (n : Nat) -> $ { 0 } = #{
    Nil : Vec A Nat.Zero;
    Cons : \ (k : Nat) -> A -> Vec A k -> Vec A (S k);
};
";
    let direct = REVERSE.replace("Nat = .std.core.Nat;\nS = Nat.S;\nVec = .vector;", header);
    let explicit = r"advance = \ (n : Nat) -> Nat -> Nat = ^ n {
    Zero => \ (m : Nat) -> Nat = m;
    S(k) => \ (m : Nat) -> Nat = advance k (S m);
};

revInto = \ (A : $ { 0 }) (n : Nat) (xs : Vec A n)
            -> \ (m : Nat) -> Vec A m -> Vec A (advance n m) = ^ xs {
    Nil => \ (m : Nat) (acc : Vec A m) -> Vec A m = acc;
    Cons(k, x, tail) => \ (m : Nat) (acc : Vec A m) -> Vec A (advance k (S m)) =
        revInto A k tail (S m) (Vec.Cons A m x acc);
};
revInto";
    let claim = r"advance = \ (n : Nat) -> Nat -> Nat = ^ n {
        Zero => \ (m : Nat) -> Nat = m;
        S(k) => \ (m : Nat) -> Nat = advance k (S m);
    };
    \ (A : $ { 0 }) (n : Nat) (_ : Vec A n) (m : Nat) -> Vec A m -> Vec A (advance n m)";
    let package = |s: &str| {
        Compiler::new()
            .check(s.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let proof = package(&direct);
    assert_eq!(proof, package(&[header, explicit].concat()));
    let annotated = direct.replace(
        "^ xs {",
        r"^ xs :
        (\ (i : Nat) (_ : Vec A i) -> $ { 0 } = Vec A (advance i m)) {",
    );
    assert_eq!(proof, package(&annotated));
    let claim = [header, claim].concat();
    Compiler::new().replay(&proof, claim.as_bytes()).unwrap();

    // The length can also precede the fixed element type. The trailing
    // length and accumulator still belong to each recursive answer.
    let length_first = |s: &str| {
        s.replace(
            r"\ (A : $ { 0 }) (n : Nat) (_ :",
            r"\ (n : Nat) (A : $ { 0 }) (_ :",
        )
    };
    let reordered = direct
        .replace(
            r"revInto = \ (A : $ { 0 }) (n : Nat)",
            r"revInto = \ (n : Nat) (A : $ { 0 })",
        )
        .replace("revInto A k tail", "revInto k A tail");
    Compiler::new()
        .replay(&package(&reordered), length_first(&claim).as_bytes())
        .unwrap();
    let wrong = claim.replace("advance n m", "advance m n");
    assert_eq!(
        Compiler::new()
            .replay(&proof, wrong.as_bytes())
            .unwrap_err()
            .kind,
        ErrorKind::Invalid
    );
}

#[test]
fn replay_the_reverse_fold_law_with_a_changing_length_and_accumulator() {
    let mut c = vectors();
    c.add_unit("revInto", REVERSE.as_bytes()).unwrap();
    let src = include_str!("../../book/src/examples/reverse-fold-proof.sigmal");
    let claim = include_str!("../../book/src/examples/reverse-fold-claim.sigmal");
    let package = |source: &str| {
        c.check(source.as_bytes())
            .unwrap()
            .into_proof_package()
            .unwrap()
    };
    let proof = package(src);
    let inferred = src.replace(
        r"^ xs :
    (\ (i : Nat) (ys : Vec A i) -> $ { 0 } = law A B step seed i ys m acc)",
        "^ xs",
    );
    assert_ne!(inferred, src);
    assert_eq!(proof, package(&inferred));
    c.replay(&proof, claim.as_bytes()).unwrap();
    let wrong = claim.replace("step b x", "b");
    assert_eq!(
        c.replay(&proof, wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    for bad in [
        src.replace("law A B step seed i ys m acc", "B"),
        src.replace("order A B step seed k tail", "order A B step seed n xs"),
        src.replace("order A B step seed k tail", "order A B step seed m acc"),
        src.replace("tail (Nat.S m)", "tail m"),
    ] {
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid
        );
    }
}

#[test]
fn a_proof_about_the_writer_checks_the_actual_order_of_the_requests() {
    let mut c = vectors();
    c.add_unit("revInto", REVERSE.as_bytes()).unwrap();
    c.add_unit(
        "order",
        include_bytes!("../../book/src/examples/reverse-fold-proof.sigmal"),
    )
    .unwrap();
    let src = include_str!("../../book/src/examples/reverse-print.sigmal");
    let entry = sigmal::Export::new("run", 0)
        .with_calls(&[("emitByte", 1)])
        .unwrap();
    let ir = |s: &str| entry.llvm_ir(&c.check(s.as_bytes()).unwrap()).unwrap();
    let direct = src.replace("\n        write\n", "\n        reference\n");
    assert_ne!(src, direct);
    assert_eq!(ir(src), ir(&direct));
    let dropped = src.replace("acc prefix", "acc empty");
    let error = c.check(dropped.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(dropped[error.span].starts_with(".order"));
}
