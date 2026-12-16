// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const PAIR: &str = include_str!("../../book/src/examples/pair-tree.sigmal");
const CALLBACK: &str = include_str!("../../book/src/examples/function-children.sigmal");

fn check(src: &str) -> sigmal::Checked {
    Compiler::new()
        .check(src.as_bytes())
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn reject(src: &str) {
    let e = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert_eq!(e.kind, ErrorKind::Invalid, "{e}\n{src}");
    assert!(e.span.start < e.span.end && e.span.end <= src.len(), "{e}");
}

#[test]
fn nested_children_keep_their_positions_through_a_long_fold() {
    let src = r"N = .std.core.Nat;
    &{ U32; wrapAdd; wrapMul; } = .machine;
    T = \ (n : N) -> $ { 0 } = #{
        Tip : \ (i : N) -> U32 -> T i;
        Fork : \ (k : N) -> &{ left : T k; right : U32 -> T k; } -> T (N.S k);
    };
    grow = \ (n : N) -> T n = ^ n {
        Zero => T.Tip 0 42;
        S(k) => T.Fork k (&{ left = grow k; right = \ (x : U32) -> T k = T.Tip k x; });
    };
    score = \ (n : N) (t : T n) -> U32 = ^ t {
        Tip(_, m) => m;
        Fork(k, f) => wrapAdd (wrapMul (score k f.left) 3) (score k (f.right 7));
    };
    score 512 (grow 512)";
    let expected = (0..512).fold(42u32, |a, _| a.wrapping_mul(3).wrapping_add(7));
    assert_eq!(check(src).as_u32(), Some(expected));
    reject(&src.replace("score k f.left", "score n f.left"));
}

#[test]
fn nested_fields_with_the_same_last_key_have_different_answers() {
    for tree in [
        PAIR.to_owned(),
        PAIR.replace("PairTree = #{", "PairTree = #@ Tree {"),
        PAIR.replace("l = score f.left.child;", "frame = f.left; l = score frame.child;"),
        PAIR.replace("        left : &{ tag : Nat; child : PairTree; };\n        right : &{ child : PairTree; };",
                     "        right : &{ child : PairTree; };\n        left : &{ tag : Nat; child : PairTree; };"),
    ] {
        assert_eq!(check(&format!("{{ {tree} }}.deeperLeft")).as_nat(), Some(7));
        assert_eq!(check(&format!("{{ {tree} }}.deeperRight")).as_nat(), Some(5));
    }
    for bad in ["t", "PairTree.End", "(PairTree.Branch f)"] {
        reject(&PAIR.replace("score f.left.child", &format!("score {bad}")));
    }
}

#[test]
fn a_call_returns_a_record_of_indexed_children() {
    for (call, n) in [
        ("follow (S r.index) r.right", 4),
        ("follow r.index r.left", 3),
        ("follow _ (f 0).right", 1),
        ("follow _ (f r.index).left", 3),
    ] {
        assert_eq!(
            check(&CALLBACK.replace("follow (S r.index) r.right", call)).as_nat(),
            Some(n)
        );
    }
    for bad in [
        "follow r.index r.right",
        "follow (S (f 0).index) r.right",
        "follow _ t",
        "follow _ (Tree.Tip r.index)",
        "{ _ = follow _ t; follow _ r.left }",
    ] {
        reject(&CALLBACK.replace("follow (S r.index) r.right", bad));
    }
}

#[test]
fn applications_and_projections_alternate_and_keep_every_selector() {
    let src = r"N = .std.core.Nat;
        T = #{ End(n : N); More(g : N -> &{ take : N -> T; }); };
        read = \ (t : T) -> N = ^ t {
            End(n) => n;
            More(g) => read ((g 3).take 4);
        };
        select = \ (a : N) -> &{ take : N -> T; } =
            &{ take = \ (b : N) -> T = ^ a { Zero => T.End 0; S(_) => T.End b; }; };
        read (T.More select)";
    assert_eq!(check(src).as_nat(), Some(4));
    assert_eq!(check(&src.replace("g 3", "g 0")).as_nat(), Some(0));
    assert_eq!(check(&src.replace(".take 4", ".take 7")).as_nat(), Some(7));
    reject(&src.replace("read ((g 3).take 4)", "read (T.More g)"));
}

#[test]
fn a_child_behind_a_function_obeys_the_open_constructor_equation() {
    let header = CALLBACK.split_once("children =").unwrap().0;
    let step = r"Eq = \ (x : Nat) (y : Nat) -> $ { 0 } = #{ Refl : Eq x x; };
        Frame = &{ index : Nat; left : Tree index; right : Tree (S index); };
        \ (g : Nat -> Frame) ->
            Eq (follow 0 (Tree.Fork g)) (follow _ (g 3).right) =
            Eq.Refl (follow 0 (Tree.Fork g))";
    let src = [header, step].concat();
    check(&src);
    reject(&src.replace("(g 3).right", "(g 3).left"));
    reject(&src.replace("(g 3).right", "(g 0).right"));
}

#[test]
fn a_payload_and_a_recursive_field_share_one_answer_slot() {
    let src = r"N = .std.core.Nat;
        T = \ (A : $ { 0 }) -> $ { 0 } = #{
            End;
            More(frame : &{ payload : A; child : T A; });
        };
        read = \ (t : T N) -> N = ^ t {
            End => 1;
            More(f) => read f.child;
        };
        read (T.More N (&{ payload = 4; child = T.End N; }))";
    assert_eq!(check(src).as_nat(), Some(1));
    reject(&src.replace("read f.child", "read f.payload"));
}

#[test]
fn a_function_can_rebuild_both_children_at_their_own_indices() {
    let copy = r"Frame = &{ index : Nat; left : Tree index; right : Tree (S index); };
        copy = \ (i : Nat) (t : Tree i) -> Tree i = ^ t {
            Tip(n) => Tree.Tip n;
            Fork(f) => Tree.Fork (\ (x : Nat) -> Frame = {
                r = f x;
                &{ index = r.index; left = copy _ r.left; right = copy _ r.right; }
            });
        };
        follow 0 (copy 0 (Tree.Fork children))";
    let src = CALLBACK.replace("follow 0 (Tree.Fork children)", copy);
    assert_eq!(check(&src).as_nat(), Some(4));
    reject(&src.replace("right = copy _ r.right", "right = copy _ r.left"));
    reject(&src.replace("copy _ r.right", "copy _ (f 0).right"));
}

#[test]
fn projecting_a_recursive_result_continues_beyond_the_answer_path() {
    let header = PAIR.split_once("both =").unwrap().0;
    let stats = r"Stats = &{ leaves : Nat; };
stats = \ (t : PairTree) -> Stats = ^ t {
    End => &{ leaves = 1; };
    Branch(f) => &{
        leaves = add (stats f.left.child).leaves (stats f.right.child).leaves;
    };
};
(stats (join PairTree.End (join PairTree.End PairTree.End))).leaves";
    let src = [header, stats].concat();
    assert_eq!(check(&src).as_nat(), Some(3));
    let numbered = src
        .replace("left", "@{ .std.core.NatSym 0 }")
        .replace("right", "@{ .std.core.NatSym 1 }");
    assert_eq!(check(&numbered).as_nat(), Some(3));
}

#[test]
fn the_handler_selects_one_of_two_programs_before_codegen() {
    let lib = include_str!("../../book/src/examples/free.sigmal");
    let src = include_str!("../../book/src/examples/two-offers.sigmal");
    let mut c = Compiler::new();
    c.add_unit("free", lib.as_bytes()).unwrap();
    let other = src.replace("= pair.first;", "= pair.second;");
    c.add_unit("more", src.as_bytes()).unwrap();
    c.add_unit("less", other.as_bytes()).unwrap();
    for n in [0u32, 40, u32::MAX] {
        for (key, answer) in [("more", n.wrapping_add(2)), ("less", n.wrapping_sub(2))] {
            assert_eq!(
                c.check(format!(".{key} {n}").as_bytes()).unwrap().as_u32(),
                Some(answer)
            );
        }
    }
    let compiled = |program: &[u8]| c.check(program).unwrap().llvm_ir("word", 1).unwrap();
    assert_eq!(
        compiled(src.as_bytes()),
        compiled(include_bytes!("../../book/src/examples/add-two.sigmal"))
    );
    let sub = compiled(other.as_bytes());
    assert_eq!(sub.matches("sub i32").count(), 2);
    assert!(!sub.contains("call "));
    reject(&lib.replace("f.k (answer f.X f.op)", "p"));
    reject(&lib.replace("bind Op A B (f.k x) g", "bind Op A B p g"));
    reject(&lib.replace("f.k x", "f.k 0"));
}
