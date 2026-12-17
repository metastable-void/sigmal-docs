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

const SHARED: &str = include_str!("../../book/src/examples/shared-tree.sigmal");

#[test]
fn a_shared_tree_contributes_twice_per_level() {
    let ir = check(SHARED).llvm_ir("sumTree", 1).unwrap();
    assert_eq!(ir.matches("add i32").count(), 30);
    for input in [0u32, 1, 3, 4, u32::MAX] {
        let applied = format!("{{ {SHARED} }} {input}");
        assert_eq!(check(&applied).as_u32(), Some(input << 30));
    }
    let body = SHARED.replace("grow x 30", "Tree.Fork U32 (grow x 20) (grow 7 18)");
    assert_eq!(
        check(&format!("{{ {body} }} 5")).as_u32(),
        Some((5 << 20) + (7 << 18))
    );
}

#[test]
fn two_projections_at_the_same_child_index_share_their_result() {
    let indexed = r"N = .std.core.Nat;
        &{ U32; wrapAdd; } = .machine;
        T = \ (i : N) -> $ { 0 } = #{
            Leaf : U32 -> T 0;
            Pair : \ (k : N) -> &{ left : T k; right : T k; } -> T (N.S k);
        };
        repeat = \ (x : U32) (i : N) -> T i = ^ i {
            Zero => T.Leaf x;
            S(k) => { c = repeat x k; T.Pair k (&{ left = c; right = c; }) };
        };
        total = \ (i : N) (t : T i) -> U32 = ^ t {
            Leaf(x) => x;
            Pair(k, p) => wrapAdd (total k p.left) (total k p.right);
        };
        \ (x : U32) -> U32 = total 30 (repeat x 30)";
    assert_eq!(
        check(indexed).llvm_ir("sumTree", 1).unwrap(),
        check(SHARED).llvm_ir("sumTree", 1).unwrap()
    );
    reject(&indexed.replace("total k p.right", "total (N.S k) p.right"));
}

#[test]
fn sharing_an_action_still_runs_every_requested_call() {
    let program = r"U32 = .machine.U32;
        Tree = #{ Tip; Pair(a : Tree)(b : Tree); };
        Ports = \ (R : $ { 0 }) -> $ { 0 } = &{ take : (U32 -> R) -> R; };
        walk = \ (R : $ { 0 }) (io : Ports R) (t : Tree) -> (U32 -> R) -> R = ^ t {
            Tip => io.take;
            Pair(a, b) => \ (done : U32 -> R) -> R =
                walk R io a \ (_ : U32) -> R = walk R io b done;
        };
        pair = Tree.Pair Tree.Tip Tree.Tip;
        \ (R : $ { 0 }) (done : U32 -> R) (io : Ports R) -> R = walk R io (Tree.Pair pair pair) done";
    let ir = sigmal::Export::new("walk", 0)
        .with_calls(&[("take", 0)])
        .unwrap()
        .llvm_ir(&check(program))
        .unwrap();
    assert_eq!(ir.matches("call i32 @take()").count(), 4);
}

#[test]
fn an_unused_answer_between_live_ones_keeps_its_place() {
    let src = r"N = .std.core.Nat;
        count = \ (n : N) (m : N) -> N = ^ n { Zero => m; S(k) => count k (N.S m); };
        T = #{ Tip(n : N); Fork(a : T)(f : N -> T)(b : T)(p : &{ t : T; }); };
        read = \ (t : T) -> N -> N = ^ t {
            Tip(n) => \ (x : N) -> N = count n 0;
            Fork(a, f, b, p) => \ (x : N) -> N = ^ x {
                Zero => read a x;
                S(i) => read b i;
            };
        };
        huge = T.Tip 0x1_0000_0000_0000_0000;
        skip = \ (_ : N) -> T = huge;
        result = read (T.Fork (T.Tip 7) skip (T.Tip 42) (&{ t = huge; }));";
    assert_eq!(check(&format!("{src} result 0")).as_nat(), Some(7));
    assert_eq!(check(&format!("{src} result 1")).as_nat(), Some(42));
    for call in ["read (f x) x", "read p.t x"] {
        let live = src.replace("read a x", call);
        let err = Compiler::new().check(live.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Limit, "{err}");
    }
    reject(&src.replace("read b i", "read t i"));
}

fn exceeds_budget(source: &str) {
    let error = Compiler::new().check(source.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit, "{error}");
    assert!(error.message.contains("step limit"), "{error}");
}

#[test]
fn a_branch_reads_only_the_needed_recursive_field() {
    let source = include_str!("../../book/src/examples/left-branch.sigmal");
    let selected = |src: &str| check(&format!("{{ {src} }} 40")).as_u32();
    assert_eq!(selected(source), Some(42));
    exceeds_budget(&source.replace("p.left", "p.right"));
    let reordered = source.replace("left : Tree; right : Tree;", "right : Tree; left : Tree;");
    assert_eq!(selected(&reordered), Some(42));
    let keyed = reordered.replace("left", "@{ .std.core.BytesSym b\"left\" }");
    assert_eq!(selected(&keyed), Some(42));
    // Both the field itself and recursive calls still undergo checking.
    reject(&source.replace("right = Tree.Tip", "right ="));
    reject(&source.replace("run x p.left", "{ _ = run x t; run x p.left }"));
}

#[test]
fn function_arguments_follow_selected_leaves_through_nested_records() {
    let src = r"N = .std.core.Nat;
        count = \ (n : N) (m : N) -> N = ^ n { Zero => m; S(k) => count k (N.S m); };
        T = #{ Tip(n : N); Join(f : N -> &{ a : T; b : N -> &{ fail : T; ok : T; }; }); };
        read = \ (t : T) -> N = ^ t {
            Tip(n) => count n 0;
            Join(f) => read ((f 1).b 7).ok;
        };
        big = T.Tip 0x1_0000_0000_0000_0000;
        get = \ (i : N) -> &{ a : T; b : N -> &{ fail : T; ok : T; }; } = &{
            a = big;
            b = \ (j : N) -> &{ fail : T; ok : T; } =
                &{ fail = big; ok = ^ i { Zero => big; S(_) => T.Tip j; }; };
        };
        read (T.Join get)";
    assert_eq!(check(src).as_nat(), Some(7));
    assert_eq!(check(&src.replace(".b 7", ".b 13")).as_nat(), Some(13));
    let both = src
        .replace("a = big;", "a = T.Tip i;")
        .replace(".b 7", ".b (read (f 5).a)");
    assert_eq!(check(&both).as_nat(), Some(5));
    for expression in ["(f 1).a", "((f 1).b 7).fail", "((f 0).b 7).ok"] {
        exceeds_budget(&src.replace("((f 1).b 7).ok", expression));
    }
}

#[test]
fn a_reused_arm_takes_the_current_child_at_each_index() {
    let src = r"N = .std.core.Nat;
        T = \ (i : N) -> $ { 0 } = #{
            Leaf : \ (i : N) -> N -> T i;
            Fork : \ (k : N) -> &{ left : T k; right : T (N.S k); } -> T (N.S k);
        };
        count = \ (n : N) (m : N) -> N = ^ n { Zero => m; S(k) => count k (N.S m); };
        make = \ (i : N) -> T i = ^ i {
            Zero => T.Leaf 0 7;
            S(k) => T.Fork k (&{ left = make k; right = T.Leaf (N.S k) 0x1_0000_0000_0000_0000; });
        };
        read = \ (i : N) (t : T i) -> N = ^ t {
            Leaf(_, n) => count n 0;
            Fork(k, p) => N.S (read k p.left);
        };
        read 512 (make 512)";
    assert_eq!(check(src).as_nat(), Some(519));
    reject(&src.replace("read k p.left", "read k p.right"));
    exceeds_budget(&src.replace("read k p.left", "read (N.S k) p.right"));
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
