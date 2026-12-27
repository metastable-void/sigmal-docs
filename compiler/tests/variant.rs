// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Scalar, Target, VariantField as V};

const BYTE: V = V::Scalar(Scalar::U8);
const WORD: V = V::Scalar(Scalar::U32);
const FLAG: V = V::Scalar(Scalar::Bool);
const FLOAT: V = V::Scalar(Scalar::Float32);

const SCORE: &str = include_str!("../../book/src/examples/variant-score.sigmal");
const EXPR: &str = include_str!("../../book/src/examples/variant-expr.sigmal");
const LIST_FOLD: &str = include_str!("../../book/src/examples/variant-list-fold.sigmal");
const LIST_BOOL: &str = include_str!("../../book/src/examples/variant-list-bool.sigmal");
const RIGHT_PATH: &str = include_str!("../../book/src/examples/variant-right-path.sigmal");
const CHOICE_TAIL: &str = include_str!("../../book/src/examples/variant-choice-tail.sigmal");
const CHOICE_BOOL: &str = include_str!("../../book/src/examples/variant-choice-bool.sigmal");
const RUNTIME_KEY: &str = include_str!("../../book/src/examples/variant-runtime-key.sigmal");
const MAP: &str = include_str!("../../book/src/examples/variant-map.sigmal");
const CASES: &[(&str, &[V])] = &[
    ("Red", &[]),
    ("Green", &[BYTE]),
    ("Blue", &[WORD, FLAG]),
    ("Float", &[FLOAT]),
];
const EXPR_CASES: &[(&str, &[V])] = &[
    ("Lit", &[WORD]),
    ("Sub", &[V::Child, V::Child]),
    ("Pick", &[FLAG, V::Child, WORD, V::Child]),
];
const TREE_CASES: &[(&str, &[V])] = &[
    ("Leaf", &[WORD]),
    ("Wrap", &[V::Child]),
    ("Pair", &[V::Child, V::Child]),
];

#[test]
fn a_tail_accumulator_follows_the_root_list_in_source_order() {
    let compiler = Compiler::new();
    let checked = compiler.check(LIST_FOLD.as_bytes()).unwrap();
    let closed = format!(
        "&{{ List; }} = .std.core; &{{ U32; }} = .machine; \
         ({{ {LIST_FOLD} }}) \
         (List.Cons U32 1 (List.Cons U32 2 (List.Cons U32 3 (List.Nil U32))))"
    );
    assert_eq!(
        compiler.check(closed.as_bytes()).unwrap().as_u32(),
        Some(7123)
    );
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("fold", 0)
            .variant_ir(
                &checked,
                &[("Nil", &[]), ("Cons", &[WORD, V::Child])],
                target,
            )
            .unwrap();
        assert!(ir.contains("variant_walk:"));
        assert!(ir.contains("%variant_walk_offset_ptr"));
        assert!(ir.contains("store i32 %variant_walk_state, ptr %out"));
    }
    let non_tail = br"&{ List; } = .std.core; &{ U32; wrapAdd; } = .machine;
        from = \ (xs : List U32) (acc : U32) -> U32 = ^ xs {
            Nil => acc;
            Cons x tail => wrapAdd x (from tail acc);
        };
        \ (xs : List U32) -> U32 = from xs 7";
    let checked = compiler.check(non_tail).unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &checked,
                &[("Nil", &[]), ("Cons", &[WORD, V::Child])],
                Target::X86_64
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_variant_accumulator_can_change_from_u64_state_to_bool_result() {
    let checked = Compiler::new().check(LIST_BOOL.as_bytes()).unwrap();
    let ir = Export::new("wide", 0)
        .variant_scalar_ir(
            &checked,
            &[("Nil", &[]), ("Cons", &[V::Scalar(Scalar::U64), V::Child])],
            Scalar::Bool,
            Target::X86_64,
        )
        .unwrap();
    assert!(ir.contains("%variant_state_slot = alloca i64"));
    assert!(ir.contains("store i8 %variant_walk_bool0, ptr %out"));
}

#[test]
fn a_tail_accumulator_can_follow_a_nonfirst_child() {
    let checked = Compiler::new().check(RIGHT_PATH.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("rightPath", 0)
            .variant_ir(
                &checked,
                &[("Leaf", &[WORD]), ("Node", &[V::Child, WORD, V::Child])],
                target,
            )
            .unwrap();
        assert!(ir.contains("%variant_walk_raw1_2"));
    }
}

#[test]
fn a_tail_accumulator_can_choose_which_child_to_follow() {
    let checked = Compiler::new().check(CHOICE_TAIL.as_bytes()).unwrap();
    let bool_checked = Compiler::new().check(CHOICE_BOOL.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("choosePath", 0)
            .variant_ir(
                &checked,
                &[
                    ("Leaf", &[WORD]),
                    ("Fork", &[V::Child, V::Child, V::Scalar(Scalar::Bool)]),
                ],
                target,
            )
            .unwrap();
        assert!(ir.contains("variant_walk_yes"));
        assert!(ir.contains("variant_walk_no"));
        let ir = Export::new("chooseBool", 0)
            .variant_scalar_ir(
                &bool_checked,
                &[
                    ("Leaf", &[V::Scalar(Scalar::Bool)]),
                    ("Fork", &[V::Child, V::Child, V::Scalar(Scalar::Bool)]),
                ],
                Scalar::Bool,
                target,
            )
            .unwrap();
        assert!(ir.contains("variant_walk_yes"));
        assert!(ir.contains("store i8 %variant_walk_bool"));
    }
}

#[test]
fn a_choice_cannot_hide_a_non_tail_accumulator_call() {
    let source = br"&{ U32; wrapAdd; } = .machine;
        &{ Bool; } = .std.core;
        Tree = #@{} { Leaf(value : U32); Fork(child : Tree)(pick : Bool); };
        walk = \ (tree : Tree) (acc : U32) -> U32 = ^ tree {
            Leaf value => value;
            Fork child pick => ^ pick {
                True => wrapAdd 1 (walk child acc);
                False => walk child acc;
            };
        };
        \ (tree : Tree) -> U32 = walk tree 0";
    let checked = Compiler::new().check(source).unwrap();
    assert_eq!(
        Export::new("badChoice", 0)
            .variant_ir(
                &checked,
                &[
                    ("Leaf", &[WORD]),
                    ("Fork", &[V::Child, V::Scalar(Scalar::Bool)])
                ],
                Target::X86_64,
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported,
    );
}

#[test]
fn a_variant_fold_can_take_one_runtime_u32_key() {
    let checked = Compiler::new().check(RUNTIME_KEY.as_bytes()).unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Fork", &[V::Child, WORD, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("searchTree", 1)
            .variant_scalar_ir(&checked, cases, Scalar::Bool, target)
            .unwrap();
        assert!(ir.contains("i32 %arg0, ptr %scratch"));
        assert!(ir.contains("store i32 %arg0, ptr %variant_state_slot"));
    }
    assert_eq!(
        Export::new("bad", 0)
            .variant_scalar_ir(&checked, cases, Scalar::Bool, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("bad", 2)
            .variant_scalar_ir(&checked, cases, Scalar::Bool, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let wide_key = br"&{ U32; U64; } = .machine;
        Tree = #@{} { Leaf(value : U32); };
        \ (tree : Tree) (key : U64) -> U32 = ^ tree { Leaf value => value; }";
    let checked = Compiler::new().check(wide_key).unwrap();
    assert_eq!(
        Export::new("bad", 1)
            .variant_ir(&checked, &[("Leaf", &[WORD])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn variant_folds_keep_the_described_scalar_width_and_bits() {
    let wide = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-wide-sum.sigmal"
        ))
        .unwrap();
    let wide_cases = &[
        ("Leaf", &[V::Scalar(Scalar::U64)][..]),
        ("Pair", &[V::Child, V::Child][..]),
    ];
    let boolean = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-computed-bool.sigmal"
        ))
        .unwrap();
    let bool_cases = &[
        ("Leaf", &[WORD][..]),
        ("Flag", &[FLAG][..]),
        ("Wrap", &[V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let wide_ir = Export::new("sum", 0)
            .variant_scalar_ir(&wide, wide_cases, Scalar::U64, target)
            .unwrap();
        assert!(wide_ir.contains("store i64 %variant_last_word, ptr %out"));
        assert!(wide_ir.contains("load i64, ptr %variant_child_ptr1_0"));
        let bool_ir = Export::new("isZero", 0)
            .variant_scalar_ir(&boolean, bool_cases, Scalar::Bool, target)
            .unwrap();
        assert!(bool_ir.contains("store i8 %variant_last_value, ptr %out"));
        assert!(
            bool_ir.contains("%variant_child_value2_0 = trunc i64 %variant_child_word2_0 to i1")
        );
    }
    assert_eq!(
        Export::new("bad", 0)
            .variant_scalar_ir(&wide, wide_cases, Scalar::Unit, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(&wide, wide_cases, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    for (source, scalar, width) in [
        (br"I8 = .machine.I8; Choice = #@{} { One(value : I8); }; \ (x : Choice) -> I8 = ^ x { One value => value; }".as_slice(), Scalar::I8, "i8"),
        (br"Float32 = .machine.Float32; Choice = #@{} { One(value : Float32); }; \ (x : Choice) -> Float32 = ^ x { One value => value; }".as_slice(), Scalar::Float32, "i32"),
    ] {
        let checked = Compiler::new().check(source).unwrap();
        let cases = &[("One", &[V::Scalar(scalar)][..])];
        let ir = Export::new("fold", 0)
            .variant_scalar_ir(&checked, cases, scalar, Target::Wasm32)
            .unwrap();
        assert!(ir.contains(&format!("store {width} %variant_last_value, ptr %out")));
    }
    let signed = Compiler::new()
        .check(
            br"&{ I8; wrapAddI8; } = .machine;
            Tree = #@{} { Leaf(value : I8); Double(child : Tree); };
            f = \ (tree : Tree) -> I8 = ^ tree {
                Leaf value => value;
                Double child => wrapAddI8 (f child) (f child);
            }; f",
        )
        .unwrap();
    let signed_ir = Export::new("signed", 0)
        .variant_scalar_ir(
            &signed,
            &[("Leaf", &[V::Scalar(Scalar::I8)]), ("Double", &[V::Child])],
            Scalar::I8,
            Target::Wasm32,
        )
        .unwrap();
    assert!(signed_ir.contains("%variant_child_value1_0 = trunc i64 %variant_child_word1_0 to i8"));
    assert!(signed_ir.contains("zext i8 %"));
}

#[test]
fn a_machine_boolean_becomes_a_checked_variant_result() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-computed-bool.sigmal"
        ))
        .unwrap();
    let input = &[
        ("Leaf", &[WORD][..]),
        ("Flag", &[FLAG][..]),
        ("Wrap", &[V::Child][..]),
    ];
    let output = &[("True", &[][..]), ("False", &[][..])];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("isZero", 0)
            .variant_map_ir(&checked, input, output, target)
            .unwrap();
        assert!(ir.contains("variant_yes"));
    }
    let source = include_str!("../../book/src/examples/variant-computed-bool.sigmal").replace(
        "Wrap child => ^ (isZero child) {\n        True => Bool.False;\n        False => Bool.True;\n    };",
        "Wrap child => ^ child { Leaf value => Bool.True; Flag bit => Bool.False; Wrap inner => Bool.True; };",
    );
    let unsupported = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(
        Export::new("isZero", 0)
            .variant_map_ir(&unsupported, input, output, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_variant_map_checks_both_families_and_their_tags() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-cross-family.sigmal"
        ))
        .unwrap();
    let input = &[("Leaf", &[WORD][..]), ("Wrap", &[V::Child][..])];
    let output = &[
        ("Item", &[WORD, V::Child][..]),
        ("Nil", &[][..]),
        ("Spare", &[][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("toChain", 0)
            .variant_map_ir(&checked, input, output, target)
            .unwrap();
        assert!(ir.contains("variant_scan_width"));
    }
    for wrong in [
        vec![("Item", &[WORD, V::Child][..])],
        vec![
            ("Item", &[V::Child, WORD][..]),
            ("Nil", &[][..]),
            ("Spare", &[][..]),
        ],
        vec![
            ("Item", &[WORD, V::Child][..]),
            ("Missing", &[][..]),
            ("Spare", &[][..]),
        ],
        vec![
            ("Item", &[WORD, V::Child][..]),
            ("Item", &[][..]),
            ("Spare", &[][..]),
        ],
        vec![
            ("Item", &[WORD, V::Child][..]),
            ("Nil", &[][..]),
            ("Spare", &[WORD][..]),
        ],
    ] {
        assert_eq!(
            Export::new("toChain", 0)
                .variant_map_ir(&checked, input, &wrong, Target::Wasm32)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
    assert_eq!(
        Export::new("toChain", 0)
            .variant_result_ir(&checked, input, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_suspended_arm_can_build_another_result_family() {
    let source = b"&{ Nat; Bool; } = .std.core;
pick = \\ (n : Nat) (b : Bool) -> Nat = ^ b { True => Nat.S n; False => n; };
\\ (b : Bool) -> Nat = pick 5 b";
    let checked = Compiler::new().check(source).unwrap();
    let input = &[("False", &[][..]), ("True", &[][..])];
    let output = &[("Zero", &[][..]), ("S", &[V::Child][..])];
    Export::new("pickFive", 0)
        .variant_map_ir(&checked, input, output, Target::Wasm32)
        .unwrap();
}

#[test]
fn a_variant_result_can_match_a_selected_recursive_answer() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-selected-result.sigmal"
        ))
        .unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Wrap", &[V::Child][..]),
        ("Choose", &[FLAG, V::Child, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("selectedResult", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
    }
}

#[test]
fn a_selected_result_subject_cannot_use_raw_or_constructed_children() {
    let fixture = include_str!("../../book/src/examples/variant-selected-result.sigmal");
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Wrap", &[V::Child][..]),
        ("Choose", &[FLAG, V::Child, V::Child][..]),
    ];
    for replacement in ["False => right;", "False => Tree.Leaf 0;"] {
        let source = fixture.replace("False => rewrite right;", replacement);
        let checked = Compiler::new().check(source.as_bytes()).unwrap();
        assert_eq!(
            Export::new("invalidSelection", 0)
                .variant_result_ir(&checked, cases, Target::Wasm32)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn a_scalar_match_can_inspect_a_selected_recursive_answer() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-selected-answer.sigmal"
        ))
        .unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, V::Child, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("selectedAnswer", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
        assert!(ir.contains("variant_scalar_arm"));
    }
}

#[test]
fn a_scalar_match_can_inspect_three_selected_recursive_answers() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-nested-selected-answer.sigmal"
        ))
        .unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("nestedSelectedAnswer", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
    }
}

#[test]
fn a_recursive_boolean_answer_can_be_used_as_a_later_test() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-bool-answer.sigmal"
        ))
        .unwrap();
    let input = &[("Leaf", &[FLAG][..]), ("Fork", &[V::Child, V::Child][..])];
    let output = &[("True", &[][..]), ("False", &[][..])];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("treeNand", 0)
            .variant_map_ir(&checked, input, output, target)
            .unwrap();
    }
    let swapped = &[("False", &[][..]), ("True", &[][..])];
    let ir = Export::new("treeNand", 0)
        .variant_map_ir(&checked, input, swapped, Target::Wasm32)
        .unwrap();
    assert!(ir.lines().any(|line| {
        line.contains("icmp eq i64 %variant_answer_bool_tag") && line.ends_with(", 1")
    }));
}

#[test]
fn a_recursive_boolean_test_cannot_read_an_untransformed_child() {
    let source = include_str!("../../book/src/examples/variant-bool-answer.sigmal").replace(
        "True => nand right;",
        "True => ^ right { Leaf bit => bit; Fork a b => Bool.False; };",
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let input = &[("Leaf", &[FLAG][..]), ("Fork", &[V::Child, V::Child][..])];
    let output = &[("True", &[][..]), ("False", &[][..])];
    assert_eq!(
        Export::new("rawBooleanChild", 0)
            .variant_map_ir(&checked, input, output, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_nested_answer_selection_cannot_inspect_a_raw_child() {
    let source = include_str!("../../book/src/examples/variant-nested-selected-answer.sigmal")
        .replace("False => rewrite c;", "False => c;");
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    assert_eq!(
        Export::new("rawChild", 0)
            .variant_result_ir(&checked, cases, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_result_match_can_inspect_three_selected_recursive_answers() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-nested-selected-result.sigmal"
        ))
        .unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("nestedSelectedResult", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
        assert_eq!(
            ir.lines()
                .filter(|line| line.contains("switch i64 %variant_match_tag"))
                .count(),
            1
        );
    }
}

#[test]
fn a_nested_selection_can_return_the_selected_answer() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-nested-selected-return.sigmal"
        ))
        .unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("nestedSelectedReturn", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
    }
}

#[test]
fn a_nested_result_match_cannot_inspect_a_raw_child() {
    let source = include_str!("../../book/src/examples/variant-nested-selected-result.sigmal")
        .replace("False => rewrite c;", "False => c;");
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    assert_eq!(
        Export::new("rawResultChild", 0)
            .variant_result_ir(&checked, cases, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn equal_nested_answer_arms_ignore_their_raw_test() {
    let source = include_str!("../../book/src/examples/variant-nested-selected-result.sigmal")
        .replace("False => rewrite c;", "False => ^ (^ c { Leaf value => Bool.True; Pick ignored more left middle right => Bool.False; }) { True => rewrite c; False => rewrite c; };");
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let cases = &[
        ("Leaf", &[WORD][..]),
        ("Pick", &[FLAG, FLAG, V::Child, V::Child, V::Child][..]),
    ];
    Export::new("equalNestedArms", 0)
        .variant_result_ir(&checked, cases, Target::Wasm32)
        .unwrap();
}

#[test]
fn repeated_selected_answer_matches_keep_one_scalar_consumer() {
    let mut sum = String::from("0");
    for _ in 0..9 {
        sum = format!(
            "wrapAdd ({sum}) (^ (^ flag {{ True => rewrite left; False => rewrite right; }}) {{ Leaf value => value; Pick next a b => 0; }})"
        );
    }
    let source = format!(
        "&{{ Bool; }} = .std.core; &{{ U32; wrapAdd; }} = .machine;\n\
         Tree = #@{{}} {{ Leaf(value : U32); Pick(flag : Bool)(left : Tree)(right : Tree); }};\n\
         rewrite = \\ (tree : Tree) -> Tree = ^ tree {{\n\
           Leaf value => Tree.Leaf value;\n\
           Pick flag left right => Tree.Leaf ({sum});\n\
         }};\nrewrite"
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("manySelectedAnswers", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Pick", &[FLAG, V::Child, V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(
        ir.len() < 150_000,
        "selected matches duplicated their consumer"
    );
}

#[test]
fn unrelated_family_choices_keep_their_scalar_lowering() {
    let mut sum = String::from("0");
    for _ in 0..10 {
        sum = format!(
            "wrapAdd ({sum}) (^ (^ flag {{ True => Opt.Some 1; False => Opt.None; }}) {{ Some value => value; None => 0; }})"
        );
    }
    let source = format!(
        "&{{ Bool; }} = .std.core; &{{ U32; wrapAdd; }} = .machine;\n\
         Opt = #@{{}} {{ None; Some(value : U32); }};\n\
         Tree = #@{{}} {{ Leaf(value : U32); Pick(flag : Bool)(left : Tree)(right : Tree); }};\n\
         rewrite = \\ (tree : Tree) -> Tree = ^ tree {{\n\
           Leaf value => Tree.Leaf value;\n\
           Pick flag left right => Tree.Leaf (wrapAdd ({sum}) (^ (rewrite left) {{ Leaf value => value; Pick next a b => 0; }}));\n\
         }};\nrewrite"
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("unrelatedChoices", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Pick", &[FLAG, V::Child, V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(
        ir.len() < 150_000,
        "unrelated family choices grew exponentially"
    );
}

#[test]
fn unrelated_family_choices_keep_their_branch_facts() {
    let source = br"&{ Bool; } = .std.core;
        &{ U32; wrapAdd; } = .machine;
        Opt = #@{} { None; Some(value : U32); };
        Tree = #@{} { Leaf(value : U32); Pick(flag : Bool)(left : Tree)(right : Tree); };
        rewrite = \ (tree : Tree) -> Tree = ^ tree {
            Leaf value => Tree.Leaf value;
            Pick flag left right => Tree.Leaf (wrapAdd
                (^ (^ flag { True => Opt.Some 1; False => Opt.None; }) {
                    Some value => ^ flag {
                        True => value;
                        False => ^ left { Leaf word => word; Pick next a b => 0; };
                    };
                    None => 0;
                })
                (^ (rewrite left) { Leaf value => value; Pick next a b => 0; }));
        };
        rewrite";
    let checked = Compiler::new().check(source).unwrap();
    Export::new("branchFacts", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Pick", &[FLAG, V::Child, V::Child])],
            Target::Wasm32,
        )
        .unwrap();
}

#[test]
fn equal_boolean_arms_do_not_evaluate_a_discarded_selected_answer() {
    let source = br"&{ Bool; } = .std.core;
        &{ U32; eqWord; } = .machine;
        Tree = #@{} { Leaf(value : U32); Pick(flag : Bool)(left : Tree)(right : Tree); };
        rewrite = \ (tree : Tree) -> Tree = ^ tree {
            Leaf value => Tree.Leaf value;
            Pick flag left right => Tree.Pick
                (^ (eqWord (^ (^ flag { True => rewrite left; False => rewrite right; }) {
                    Leaf value => ^ left { Leaf word => word; Pick next a b => 0; };
                    Pick next a b => 0;
                }) 0) { True => flag; False => flag; })
                (rewrite left) (rewrite right);
        };
        rewrite";
    let checked = Compiler::new().check(source).unwrap();
    Export::new("discardedTest", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Pick", &[FLAG, V::Child, V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    #[cfg(feature = "llvm-wasm")]
    assert!(
        Export::new("discardedTest", 0)
            .variant_result_object(
                &checked,
                &[("Leaf", &[WORD]), ("Pick", &[FLAG, V::Child, V::Child])],
                Target::Wasm32,
            )
            .unwrap()
            .starts_with(b"\0asm")
    );
}

#[test]
fn a_variant_result_matches_a_transformed_child_for_a_scalar_field() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-scalar-child.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("rewriteScalar", 0)
            .variant_result_ir(
                &checked,
                &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
                target,
            )
            .unwrap();
    }
}

#[test]
fn independent_scalar_matches_do_not_duplicate_the_enclosing_expression() {
    let mut sum = String::from("0");
    for _ in 0..10 {
        sum = format!(
            "wrapAdd ({sum}) (^ (rewrite child) {{ Leaf value => value; Wrap inner => 10; }})"
        );
    }
    let source = format!(
        "&{{ U32; wrapAdd; }} = .machine;\n\
         Tree = #@{{}} {{ Leaf(value : U32); Wrap(child : Tree); }};\n\
         rewrite = \\ (tree : Tree) -> Tree = ^ tree {{\n\
           Leaf value => Tree.Leaf value;\n\
           Wrap child => Tree.Leaf ({sum});\n\
         }};\nrewrite"
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("manyScalarMatches", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(
        ir.len() < 150_000,
        "scalar matches duplicated their consumer"
    );
}

#[test]
fn a_boolean_only_scalar_field_keeps_the_existing_linear_lowering() {
    let mut sum = String::from("0");
    for _ in 0..16 {
        sum = format!("wrapAdd ({sum}) (^ flag {{ True => 1; False => 0; }})");
    }
    let source = format!(
        "&{{ Bool; }} = .std.core; &{{ U32; wrapAdd; }} = .machine;\n\
         Tree = #@{{}} {{ Leaf(value : U32); Flags(flag : Bool)(child : Tree); }};\n\
         rewrite = \\ (tree : Tree) -> Tree = ^ tree {{\n\
           Leaf value => Tree.Leaf value;\n\
           Flags flag child => Tree.Leaf ({sum});\n\
         }};\nrewrite"
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("manyBooleanChoices", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Flags", &[FLAG, V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.len() < 100_000, "Boolean choices expanded exponentially");
}

#[test]
fn a_match_on_a_transformed_child_can_select_a_scalar_function() {
    let source = br"&{ U32; wrapAdd; } = .machine;
        Tree = #@{} { Leaf(value : U32); Wrap(child : Tree); };
        pick = \ (t : Tree) -> U32 -> U32 = ^ t {
            Leaf v => \ (x : U32) -> U32 = wrapAdd v x;
            Wrap inner => \ (x : U32) -> U32 = x;
        };
        rewrite = \ (tree : Tree) -> Tree = ^ tree {
            Leaf value => Tree.Leaf value;
            Wrap child => Tree.Leaf (pick (rewrite child) 1);
        };
        rewrite";
    let checked = Compiler::new().check(source).unwrap();
    let ir = Export::new("pickScalar", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.contains("variant_scalar_arm"));
    #[cfg(feature = "llvm-wasm")]
    assert!(
        Export::new("pickScalar", 0)
            .variant_result_object(
                &checked,
                &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
                Target::Wasm32,
            )
            .unwrap()
            .starts_with(b"\0asm")
    );
}

#[test]
fn a_boolean_test_uses_one_precomputed_child_match() {
    let mut value = String::from("(^ (rewrite child) { Leaf value => value; Wrap inner => 10; })");
    for _ in 0..8 {
        value = format!("step ({value})");
    }
    let source = format!(
        "&{{ U32; eqWord; wrapAdd; }} = .machine;\n\
         Tree = #@{{}} {{ Leaf(value : U32); Wrap(child : Tree); }};\n\
         step = \\ (x : U32) -> U32 = ^ eqWord x 0 {{\n\
           True => 1; False => wrapAdd x 1;\n\
         }};\n\
         rewrite = \\ (tree : Tree) -> Tree = ^ tree {{\n\
           Leaf value => Tree.Leaf value;\n\
           Wrap child => Tree.Leaf ({value});\n\
         }};\nrewrite"
    );
    let checked = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("nestedScalarChoice", 0)
        .variant_result_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(
        ir.len() < 150_000,
        "Boolean tests duplicated the child match"
    );
    #[cfg(feature = "llvm-wasm")]
    assert!(
        Export::new("nestedScalarChoice", 0)
            .variant_result_object(
                &checked,
                &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
                Target::Wasm32,
            )
            .unwrap()
            .starts_with(b"\0asm")
    );
}

#[test]
fn a_variant_result_matches_transformed_children() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-inspect-child.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        Export::new("rewriteTree", 0)
            .variant_result_ir(&checked, TREE_CASES, target)
            .unwrap();
    }
}

#[test]
fn a_matched_output_child_cannot_become_a_recursive_input() {
    let source = br"T = #@{} { Leaf; Wrap(child : T); };
        rewrite = \ (t : T) -> T = ^ t {
            Leaf => T.Leaf;
            Wrap child => ^ (rewrite child) {
                Leaf => T.Leaf;
                Wrap inner => rewrite inner;
            };
        };
        rewrite";
    let err = Compiler::new().check(source).unwrap_err();
    assert!(
        err.message
            .contains("recursive argument must select a child")
    );
}

#[test]
fn a_variant_result_selects_a_constructor_function() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-choice-head.sigmal"
        ))
        .unwrap();
    let cases: &[(&str, &[V])] = &[("Lit", &[FLAG, WORD]), ("A", &[WORD]), ("B", &[V::Child])];
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("chooseResult", 0)
            .variant_result_ir(&checked, cases, target)
            .unwrap();
        assert!(ir.contains("variant_yes"));
        assert!(ir.contains("variant_no"));
    }
}

#[test]
fn a_variant_result_projects_a_selected_constructor_function() {
    let source = br"&{ Bool; } = .std.core;
        U32 = .machine.U32;
        T = #@{} { Lit(flag : Bool)(value : U32); A(value : U32); B(value : U32); };
        choose = \ (flag : Bool) -> &{ make : U32 -> T; } = ^ flag {
            True => &{ make = T.A; };
            False => &{ make = T.B; };
        };
        map = \ (t : T) -> T = ^ t {
            Lit flag value => (choose flag).make value;
            A value => T.A value;
            B value => T.B value;
        };
        map";
    let checked = Compiler::new().check(source).unwrap();
    let cases: &[(&str, &[V])] = &[("Lit", &[FLAG, WORD]), ("A", &[WORD]), ("B", &[WORD])];
    let ir = Export::new("projectedResult", 0)
        .variant_result_ir(&checked, cases, Target::Wasm32)
        .unwrap();
    assert!(ir.contains("variant_yes"));
    assert!(ir.contains("variant_no"));
}

#[test]
fn a_variant_result_translates_recursive_answers_and_nested_constructors() {
    let checked = Compiler::new().check(MAP.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("mapExpr", 0)
            .variant_result_ir(&checked, EXPR_CASES, target)
            .unwrap();
        assert!(ir.contains("%variant_answer_end_ptr_"));
        assert!(ir.contains("%variant_out_tag_ptr"));
        assert!(ir.contains("store i64 1, ptr %variant_out_tag_ptr"));
        assert!(ir.contains("ret i32 3"));
    }
    let permuted = [EXPR_CASES[2], EXPR_CASES[1], EXPR_CASES[0]];
    let ir = Export::new("mapExpr", 0)
        .variant_result_ir(&checked, &permuted, Target::Wasm32)
        .unwrap();
    assert!(ir.contains("store i64 2, ptr %variant_out_tag_ptr"));

    let signed = br"I8 = .machine.I8;
        T = #@{} { Value(n : I8); };
        \ (x : T) -> T = ^ x { Value n => T.Value n; }";
    let signed = Compiler::new().check(signed).unwrap();
    let ir = Export::new("signed", 0)
        .variant_result_ir(
            &signed,
            &[("Value", &[V::Scalar(Scalar::I8)])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.contains("zext i8"));

    let raw_child = br"&{ Bool; } = .std.core;
        U32 = .machine.U32;
        Tree = #@{} { Lit(v : U32); Join(left : Tree)(right : Tree); };
        \ (e : Tree) -> Tree = ^ e {
            Lit v => Tree.Lit v;
            Join left right => left;
        }";
    let checked = Compiler::new().check(raw_child).unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_result_ir(
                &checked,
                &[("Lit", &[WORD]), ("Join", &[V::Child, V::Child])],
                Target::X86_64,
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_large_wasm_variant_result_has_unique_register_names() {
    let source = br"T = #@{} {
        Nine(a : T)(b : T)(c : T)(d : T)(e : T)(f : T)(g : T)(h : T)(i : T);
        End;
    };
    q = \ (x : T) -> T = T.Nine x x x x x x x x x;
    map = \ (t : T) -> T = ^ t {
        Nine a b c d e f g h i => q (q (q (map a)));
        End => T.End;
    };
    map";
    let checked = Compiler::new().check(source).unwrap();
    let cases: &[(&str, &[V])] = &[("Nine", &[V::Child; 9]), ("End", &[])];
    let ir = Export::new("wideMap", 0)
        .variant_result_ir(&checked, cases, Target::Wasm32)
        .unwrap();
    let mut names = std::collections::BTreeSet::new();
    for line in ir.lines() {
        if let Some((name, _)) = line.trim().split_once(" = ")
            && name.starts_with('%')
        {
            assert!(names.insert(name), "duplicate LLVM register {name}");
        }
    }
    assert!(names.len() > 643);
}

#[test]
fn a_nat_result_uses_the_same_constructor_stream() {
    let checked = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/variant-nat-bump.sigmal"
        ))
        .unwrap();
    let ir = Export::new("bump", 0)
        .variant_result_ir(
            &checked,
            &[("Zero", &[]), ("S", &[V::Child])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.contains("store i64 1, ptr %variant_out_tag_ptr"));
}

#[test]
fn a_checked_recursive_family_uses_prior_node_answers() {
    let checked = Compiler::new().check(EXPR.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("evalExpr", 0)
            .variant_ir(&checked, EXPR_CASES, target)
            .unwrap();
        assert!(ir.contains("i64 1, label %variant_arm1"));
        assert!(ir.contains("%variant_child_ok1_0 = icmp ult i64"));
        assert!(ir.contains("%variant_child_value1_1 = trunc i64"));
        assert!(ir.contains("%variant_room2 = icmp ult"));
    }
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &checked,
                &[
                    ("Lit", &[WORD]),
                    ("Sub", &[WORD, V::Child]),
                    ("Pick", &[FLAG, V::Child, WORD, V::Child])
                ],
                Target::X86_64,
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn an_arm_can_match_the_original_input_again() {
    let source = br"&{ U32; } = .machine;
        Choice = #@{} { Red; Green(value : U32); };
        \ (x : Choice) -> U32 = ^ x {
            Red => 0;
            Green v => ^ x { Red => 1; Green w => w; };
        }";
    let checked = Compiler::new().check(source).unwrap();
    Export::new("again", 0)
        .variant_ir(
            &checked,
            &[("Red", &[]), ("Green", &[WORD])],
            Target::X86_64,
        )
        .unwrap();
}

#[test]
fn recursive_arms_cannot_treat_the_original_root_as_each_child() {
    let source = r"U32 = .machine.U32;
        Tree = #@{} { Leaf(value : U32); Wrap(child : Tree); };
        f = \ (t : Tree) -> U32 = {
            go = \ (u : Tree) -> U32 = ^ u {
                Leaf v => ^ t { Leaf _ => 0; Wrap _ => v; };
                Wrap c => go c;
            };
            go t
        };";
    let compiler = Compiler::new();
    let closed = format!("{source} f (Tree.Wrap (Tree.Leaf 5))");
    assert_eq!(compiler.check(closed.as_bytes()).unwrap().as_u32(), Some(5));
    let open = format!("{source} f");
    let checked = compiler.check(open.as_bytes()).unwrap();
    let error = Export::new("bad", 0)
        .variant_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
            Target::X86_64,
        )
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("original input"));
}

#[test]
fn direct_recursion_can_match_its_current_node_again() {
    let source = r"&{ U32; wrapAdd; } = .machine;
        Tree = #@{} { Leaf(value : U32); Wrap(child : Tree); };
        f = \ (t : Tree) -> U32 = ^ t {
            Leaf v => v;
            Wrap c => wrapAdd (f c) (^ t { Leaf _ => 0; Wrap _ => 1; });
        };";
    let compiler = Compiler::new();
    let closed = format!("{source} f (Tree.Wrap (Tree.Leaf 5))");
    assert_eq!(compiler.check(closed.as_bytes()).unwrap().as_u32(), Some(6));
    let open = format!("{source} f");
    let checked = compiler.check(open.as_bytes()).unwrap();
    Export::new("direct", 0)
        .variant_ir(
            &checked,
            &[("Leaf", &[WORD]), ("Wrap", &[V::Child])],
            Target::X86_64,
        )
        .unwrap();
}

#[test]
fn checked_variant_arms_use_explicit_tags_and_scalar_fields() {
    let compiler = Compiler::new();
    let checked = compiler.check(SCORE.as_bytes()).unwrap();
    let saved = compiler
        .check(SCORE.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let mut with_interface = Compiler::new();
    with_interface.add_unit("score", SCORE.as_bytes()).unwrap();
    with_interface.add_interface("score", saved).unwrap();
    let checked_interface = with_interface.check(b".score").unwrap();
    Export::new("fromInterface", 0)
        .variant_ir(&checked_interface, CASES, Target::X86_64)
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("variantScore", 0)
            .variant_ir(&checked, CASES, target)
            .unwrap();
        assert!(ir.contains("i64 0, label %variant_arm0"));
        assert!(ir.contains("i64 1, label %variant_arm1"));
        assert!(ir.contains("i64 2, label %variant_arm2"));
        assert!(ir.contains("i64 3, label %variant_arm3"));
        assert!(ir.contains("%variant_field_ok1_0 = icmp ule i64 %variant_raw1_0, 255"));
        assert!(ir.contains("%variant_field_ok2_1 = icmp ule i64 %variant_raw2_1, 1"));
        assert!(ir.contains("store i32"));
        assert!(ir.contains("ret i32 1"));
        assert!(ir.contains("ret i32 2"));
    }
    let invalid_cases: &[&[(&str, &[V])]] = &[
        &[("Red", &[]), ("Green", &[BYTE]), ("Blue", &[WORD, FLAG])],
        &[
            ("Red", &[]),
            ("Red", &[]),
            ("Blue", &[WORD, FLAG]),
            ("Float", &[FLOAT]),
        ],
        &[
            ("Red", &[]),
            ("Green", &[BYTE]),
            ("Missing", &[WORD, FLAG]),
            ("Float", &[FLOAT]),
        ],
        &[
            ("Red", &[]),
            ("Green", &[WORD]),
            ("Blue", &[WORD, FLAG]),
            ("Float", &[FLOAT]),
        ],
    ];
    for &tags in invalid_cases {
        assert_eq!(
            Export::new("bad", 0)
                .variant_ir(&checked, tags, Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
    let too_many = [BYTE; 65];
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &checked,
                &[
                    ("Red", &[]),
                    ("Green", &too_many),
                    ("Blue", &[WORD, FLAG]),
                    ("Float", &[FLOAT]),
                ],
                Target::X86_64,
            )
            .unwrap_err()
            .message,
        "variant constructor has more than 64 fields"
    );
    let nested = br"&{ U32; } = .machine;
        Choice = #@{} { Red; Green(value : Choice); };
        \ (choice : Choice) -> U32 = ^ choice {
            Red => 0;
            Green value => 1;
        }";
    let checked = compiler.check(nested).unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &checked,
                &[("Red", &[]), ("Green", &[WORD])],
                Target::X86_64
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    Export::new("nested", 0)
        .variant_ir(
            &checked,
            &[("Red", &[]), ("Green", &[V::Child])],
            Target::X86_64,
        )
        .unwrap();
    let option = br"&{ Option; } = .std.core;
        &{ U8; U32; widen; } = .machine;
        \ (x : Option U8) -> U32 = ^ x {
            None => 256;
            Some value => widen value;
        }";
    let option = compiler.check(option).unwrap();
    let ir = Export::new("option", 0)
        .variant_ir(&option, &[("None", &[]), ("Some", &[BYTE])], Target::Wasm32)
        .unwrap();
    assert!(ir.contains("%variant_field_ok1_0 = icmp ule i64 %variant_raw1_0, 255"));
    let package = option.into_proof_package().unwrap();
    let replayed = compiler
        .replay(
            &package,
            br"&{ Option; } = .std.core;
               &{ U8; U32; } = .machine;
               Option U8 -> U32",
        )
        .unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &replayed,
                &[("None", &[]), ("Some", &[BYTE])],
                Target::X86_64,
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    let owned = br"&{ Contract; inspect; } = .std.ownership;
        U32 = .machine.U32;
        H = #@{} { Open(number : U32); };
        tag = \ (h : H) -> U32 = ^ h { Open n => n; };
        _ (Contract 0 (H -> U32) tag) = inspect H U32 tag;
        tag";
    let owned = compiler.check(owned).unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(&owned, &[("Open", &[WORD])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("bad", 0)
            .variant_result_ir(&owned, &[("Open", &[WORD])], Target::X86_64)
            .unwrap_err()
            .message,
        "variant result export needs explicit ownership grants for contract or package evidence"
    );
    let package = owned.into_proof_package().unwrap();
    let mut imported = Compiler::new();
    imported.add_portable_package("h", package).unwrap();
    let replayed = imported.check(b".h").unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(&replayed, &[("Open", &[WORD])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    imported.add_unit("wrapper", b".h").unwrap();
    let transitive = imported.check(b".wrapper").unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(&transitive, &[("Open", &[WORD])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}
