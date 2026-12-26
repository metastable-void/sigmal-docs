// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Scalar, Target, VariantField as V};

const BYTE: V = V::Scalar(Scalar::U8);
const WORD: V = V::Scalar(Scalar::U32);
const FLAG: V = V::Scalar(Scalar::Bool);
const FLOAT: V = V::Scalar(Scalar::Float32);

const SCORE: &str = include_str!("../../book/src/examples/variant-score.sigmal");
const EXPR: &str = include_str!("../../book/src/examples/variant-expr.sigmal");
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

#[test]
fn a_checked_recursive_family_uses_prior_node_answers() {
    let checked = Compiler::new().check(EXPR.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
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
    for target in [Target::X86_64, Target::Wasm32] {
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
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(
                &compiler.check(SCORE.as_bytes()).unwrap(),
                CASES,
                Target::WindowsX86_64
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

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
