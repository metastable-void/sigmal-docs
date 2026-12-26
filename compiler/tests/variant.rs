// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Scalar, Target};

const SCORE: &str = include_str!("../../book/src/examples/variant-score.sigmal");
const CASES: &[(&str, &[Scalar])] = &[
    ("Red", &[]),
    ("Green", &[Scalar::U8]),
    ("Blue", &[Scalar::U32, Scalar::Bool]),
];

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
        assert!(ir.contains("i32 0, label %arm0"));
        assert!(ir.contains("i32 1, label %arm1"));
        assert!(ir.contains("i32 2, label %arm2"));
        assert!(ir.contains("%field_ok1_0 = icmp ule i64 %field_raw1_0, 255"));
        assert!(ir.contains("%field_ok2_1 = icmp ule i64 %field_raw2_1, 1"));
        assert!(ir.contains("store i32"));
        assert!(ir.contains("ret i32 1"));
    }
    let invalid_cases: &[&[(&str, &[Scalar])]] = &[
        &[("Red", &[]), ("Blue", &[Scalar::U32, Scalar::Bool])],
        &[
            ("Red", &[]),
            ("Red", &[]),
            ("Blue", &[Scalar::U32, Scalar::Bool]),
        ],
        &[
            ("Red", &[]),
            ("Green", &[Scalar::U8]),
            ("Missing", &[Scalar::U32, Scalar::Bool]),
        ],
        &[
            ("Red", &[]),
            ("Green", &[Scalar::U32]),
            ("Blue", &[Scalar::U32, Scalar::Bool]),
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
                &[("Red", &[]), ("Green", &[Scalar::U32])],
                Target::X86_64
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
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
        .variant_ir(
            &option,
            &[("None", &[]), ("Some", &[Scalar::U8])],
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.contains("%field_ok1_0 = icmp ule i64 %field_raw1_0, 255"));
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
                &[("None", &[]), ("Some", &[Scalar::U8])],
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
            .variant_ir(&owned, &[("Open", &[Scalar::U32])], Target::X86_64)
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
            .variant_ir(&replayed, &[("Open", &[Scalar::U32])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    imported.add_unit("wrapper", b".h").unwrap();
    let transitive = imported.check(b".wrapper").unwrap();
    assert_eq!(
        Export::new("bad", 0)
            .variant_ir(&transitive, &[("Open", &[Scalar::U32])], Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}
