// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{CAbiType as C, Compiler, ErrorKind, Export, Scalar};

const SAMPLE: [(&str, Scalar); 2] = [("value", Scalar::Float64), ("count", Scalar::U64)];
const SNAPSHOT: [(&str, Scalar); 3] = [
    ("value", Scalar::Float64),
    ("count", Scalar::U64),
    ("scale", Scalar::Float64),
];
const PAIR: [(&str, Scalar); 2] = [("left", Scalar::U64), ("right", Scalar::U64)];
const BRANDED: [(&str, Scalar); 1] = [("value", Scalar::U64)];
const BRANDED_PAIR: [(&str, Scalar); 2] = [("right", Scalar::I64), ("left", Scalar::U64)];
const REVERSED: [(&str, Scalar); 2] = [("count", Scalar::U64), ("value", Scalar::Float64)];

const BUMP: &str = include_str!("../../book/src/examples/c-abi-bump.sigmal");
const CAPTURE: &str = include_str!("../../book/src/examples/c-abi-capture.sigmal");
const ROLLOVER: &str = include_str!("../../book/src/examples/c-abi-rollover.sigmal");
const BRANDED_SOURCE: &str = include_str!("../../book/src/examples/c-abi-nominal-result.sigmal");
const BRANDED_ARGUMENT: &str =
    include_str!("../../book/src/examples/c-abi-nominal-argument.sigmal");
const BRANDED_PAIR_ARGUMENT: &str =
    include_str!("../../book/src/examples/c-abi-nominal-pair-argument.sigmal");

fn checked(source: &str) -> sigmal::Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}: {source}"))
}

#[test]
fn full_width_records_get_exact_source_and_sysv_signatures() {
    let bump = Export::new("bump", 2)
        .with_c_abi(
            &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
            C::Record(&SAMPLE),
        )
        .unwrap();
    let ir = bump.llvm_ir(&checked(BUMP)).unwrap();
    assert!(ir.contains("define { double, i64 } @bump(double %flat0, i64 %flat1, double %flat2)"));
    assert!(ir.contains("define internal double @SigmalRecordOutput0"));

    let capture = Export::new("capture", 7)
        .with_c_abi(
            &[
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Record(&SAMPLE),
                C::Scalar(Scalar::Float64),
            ],
            C::Record(&SNAPSHOT),
        )
        .unwrap();
    let ir = capture.llvm_ir(&checked(CAPTURE)).unwrap();
    assert!(ir.contains("ptr sret(%sigmal_result) align 8 %out"));
    assert!(ir.contains("ptr byval(%sigmal_arg5) align 8 %arg5"));
    assert!(ir.contains("double %flat7)"));
    assert!(ir.contains("load double, ptr %field5, align 8"));

    let rollover = Export::new("rollover", 7)
        .with_c_abi(
            &[
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Scalar(Scalar::U64),
                C::Record(&PAIR),
                C::Scalar(Scalar::U64),
            ],
            C::Scalar(Scalar::U64),
        )
        .unwrap();
    let ir = rollover.llvm_ir(&checked(ROLLOVER)).unwrap();
    assert!(ir.contains("ptr byval(%sigmal_arg5) align 8 %arg5, i64 %flat7)"));

    let reversed = Export::new("reverse", 2)
        .with_c_abi(
            &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
            C::Record(&REVERSED),
        )
        .unwrap();
    assert!(
        reversed
            .llvm_ir(&checked(BUMP))
            .unwrap()
            .contains("define { i64, double } @reverse")
    );

    let collision = Export::new("SigmalRecordOutput0", 2)
        .with_c_abi(
            &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
            C::Record(&SAMPLE),
        )
        .unwrap()
        .llvm_ir(&checked(BUMP))
        .unwrap();
    assert!(collision.contains("define internal double @SigmalRecordOutput0_("));
    assert!(collision.contains("define { double, i64 } @SigmalRecordOutput0("));
    #[cfg(feature = "llvm-x86")]
    assert!(
        Export::new("SigmalRecordOutput0", 2)
            .with_c_abi(
                &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
                C::Record(&SAMPLE),
            )
            .unwrap()
            .object(&checked(BUMP))
            .is_ok()
    );

    for bad in [
        Export::new("bump", 2)
            .with_c_abi(
                &[
                    C::Record(&[("count", Scalar::U64), ("value", Scalar::U64)]),
                    C::Scalar(Scalar::Float64),
                ],
                C::Record(&SAMPLE),
            )
            .unwrap(),
        Export::new("bump", 2)
            .with_c_abi(
                &[
                    C::Record(&[("other", Scalar::Float64), ("count", Scalar::U64)]),
                    C::Scalar(Scalar::Float64),
                ],
                C::Record(&SAMPLE),
            )
            .unwrap(),
    ] {
        assert_eq!(
            bad.llvm_ir(&checked(BUMP)).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    let wrong_result = Export::new("bump", 2)
        .with_c_abi(
            &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
            C::Record(&[("value", Scalar::Float64), ("count", Scalar::I64)]),
        )
        .unwrap();
    assert_eq!(
        wrong_result.llvm_ir(&checked(BUMP)).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert!(
        Export::new("bad", 1)
            .with_c_abi(&[C::Record(&[("x", Scalar::U8)])], C::Scalar(Scalar::U64))
            .is_err()
    );
    assert!(
        Export::new("bad", 1)
            .with_c_abi(
                &[C::Record(&[("x", Scalar::U64), ("x", Scalar::U64)])],
                C::Scalar(Scalar::U64)
            )
            .is_err()
    );
}

#[test]
fn a_nominal_record_result_keeps_its_checked_payload_shape() {
    let unit = checked(BRANDED_SOURCE);
    let export = Export::new("branded", 1)
        .with_c_abi(&[C::Scalar(Scalar::U64)], C::Record(&BRANDED))
        .unwrap();
    let ir = export.llvm_ir(&unit).unwrap();
    assert!(ir.contains("define i64 @branded(i64 %flat0)"), "{ir}");

    let structural_alias = checked(
        r"&{ U64; } = .machine;
        Pair = &{ value : U64; };
        \ (x : U64) -> Pair = &{ value = x; }",
    );
    export.llvm_ir(&structural_alias).unwrap();

    let generic = checked(
        r"&{ U64; } = .machine;
        Box = \ (A : $ { 0 }) -> $ { 0 } = &@{} { value : A; };
        \ (x : U64) -> Box U64 = &{ value = x; }",
    );
    export.llvm_ir(&generic).unwrap();

    let wrong = Export::new("branded", 1)
        .with_c_abi(
            &[C::Scalar(Scalar::U64)],
            C::Record(&[("value", Scalar::I64)]),
        )
        .unwrap();
    assert_eq!(
        wrong.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let extra = checked(
        r"&{ U64; } = .machine;
        Box = &@{} { value : U64; marker : .std.core.Unit; };
        \ (x : U64) -> Box = &{ value = x; marker = .std.core.unit; }",
    );
    assert_eq!(
        export.llvm_ir(&extra).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_nominal_record_parameter_is_wrapped_after_its_payload_is_checked() {
    let unit = checked(BRANDED_ARGUMENT);
    let export = Export::new("read_branded", 1)
        .with_c_abi(&[C::Record(&BRANDED)], C::Scalar(Scalar::U64))
        .unwrap();
    let ir = export.llvm_ir(&unit).unwrap();
    assert!(ir.contains("define i64 @read_branded(i64 %flat0)"), "{ir}");
    assert!(ir.contains("ret i64"), "{ir}");

    let pair = Export::new("roundtrip_branded_pair", 1)
        .with_c_abi(&[C::Record(&BRANDED_PAIR)], C::Record(&BRANDED_PAIR))
        .unwrap();
    pair.llvm_ir(&checked(BRANDED_PAIR_ARGUMENT)).unwrap();

    let generic = checked(
        r"&{ U64; } = .machine;
        Box = \ (A : $ { 0 }) -> $ { 0 } = &@{} { value : A; };
        \ (x : Box U64) -> U64 = x.value",
    );
    export.llvm_ir(&generic).unwrap();

    let alias = checked(
        r"&{ U64; } = .machine;
        Box = &@{} { value : U64; };
        First = Box; Second = First;
        \ (x : Second) -> U64 = x.value",
    );
    export.llvm_ir(&alias).unwrap();

    let wrong = Export::new("read_branded", 1)
        .with_c_abi(
            &[C::Record(&[("value", Scalar::I64)])],
            C::Scalar(Scalar::U64),
        )
        .unwrap();
    assert_eq!(
        wrong.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let extra = checked(
        r"&{ U64; } = .machine;
        Box = &@{} { value : U64; marker : .std.core.Unit; };
        \ (x : Box) -> U64 = x.value",
    );
    assert_eq!(
        export.llvm_ir(&extra).unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let other_family = checked(
        r"&{ U64; } = .machine;
        Box = #@{} { Wrap (row : &{ value : U64; }); };
        \ (_ : Box) -> U64 = 0",
    );
    assert_eq!(
        export.llvm_ir(&other_family).unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let nested = checked(
        r"&{ U64; } = .machine;
        Box = &@{} { value : U64; };
        Outer = &{ inner : Box; };
        \ (x : Outer) -> U64 = x.inner.value",
    );
    let nested_export = Export::new("read_nested", 1)
        .with_c_abi(
            &[C::Record(&[("inner", Scalar::U64)])],
            C::Scalar(Scalar::U64),
        )
        .unwrap();
    assert_eq!(
        nested_export.llvm_ir(&nested).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[cfg(all(feature = "llvm-x86", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn a_c_caller_observes_registers_stack_and_record_results() {
    use std::{fs, process::Command};

    const ONE: [(&str, Scalar); 1] = [("value", Scalar::Float64)];
    const FLOAT_PAIR: [(&str, Scalar); 2] = [("left", Scalar::Float64), ("right", Scalar::Float64)];
    const SINGLE: &str = r"&{ Float64; } = .machine;
    \ (x : &{ value : Float64; }) -> &{ value : Float64; } = x";
    const WORDS: &str = r"&{ U64; } = .machine;
    \ (x : U64) (y : U64) -> &{ left : U64; right : U64; } =
        &{ right = x; left = y; }";
    const FLOATS: &str = r"&{ Float64; } = .machine;
    \ (x : Float64) (y : Float64) -> &{ left : Float64; right : Float64; } =
        &{ right = x; left = y; }";

    let entries = [
        (
            "bump",
            checked(BUMP),
            Export::new("bump", 2)
                .with_c_abi(
                    &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
                    C::Record(&SAMPLE),
                )
                .unwrap(),
        ),
        (
            "capture",
            checked(CAPTURE),
            Export::new("capture", 7)
                .with_c_abi(
                    &[C::Scalar(Scalar::U64); 5]
                        .into_iter()
                        .chain([C::Record(&SAMPLE), C::Scalar(Scalar::Float64)])
                        .collect::<Vec<_>>(),
                    C::Record(&SNAPSHOT),
                )
                .unwrap(),
        ),
        (
            "rollover",
            checked(ROLLOVER),
            Export::new("rollover", 7)
                .with_c_abi(
                    &[C::Scalar(Scalar::U64); 5]
                        .into_iter()
                        .chain([C::Record(&PAIR), C::Scalar(Scalar::U64)])
                        .collect::<Vec<_>>(),
                    C::Scalar(Scalar::U64),
                )
                .unwrap(),
        ),
        (
            "reverse",
            checked(BUMP),
            Export::new("reverse", 2)
                .with_c_abi(
                    &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
                    C::Record(&REVERSED),
                )
                .unwrap(),
        ),
        (
            "single",
            checked(SINGLE),
            Export::new("single", 1)
                .with_c_abi(&[C::Record(&ONE)], C::Record(&ONE))
                .unwrap(),
        ),
        (
            "words",
            checked(WORDS),
            Export::new("words", 2)
                .with_c_abi(
                    &[C::Scalar(Scalar::U64), C::Scalar(Scalar::U64)],
                    C::Record(&PAIR),
                )
                .unwrap(),
        ),
        (
            "floats",
            checked(FLOATS),
            Export::new("floats", 2)
                .with_c_abi(
                    &[C::Scalar(Scalar::Float64), C::Scalar(Scalar::Float64)],
                    C::Record(&FLOAT_PAIR),
                )
                .unwrap(),
        ),
        (
            "branded",
            checked(BRANDED_SOURCE),
            Export::new("branded", 1)
                .with_c_abi(&[C::Scalar(Scalar::U64)], C::Record(&BRANDED))
                .unwrap(),
        ),
        (
            "read_branded",
            checked(BRANDED_ARGUMENT),
            Export::new("read_branded", 1)
                .with_c_abi(&[C::Record(&BRANDED)], C::Scalar(Scalar::U64))
                .unwrap(),
        ),
        (
            "roundtrip_branded_pair",
            checked(BRANDED_PAIR_ARGUMENT),
            Export::new("roundtrip_branded_pair", 1)
                .with_c_abi(&[C::Record(&BRANDED_PAIR)], C::Record(&BRANDED_PAIR))
                .unwrap(),
        ),
    ];
    let dir = std::env::temp_dir().join(format!("sigmal-c-records-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    for (name, unit, export) in entries {
        fs::write(dir.join(format!("{name}.o")), export.object(&unit).unwrap()).unwrap();
    }
    let source = dir.join("caller.c");
    let executable = dir.join("caller");
    fs::write(
        &source,
        include_str!("../../book/src/examples/source-record-caller.c"),
    )
    .unwrap();
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let status = Command::new(compiler)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"])
        .arg(&source)
        .arg(dir.join("bump.o"))
        .arg(dir.join("capture.o"))
        .arg(dir.join("rollover.o"))
        .arg(dir.join("reverse.o"))
        .arg(dir.join("single.o"))
        .arg(dir.join("words.o"))
        .arg(dir.join("floats.o"))
        .arg(dir.join("branded.o"))
        .arg(dir.join("read_branded.o"))
        .arg(dir.join("roundtrip_branded_pair.o"))
        .arg("-o")
        .arg(&executable)
        .status()
        .unwrap();
    assert!(status.success());
    let status = Command::new(&executable).status().unwrap();
    assert!(status.success(), "C caller exited with {status}");
    fs::remove_dir_all(dir).unwrap();
}
