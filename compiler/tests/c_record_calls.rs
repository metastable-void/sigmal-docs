// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{CAbiType, Compiler, ErrorKind, Export, RecordExports, Scalar, Target};

const U64_PARAM: &[CAbiType<'_>] = &[CAbiType::Scalar(Scalar::U64)];

const PAIR: &[(&str, Scalar)] = &[("left", Scalar::U64), ("right", Scalar::Float64)];
const WORDS: &[(&str, Scalar)] = &[("left", Scalar::U64), ("right", Scalar::U64)];
const TRIPLE: &[(&str, Scalar)] = &[
    ("left", Scalar::U64),
    ("middle", Scalar::U64),
    ("right", Scalar::U64),
];
const PAIR_PARAM: &[CAbiType<'_>] = &[CAbiType::Record(PAIR)];
const ROLL_PARAMS: &[CAbiType<'_>] = &[
    CAbiType::Scalar(Scalar::U64),
    CAbiType::Scalar(Scalar::U64),
    CAbiType::Scalar(Scalar::U64),
    CAbiType::Scalar(Scalar::U64),
    CAbiType::Scalar(Scalar::U64),
    CAbiType::Record(WORDS),
    CAbiType::Scalar(Scalar::U64),
];
const PAIR_SOURCE: &str = include_str!("../../book/src/examples/c-record-call.sigmal");
const BRANCH_SOURCE: &str = include_str!("../../book/src/examples/c-record-call-branch.sigmal");
const TRIPLE_SOURCE: &str = include_str!("../../book/src/examples/c-record-call-wide.sigmal");
const ARG_SOURCE: &str = include_str!("../../book/src/examples/c-record-argument.sigmal");
const STACK_SOURCE: &str = include_str!("../../book/src/examples/c-record-argument-stack.sigmal");
const SRET_SOURCE: &str = include_str!("../../book/src/examples/c-record-argument-sret.sigmal");

fn checked(source: &str) -> sigmal::Checked {
    Compiler::new().check(source.as_bytes()).unwrap()
}

#[test]
fn a_record_reply_has_one_call_and_an_exact_checked_shape() {
    for (symbol, source, fields) in [
        ("makePair", PAIR_SOURCE, PAIR),
        ("makeTriple", TRIPLE_SOURCE, TRIPLE),
    ] {
        let export = if symbol == "makePair" {
            "runPair"
        } else {
            "runTriple"
        };
        let entry = Export::new(export, 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(symbol, U64_PARAM, fields)
            .unwrap();
        let ir = entry.llvm_ir(&checked(source)).unwrap();
        assert_eq!(ir.matches("call ").count(), 1, "{ir}");
        assert_eq!(ir.matches(&format!("@{symbol}(")).count(), 2, "{ir}");
        if fields.len() == 3 {
            assert!(ir.contains("ptr sret({ i64, i64, i64 }) align 8"));
            assert!(ir.contains("%record_slot0 = alloca { i64, i64, i64 }"));
        }
        let wrong = Export::new("run", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(symbol, U64_PARAM, &[("other", Scalar::U64)])
            .unwrap();
        assert_eq!(
            wrong.llvm_ir(&checked(source)).unwrap_err().kind,
            ErrorKind::Unsupported
        );
        if symbol == "makePair" {
            let wrong_type = Export::new("run", 1)
                .with_scalars(&[Scalar::U64], Scalar::U64)
                .unwrap()
                .with_record_call(
                    symbol,
                    U64_PARAM,
                    &[("left", Scalar::U64), ("right", Scalar::U64)],
                )
                .unwrap();
            assert_eq!(
                wrong_type.llvm_ir(&checked(source)).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
    }

    let record = checked(&format!("&{{ runPair = {{ {PAIR_SOURCE} }}; }}"));
    let entry = Export::new("runPair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("makePair", U64_PARAM, PAIR)
        .unwrap();
    assert_eq!(
        RecordExports::new(vec![entry])
            .unwrap()
            .llvm_ir_for(&record, Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn record_and_scalar_imports_cannot_claim_one_linked_symbol() {
    let record = Export::new("record", 0)
        .with_scalars(&[], Scalar::U64)
        .unwrap()
        .with_record_call("makePair", U64_PARAM, PAIR)
        .unwrap();
    let scalar = Export::new("scalar", 0)
        .with_scalars(&[], Scalar::U64)
        .unwrap()
        .with_call("makePair", &[Scalar::U64], Scalar::U64)
        .unwrap();
    assert_eq!(
        RecordExports::new(vec![record, scalar]).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn separate_logical_record_keys_can_share_one_c_declaration() {
    let other_fields = [("first", Scalar::U64), ("second", Scalar::Float64)];
    let other_params = [CAbiType::Record(&other_fields)];
    let first = Export::new("first", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", PAIR_PARAM, PAIR)
        .unwrap();
    let second = Export::new("second", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", &other_params, &other_fields)
        .unwrap();
    let other_source = ARG_SOURCE
        .replace("left", "first")
        .replace("right", "second");
    let record = checked(&format!(
        "&{{ first = {{ {ARG_SOURCE} }}; second = {{ {other_source} }}; }}"
    ));
    let ir = RecordExports::new(vec![first, second])
        .unwrap()
        .llvm_ir_for(&record, Target::X86_64)
        .unwrap();
    assert_eq!(
        ir.matches("declare hidden { i64, double } @swapPair")
            .count(),
        1,
        "{ir}"
    );

    let incompatible = Export::new("second", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", &other_params, WORDS)
        .unwrap();
    let first = Export::new("first", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", PAIR_PARAM, PAIR)
        .unwrap();
    assert_eq!(
        RecordExports::new(vec![first, incompatible])
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn record_replies_join_field_by_field() {
    let entry = Export::new("runPair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("makePair", U64_PARAM, PAIR)
        .unwrap();
    let ir = entry.llvm_ir(&checked(BRANCH_SOURCE)).unwrap();
    assert_eq!(
        ir.matches("call { i64, double } @makePair").count(),
        2,
        "{ir}"
    );
    assert_eq!(ir.matches("phi i64").count(), 2, "{ir}");
}

#[test]
fn record_arguments_use_registers_or_stack_without_stealing_a_later_register() {
    let direct = Export::new("runSwap", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", PAIR_PARAM, PAIR)
        .unwrap();
    let ir = direct.llvm_ir(&checked(ARG_SOURCE)).unwrap();
    assert!(
        ir.contains("declare hidden { i64, double } @swapPair(i64, double)"),
        "{ir}"
    );
    assert!(ir.contains("call { i64, double } @swapPair(i64 "), "{ir}");

    let stack = Export::new("runRoll", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("rollPair", ROLL_PARAMS, WORDS)
        .unwrap();
    let ir = stack.llvm_ir(&checked(STACK_SOURCE)).unwrap();
    assert!(ir.contains("ptr byval({ i64, i64 }) align 8, i64)"), "{ir}");
    assert!(ir.contains("%record_arg0_5 = alloca { i64, i64 }"), "{ir}");
    assert!(ir.contains("@rollPair(i64 "), "{ir}");

    let sret = Export::new("runTriplePair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("makeTripleFromPair", &ROLL_PARAMS[..6], TRIPLE)
        .unwrap();
    let ir = sret.llvm_ir(&checked(SRET_SOURCE)).unwrap();
    assert!(ir.contains("ptr sret({ i64, i64, i64 }) align 8"), "{ir}");
    assert!(ir.contains("ptr byval({ i64, i64 }) align 8)"), "{ir}");

    let wrong = Export::new("runSwap", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", &[CAbiType::Record(WORDS)], PAIR)
        .unwrap();
    assert_eq!(
        wrong.llvm_ir(&checked(ARG_SOURCE)).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert!(
        Export::new("run", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(
                "swapPair",
                &[CAbiType::Record(&[
                    ("left", Scalar::U64),
                    ("left", Scalar::U64)
                ])],
                PAIR
            )
            .is_err()
    );
    let base = || {
        Export::new("run", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
    };
    assert!(
        base()
            .with_record_call("swapPair", &[CAbiType::Scalar(Scalar::Unit)], PAIR)
            .is_err()
    );
    assert!(
        base()
            .with_record_call("swapPair", &[CAbiType::Record(WORDS); 33], PAIR)
            .is_err()
    );
}

#[cfg(all(feature = "llvm-x86", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn c_record_arguments_follow_the_system_v_calling_convention() {
    use std::{fs, process::Command};

    let dir =
        std::env::temp_dir().join(format!("sigmal-c-record-arguments-{}", std::process::id()));
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    fs::create_dir_all(&dir).unwrap();
    for (export, symbol, source, args, fields) in [
        ("runSwap", "swapPair", ARG_SOURCE, PAIR_PARAM, PAIR),
        ("runRoll", "rollPair", STACK_SOURCE, ROLL_PARAMS, WORDS),
        (
            "runTriplePair",
            "makeTripleFromPair",
            SRET_SOURCE,
            &ROLL_PARAMS[..6],
            TRIPLE,
        ),
    ] {
        let entry = Export::new(export, 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(symbol, args, fields)
            .unwrap();
        fs::write(
            dir.join(format!("{export}.o")),
            entry.object(&checked(source), Target::X86_64).unwrap(),
        )
        .unwrap();
    }
    let source = dir.join("caller.c");
    fs::write(
        &source,
        include_str!("../../book/src/examples/c-record-argument-caller.c"),
    )
    .unwrap();
    assert!(
        Command::new(&cc)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
            .arg(&source)
            .arg(dir.join("runSwap.o"))
            .arg(dir.join("runRoll.o"))
            .arg(dir.join("runTriplePair.o"))
            .arg("-o")
            .arg(dir.join("caller"))
            .status()
            .unwrap()
            .success()
    );
    assert!(Command::new(dir.join("caller")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}

#[cfg(all(feature = "llvm-x86", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn c_record_returns_are_called_once() {
    use sigmal::LinkInput;
    use std::{fs, process::Command};

    let dir = std::env::temp_dir().join(format!("sigmal-c-record-calls-{}", std::process::id()));
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    fs::create_dir_all(&dir).unwrap();
    for (export, symbol, source, fields) in [
        ("runPair", "makePair", PAIR_SOURCE, PAIR),
        ("runTriple", "makeTriple", TRIPLE_SOURCE, TRIPLE),
    ] {
        let entry = Export::new(export, 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(symbol, U64_PARAM, fields)
            .unwrap();
        fs::write(
            dir.join(format!("{export}.o")),
            entry
                .object(&checked(source), sigmal::Target::X86_64)
                .unwrap(),
        )
        .unwrap();
    }
    let source = dir.join("caller.c");
    fs::write(
        &source,
        include_str!("../../book/src/examples/c-record-call-caller.c"),
    )
    .unwrap();
    let status = Command::new(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&source)
        .arg(dir.join("runPair.o"))
        .arg(dir.join("runTriple.o"))
        .arg("-o")
        .arg(dir.join("caller"))
        .status()
        .unwrap();
    assert!(status.success());
    assert!(Command::new(dir.join("caller")).status().unwrap().success());

    let provider = dir.join("provider.o");
    assert!(
        Command::new(&cc)
            .args(["-std=c11", "-fPIC", "-DSIGMAL_PROVIDER_ONLY", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&provider)
            .status()
            .unwrap()
            .success()
    );
    let provider = fs::read(provider).unwrap();
    let entry = Export::new("runPair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("makePair", U64_PARAM, PAIR)
        .unwrap();
    assert!(unsafe { entry.link(&checked(PAIR_SOURCE), Target::X86_64, &[]) }.is_err());
    // The dependency object is produced by the trusted C compiler above.
    let image = unsafe {
        entry.link(
            &checked(PAIR_SOURCE),
            Target::X86_64,
            &[LinkInput {
                key: "provider.o",
                bytes: Some(&provider),
            }],
        )
    }
    .unwrap();
    let library = dir.join("libpair.so");
    fs::write(&library, image).unwrap();
    let linked_source = dir.join("linked.c");
    fs::write(
        &linked_source,
        "#include <stdint.h>\nextern uint64_t runPair(uint64_t);\nint main(void) { return runPair(20) != 42; }\n",
    )
    .unwrap();
    assert!(
        Command::new(&cc)
            .arg(&linked_source)
            .arg(&library)
            .arg("-o")
            .arg(dir.join("linked"))
            .status()
            .unwrap()
            .success()
    );
    assert!(Command::new(dir.join("linked")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}
