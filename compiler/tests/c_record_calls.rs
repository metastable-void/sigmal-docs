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
const WORD_CALL: &str = include_str!("../../book/src/examples/c-word-pair-call.sigmal");
const NOMINAL_ADAPTER: &str =
    include_str!("../../book/src/examples/c-record-call-nominal-adapter.sigmal");
const ONE_FLOAT_CALL: &str = include_str!("../../book/src/examples/c-one-float-call.sigmal");
const WORD_PAIR: &[(&str, Scalar)] = &[("code", Scalar::U32), ("len", Scalar::U32)];

fn checked(source: &str) -> sigmal::Checked {
    Compiler::new().check(source.as_bytes()).unwrap()
}

#[test]
fn a_single_float_field_uses_the_sse_class_for_c_calls() {
    let source = checked(ONE_FLOAT_CALL);
    let fields = [("value", Scalar::Float32)];
    let entry = Export::new("run", 1)
        .with_scalars(&[Scalar::Float32], Scalar::Float32)
        .unwrap()
        .with_record_call("bounce", &[CAbiType::Record(&fields)], &fields)
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = entry.llvm_ir_for(&source, target).unwrap();
        assert!(ir.contains("declare hidden float @bounce(float)"), "{ir}");
        assert!(ir.contains("call float @bounce(float "), "{ir}");
    }
}

#[test]
fn a_c_record_reply_can_be_wrapped_explicitly_as_a_nominal_value() {
    let entry = Export::new("runPair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("makePair", U64_PARAM, PAIR)
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = entry
            .llvm_ir_for(&checked(NOMINAL_ADAPTER), target)
            .unwrap();
        assert_eq!(ir.matches("@makePair(").count(), 2, "{ir}");
    }

    let implicit = NOMINAL_ADAPTER
        .replace(
            "makePair : U64 -> (Payload -> R) -> R",
            "makePair : U64 -> (Pair -> R) -> R",
        )
        .replace("row : Payload", "row : Pair")
        .replace("Pair.Wrap row", "row");
    assert_eq!(
        entry.llvm_ir(&checked(&implicit)).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn two_32_bit_record_fields_use_one_word_on_sysv_and_indirection_on_wasm() {
    let entry = Export::new("run", 1)
        .with_scalars(&[Scalar::U32], Scalar::U32)
        .unwrap()
        .with_record_call("echo", &[CAbiType::Record(WORD_PAIR)], WORD_PAIR)
        .unwrap();
    let unit = checked(WORD_CALL);
    let sysv = entry.llvm_ir(&unit).unwrap();
    assert!(sysv.contains("declare hidden i64 @echo(i64)"), "{sysv}");
    assert!(sysv.contains("call i64 @echo(i64 "), "{sysv}");
    assert!(sysv.contains("%record0_word_lo = trunc i64"), "{sysv}");
    let wasm = entry.llvm_ir_for(&unit, Target::Wasm32).unwrap();
    assert!(wasm.contains("declare hidden void @echo(ptr sret({ i32, i32 }) align 4, ptr byval({ i32, i32 }) align 4)"), "{wasm}");
    assert!(wasm.contains("store i32 "), "{wasm}");
    assert!(wasm.contains("align 4"), "{wasm}");
    assert!(
        Export::new("bad", 1)
            .with_scalars(&[Scalar::U32], Scalar::U32)
            .unwrap()
            .with_record_call(
                "echo",
                &[CAbiType::Record(&[("only", Scalar::U8)])],
                WORD_PAIR
            )
            .is_err()
    );
}

#[test]
fn record_calls_need_ownership_grants_with_contracts_or_packages() {
    const SOURCE: &str = r"&{ Contract; inspect; } = .std.ownership;
        U64 = .machine.U64;
        H = &{ number : U64; };
        tag = \ (h : H) -> U64 = h.number;
        _ (Contract 0 (H -> U64) tag) = inspect H U64 tag;
        Calls = \ (R : $ { 0 }) -> $ { 0 } = &{ make : U64 -> (H -> R) -> R; };
        \ (R : $ { 0 }) (done : U64 -> R) (io : Calls R) (x : U64) -> R =
            io.make x \ (h : H) -> R = done (tag h)";
    let bind = || {
        Export::new("run", 1)
            .with_scalars(&[Scalar::U64], Scalar::U64)
            .unwrap()
            .with_record_call(
                "make",
                &[CAbiType::Scalar(Scalar::U64)],
                &[("number", Scalar::U64)],
            )
            .unwrap()
    };
    let unit = checked(SOURCE);
    let error = bind().llvm_ir(&unit).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("ownership grants"));

    let record = checked(&format!("&{{ run = {{ {SOURCE} }}; }}"));
    let error = RecordExports::new(vec![bind()])
        .unwrap()
        .llvm_ir_for(&record, Target::Wasm32)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("ownership grants"));

    let mut imported = Compiler::new();
    imported
        .add_portable_package("h", unit.into_proof_package().unwrap())
        .unwrap();
    let replayed = imported.check(b".h").unwrap();
    assert!(
        bind()
            .llvm_ir(&replayed)
            .unwrap_err()
            .message
            .contains("ownership grants")
    );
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
    let ir = RecordExports::new(vec![entry])
        .unwrap()
        .llvm_ir_for(&record, Target::Wasm32)
        .unwrap();
    assert!(
        ir.contains("declare hidden void @makePair(ptr sret({ i64, double }) align 8, i64)"),
        "{ir}"
    );
}

#[test]
fn wasm_record_calls_share_the_export_abi_rules() {
    let pair = Export::new("runSwap", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", PAIR_PARAM, PAIR)
        .unwrap();
    let source = checked(ARG_SOURCE);
    let ir = pair.llvm_ir_for(&source, Target::Wasm32).unwrap();
    assert!(
        ir.contains("declare hidden void @swapPair(ptr sret({ i64, double }) align 8, ptr byval({ i64, double }) align 8)"),
        "{ir}"
    );
    assert!(
        ir.contains("%record_slot0 = alloca { i64, double }"),
        "{ir}"
    );
    assert!(
        ir.contains("%record_arg0_0 = alloca { i64, double }"),
        "{ir}"
    );
    assert!(ir.contains("call void @swapPair(ptr sret("), "{ir}");
    assert!(!ir.contains("extractvalue"), "{ir}");
    assert_eq!(
        pair.llvm_ir(&source).unwrap(),
        pair.llvm_ir_for(&source, Target::X86_64).unwrap()
    );
    assert_eq!(
        pair.llvm_ir_for(&source, Target::WindowsX86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    let stack = Export::new("runRoll", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("rollPair", ROLL_PARAMS, WORDS)
        .unwrap();
    let ir = stack
        .llvm_ir_for(&checked(STACK_SOURCE), Target::Wasm32)
        .unwrap();
    assert!(ir.contains("ptr byval({ i64, i64 }) align 8, i64)"), "{ir}");
    assert!(ir.contains("%record_arg0_5 = alloca { i64, i64 }"), "{ir}");

    let one = [("value", Scalar::Float64)];
    let source = checked(
        "&{ U64; Float64; toBits64; } = .machine; One = &{ value : Float64; }; Calls = \\ (R : $ { 0 }) -> $ { 0 } = &{ echo : One -> (One -> R) -> R; }; \\ (R : $ { 0 }) (done : U64 -> R) (io : Calls R) (x : Float64) -> R = io.echo &{ value = x; } \\ (r : One) -> R = done (toBits64 r.value)",
    );
    let entry = Export::new("runOne", 1)
        .with_scalars(&[Scalar::Float64], Scalar::U64)
        .unwrap()
        .with_record_call("echo", &[CAbiType::Record(&one)], &one)
        .unwrap();
    let ir = entry.llvm_ir_for(&source, Target::Wasm32).unwrap();
    assert!(ir.contains("declare hidden double @echo(double)"), "{ir}");
    assert!(ir.contains("call double @echo(double "), "{ir}");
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

    let ir = entry
        .llvm_ir_for(&checked(BRANCH_SOURCE), Target::Wasm32)
        .unwrap();
    assert_eq!(ir.matches("call void @makePair").count(), 2, "{ir}");
    assert_eq!(
        ir.matches(" = alloca { i64, double }, align 8").count(),
        1,
        "{ir}"
    );
    assert_eq!(
        ir.matches("ptr sret({ i64, double }) align 8 %record_slot0")
            .count(),
        2,
        "{ir}"
    );
    assert_eq!(ir.matches("phi i64").count(), 2, "{ir}");
}

#[test]
fn sequential_wasm_record_calls_reuse_slots_without_aliasing_arguments() {
    let source = checked(
        r#"&{ U64; Float64; } = .machine;
        Pair = &{ left : U64; right : Float64; };
        Calls = \ (R : $ { 0 }) -> $ { 0 } = &{
            swapPair : Pair -> Pair -> (Pair -> R) -> R;
        };
        \ (R : $ { 0 }) (done : U64 -> R) (io : Calls R) (x : U64) -> R =
            io.swapPair &{ left = x; right = 1.5; } &{ left = x; right = 2.5; }
                \ (first : Pair) -> R =
                    io.swapPair first first \ (second : Pair) -> R = done second.left"#,
    );
    let arguments = [CAbiType::Record(PAIR), CAbiType::Record(PAIR)];
    let entry = Export::new("runPair", 1)
        .with_scalars(&[Scalar::U64], Scalar::U64)
        .unwrap()
        .with_record_call("swapPair", &arguments, PAIR)
        .unwrap();
    let ir = entry.llvm_ir_for(&source, Target::Wasm32).unwrap();
    assert_eq!(ir.matches("call void @swapPair").count(), 2, "{ir}");
    assert_eq!(
        ir.matches(" = alloca { i64, double }, align 8").count(),
        3,
        "{ir}"
    );
    for slot in ["%record_slot0", "%record_arg0_0", "%record_arg0_1"] {
        assert_eq!(ir.matches(&format!("align 8 {slot}")).count(), 2, "{ir}");
    }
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
