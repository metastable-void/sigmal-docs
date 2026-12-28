// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{CAbiType as C, Compiler, ErrorKind, Export, Scalar, Target};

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
const CHECKED_BYTE_RECORD: &str =
    include_str!("../../book/src/examples/checked-byte-c-record.sigmal");
const CHECKED_BYTE_FIELDS: [(&str, Scalar); 2] = [("status", Scalar::U64), ("value", Scalar::U64)];
const WORD_PAIR: [(&str, Scalar); 2] = [("code", Scalar::U32), ("len", Scalar::U32)];
const WORD_SWAP: &str = include_str!("../../book/src/examples/c-word-pair-swap.sigmal");
const FLOAT_AFTER_WORDS: &str =
    include_str!("../../book/src/examples/c-one-float-after-words.sigmal");
const FLOAT_STACK: &str = include_str!("../../book/src/examples/c-one-float-stack.sigmal");

fn checked(source: &str) -> sigmal::Checked {
    Compiler::new()
        .check(source.as_bytes())
        .unwrap_or_else(|err| panic!("{err}: {source}"))
}

#[test]
fn one_32_bit_field_uses_its_scalar_c_abi_on_both_targets() {
    for (name, scalar, abi) in [
        ("U32", Scalar::U32, "i32"),
        ("I32", Scalar::I32, "i32"),
        ("Float32", Scalar::Float32, "float"),
    ] {
        let source = format!("T = .machine.{name}; R = &{{ value : T; }}; \\ (r : R) -> R = r");
        let fields = [("value", scalar)];
        let entry = Export::new("echo", 1)
            .with_c_abi(&[C::Record(&fields)], C::Record(&fields))
            .unwrap();
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = entry.llvm_ir_for(&checked(&source), target).unwrap();
            assert!(
                ir.contains(&format!("define {abi} @echo({abi} %flat0)")),
                "{ir}"
            );
        }
    }

    let float_field = [("value", Scalar::Float32)];
    let mut parameters = vec![C::Scalar(Scalar::U64); 6];
    parameters.push(C::Record(&float_field));
    let ir = Export::new("six_then_float", 7)
        .with_c_abi(&parameters, C::Scalar(Scalar::U32))
        .unwrap()
        .llvm_ir(&checked(FLOAT_AFTER_WORDS))
        .unwrap();
    assert!(ir.contains("i64 %flat5, float %flat6)"), "{ir}");
    assert!(!ir.contains("byval"), "{ir}");

    let mut parameters = vec![C::Scalar(Scalar::Float32); 8];
    parameters.push(C::Record(&float_field));
    parameters.push(C::Scalar(Scalar::U32));
    let ir = Export::new("eight_then_float", 10)
        .with_c_abi(&parameters, C::Scalar(Scalar::U32))
        .unwrap()
        .llvm_ir(&checked(FLOAT_STACK))
        .unwrap();
    assert!(
        ir.contains("ptr byval(%sigmal_arg8) align 8 %arg8, i32 %flat9)"),
        "{ir}"
    );
}

#[test]
fn two_32_bit_fields_share_one_sysv_word_and_use_wasm_indirection() {
    let export = Export::new("swap", 1)
        .with_c_abi(&[C::Record(&WORD_PAIR)], C::Record(&WORD_PAIR))
        .unwrap();
    let unit = checked(WORD_SWAP);
    let sysv = export.llvm_ir(&unit).unwrap();
    assert!(sysv.contains("define i64 @swap(i64 %arg0)"), "{sysv}");
    assert!(sysv.contains("%arg0_lo = trunc i64 %arg0 to i32"), "{sysv}");
    assert!(sysv.contains("%result_pair = or i64"), "{sysv}");
    let wasm = export.llvm_ir_for(&unit, Target::Wasm32).unwrap();
    assert!(wasm.contains("define void @swap(ptr sret(%sigmal_result) align 4 %out, ptr byval(%sigmal_arg0) align 4 %arg0)"), "{wasm}");
    assert!(wasm.contains("load i32, ptr %field0, align 4"), "{wasm}");
    assert!(
        wasm.contains("store i32 %result1, ptr %out_field1, align 4"),
        "{wasm}"
    );
    assert!(!wasm.contains("align 8"), "{wasm}");

    let signed = WORD_SWAP
        .replace("U32", "I32")
        .replace("wrapSub", "wrapSubI32");
    let signed_fields = [("code", Scalar::I32), ("len", Scalar::I32)];
    Export::new("swap_signed", 1)
        .with_c_abi(&[C::Record(&signed_fields)], C::Record(&signed_fields))
        .unwrap()
        .llvm_ir(&checked(&signed))
        .unwrap();

    let exhausted = checked(
        "&{ U32; U64; } = .machine; Pair = &{ code : U32; len : U32; }; \
         \\ (a : U64) (b : U64) (c : U64) (d : U64) (e : U64) (f : U64) \
         (p : Pair) (tail : U64) -> Pair = p",
    );
    let mut params = vec![C::Scalar(Scalar::U64); 6];
    params.push(C::Record(&WORD_PAIR));
    params.push(C::Scalar(Scalar::U64));
    let ir = Export::new("stack_pair", params.len())
        .with_c_abi(&params, C::Record(&WORD_PAIR))
        .unwrap()
        .llvm_ir(&exhausted)
        .unwrap();
    assert!(ir.contains("i64 %arg6, i64 %flat8)"), "{ir}");
    assert!(!ir.contains("byval"), "{ir}");

    for fields in [
        vec![("code", Scalar::U8)],
        vec![("code", Scalar::U32), ("len", Scalar::U64)],
        vec![("code", Scalar::U64), ("len", Scalar::U32)],
        vec![("code", Scalar::Float32), ("len", Scalar::Float32)],
        vec![("code", Scalar::U32), ("len", Scalar::Float32)],
        vec![
            ("code", Scalar::U32),
            ("len", Scalar::U32),
            ("other", Scalar::U32),
        ],
    ] {
        assert!(
            Export::new("bad", 1)
                .with_c_abi(&[C::Record(&fields)], C::Record(&WORD_PAIR))
                .is_err()
        );
    }
}

#[test]
fn record_exports_need_ownership_grants_when_contracts_or_packages_are_present() {
    let source = br"&{ Contract; inspect; } = .std.ownership;
        U64 = .machine.U64;
        H = &@{} { number : U64; };
        tag = \ (h : H) -> U64 = h.number;
        _ (Contract 0 (H -> U64) tag) = inspect H U64 tag;
        tag";
    let owned = Compiler::new().check(source).unwrap();
    let export = Export::new("tag", 1)
        .with_c_abi(
            &[C::Record(&[("number", Scalar::U64)])],
            C::Scalar(Scalar::U64),
        )
        .unwrap();
    let error = export.llvm_ir(&owned).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("ownership grants"));
    let mut imported = Compiler::new();
    imported
        .add_portable_package("h", owned.into_proof_package().unwrap())
        .unwrap();
    let replayed = imported.check(b".h").unwrap();
    let error = export.llvm_ir(&replayed).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Unsupported);
    assert!(error.message.contains("ownership grants"));

    let result = br"&{ Contract; inspect; } = .std.ownership;
        U64 = .machine.U64;
        H = &@{} { number : U64; };
        tag = \ (h : H) -> U64 = h.number;
        _ (Contract 0 (H -> U64) tag) = inspect H U64 tag;
        R = &{ number : U64; };
        \ (n : U64) -> R = &{ number = n; }";
    let result = Compiler::new().check(result).unwrap();
    let output = Export::new("out", 1)
        .with_c_abi(
            &[C::Scalar(Scalar::U64)],
            C::Record(&[("number", Scalar::U64)]),
        )
        .unwrap();
    assert!(
        output
            .llvm_ir(&result)
            .unwrap_err()
            .message
            .contains("ownership grants")
    );
    let scalar = Export::new("tag", 1)
        .with_c_abi(&[C::Scalar(Scalar::U64)], C::Scalar(Scalar::U64))
        .unwrap();
    let scalar_source = br"&{ Contract; inspect; } = .std.ownership;
        U64 = .machine.U64;
        H = &@{} { number : U64; };
        tag = \ (h : H) -> U64 = h.number;
        _ (Contract 0 (H -> U64) tag) = inspect H U64 tag;
        \ (n : U64) -> U64 = n";
    scalar
        .llvm_ir(&Compiler::new().check(scalar_source).unwrap())
        .unwrap();
}

#[test]
fn a_result_can_cross_the_c_boundary_as_an_explicit_record() {
    let unit = checked(CHECKED_BYTE_RECORD);
    let export = Export::new("checked_byte", 1)
        .with_c_abi(&[C::Scalar(Scalar::I64)], C::Record(&CHECKED_BYTE_FIELDS))
        .unwrap();
    let ir = export.llvm_ir(&unit).unwrap();
    assert!(
        ir.contains("define { i64, i64 } @checked_byte(i64 %flat0)"),
        "{ir}"
    );
    assert!(
        ir.contains("define internal i64 @SigmalRecordOutput0"),
        "{ir}"
    );
    assert!(
        ir.contains("define internal i64 @SigmalRecordOutput1"),
        "{ir}"
    );

    let mut compiler = Compiler::new();
    compiler
        .add_unit("codec", CHECKED_BYTE_RECORD.as_bytes())
        .unwrap();
    for (input, status, value) in [
        ("0", 0, 0),
        ("255", 0, 255),
        ("256", 2, 0),
        (".machine.fromBitsI64 0xffff_ffff_ffff_ffff", 1, 0),
        (".machine.fromBitsI64 0x8000_0000_0000_0000", 1, 0),
        (".machine.fromBitsI64 0x7fff_ffff_ffff_ffff", 2, 0),
    ] {
        for (field, expected) in [("status", status), ("value", value)] {
            let source = format!("(.codec ({input})).{field}");
            assert_eq!(
                compiler.check(source.as_bytes()).unwrap().as_u64(),
                Some(expected),
                "{source}"
            );
        }
    }

    let wrong_field = Export::new("checked_byte", 1)
        .with_c_abi(
            &[C::Scalar(Scalar::I64)],
            C::Record(&[("code", Scalar::U64), ("value", Scalar::U64)]),
        )
        .unwrap();
    assert_eq!(
        wrong_field.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let wrong_kind = Export::new("checked_byte", 1)
        .with_c_abi(
            &[C::Scalar(Scalar::I64)],
            C::Record(&[("status", Scalar::I64), ("value", Scalar::U64)]),
        )
        .unwrap();
    assert_eq!(
        wrong_kind.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let wrong_argument = Export::new("checked_byte", 1)
        .with_c_abi(&[C::Scalar(Scalar::U64)], C::Record(&CHECKED_BYTE_FIELDS))
        .unwrap();
    assert_eq!(
        wrong_argument.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    Export::new("checked_byte", 1)
        .with_c_abi(
            &[C::Scalar(Scalar::I64)],
            C::Record(&[("value", Scalar::U64), ("status", Scalar::U64)]),
        )
        .unwrap()
        .llvm_ir(&unit)
        .unwrap();

    let direct = checked(
        "&{ I64; U8; } = .machine; \
         \\ (x : I64) -> .std.core.Result U8 (.std.low.convert.RangeError) = \
         .std.low.convert.i64.u8 x",
    );
    assert_eq!(
        export.llvm_ir(&direct).unwrap_err().kind,
        ErrorKind::Unsupported
    );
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
            .with_c_abi(&[C::Scalar(Scalar::Unit)], C::Scalar(Scalar::U64))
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
fn wasm_c_records_use_direct_single_fields_and_indirect_larger_records() {
    let bump = Export::new("bump", 2)
        .with_c_abi(
            &[C::Record(&SAMPLE), C::Scalar(Scalar::Float64)],
            C::Record(&SAMPLE),
        )
        .unwrap();
    let ir = bump.llvm_ir_for(&checked(BUMP), Target::Wasm32).unwrap();
    assert!(
        ir.contains("define void @bump(ptr sret(%sigmal_result) align 8 %out, ptr byval(%sigmal_arg0) align 8 %arg0, double %flat2)"),
        "{ir}"
    );
    assert!(!ir.contains("insertvalue"), "{ir}");

    let one = Export::new("one", 1)
        .with_c_abi(&[C::Record(&BRANDED)], C::Record(&BRANDED))
        .unwrap();
    let ir = one
        .llvm_ir_for(
            &checked("\\ (r : &{ value : .machine.U64; }) -> &{ value : .machine.U64; } = r"),
            Target::Wasm32,
        )
        .unwrap();
    assert!(ir.contains("define i64 @one(i64 %flat0)"), "{ir}");

    let floating = [("value", Scalar::Float64)];
    let one_float = Export::new("one_float", 1)
        .with_c_abi(&[C::Record(&floating)], C::Record(&floating))
        .unwrap();
    let ir = one_float
        .llvm_ir_for(
            &checked(
                "\\ (r : &{ value : .machine.Float64; }) -> &{ value : .machine.Float64; } = r",
            ),
            Target::Wasm32,
        )
        .unwrap();
    assert!(
        ir.contains("define double @one_float(double %flat0)"),
        "{ir}"
    );

    let source = format!(
        "\\ {} (r : &{{ value : .machine.U64; }}) -> .machine.U64 = r.value",
        "(_ : .machine.U64)".repeat(6)
    );
    let parameters = [C::Scalar(Scalar::U64); 6]
        .into_iter()
        .chain([C::Record(&BRANDED)])
        .collect::<Vec<_>>();
    let exhausted = Export::new("last", 7)
        .with_c_abi(&parameters, C::Scalar(Scalar::U64))
        .unwrap();
    let source = checked(&source);
    let x86 = exhausted.llvm_ir(&source).unwrap();
    assert!(
        x86.contains("ptr byval(%sigmal_arg6) align 8 %arg6"),
        "{x86}"
    );
    let wasm = exhausted.llvm_ir_for(&source, Target::Wasm32).unwrap();
    assert!(wasm.contains("i64 %flat5, i64 %flat6)"), "{wasm}");

    let three = Export::new("capture", 7)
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
    let ir = three
        .llvm_ir_for(&checked(CAPTURE), Target::Wasm32)
        .unwrap();
    assert!(ir.contains("ptr sret(%sigmal_result) align 8 %out"), "{ir}");
    assert!(
        ir.contains("ptr byval(%sigmal_arg5) align 8 %arg5, double %flat7"),
        "{ir}"
    );
    assert_eq!(
        three
            .llvm_ir_for(&checked(CAPTURE), Target::WindowsX86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    #[cfg(feature = "llvm-wasm")]
    assert!(
        bump.object_for(&checked(BUMP), Target::Wasm32)
            .unwrap()
            .starts_with(b"\0asm")
    );
}

#[test]
fn narrow_scalar_slots_keep_their_c_extension_attributes() {
    for (scalar, ty, abi, extension) in [
        (Scalar::U8, ".machine.U8", "i8", "zeroext"),
        (Scalar::I8, ".machine.I8", "i8", "signext"),
        (Scalar::Bool, ".std.core.Bool", "i1", "zeroext"),
    ] {
        let source = format!("\\ (n : {ty}) (r : &{{ value : .machine.U64; }}) -> {ty} = n");
        let export = Export::new("echo", 2)
            .with_c_abi(&[C::Scalar(scalar), C::Record(&BRANDED)], C::Scalar(scalar))
            .unwrap();
        let ir = export.llvm_ir(&checked(&source)).unwrap();
        assert!(
            ir.contains(&format!(
                "define {extension} {abi} @echo({abi} {extension} %flat0, i64 %flat1)"
            )),
            "{ir}"
        );
        assert!(
            ir.contains(&format!(
                "define internal {extension} {abi} @SigmalRecordOutput0({abi} {extension} %arg0"
            )),
            "{ir}"
        );
        assert!(
            ir.contains(&format!(
                "call {extension} {abi} @SigmalRecordOutput0({abi} {extension} %flat0, i64 %flat1)"
            )),
            "{ir}"
        );
        assert!(ir.contains(&format!("ret {abi} %result0")), "{ir}");
    }
    let source =
        "\\ (n : .machine.Float32) (r : &{ value : .machine.U64; }) -> .machine.Float32 = n";
    let export = Export::new("echo", 2)
        .with_c_abi(
            &[C::Scalar(Scalar::Float32), C::Record(&BRANDED)],
            C::Scalar(Scalar::Float32),
        )
        .unwrap();
    let ir = export.llvm_ir(&checked(source)).unwrap();
    assert!(
        ir.contains("define float @echo(float %flat0, i64 %flat1)"),
        "{ir}"
    );
    assert!(
        ir.contains("call float @SigmalRecordOutput0(float %flat0, i64 %flat1)"),
        "{ir}"
    );
    let mismatch = Export::new("echo", 2)
        .with_c_abi(
            &[C::Scalar(Scalar::U8), C::Record(&BRANDED)],
            C::Scalar(Scalar::I8),
        )
        .unwrap();
    assert_eq!(
        mismatch
            .llvm_ir(&checked(
                "\\ (n : .machine.I8) (_ : &{ value : .machine.U64; }) -> .machine.I8 = n"
            ))
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn narrow_scalars_use_their_own_register_class_before_a_record() {
    for (scalar, ty, stack) in [
        (Scalar::Float32, "Float32", false),
        (Scalar::I8, "I8", true),
    ] {
        let source = format!(
            "\\ (_ : .machine.{ty}) (_ : .machine.{ty}) (_ : .machine.{ty}) \
             (_ : .machine.{ty}) (_ : .machine.{ty}) \
             (r : &{{ left : .machine.U64; right : .machine.U64; }}) -> .machine.U64 = r.left"
        );
        let parameters = [C::Scalar(scalar); 5]
            .into_iter()
            .chain([C::Record(&PAIR)])
            .collect::<Vec<_>>();
        let ir = Export::new("read", 6)
            .with_c_abi(&parameters, C::Scalar(Scalar::U64))
            .unwrap()
            .llvm_ir(&checked(&source))
            .unwrap();
        assert_eq!(
            ir.contains("ptr byval(%sigmal_arg5) align 8 %arg5"),
            stack,
            "{ir}"
        );
    }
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
        (
            "echo_signed",
            checked(r"\ (n : .machine.I8) (_ : &{ value : .machine.U64; }) -> .machine.I8 = n"),
            Export::new("echo_signed", 2)
                .with_c_abi(
                    &[C::Scalar(Scalar::I8), C::Record(&BRANDED)],
                    C::Scalar(Scalar::I8),
                )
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
        .arg(dir.join("echo_signed.o"))
        .arg("-o")
        .arg(&executable)
        .status()
        .unwrap();
    assert!(status.success());
    let status = Command::new(&executable).status().unwrap();
    assert!(status.success(), "C caller exited with {status}");
    fs::remove_dir_all(dir).unwrap();
}
