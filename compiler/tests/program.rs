// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Lookup, Target};
use std::fmt::Write;

#[test]
fn retained_session_keeps_state_and_reports_errors() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-retained-session.sigmal"
        ))
        .unwrap();
    let mut session = unit.session().unwrap();
    assert!(session.is_retained());
    assert_eq!(session.step(&[]).unwrap(), Ok(vec![1, 1, 0, 10]));
    assert_eq!(session.step(&[1, 7]).unwrap(), Ok(vec![1, 1, 0, 7]));
    assert_eq!(session.step(&[1, 255]).unwrap(), Err(vec![255]));
    assert_eq!(session.step(&[0]).unwrap(), Ok(vec![0, 7]));

    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "free",
            include_bytes!("../../book/src/examples/free.sigmal"),
        )
        .unwrap();
    let free = compiler
        .check(include_bytes!(
            "../../book/src/examples/program-free-retained.sigmal"
        ))
        .unwrap();
    let mut free_session = free.session().unwrap();
    assert_eq!(free_session.step(&[]).unwrap(), Ok(vec![1, 10]));
    assert_eq!(free_session.step(&[7]).unwrap(), Ok(vec![1, 7]));
    assert_eq!(free_session.step(&[9]).unwrap(), Ok(vec![0, 7, 9]));

    let replay = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-stateful-session.sigmal"
        ))
        .unwrap();
    assert!(!replay.session().unwrap().is_retained());

    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "handles",
            include_bytes!("../../book/src/examples/handles.sigmal"),
        )
        .unwrap();
    let contracted = format!(
        "_ = .handles; {}",
        include_str!("../../book/src/examples/program-retained-session.sigmal")
    );
    let checked = compiler.check(contracted.as_bytes()).unwrap();
    assert_eq!(
        checked.session().err().unwrap().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn retained_program_checks_both_entry_paths() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-retained.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("retain", 0)
            .retained_program_ir(&unit, target)
            .unwrap();
        assert!(ir.contains("i32 %resume_mode, ptr %input"));
        assert!(ir.contains("retained_unpack:"));
        assert!(ir.contains("%committed_heap_slot"));
        assert!(ir.contains("@sigmal.program.compact(ptr %scratch"));
    }
    assert_eq!(
        Export::new("retain", 1)
            .retained_program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let nonrecord = Compiler::new().check(b".std.core.unit").unwrap();
    assert_eq!(
        Export::new("retain", 0)
            .retained_program_ir(&nonrecord, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let dependent = Compiler::new()
        .check(
            br#"
&{ List; Result; Bool; Nat; } = .std.core;
&{ U8; } = .machine;
L = List U8;
R = Result L L;
T = \ (b : Bool) -> $ { 0 } = ^ b { True => R; False => Nat; };
F = &{ state : Bool; output : T state; };
step = \ (s : Bool) (x : L) -> F = ^ s {
    False => &{ state = Bool.True; output = Result.Ok L L x; };
    True => &{ state = Bool.False; output = 1099511627776; };
};
&{ start = Bool.False; step = step; }
"#,
        )
        .unwrap();
    assert_eq!(
        Export::new("retain", 0)
            .retained_program_ir(&dependent, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let closure = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-retained-closure.sigmal"
        ))
        .unwrap();
    let ir = Export::new("retainClosure", 0)
        .retained_program_ir(&closure, Target::X86_64)
        .unwrap();
    assert!(!ir.contains("@sigmal.program.compact(ptr %scratch"));
}

#[test]
fn nat_program_accepts_recursive_parity_outside_the_arithmetic_planner() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-parity.sigmal"
        ))
        .unwrap();
    assert_eq!(
        Export::new("parity", 1)
            .nat_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("parity", 1)
            .nat_program_ir(&unit, target)
            .unwrap();
        assert!(ir.contains("@sigmal.program.nat.bytes"));
        assert!(ir.contains("nat_output_check:"));
    }
}

#[test]
fn int_program_uses_the_checked_integer_family() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-int-negate.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("negateInt", 1)
            .int_program_ir(&unit, target)
            .unwrap();
        assert!(ir.contains("%int_input_tag = load i8"));
        assert!(ir.contains("%int_sign = zext i1"));
    }
    assert_eq!(
        Export::new("negateInt", 2)
            .int_program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let lookalike = Compiler::new()
        .check(br"Nat = .std.core.Nat; Fake = #@{} { Nonnegative(n : Nat); NegativeStep(n : Nat); }; \ (x : Fake) -> Fake = x")
        .unwrap();
    assert_eq!(
        Export::new("fake", 1)
            .int_program_ir(&lookalike, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "integers",
            include_bytes!("../../book/src/examples/signed-arithmetic.sigmal"),
        )
        .unwrap();
    let binary = compiler
        .check(include_bytes!(
            "../../book/src/examples/program-int-sub.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("subtract", 2)
            .int_program_ir(&binary, target)
            .unwrap();
        let size = if target == Target::Wasm32 {
            "i32"
        } else {
            "i64"
        };
        assert!(ir.contains(&format!(
            "define i32 @subtract(ptr %input, {size} %input_len, ptr %second, {size} %second_len, ptr %output"
        )));
        assert!(ir.contains("%int_second_tag = load i8"));
        assert!(ir.contains("%int_second = call i64 @sigmal.program.cons"));
    }
    assert_eq!(
        Export::new("subtract", 3)
            .int_program_ir(&binary, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("subtract", 1)
            .int_program_ir(&binary, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let wrong_second = Compiler::new()
        .check(br"&{ Int; Nat; } = .std.core.prelude; \ (x : Int) (n : Nat) -> Int = x")
        .unwrap();
    assert_eq!(
        Export::new("wrong", 2)
            .int_program_ir(&wrong_second, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn nat_program_accepts_two_independent_runtime_naturals() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-pair.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("weighted", 2)
            .nat_program_ir(&unit, target)
            .unwrap();
        let size = if target == Target::Wasm32 {
            "i32"
        } else {
            "i64"
        };
        assert!(ir.contains(&format!(
            "define i32 @weighted(ptr %input, {size} %input_len, ptr %second, {size} %second_len, ptr %output"
        )));
        assert!(ir.contains("%nat_second = call i64 @sigmal.program.nat.bytes"));
    }
    assert_eq!(
        Export::new("weighted", 1)
            .nat_program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("weighted", 3)
            .nat_program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn nat_program_packs_an_open_successor_chain() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-add-2048.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("add2048", 1)
            .nat_program_ir(&unit, target)
            .unwrap();
        assert!(ir.len() < 100_000, "{} bytes of IR", ir.len());
        assert!(ir.contains("@sigmal.program.nat.add"));
        assert!(ir.contains("i64 8, i64 2048, i64 0"));
    }
}

#[cfg(feature = "llvm-x86")]
#[test]
fn built_in_linux_startup_rejects_program_word_arguments() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-word-argument.sigmal"
        ))
        .unwrap();
    assert_eq!(
        sigmal::LinkOptions::default()
            .link_pure_program(&Export::new("run", 1), &unit)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn pure_program_accepts_a_trailing_word_argument() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-word-argument.sigmal"
        ))
        .unwrap();
    assert_eq!(
        unit.eval_program(b"\x01").unwrap_err().kind,
        ErrorKind::Unsupported
    );
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("addKey", 1).program_ir(&unit, target).unwrap();
        let size = if target == Target::Wasm32 {
            "i32"
        } else {
            "i64"
        };
        assert!(ir.contains(&format!(
            "define i32 @addKey(ptr %input, {size} %input_len, i32 %arg0, ptr %output"
        )));
        assert!(ir.contains("%arg0_env = call i64 @sigmal.program.bind"));
    }
    assert_eq!(
        Export::new("addKey", 0)
            .program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("addKey", 2)
            .program_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        Export::new("addKey", 58)
            .validate_program()
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let wrong = Compiler::new()
        .check(b"&{ List; } = .std.core; &{ U8; } = .machine; \\ (xs : List U8) (_ : U8) -> List U8 = xs")
        .unwrap();
    assert_eq!(
        Export::new("wrong", 1)
            .program_ir(&wrong, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn pure_program_keeps_two_word_order_and_width() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-two-words.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("order", 2).program_ir(&unit, target).unwrap();
        assert!(ir.contains("i32 %arg0, i32 %arg1, ptr %output"));
        assert!(ir.contains("%arg1_env = call i64 @sigmal.program.bind"));
    }
}

#[test]
fn reference_evaluator_applies_caller_words_in_order() {
    let one = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-word-argument.sigmal"
        ))
        .unwrap();
    assert_eq!(
        one.eval_program_with_words(&[1, 2, 255], &[1])
            .unwrap()
            .unwrap(),
        [2, 3, 0]
    );
    assert_eq!(
        one.eval_program_with_words(&[], &[42]).unwrap().unwrap(),
        []
    );
    assert_eq!(
        one.eval_program_with_words(&[1], &[1, 2]).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let two = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-two-words.sigmal"
        ))
        .unwrap();
    assert_eq!(
        two.eval_program_with_words(&[0x78], &[0x12345678, 0x02345678])
            .unwrap()
            .unwrap(),
        [16, 0x78]
    );
    assert_eq!(
        two.eval_program_with_words(&[0x78], &[0x02345678, 0x12345678])
            .unwrap()
            .unwrap(),
        [240, 0x78]
    );
    let branched = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/list-byte-keyed.sigmal"
        ))
        .unwrap();
    let mut expected = vec![b'a'; 20];
    expected.push(20);
    assert_eq!(
        branched
            .eval_program_with_words(&[b'a'; 20], &[98, 0])
            .unwrap()
            .unwrap(),
        expected
    );
}

#[test]
fn long_literal_byte_list_checks_and_lowers_compactly() {
    let mut source = String::from(
        "&{ List; bytes; } = .std.core; &{ U8; } = .machine; \\ (xs : List U8) -> List U8 = ^ xs { Nil => bytes.toList b\"",
    );
    let expected: Vec<u8> = (0..4).flat_map(|_| 0..=255u8).collect();
    for byte in &expected {
        write!(source, "\\x{byte:02x}").unwrap();
    }
    source.push_str("\"; Cons _ _ => xs; }");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(unit.eval_program(b"").unwrap().unwrap(), expected);
    assert_eq!(unit.eval_program(b"\0\xff").unwrap().unwrap(), b"\0\xff");
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("longLiteral", target).unwrap();
        assert!(ir.len() < 100_000);
        assert!(ir.contains("@sigmal.program.words"));
        assert!(ir.contains("_scratch_overlap"));
    }
}

#[test]
fn checked_reverse_uses_structural_program_lowering() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-reverse.sigmal"
        ))
        .unwrap();
    let error = Export::new("reverseBytes", 0)
        .list_ir(&unit, Target::X86_64)
        .unwrap_err();
    assert!(error.message.contains("byte-list state must have type U32"));
    let ir = Export::new("reverseBytes", 0)
        .program_ir(&unit, Target::X86_64)
        .unwrap();
    assert!(ir.contains("define i32 @reverseBytes("));
    assert!(ir.contains("@sigmal.program.cons"));
    assert!(!ir.contains("@sigmal_program_cons"));
    assert!(
        Export::new("sigmal_program_cons", 0)
            .program_ir(&unit, Target::X86_64)
            .is_ok()
    );
}

#[test]
fn standard_result_lists_have_a_distinct_runtime_status() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-result.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.program_ir("checkedFilter", target).unwrap();
        assert!(ir.contains("%output_status = select i1 %result_err, i32 4, i32 0"));
        assert!(ir.contains("ret i32 %output_status"));
    }
    let always_error = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-result-error.sigmal"
        ))
        .unwrap();
    always_error
        .program_ir("errorTwice", Target::Wasm32)
        .unwrap();
    for source in [
        br#"&{ List; Result; } = .std.core;
&{ U8; U32; } = .machine;
L = List U8;
\ (xs : L) -> Result L U32 = Result.Ok L U32 xs"#
            .as_slice(),
        br#"&{ List; Result; } = .std.core;
&{ U8; U32; } = .machine;
L = List U8;
\ (_ : L) -> Result U32 L = Result.Err U32 L (List.Nil U8)"#
            .as_slice(),
        br#"&{ List; } = .std.core;
&{ U8; } = .machine;
L = List U8;
Result = \ (A : $ { 0 }) (E : $ { 0 }) -> $ { 0 } =
    #@{} { Err(error : E); Ok(value : A); };
\ (xs : L) -> Result L L = Result.Ok L L xs"#
            .as_slice(),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        assert_eq!(
            unit.eval_program(&[]).unwrap_err().kind,
            ErrorKind::Unsupported
        );
        assert_eq!(
            unit.program_ir("wrongResult", Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn byte_string_choice_lowers_after_runtime_selection() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-choice.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"".as_slice()),
        (b"\0".as_slice(), b"zero\n".as_slice()),
        (b"\x01".as_slice(), b"other\n".as_slice()),
        (b"\xff".as_slice(), b"other\n".as_slice()),
    ] {
        assert_eq!(unit.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("byteLabel", target).unwrap().len() < 100_000);
    }

    let source = include_str!("../../book/src/examples/program-byte-string-choice.sigmal").replace(
        "False => b\"other\\n\";",
        "False => ^ eqWord (widen b) 1 { True => b\"\\x00\\xff\"; False => b\"\"; };",
    );
    let nested = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(nested.eval_program(b"\x01").unwrap().unwrap(), b"\x00\xff");
    assert_eq!(nested.eval_program(b"\x02").unwrap().unwrap(), b"");
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(nested.program_ir("byteLabel", target).unwrap().len() < 100_000);
    }

    let tree = include_str!("../../book/src/examples/program-byte-string-choice.sigmal")
        .replace(
            "True => b\"zero\\n\";",
            "True => ^ eqWord (widen b) 1 { True => b\"one\"; False => b\"zero\\n\"; };",
        )
        .replace(
            "False => b\"other\\n\";",
            "False => ^ eqWord (widen b) 2 { True => b\"two\"; False => b\"other\\n\"; };",
        );
    let tree = Compiler::new().check(tree.as_bytes()).unwrap();
    assert_eq!(tree.eval_program(b"\x02").unwrap().unwrap(), b"two");
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(tree.program_ir("byteLabel", target).unwrap().len() < 100_000);
    }

    let shared = include_str!("../../book/src/examples/program-byte-string-choice.sigmal")
        .replace(
            "\\ (xs : List U8) -> List U8 =",
            "dup = \\ (s : ByteString) -> List U8 = ^ s { Wrap _ => bytes.toList s; }; \\ (xs : List U8) -> List U8 =",
        )
        .replace("Cons b _ => bytes.toList (label b);", "Cons b _ => dup (label b);");
    let shared = Compiler::new().check(shared.as_bytes()).unwrap();
    assert_eq!(shared.eval_program(b"\0").unwrap().unwrap(), b"zero\n");
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(shared.program_ir("byteLabel", target).unwrap().len() < 100_000);
    }
}

#[test]
fn byte_string_value_lowers_through_an_option() {
    let source = include_str!("../../book/src/examples/program-byte-string-value.sigmal");
    for (literal, expected) in [
        ("b\"\\x00\\xffdata\\n\"", b"\x00\xffdata\n".as_slice()),
        ("b\"\"", b"".as_slice()),
        ("b\"\\x00\"", b"\x00".as_slice()),
        ("b\"\\xff\"", b"\xff".as_slice()),
    ] {
        let source = source.replace("b\"\\x00\\xffdata\\n\"", literal);
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert_eq!(unit.eval_program(b"").unwrap().unwrap(), b"");
        assert_eq!(unit.eval_program(b"A").unwrap().unwrap(), expected);
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = unit.program_ir("byteLabel", target).unwrap();
            assert!(ir.contains("@sigmal.program.bytes"));
            if literal != "b\"\"" {
                for range in ["scratch", "output", "length"] {
                    assert!(ir.contains(&format!("_{range}_overlap = and i1")));
                    assert!(ir.contains(&format!("_{range}_nonempty = icmp ne i64")));
                }
                if target == Target::Wasm32 {
                    assert!(ir.contains("%wasm_scratch_fits = icmp ule i64"));
                }
            }
            assert!(ir.len() < 100_000);
        }
    }
}

#[test]
fn raw_literal_ir_respects_the_checking_allowance() {
    let source = include_str!("../../book/src/examples/program-byte-string-value.sigmal")
        .replace("b\"\\x00\\xffdata\\n\"", "(.asset)");
    let mut small = Compiler::new();
    small.add_raw_unit("asset", vec![42; 16 * 1024]).unwrap();
    let checked = small.check(source.as_bytes()).unwrap();
    assert!(
        checked
            .program_ir("smallRaw", Target::X86_64)
            .unwrap()
            .contains("[16384 x i8]")
    );

    let mut large = Compiler::new();
    large.add_raw_unit("asset", vec![42; 256 * 1024]).unwrap();
    let checked = large.check(source.as_bytes()).unwrap();
    assert_eq!(
        checked
            .program_ir("largeRaw", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Limit
    );
}

#[test]
fn byte_string_runtime_position_keeps_its_checked_bounds() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-bound.sigmal"
        ))
        .unwrap();
    assert_eq!(unit.eval_program(b"A").unwrap().unwrap(), [255, 254, 253]);
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("traceBounds", target).is_ok());
    }
}

#[test]
fn byte_string_match_lowers_after_constructor_selection() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-match.sigmal"
        ))
        .unwrap();
    assert_eq!(unit.eval_program(b"").unwrap().unwrap(), b"empty\n");
    assert_eq!(unit.eval_program(b"\x01").unwrap().unwrap(), b"data\n");
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("byteDescription", target).unwrap().len() < 100_000);
    }

    let enum_unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-enum.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"".as_slice()),
        (b"\x00".as_slice(), b"\x00zero\n".as_slice()),
        (b"\x01".as_slice(), b"\x01one\n".as_slice()),
        (b"\x02".as_slice(), b"\x02many\n".as_slice()),
        (b"\xff".as_slice(), b"\xffother\n".as_slice()),
    ] {
        assert_eq!(enum_unit.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(enum_unit.program_ir("byteEnum", target).unwrap().len() < 100_000);
    }

    let nested = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-nested-match.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"empty\n".as_slice()),
        (b"\x01".as_slice(), b"one\n".as_slice()),
        (b"\x01\x02".as_slice(), b"many\n".as_slice()),
    ] {
        assert_eq!(nested.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(nested.program_ir("byteNested", target).unwrap().len() < 100_000);
    }
}

#[test]
fn byte_string_literal_in_selected_record_field_lowers() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-record-choice.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"".as_slice()),
        (b"\0".as_slice(), b"A".as_slice()),
        (b"\x01".as_slice(), b"B".as_slice()),
    ] {
        assert_eq!(unit.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("recordLabel", target).unwrap().len() < 100_000);
    }

    let nominal = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-nominal-record.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"".as_slice()),
        (b"\0".as_slice(), b"\x01A".as_slice()),
        (b"\x01".as_slice(), b"\x02B".as_slice()),
    ] {
        assert_eq!(nominal.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(nominal.program_ir("nominalLabel", target).unwrap().len() < 100_000);
    }

    let matched = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-byte-string-record-match.sigmal"
        ))
        .unwrap();
    for (input, output) in [
        (b"".as_slice(), b"\x01A".as_slice()),
        (b"\0".as_slice(), b"\x02B".as_slice()),
    ] {
        assert_eq!(matched.eval_program(input).unwrap().unwrap(), output);
    }
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(matched.program_ir("matchedLabel", target).unwrap().len() < 100_000);
    }
}

#[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
#[test]
fn checked_reverse_emits_objects() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-reverse.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(
            !unit
                .program_object("reverseBytes", target)
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn nonrecursive_list_match_and_unsupported_program() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-first-byte.sigmal"
        ))
        .unwrap();
    assert!(unit.program_ir("firstByte", Target::X86_64).is_ok());
    let copy = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-copy.sigmal"
        ))
        .unwrap();
    assert!(copy.program_ir("copyBytes", Target::X86_64).is_ok());
    let scalar = Compiler::new()
        .check(b"\\ (n : .std.core.Nat) -> .std.core.Nat = n")
        .unwrap();
    assert_eq!(
        scalar.program_ir("wrong", Target::X86_64).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn indexed_vec_match_lowers_to_a_pure_program() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-vec-first.sigmal"
        ))
        .unwrap();
    unit.program_ir("vecFirst", Target::X86_64).unwrap();
    let roundtrip = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-vec-roundtrip.sigmal"
        ))
        .unwrap();
    roundtrip
        .program_ir("vecRoundTrip", Target::Wasm32)
        .unwrap();
    let invalid = include_str!("../../book/src/examples/program-vec-first.sigmal").replace(
        "v = list.toVec U8 xs;",
        "v : Vec U8 (list.length U8 xs) = Vec.Nil U8;",
    );
    let error = Compiler::new().check(invalid.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("expected type"));
}

#[test]
fn indexed_vec_match_can_omit_an_impossible_arm() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-vec-nonempty.sigmal"
        ))
        .unwrap();
    unit.program_ir("vecNonempty", Target::X86_64).unwrap();
    let invalid = include_str!("../../book/src/examples/program-vec-nonempty.sigmal")
        .replace("^ v {", "^ tail {");
    let error = Compiler::new().check(invalid.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("missing match arm"));
}

#[test]
fn byte_escape_uses_checked_scalar_expression_and_bool_choice() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/list-byte-escape.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("escapeProgram", target).unwrap();
        assert!(ir.contains("icmp eq i32"));
        assert!(ir.contains("zext i8 %scalar"));
    }
}

#[test]
fn a_state_fold_uses_the_checked_word_to_natural_conversion() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/list-byte-state-fold.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("stateFold", target).unwrap();
        assert!(ir.contains("define internal i64 @sigmal.program.nat.word("));
        assert!(ir.contains("call i64 @sigmal.program.nat.word(ptr %scratch, i64 %word"));
        assert!(!ir.contains("i128 9223372036854775808"));
    }
}

#[test]
fn a_similar_word_to_natural_function_keeps_its_own_result() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-word-nat-lookalike.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("lookalike", target).unwrap();
        assert!(!ir.contains("_count = zext i64 %word"));
    }
}

#[test]
fn byte_tidy_lowers_for_both_targets() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/list-byte-tidy.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("tidyProgram", target).is_ok());
    }
}

#[test]
fn scalar_operand_choice_lowers_for_both_targets() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-scalar-choice.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("chooseOperand", target).unwrap();
        assert!(ir.contains("select i1"));
    }
    let nested = include_str!("../../book/src/examples/program-scalar-choice.sigmal").replace(
        "False => widen byte;",
        "False => ^ tail { Nil => 2; Cons b _ => widen b; };",
    );
    let checked = Compiler::new().check(nested.as_bytes()).unwrap();
    assert!(checked.program_ir("nested", Target::X86_64).is_ok());
}

#[test]
fn a_scalar_operand_can_use_an_internal_variant_match() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-scalar-variant.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("variantScalar", target).is_ok());
    }
}

#[test]
fn float_literals_lower_inside_scalar_choices_and_variant_fields() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-float-literals.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("floatProgram", target).is_ok());
    }
}

#[test]
fn a_pure_program_can_construct_and_match_an_internal_option() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-option-choice.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("optionChoice", target).unwrap();
        assert!(ir.contains("@optionChoice("));
        assert!(ir.contains("_immediate:"));
    }
}

#[test]
fn a_recursive_program_can_filter_through_an_internal_option() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-option-filter.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("filterZeros", target).is_ok());
    }
}

#[test]
fn an_internal_variant_can_have_multiple_nullaries_and_three_fields() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-variant-fields.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("variantFields", target).unwrap();
        assert!(ir.contains("@variantFields("));
        assert!(ir.contains("store i64 -1, ptr %value_slot"));
    }
}

#[test]
fn a_runtime_record_can_supply_a_closure_field() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-record-choice.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("recordChoice", target).unwrap();
        assert!(ir.contains("after_project:"));
        assert!(ir.contains("%project_value = call i64 @sigmal.program.lookup"));
    }
}

#[test]
fn constructor_values_lower_with_erased_type_arguments() {
    for source in [
        include_bytes!("../../book/src/examples/program-constructor-value.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/program-constructor-computed-key.sigmal")
            .as_slice(),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        for target in [Target::X86_64, Target::Wasm32] {
            assert!(unit.program_ir("constructorValue", target).is_ok());
        }
    }

    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-type-constructor.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("partialFamily", target).is_ok());
    }
    let invalid = include_str!("../../book/src/examples/program-type-constructor.sigmal")
        .replace("&{ List; Option; }", "&{ List; Vec; Option; }")
        .replace(
            "maker.make List maker.wrap tail",
            "maker.make Vec maker.wrap tail",
        );
    let error = Compiler::new().check(invalid.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("expected type"));
    let invalid = include_str!("../../book/src/examples/program-type-constructor.sigmal").replace(
        "maker.wrap (&{ item : U8; })",
        "maker.wrap (&{ item : List U8; })",
    );
    let error = Compiler::new().check(invalid.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("expected type"));
}

#[test]
fn a_shared_branch_result_uses_runtime_memoization() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-share-branch.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("branchShare", target).unwrap();
        assert!(ir.contains("@sigmal.program.memo.find"));
        assert!(ir.contains("after_memo:"));
    }
}

#[test]
fn a_branch_only_recursive_answer_lowers_on_both_targets() {
    for (source, entry) in [
        (
            &include_bytes!("../../book/src/examples/program-stop-at-zero.sigmal")[..],
            "stopAtZero",
        ),
        (
            &include_bytes!("../../book/src/examples/program-stop-specialized.sigmal")[..],
            "stopSpecialized",
        ),
        (
            &include_bytes!("../../book/src/examples/program-stop-nested.sigmal")[..],
            "nestedStop",
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        for target in [Target::X86_64, Target::Wasm32] {
            unit.program_ir(entry, target).unwrap();
        }
    }
}

#[test]
fn a_nested_skip_keeps_scalar_recursive_operands() {
    let source = include_bytes!("../../book/src/examples/program-stop-nested-scalar.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("sumStop", target).unwrap();
    }
}

#[test]
fn a_natural_in_a_record_drives_a_runtime_match() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-length.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("natLength", target).is_ok());
    }
    let source = r#"&{ Nat; List; } = .std.core;
&{ U8; } = .machine;
\ (xs : List U8) -> List U8 = {
    n = ^ xs { Nil => 257; Cons byte tail => 0; };
    ^ n { Zero => List.Nil U8; S earlier => List.Nil U8; }
}"#;
    let large = Compiler::new().check(source.as_bytes()).unwrap();
    let thousand = Compiler::new()
        .check(source.replace("257", "1000").as_bytes())
        .unwrap();
    let maximum = Compiler::new()
        .check(source.replace("257", &u128::MAX.to_string()).as_bytes())
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        large.program_ir("closed257", target).unwrap();
        let ir = thousand.program_ir("closed1000", target).unwrap();
        assert!(ir.contains("call i64 @sigmal.program.nat.bytes("));
        assert!(ir.contains("[2 x i8] [i8 232, i8 3]"));
        assert!(ir.len() < 50_000);
        assert!(
            maximum
                .program_ir("closedMax", target)
                .unwrap()
                .contains("[16 x i8]")
        );
    }
    let too_wide = Compiler::new()
        .check(
            br#"&{ Nat; List; } = .std.core;
&{ U8; } = .machine;
\ (xs : List U8) -> List U8 = {
    n = ^ xs { Nil => 340282366920938463463374607431768211456; Cons byte tail => 0; };
    ^ n { Zero => List.Nil U8; S earlier => List.Cons U8 7 (List.Nil U8); }
}"#,
        )
        .unwrap();
    assert_eq!(too_wide.eval_program(&[]).unwrap(), Ok(vec![7]));
    assert_eq!(too_wide.eval_program(&[1]).unwrap(), Ok(vec![]));
    let ir = too_wide.program_ir("tooWide", Target::X86_64).unwrap();
    assert!(ir.contains("[17 x i8]"));
}

#[test]
fn a_byte_list_can_return_a_canonical_natural() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-list-length.sigmal"
        ))
        .unwrap();
    for (len, expected) in [
        (0, &[][..]),
        (1, &[1][..]),
        (255, &[255][..]),
        (256, &[0, 1][..]),
    ] {
        assert_eq!(unit.eval_program(&vec![0; len]).unwrap().unwrap(), expected);
    }
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.program_ir("lengthBytes", target).unwrap();
        assert!(ir.contains("nat_output_check:"));
        assert!(!ir.contains("noncanonical:"));
    }
    assert_eq!(
        unit.validate_session_program().unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let wrong = Compiler::new()
        .check(
            b"&{ List; Nat; Result; } = .std.core; &{ U8; } = .machine; \
                 \\ (xs : List U8) -> Result Nat Nat = Result.Ok Nat Nat 0",
        )
        .unwrap();
    assert_eq!(
        wrong
            .program_ir("wrongPayload", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_trailing_word_can_become_the_natural_result() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-word-nat-result.sigmal"
        ))
        .unwrap();
    assert_eq!(
        unit.eval_program_with_words(&[], &[0]).unwrap().unwrap(),
        []
    );
    assert_eq!(
        unit.eval_program_with_words(&[], &[u32::MAX])
            .unwrap()
            .unwrap(),
        [0xff; 4]
    );
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = Export::new("wordNat", 1).program_ir(&unit, target).unwrap();
        assert!(ir.contains("nat_output_check:"));
    }
}

#[test]
fn a_byte_list_can_return_a_wide_natural() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-list-wide-nat.sigmal"
        ))
        .unwrap();
    assert_eq!(unit.eval_program(&[]).unwrap().unwrap(), []);
    let mut wide = vec![0; 17];
    wide[16] = 1;
    assert_eq!(unit.eval_program(&[0]).unwrap().unwrap(), wide);
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        assert!(unit.program_ir("listWideNat", target).is_ok());
    }
}

#[test]
fn a_fallible_count_returns_naturals_or_list_errors() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-fallible-count.sigmal"
        ))
        .unwrap();
    for (input, expected) in [
        (&[][..], &[][..]),
        (&b"ab"[..], &[2][..]),
        (&vec![b'a'; 255], &[255][..]),
        (&vec![b'a'; 256], &[0, 1][..]),
    ] {
        assert_eq!(unit.eval_program(input).unwrap(), Ok(expected.to_vec()));
    }
    assert_eq!(unit.eval_program(b"a\0b").unwrap(), Err(b"?".to_vec()));
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.program_ir("countOrError", target).unwrap();
        assert!(ir.contains("label %nat_output_start"));
        assert!(ir.contains("label %list_output_start"));
        assert!(ir.contains("ret i32 4"));
    }
    assert_eq!(
        unit.validate_session_program().unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn several_closed_naturals_share_one_packed_runtime_helper() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-nat-closed.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("closedNaturals", target).unwrap();
        assert_eq!(
            ir.matches("define internal i64 @sigmal.program.nat.bytes(")
                .count(),
            1
        );
    }
}

#[test]
fn a_list_shaped_branded_family_can_be_used_internally() {
    let source = br#"&{ List; } = .std.core;
&{ U8; eqWord; widen; } = .machine;
Stack = \ (A : $ { 0 }) -> $ { 0 } = #@{} { Nil; Cons(x : A)(xs : Stack A); };
pick = \ (byte : U8) -> Stack U8 = ^ eqWord (widen byte) 0 {
    True => Stack.Nil U8;
    False => Stack.Cons U8 byte (Stack.Nil U8);
};
\ (xs : List U8) -> List U8 = ^ xs {
    Nil => List.Nil U8;
    Cons byte tail => ^ pick byte {
        Nil => tail;
        Cons b _ => List.Cons U8 b tail;
    };
}"#;
    let unit = Compiler::new().check(source).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("listShaped", target).is_ok());
    }
}

#[test]
fn an_internal_tree_can_recurse_over_two_children() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-tree.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("treeProgram", target).unwrap();
        assert!(ir.contains("child_case"));
        assert!(ir.contains("_answer1"));
    }
}

#[test]
fn an_unused_recursive_child_is_not_evaluated() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-tree-shared.sigmal"
        ))
        .unwrap();
    let ir = unit.program_ir("leftmostProgram", Target::X86_64).unwrap();
    assert!(!ir.contains("_answer1"));
}

#[test]
fn an_unused_first_child_keeps_the_second_answer() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-tree-right.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(unit.program_ir("rightmostProgram", target).is_ok());
    }
}

#[test]
fn a_function_valued_recursive_child_reuses_the_case() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-function-child.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("functionChild", target).unwrap();
        assert!(ir.contains("_function0_closure"));
        assert!(ir.contains("_parent1"));
    }
}

#[test]
fn a_record_function_child_reuses_the_case() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-record-function-child.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("recordFunctionChild", target).unwrap();
        assert!(ir.contains("_function0_closure"));
        assert!(ir.contains("_parent1"));
    }
}

#[test]
fn an_imported_free_example_runs_as_a_pure_program() {
    let unit = Compiler::new()
        .check_with(
            include_bytes!("../../book/src/examples/program-free-reverse.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("free") => b"free".as_slice(),
                    Lookup::Read("free") => include_bytes!("../../book/src/examples/free.sigmal"),
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.program_ir("freeReverse", target).unwrap();
        assert!(ir.contains("_function0_closure"));
    }
    let invalid = include_str!("../../book/src/examples/program-free-reverse.sigmal")
        .replace("X = U8;", "X = List U8;");
    let error = Compiler::new()
        .check_with(invalid.as_bytes(), None, |query, offer| {
            offer(match query {
                Lookup::Text("free") => b"free".as_slice(),
                Lookup::Read("free") => include_bytes!("../../book/src/examples/free.sigmal"),
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
}

#[test]
fn an_imported_free_bind_runs_as_a_pure_program() {
    let source = include_bytes!("../../book/src/examples/program-free-bind.sigmal");
    let unit = Compiler::new()
        .check_with(source, None, |query, offer| {
            offer(match query {
                Lookup::Text("free") => b"free".as_slice(),
                Lookup::Read("free") => include_bytes!("../../book/src/examples/free.sigmal"),
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("freeBound", target).unwrap();
    }
    let invalid = core::str::from_utf8(source).unwrap().replace(
        "build tail (List.Cons U8 reply acc)",
        "build xs (List.Cons U8 reply acc)",
    );
    let error = Compiler::new()
        .check_with(invalid.as_bytes(), None, |query, offer| {
            offer(match query {
                Lookup::Text("free") => b"free".as_slice(),
                Lookup::Read("free") => include_bytes!("../../book/src/examples/free.sigmal"),
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
}

#[test]
fn external_free_replies_replay_through_checked_decoders() {
    let source = include_bytes!("../../book/src/examples/program-free-external-replay.sigmal");
    let check = |source: &[u8]| {
        Compiler::new().check_with(source, None, |query, offer| {
            offer(match query {
                Lookup::Text("free") => b"free".as_slice(),
                Lookup::Read("free") => include_bytes!("../../book/src/examples/free.sigmal"),
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
    };
    let unit = check(source).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("freeReplay", target).unwrap();
    }
    for (replies, expected) in [
        (&[][..], Ok(vec![1, 10])),
        (&[7][..], Ok(vec![1, 7])),
        (&[7, 1][..], Ok(vec![1, 12])),
        (&[7, 1, 9][..], Ok(vec![0, 9])),
        (&[7, 2][..], Err(Vec::new())),
    ] {
        assert_eq!(unit.eval_program(replies).unwrap(), expected);
    }
    let (before, after) = core::str::from_utf8(source)
        .unwrap()
        .rsplit_once("decode = decodeU8;")
        .unwrap();
    let invalid = format!("{before}decode = decodeBool;{after}");
    let error = check(invalid.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(error.message, "expression does not have the expected type");
}

#[test]
fn pure_program_evaluator_checks_its_input_shape() {
    let copy = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-copy.sigmal"
        ))
        .unwrap();
    let input: Vec<_> = (0..100).collect();
    assert_eq!(copy.eval_program(&input).unwrap(), Ok(input));
    let reverse = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-reverse.sigmal"
        ))
        .unwrap();
    assert_eq!(reverse.eval_program(&[9, 5, 6]).unwrap(), Ok(vec![6, 5, 9]));
    let result = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-result.sigmal"
        ))
        .unwrap();
    assert_eq!(result.eval_program(&[0]).unwrap(), Err(vec![63]));
    assert_eq!(
        copy.eval_program(&vec![0; 50_000]).unwrap_err().kind,
        ErrorKind::Limit
    );
    let scalar = Compiler::new()
        .check(b"\\ (n : .std.core.Nat) -> .std.core.Nat = n")
        .unwrap();
    assert_eq!(
        scalar.eval_program(&[]).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn direct_record_children_lower_through_concrete_key_paths() {
    let source = include_bytes!("../../book/src/examples/program-record-direct-child.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("directRecordChild", target).unwrap();
    }
}

#[test]
fn a_runtime_decrease_clause_keeps_its_checked_proof() {
    let source = include_str!("../../book/src/examples/program-decrease.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        unit.program_ir("decreaseProgram", target).unwrap();
    }
    let wrong = source.replace("go (pred k) (Eq.Refl (pred k))", "go k (Eq.Refl (pred k))");
    assert_ne!(wrong, source);
    let error = Compiler::new().check(wrong.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(
        error
            .message
            .contains("expression does not have the expected type")
    );
}

#[test]
fn an_unused_record_child_does_not_block_the_other_recursive_answer() {
    let source = br#"&{ List; } = .std.core;
&{ U8; } = .machine;
Tree = #@{} { Leaf; Node(kids : &{ left : Tree; right : Tree; })(next : Tree); };
grow = \ (xs : List U8) -> Tree = ^ xs {
    Nil => Tree.Leaf;
    Cons _ tail => Tree.Node &{ left = Tree.Leaf; right = Tree.Leaf; } (grow tail);
};
walk = \ (tree : Tree) -> List U8 = ^ tree {
    Leaf => List.Nil U8;
    Node _ next => List.Cons U8 1 (walk next);
};
\ (xs : List U8) -> List U8 = walk (grow xs)"#;
    let unit = Compiler::new().check(source).unwrap();
    unit.program_ir("skipRecordChild", Target::X86_64).unwrap();
    let used = core::str::from_utf8(source).unwrap().replace(
        "Node _ next => List.Cons U8 1 (walk next);",
        "Node kids next => List.Cons U8 1 (walk kids.left);",
    );
    let unit = Compiler::new().check(used.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("needRecordChild", target).unwrap();
    }
}

#[test]
fn grouped_record_children_lower_to_individual_answers() {
    let source = include_bytes!("../../book/src/examples/program-record-grouped-children.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("groupedRecordChild", target).unwrap();
    }
    let function = include_bytes!("../../book/src/examples/program-record-grouped-function.sigmal");
    let unit = Compiler::new().check(function).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        unit.program_ir("groupedFunctionChild", target).unwrap();
    }
}

#[test]
fn portable_package_evaluates_and_compiles() {
    let original = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-reverse.sigmal"
        ))
        .unwrap();
    let package = original.into_proof_package().unwrap();
    let mut imported = Compiler::new();
    imported.add_portable_package("p", package).unwrap();
    let replayed = imported.check(b".p").unwrap();
    assert_eq!(
        replayed.eval_program(&[7, 1, 9]).unwrap().unwrap(),
        [9, 1, 7]
    );
    for target in [Target::X86_64, Target::Wasm32] {
        replayed.program_ir("reverseBytes", target).unwrap();
    }

    let wrapped = Compiler::new()
        .check(b"&{ List; } = .std.core; &{ U8; } = .machine; L = List U8; W = &@{} { value : L; }; wrap = \\ (xs : L) -> W = &{ value = xs; }; wrap")
        .unwrap()
        .into_proof_package()
        .unwrap();
    let mut imported = Compiler::new();
    imported.add_portable_package("wrapped", wrapped).unwrap();
    let replayed = imported.check(b".wrapped").unwrap();
    assert_eq!(
        replayed
            .program_ir("wrongOutput", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn checked_ownership_contracts_allow_pure_program_export() {
    let source = include_str!("../../book/src/examples/program-owned-byte.sigmal");
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "handles",
            include_bytes!("../../book/src/examples/handles.sigmal"),
        )
        .unwrap();
    let checked = compiler.check(source.as_bytes()).unwrap();
    assert_eq!(checked.eval_program(b"ab").unwrap().unwrap(), b"bb");
    for target in [Target::X86_64, Target::Wasm32] {
        checked.program_ir("ownedByte", target).unwrap();
    }
    let stale = source.replace("pass moved", "pass h");
    assert!(
        compiler
            .check(stale.as_bytes())
            .unwrap_err()
            .message
            .contains("moved handle")
    );

    for grant in ["transfer", "share"] {
        let source = format!(
            "&{{ Contract; {grant}; }} = .std.ownership; &{{ List; }} = .std.core; \
             &{{ U8; }} = .machine; L = List U8; copy = \\ (xs : L) -> L = xs; \
             _ (Contract 0 (L -> L) copy) = {grant} L copy; copy"
        );
        let checked = Compiler::new().check(source.as_bytes()).unwrap();
        assert_eq!(checked.eval_program(b"ab").unwrap().unwrap(), b"ab");
        for target in [Target::X86_64, Target::Wasm32] {
            checked.program_ir("contractedEntry", target).unwrap();
        }
    }

    let handle_entry = compiler.check(b".handles.pass").unwrap();
    assert_eq!(
        handle_entry
            .program_ir("wrongInput", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn checked_reverse_computes_with_constructed_list_values() {
    let source = format!(
        "&{{ List; }} = .std.core; &{{ U8; }} = .machine; f = {{ {} }}; \
         ^ (f (List.Cons U8 1 (List.Cons U8 2 (List.Nil U8)))) \
         {{ Nil => 0; Cons first _ => first; }}",
        include_str!("../../book/src/examples/program-reverse.sigmal")
    );
    let result = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(result.as_u8(), Some(2));
}
