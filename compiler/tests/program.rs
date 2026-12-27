// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Target};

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
    let unsupported = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/list-byte-state-fold.sigmal"
        ))
        .unwrap();
    assert_eq!(
        unsupported
            .program_ir("unsupported", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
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
    let unsupported = include_str!("../../book/src/examples/program-scalar-choice.sigmal").replace(
        "False => widen byte;",
        "False => ^ tail { Nil => 2; Cons b _ => widen b; };",
    );
    let checked = Compiler::new().check(unsupported.as_bytes()).unwrap();
    assert_eq!(
        checked
            .program_ir("unsupported", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn portable_package_needs_explicit_export_grants() {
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
        replayed
            .program_ir("reverseBytes", Target::X86_64)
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
