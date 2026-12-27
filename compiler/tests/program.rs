// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Target};

#[test]
fn checked_reverse_needs_general_pure_lowering() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/program-reverse.sigmal"
        ))
        .unwrap();
    let error = Export::new("reverseBytes", 0)
        .list_ir(&unit, Target::X86_64)
        .unwrap_err();
    assert!(error.message.contains("byte-list state must have type U32"));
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
