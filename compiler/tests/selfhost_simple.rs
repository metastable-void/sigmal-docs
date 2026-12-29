// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Target};

#[test]
fn a_sigmal_type_checker_checks_and_lowers_without_a_target_backend() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 1_000_000;
    compiler.limits.steps = 10_000_000;
    let checked = compiler
        .check(include_bytes!(
            "../../book/src/examples/program-simple-check.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("simpleCheck", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@simpleCheck("));
    }
}

#[test]
fn the_reference_checker_accepts_the_matching_source_examples() {
    let compiler = Compiler::new();
    for source in [
        ".std.core.Nat",
        "Nat = .std.core.Nat; zero : Nat = 0; zero",
        "Nat = .std.core.Nat; \\ (x : Nat) -> Nat = x",
        "Nat = .std.core.Nat; f = \\ (x : Nat) -> Nat = x; f 0",
        "Nat = .std.core.Nat; { x = 0; x }",
        "Nat = .std.core.Nat; \\ (x : Nat) (y : Nat) -> Nat = x",
    ] {
        assert!(compiler.check(source.as_bytes()).is_ok(), "{source}");
    }
    for source in [
        "Nat = .std.core.Nat; f = \\ (x : Nat) -> Nat = x; f Nat",
        "Nat = .std.core.Nat; \\ (x : Nat) -> Nat = y",
    ] {
        assert!(compiler.check(source.as_bytes()).is_err(), "{source}");
    }
}
