// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Lookup, Target};

#[test]
fn a_sigmal_source_checker_checks_and_lowers_without_llvm() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 1_000_000;
    compiler.limits.steps = 10_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-source-check.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("unitResolve") => b"unitResolve",
                    Lookup::Read("unitResolve") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve.sigmal")
                    }
                    Lookup::Text("tokenSeed") => b"tokenSeed",
                    Lookup::Read("tokenSeed") => {
                        include_bytes!("../../book/src/examples/program-token-seed.sigmal")
                    }
                    Lookup::Text("itemParse") => b"itemParse",
                    Lookup::Read("itemParse") => {
                        include_bytes!("../../book/src/examples/program-item-parse.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("sourceCheck", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@sourceCheck("));
    }
}

#[test]
fn stored_items_and_their_proof_writer_lower_without_llvm() {
    for (source, name) in [
        (
            include_bytes!("../../book/src/examples/program-unit-store.sigmal") as &[u8],
            "unitStore",
        ),
        (
            include_bytes!("../../book/src/examples/program-unit-log-proof.sigmal") as &[u8],
            "unitLogProof",
        ),
    ] {
        let mut compiler = Compiler::new();
        compiler.limits.nodes = 5_000_000;
        compiler.limits.steps = 100_000_000;
        let checked = compiler.check(source).unwrap();
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = Export::new(name, 0).program_ir(&checked, target).unwrap();
            assert!(ir.contains(&format!("@{name}(")));
        }
    }
}

#[test]
fn the_reference_checker_agrees_on_the_source_examples() {
    let mut compiler = Compiler::new();
    for (source, ty) in [
        ("\\ (x : Nat) -> Nat = x", "Nat -> Nat"),
        ("\\ (f : Nat -> Nat) -> Nat = f 0", "(Nat -> Nat) -> Nat"),
        ("(\\ (x : Nat) -> Nat = x) 0", "Nat"),
        (
            "\\ (x : Nat -> Nat) -> Nat -> Nat = \\ (y : Nat) -> Nat = y",
            "(Nat -> Nat) -> Nat -> Nat",
        ),
    ] {
        let source = format!("&{{ Nat; }} = .std.core; ({source}) : ({ty})");
        assert!(compiler.check(source.as_bytes()).is_ok(), "{source}");
    }
    for source in [
        "\\ (x : Nat) -> Nat -> Nat = x",
        "\\ (Nat : Nat) -> Nat = 0",
        "\\ (x : x) -> Nat = 0",
        "(\\ (x : Nat) -> Nat = x) x",
    ] {
        let source = format!("&{{ Nat; }} = .std.core; {source}");
        assert!(compiler.check(source.as_bytes()).is_err(), "{source}");
    }
    for source in [
        "&{ Nat; } = .std.core; A=Nat; id=\\ (x : A) -> A = x; id 3",
        "&{ Nat; } = .std.core; A=Nat; B=A -> A; B",
    ] {
        assert!(compiler.check(source.as_bytes()).is_ok(), "{source}");
    }
    compiler.add_unit("nat", b".std.core.Nat").unwrap();
    for source in [
        "N=.nat;f=\\ (x : N) -> N = x;f 0",
        "N=.nat;A=N;f=\\ (x : A) -> A = x;f 0",
    ] {
        assert!(compiler.check(source.as_bytes()).is_ok(), "{source}");
    }
    for source in [
        "N=.nat;f=\\ (x : N) -> N = N;f",
        "N=.nat;f=\\ (x : N) -> N -> N = x;f",
    ] {
        assert!(compiler.check(source.as_bytes()).is_err(), "{source}");
    }
}
