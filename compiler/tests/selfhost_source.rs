// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Lookup, Target};

#[test]
fn sigmal_source_checker_reads_prefixed_whole_numerals() {
    let mut compiler = Compiler::new();
    compiler
        .add_unit(
            "sourceCheckCore",
            include_bytes!("../../book/src/examples/program-source-check-core.sigmal"),
        )
        .unwrap();
    let checked = compiler
        .check(include_bytes!(
            "../../book/src/examples/selfhost-radix-number.sigmal"
        ))
        .unwrap();
    for (source, value) in [
        (b"0x2a".as_slice(), 42u64),
        (b"0b101010".as_slice(), 42),
        (b"0o52".as_slice(), 42),
        (b"042".as_slice(), 42),
    ] {
        assert_eq!(
            checked.eval_program(source).unwrap(),
            Ok(value.to_le_bytes().to_vec())
        );
    }
    for source in [
        b"0xffffffffffffffff".as_slice(),
        b"18446744073709551615".as_slice(),
    ] {
        assert_eq!(
            checked.eval_program(source).unwrap(),
            Ok(u64::MAX.to_le_bytes().to_vec())
        );
    }
    assert_eq!(checked.eval_program(b"0x").unwrap(), Err(vec![8]));
    assert_eq!(
        checked.eval_program(b"0x10000000000000000").unwrap(),
        Err(vec![2])
    );
    assert_eq!(checked.eval_program(b"0b2").unwrap(), Err(vec![8]));
    assert_eq!(checked.eval_program(b"0o8").unwrap(), Err(vec![8]));
}

#[test]
fn dependent_conversion_has_a_reference_verdict_for_self_hosting() {
    assert!(
        Compiler::new()
            .check(include_bytes!(
                "../../book/src/examples/selfhost-dependent-conversion.sigmal"
            ))
            .is_ok()
    );
    assert!(
        Compiler::new()
            .check(include_bytes!(
                "../../book/src/examples/selfhost-dependent-capture-reject.sigmal"
            ))
            .is_err()
    );
    assert!(
        Compiler::new()
            .check(
                br"pick = \ (A : $ { 0 }) (B : $ { 0 }) -> $ { 0 } = A;
            \ (B : $ { 0 }) (A : $ { 0 }) (x : pick B A) -> B = x"
            )
            .is_ok()
    );
}

#[test]
fn profile_field_marker_only_applies_to_structural_rows() {
    let original =
        include_str!("../../book/src/examples/program-source-check-dependent-core.sigmal");
    let exposed = original.replacen(
        "encodeTerm = encodeTerm;",
        "encodeTerm = encodeTerm; enumFieldDomain = enumFieldDomain; structuralSelfFields = structuralSelfFields; enumBinderTarget = enumBinderTarget; wordArm = wordArm; Entry = Entry; Match = Match; Node = Node; EnumArm = EnumArm; WordAlt = WordAlt;",
        1,
    );
    assert_ne!(exposed.len(), original.len());
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 10_000_000;
    compiler.limits.steps = 500_000_000;
    compiler
        .check_with(
            include_bytes!("../../book/src/examples/selfhost-profile-field-marker.sigmal"),
            None,
            |query, offer| {
                let bytes: &[u8] = match query {
                    Lookup::Text("probe") => b"probe",
                    Lookup::Read("probe") => exposed.as_bytes(),
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    _ => panic!("{query:?}"),
                };
                offer(bytes)?;
                Ok(())
            },
        )
        .unwrap();
}

#[test]
fn dependent_checker_seed_checks_and_lowers_without_llvm() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-dependent-proof-export.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("dependentProof") => b"dependentProof",
                    Lookup::Read("dependentProof") => {
                        include_bytes!(
                            "../../book/src/examples/program-dependent-proof-check.sigmal"
                        )
                    }
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("dependentProof", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@dependentProof("));
    }
}

#[test]
fn dependent_kernel_exports_can_be_used_by_another_sigmal_unit() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/selfhost-kernel-interface.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("kernelProbe", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@kernelProbe("));
    }
}

#[test]
fn dependent_checker_package_cases_have_reference_verdicts() {
    let accepted = b"\x88\x6csigmal-proof\x01\x65first\x80\x80\x80\x82\x02\x01\x82\x02\x00";
    let mut checker = Compiler::new();
    checker
        .add_portable_package("p", accepted.to_vec())
        .unwrap();
    assert!(checker.check(b".p").is_ok());
    assert!(checker.check(b".p : $ { 1 }").is_ok());
    assert!(checker.check(b".p : $ { 2 }").is_err());

    let mut wrong_claim = accepted.to_vec();
    let claim_level = wrong_claim.len() - 4;
    wrong_claim[claim_level] = 0;
    let mut checker = Compiler::new();
    checker.add_portable_package("p", wrong_claim).unwrap();
    assert!(checker.check(b".p").is_err());
}

#[test]
fn a_sigmal_source_checker_checks_and_lowers_without_llvm() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-source-check.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    Lookup::Text("unitResolve") => b"unitResolve",
                    Lookup::Read("unitResolve") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve.sigmal")
                    }
                    Lookup::Text("unitResolveCore") => b"unitResolveCore",
                    Lookup::Read("unitResolveCore") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve-core.sigmal")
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
fn dependent_source_checker_reuses_the_checked_kernel() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 10_000_000;
    compiler.limits.steps = 500_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-source-check-dependent.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheckDependentCore") => b"sourceCheckDependentCore",
                    Lookup::Read("sourceCheckDependentCore") => include_bytes!(
                        "../../book/src/examples/program-source-check-dependent-core.sigmal"
                    ),
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    Lookup::Text("unitResolve") => b"unitResolve",
                    Lookup::Read("unitResolve") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve.sigmal")
                    }
                    Lookup::Text("unitResolveCore") => b"unitResolveCore",
                    Lookup::Read("unitResolveCore") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve-core.sigmal")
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
        let ir = Export::new("dependentSourceCheck", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@dependentSourceCheck("));
    }
}

#[test]
fn sigmal_source_and_proof_checkers_lower_as_one_program() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-source-proof-pipeline.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheck") => b"sourceCheck",
                    Lookup::Read("sourceCheck") => {
                        include_bytes!("../../book/src/examples/program-source-check.sigmal")
                    }
                    Lookup::Text("dependentProof") => b"dependentProof",
                    Lookup::Read("dependentProof") => {
                        include_bytes!(
                            "../../book/src/examples/program-dependent-proof-check.sigmal"
                        )
                    }
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    Lookup::Text("unitResolve") => b"unitResolve",
                    Lookup::Read("unitResolve") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve.sigmal")
                    }
                    Lookup::Text("unitResolveCore") => b"unitResolveCore",
                    Lookup::Read("unitResolveCore") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve-core.sigmal")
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
        let ir = Export::new("sourceProof", 2)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@sourceProof("));
    }
}

#[test]
fn source_checker_reuses_context_across_source_windows() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 1_000_000;
    compiler.limits.steps = 10_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-source-check-window.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    let proof = checked.eval_program(b"id 24").unwrap().unwrap();
    assert_eq!(checked.eval_program(b"id xx").unwrap(), Err(vec![8]));
    assert_eq!(checked.eval_program(b"id 24 extra").unwrap(), Err(vec![8]));
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("checkWindow", 0)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@checkWindow("));
    }

    let mut replay = Compiler::new();
    replay.add_portable_package("p", proof).unwrap();
    let actual = replay.check(b".p").unwrap().into_proof_package().unwrap();
    let expected = Compiler::new()
        .check(b"24")
        .unwrap()
        .into_proof_package()
        .unwrap();
    assert_eq!(actual, expected);
}

#[test]
fn item_checker_lowers_without_llvm() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-item-check.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("itemCheck", 0)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@itemCheck("));
    }
}

#[test]
fn item_step_resolves_and_checks_in_sigmal() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 5_000_000;
    compiler.limits.steps = 100_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-item-step.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("unitResolveCore") => b"unitResolveCore",
                    Lookup::Read("unitResolveCore") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve-core.sigmal")
                    }
                    Lookup::Text("itemCheck") => b"itemCheck",
                    Lookup::Read("itemCheck") => {
                        include_bytes!("../../book/src/examples/program-item-check.sigmal")
                    }
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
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
        let ir = Export::new("itemStep", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@itemStep("));
    }
}

#[test]
fn dependent_item_step_checks_and_lowers_without_llvm() {
    let mut compiler = Compiler::new();
    compiler.limits.nodes = 10_000_000;
    compiler.limits.steps = 500_000_000;
    let checked = compiler
        .check_with(
            include_bytes!("../../book/src/examples/program-dependent-item-step.sigmal"),
            None,
            |query, offer| {
                offer(match query {
                    Lookup::Text("sourceRootValue") => b"sourceRootValue",
                    Lookup::Read("sourceRootValue") => {
                        include_bytes!(
                            "../../book/src/examples/program-source-check-root-value.sigmal"
                        )
                    }
                    Lookup::Text("unitResolveCore") => b"unitResolveCore",
                    Lookup::Read("unitResolveCore") => {
                        include_bytes!("../../book/src/examples/program-unit-resolve-core.sigmal")
                    }
                    Lookup::Text("tokenSeed") => b"tokenSeed",
                    Lookup::Read("tokenSeed") => {
                        include_bytes!("../../book/src/examples/program-token-seed.sigmal")
                    }
                    Lookup::Text("itemParse") => b"itemParse",
                    Lookup::Read("itemParse") => {
                        include_bytes!("../../book/src/examples/program-item-parse.sigmal")
                    }
                    Lookup::Text("dependentProof") => b"dependentProof",
                    Lookup::Read("dependentProof") => {
                        include_bytes!(
                            "../../book/src/examples/program-dependent-proof-check.sigmal"
                        )
                    }
                    Lookup::Text("sourceCheckDependentCore") => b"sourceCheckDependentCore",
                    Lookup::Read("sourceCheckDependentCore") => {
                        include_bytes!(
                            "../../book/src/examples/program-source-check-dependent-core.sigmal"
                        )
                    }
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    Lookup::Text("dependentKernel") => b"dependentKernel",
                    Lookup::Read("dependentKernel") => {
                        include_bytes!("../../book/src/examples/program-dependent-kernel.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("dependentItemStep", 1)
            .program_ir(&checked, target)
            .unwrap();
        assert!(ir.contains("@dependentItemStep("));
    }
}

#[test]
fn shared_source_checker_rejects_reused_definition_keys() {
    use std::fmt::Write as _;

    const TEMPLATE: &str = r#"
        &{ List; } = .std.core;
        &{ U8; } = .machine;
        core = .sourceCheckCore;
        rows = .std.core.bytes.toList b"ROWS";
        result : U8 = ^ core.consume 4 rows (List.Nil U8)
            0 17 4096 core.initial { Err code => code; Ok _ => 0; };
        result
    "#;
    for (second_key, expected) in [(0_u64, 8_u8), (7, 0)] {
        let mut rows = Vec::new();
        for (kind, first, end) in [
            (10_u8, 5_u64, 0_u64),
            (9, 0, 7),
            (10, 12, 0),
            (9, second_key, 17),
        ] {
            rows.push(kind);
            rows.extend(first.to_le_bytes());
            rows.extend(end.to_le_bytes());
        }
        let mut literal = String::new();
        for byte in rows {
            write!(&mut literal, "\\x{byte:02x}").unwrap();
        }
        let source = TEMPLATE.replace("ROWS", &literal);
        let checked = Compiler::new()
            .check_with(source.as_bytes(), None, |query, offer| {
                offer(match query {
                    Lookup::Text("sourceCheckCore") => b"sourceCheckCore",
                    Lookup::Read("sourceCheckCore") => {
                        include_bytes!("../../book/src/examples/program-source-check-core.sigmal")
                    }
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            })
            .unwrap();
        assert_eq!(checked.as_u8(), Some(expected));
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
