// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Target};

#[test]
fn buffered_nat_export_has_target_width_and_checked_successors() {
    let fixtures = [
        (
            include_bytes!("../../book/src/examples/runtime-nat-identity.sigmal").as_slice(),
            0,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-plus1.sigmal").as_slice(),
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-plus256.sigmal").as_slice(),
            256,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-plus257.sigmal").as_slice(),
            257,
        ),
    ];
    for (source, successors) in fixtures {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("runtimeNat", 1);
        for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(&format!("%carry = phi i64 [ {successors}, %start ]")));
            assert!(ir.contains(&format!("{width} %input_len")));
            assert!(ir.contains(&format!("{width} %scratch_cap")));
            assert!(ir.contains("attributes #0 = { \"no-builtins\" }"));
            assert!(!ir.contains("call "));
        }
        assert!(export.nat_ir(&unit, Target::WindowsX86_64).is_err());
    }
}

#[test]
fn buffered_nat_export_rejects_other_functions() {
    let export = Export::new("runtimeNat", 1);
    assert!(Export::new("runtimeNat", 2).validate_nat().is_err());
    assert!(
        Export {
            import_u32: Some("read"),
            ..export
        }
        .validate_nat()
        .is_err()
    );
    for source in [
        "Nat = .std.core.Nat; \\ (n : Nat) -> Nat = 0",
        "Nat = .std.core.Nat; \\ (n : Nat) -> Nat = Nat.S 0",
        "Nat = .std.core.Nat; \\ (n : Nat) (m : Nat) -> Nat = n",
        "Nat = .std.core.Nat; \\ (n : Nat) -> .machine.U32 = 7",
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_err(), "{source}");
    }
}
