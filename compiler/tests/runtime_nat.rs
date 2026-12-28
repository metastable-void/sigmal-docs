// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Export, Target};

#[cfg(feature = "llvm-wasm")]
fn wasm_memory(image: &[u8]) -> (Option<usize>, Option<usize>, bool) {
    fn leb(input: &mut &[u8]) -> usize {
        let mut value = 0;
        for shift in (0..35).step_by(7) {
            let (&byte, rest) = input.split_first().unwrap();
            *input = rest;
            value |= usize::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return value;
            }
        }
        panic!("oversized Wasm length");
    }
    fn take<'a>(input: &mut &'a [u8], len: usize) -> &'a [u8] {
        let (first, rest) = input.split_at(len);
        *input = rest;
        first
    }
    assert_eq!(&image[..8], b"\0asm\x01\0\0\0");
    let mut image = &image[8..];
    let mut minimum = None;
    let mut maximum = None;
    let mut exported = false;
    while !image.is_empty() {
        let section = take(&mut image, 1)[0];
        let len = leb(&mut image);
        let mut payload = take(&mut image, len);
        if section == 5 {
            assert_eq!(leb(&mut payload), 1);
            let flags = leb(&mut payload);
            assert!(flags <= 1);
            minimum = Some(leb(&mut payload));
            if flags == 1 {
                maximum = Some(leb(&mut payload));
            }
        } else if section == 7 {
            for _ in 0..leb(&mut payload) {
                let len = leb(&mut payload);
                let name = take(&mut payload, len);
                let kind = take(&mut payload, 1)[0];
                let index = leb(&mut payload);
                if name == b"memory" && kind == 2 {
                    assert_eq!(index, 0);
                    exported = true;
                }
            }
        }
    }
    (minimum, maximum, exported)
}

#[cfg(feature = "llvm-wasm")]
#[test]
fn linked_buffered_wasm_exports_growable_memory_with_and_without_static_data() {
    use sigmal::{LinkInput, LinkOptions};
    for (source, name, arity, list) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-constant300.sigmal").as_slice(),
            "constant300",
            1,
            false,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-nested-product.sigmal").as_slice(),
            "nestedProduct",
            2,
            false,
        ),
        (
            include_bytes!("../../book/src/examples/list-byte-identity.sigmal").as_slice(),
            "copyBytes",
            0,
            true,
        ),
    ] {
        let checked = Compiler::new().check(source).unwrap();
        let export = Export::new(name, arity);
        let object = if list {
            export.list_object(&checked, Target::Wasm32)
        } else {
            export.nat_object(&checked, Target::Wasm32)
        }
        .unwrap();
        let input = LinkInput {
            key: "entry",
            bytes: Some(&object),
        };
        // The object was just emitted from a checked unit by this compiler.
        let module =
            unsafe { LinkOptions::default().link_objects(Target::Wasm32, name, &[input]) }.unwrap();
        let (minimum, maximum, exported) = wasm_memory(module.as_bytes());
        assert!(minimum.is_some_and(|pages| pages > 0), "{name}");
        assert_eq!(maximum, None, "{name}");
        assert!(exported, "{name}");
    }
    let plain = Compiler::new().check(b".machine.wrapAdd 40 2").unwrap();
    let module = plain.link("answer", 0, Target::Wasm32).unwrap();
    let (minimum, maximum, exported) = wasm_memory(&module);
    assert!(minimum.is_some_and(|pages| pages > 0));
    assert_eq!(maximum, None);
    assert!(exported);
    let fold = Compiler::new()
        .check(br"&{ ... } = .machine; foldBytes (\ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b)) 0")
        .unwrap();
    let module = fold.link_byte_fold("sum", Target::Wasm32).unwrap();
    assert_eq!(wasm_memory(&module), (Some(1), Some(1), true));
}

#[test]
fn windows_nat_plan_stays_below_the_external_stack_probe_threshold() {
    for (steps, accepted) in [(64, true), (65, false)] {
        let mut source = String::from(
            r"Nat = .std.core.Nat; pred = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => k; }; \ (n : Nat) -> Nat = { p0 = n; ",
        );
        for i in 1..=steps {
            source.push_str(&format!("p{i} = pred p{}; ", i - 1));
        }
        source.push_str(&format!("p{steps} }}"));
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        let export = Export::new("manyPred", 1);
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok());
        assert_eq!(
            export.nat_ir(&unit, Target::WindowsX86_64).is_ok(),
            accepted
        );
    }
}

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
        assert!(export.nat_ir(&unit, Target::WindowsX86_64).is_ok());
    }
}

#[test]
fn buffered_nat_export_rejects_other_functions() {
    let export = Export::new("runtimeNat", 1);
    assert!(Export::new("runtimeNat", 0).validate_nat().is_err());
    assert!(Export::new("runtimeNat", 3).validate_nat().is_err());
    assert!(
        Export {
            import_u32: Some("read"),
            ..export
        }
        .validate_nat()
        .is_err()
    );
    for source in [
        "Nat = .std.core.Nat; \\ (n : Nat) (m : Nat) -> Nat = n",
        "Nat = .std.core.Nat; \\ (n : Nat) -> .machine.U32 = 7",
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_err(), "{source}");
    }
}

#[test]
fn buffered_nat_export_lowers_two_inputs() {
    for (source, a, b, carry) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-add.sigmal").as_slice(),
            1,
            1,
            0,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-add-first.sigmal").as_slice(),
            1,
            1,
            0,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-first-stride2.sigmal").as_slice(),
            2,
            1,
            0,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-weighted.sigmal").as_slice(),
            2,
            1,
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-left.sigmal").as_slice(),
            1,
            0,
            0,
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("runtimeNat", 2);
        for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(&format!("%a_product = mul i64 %a_digit, {a}")));
            assert!(ir.contains(&format!("%b_product = mul i64 %b_digit, {b}")));
            assert!(ir.contains(&format!("%carry = phi i64 [ {carry}, %start ]")));
            assert!(ir.contains(&format!("{width} %b_len")));
            let end = if b == 0 { "0" } else { "%b_len" };
            assert!(ir.contains(&format!("%has_b = icmp ult {width} %index, {end}")));
            assert!(ir.contains("attributes #0 = { \"no-builtins\" }"));
        }
        assert!(export.nat_ir(&unit, Target::WindowsX86_64).is_ok());
    }
    let export = Export::new("runtimeNat", 2);
    for source in [
        r"Nat = .std.core.Nat; \ (n : Nat) -> Nat = n",
        r"Nat = .std.core.Nat; \ (a : Nat) (b : Nat) (c : Nat) -> Nat = a",
        r"Nat = .std.core.Nat;
          S = Nat.S;
          add = \ (a : Nat) (b : Nat) -> Nat = ^ a { Zero => b; S k => S (add k (S b)); };
          add",
        r"Nat = .std.core.Nat;
          S = Nat.S;
          add = \ (a : Nat) (b : Nat) -> Nat = ^ a { Zero => b; S k => S (add k k); };
          add",
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_err(), "{source}");
    }
}

#[test]
fn carried_fold_zero_arm_uses_the_recursive_subject() {
    let source = include_str!("../../book/src/examples/runtime-nat-subject-zero.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    assert!(
        Export::new("runtimeNat", 2)
            .nat_ir(&unit, Target::X86_64)
            .is_ok()
    );
    for (a, b) in [(0, 0), (1, 0), (3, 7)] {
        let call = format!("{source} {a} {b}");
        assert_eq!(
            Compiler::new().check(call.as_bytes()).unwrap().as_nat(),
            Some(a)
        );
    }
}

#[test]
fn buffered_two_input_nat_export_lowers_wide_closed_constants() {
    let export = Export::new("runtimeConstantTwo", 2);
    for (body, length) in [
        ("18446744073709551616", 9),
        ("0x100000000000000000000000000000000", 17),
        ("0x112233445566778800aabbccddeeff0011", 17),
        ("Nat.S 0xffffffffffffffffffffffffffffffff", 17),
    ] {
        let source = format!("Nat = .std.core.Nat; \\ (a : Nat) (b : Nat) -> Nat = {body}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(&format!("[{length} x i8] c\"")));
            assert!(ir.contains(&format!("icmp ule {width} {length}, %scratch_cap")));
            assert!(ir.contains("%copy_src = getelementptr i8, ptr @runtimeConstantTwo.nat"));
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/runtime-nat-wide-add.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert!(ir.contains("@runtimeConstantTwo.nat_op_"));
        assert!(ir.contains("[9 x i8] c\""));
    }
}

#[test]
fn buffered_nat_export_lowers_uniform_matches() {
    for (source, arity, expected) in [
        (
            include_str!("../../book/src/examples/runtime-nat-uniform-match.sigmal"),
            1,
            "[1 x i8] c\"\\07\"",
        ),
        (
            r"Nat = .std.core.Nat; \ (n : Nat) -> Nat = ^ n { Zero => n; S k => n; }",
            1,
            "%index, %input_len",
        ),
        (
            r"Nat = .std.core.Nat; Bool = .std.core.Bool; S = Nat.S; g = \ (b : Bool) (m : Nat) -> Nat = ^ b { False => S m; True => 6; }; \ (n : Nat) -> Nat = { b = ^ n { Zero => Bool.False; S k => Bool.True; }; g b 5 }",
            1,
            "[1 x i8] c\"\\06\"",
        ),
        (
            r"Nat = .std.core.Nat; S = Nat.S; \ (n : Nat) -> Nat = S (^ n { Zero => 5; S k => 5; })",
            1,
            "%carry = phi i64 [ 6, %start ]",
        ),
        (
            r"Nat = .std.core.Nat; \ (n : Nat) -> Nat = ^ n { Zero => 0x112233445566778800aabbccddeeff0011; S k => 0x112233445566778800aabbccddeeff0011; }",
            1,
            "[17 x i8] c\"",
        ),
        (
            r"Nat = .std.core.Nat; \ (n : Nat) -> Nat = { inner = ^ n { Zero => 9; S j => 9; }; ^ n { Zero => inner; S k => inner; } }",
            1,
            "[1 x i8] c\"\\09\"",
        ),
        (
            include_str!("../../book/src/examples/runtime-nat-two-uniform-match.sigmal"),
            2,
            "%a_product = mul i64 %a_digit, 1",
        ),
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        let export = Export::new("uniformNat", arity);
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(expected), "{source}\n{ir}");
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
    let export = Export::new("uniformNat", 1);
    for body in [
        "^ n { Zero => 5; S k => 6; }",
        "^ n { Zero => n; S k => Nat.S k; }",
    ] {
        let source = format!("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = {body}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok(), "{body}");
    }
}

#[test]
fn buffered_nat_export_selects_different_checked_arms() {
    for source in [
        include_bytes!("../../book/src/examples/runtime-nat-choice.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/runtime-nat-choose-input.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/runtime-nat-nested-choice.sigmal").as_slice(),
        b"Nat = .std.core.Nat; \\ (n : Nat) -> Nat = ^ n { Zero => 5; S k => 6; }",
    ] {
        let unit = Compiler::new().check(source).unwrap();
        for target in [Target::Wasm32, Target::X86_64, Target::WindowsX86_64] {
            let export = Export::new("chooseNat", 1);
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains("_is_zero = icmp eq"));
            #[cfg(feature = "llvm")]
            if target != Target::WindowsX86_64 {
                assert!(!export.nat_object(&unit, target).unwrap().is_empty());
            }
        }
    }
    let two = include_bytes!("../../book/src/examples/runtime-nat-two-choice.sigmal");
    let unit = Compiler::new().check(two).unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        let export = Export::new("chooseTwo", 2);
        assert!(
            export
                .nat_ir(&unit, target)
                .unwrap()
                .contains("_is_zero = icmp eq")
        );
        #[cfg(feature = "llvm")]
        assert!(!export.nat_object(&unit, target).unwrap().is_empty());
    }
}

#[test]
fn buffered_nat_choices_reuse_shared_open_arms() {
    for zero_uses_fold in [false, true] {
        let mut source = String::from(
            r"Nat = .std.core.Nat; S = Nat.S;
        add = \ (a : Nat) (b : Nat) -> Nat = ^ b { Zero => a; S k => S (add a k); };
        \ (n : Nat) -> Nat = { p0 = S n; ",
        );
        for i in 1..=20 {
            let previous = i - 1;
            let zero = if zero_uses_fold {
                format!("add p{previous} n")
            } else {
                format!("p{previous}")
            };
            source.push_str(&format!(
                "p{i} = ^ n {{ Zero => {zero}; S k => add p{previous} k; }}; "
            ));
        }
        source.push_str("p20 }");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        let ir = Export::new("sharedChoices", 1)
            .nat_ir(&unit, Target::X86_64)
            .unwrap();
        assert_eq!(ir.matches("_is_zero = icmp eq").count(), 20);
    }
}

#[test]
fn buffered_nat_choices_reuse_shared_carried_folds() {
    let mut source = String::from(
        r"Nat = .std.core.Nat; S = Nat.S;
        add = \ (a : Nat) (b : Nat) -> Nat = ^ a { Zero => b; S k => S (add k b); };
        \ (n : Nat) -> Nat = { p0 = S n; ",
    );
    for i in 1..=20 {
        let previous = i - 1;
        source.push_str(&format!(
            "p{i} = ^ n {{ Zero => add p{previous} n; S k => add p{previous} k; }}; "
        ));
    }
    source.push_str("p20 }");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let ir = Export::new("sharedCarried", 1)
        .nat_ir(&unit, Target::X86_64)
        .unwrap();
    assert_eq!(ir.matches("_is_zero = icmp eq").count(), 20);
}

#[test]
fn buffered_nat_export_lowers_only_checked_predecessor() {
    let source = include_bytes!("../../book/src/examples/runtime-nat-pred.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let export = Export::new("runtimePred", 1);
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert!(ir.contains("%sum = sub i64 %digit, %carry"));
        assert!(ir.contains("%next_carry = lshr i64 %sum, 63"));
        assert!(ir.contains("%last_result = load i8"));
        assert!(ir.contains("%result_len = phi"));
        #[cfg(feature = "llvm")]
        assert!(!export.nat_object(&unit, target).unwrap().is_empty());
    }
    let prefix = r"Nat = .std.core.Nat; pred = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => k; }; ";
    for body in ["pred n", "^ n { Zero => pred n; S k => pred n; }"] {
        let source = format!("{prefix}\\ (n : Nat) -> Nat = {body}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok(), "{body}");
    }
    for body in [
        "^ n { Zero => 1; S k => k; }",
        "^ n { Zero => 0; S k => n; }",
        "^ n { Zero => 0; S k => Nat.S k; }",
    ] {
        let source = format!("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = {body}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok(), "{body}");
    }
    for body in ["pred (pred n)", "pred (pred (pred n))"] {
        let source = format!("{prefix}\\ (n : Nat) -> Nat = {body}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok(), "{body}");
    }
}

#[test]
fn buffered_nat_export_adds_after_checked_predecessor() {
    for (source, carry) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-pred-plus1.sigmal").as_slice(),
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-pred-plus2.sigmal").as_slice(),
            2,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-pred-plus256.sigmal").as_slice(),
            256,
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("runtimePredPlus", 1);
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(&format!(
                "%initial_carry = select i1 %nonempty, i64 {}, i64 {carry}",
                carry - 1
            )));
            assert!(ir.contains("%copy_more = icmp ult"));
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
}

#[test]
fn buffered_nat_export_lowers_checked_product_only() {
    let source = include_str!("../../book/src/examples/runtime-nat-mul.sigmal");
    let export = Export::new("runtimeMul", 2);
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert!(ir.contains(&format!("%scratch_needed = add {width} %a_len, %b_len")));
        assert!(ir.contains("%partial = mul i32 %a_digit, %b_digit"));
        assert!(!ir.contains("call "));
    }
    let swapped = format!(
        "{}\\ (a : Nat) (b : Nat) -> Nat = mul b a",
        source.trim_end().strip_suffix("mul").unwrap()
    );
    for variant in [
        source.replace("add a (mul a k)", "add (mul a k) a"),
        swapped,
    ] {
        let unit = Compiler::new().check(variant.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_ok());
    }
    for modified in [
        source.replace("Zero => 0;", "Zero => 1;"),
        source.replace("add a (mul a k)", "add a (add a (mul a k))"),
        source.replace("add a (mul a k)", "add b (mul a k)"),
        source.replace("add a (mul a k)", "add k (mul a k)"),
        source.replace("S (add a k)", "S (S (add a k))"),
    ] {
        let unit = Compiler::new().check(modified.as_bytes()).unwrap();
        assert!(export.nat_ir(&unit, Target::X86_64).is_err());
    }
}

#[test]
fn buffered_nat_export_lowers_checked_subtraction_only() {
    let source = include_bytes!("../../book/src/examples/runtime-nat-sub.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let export = Export::new("runtimeSub", 2);
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert!(ir.contains("%with_borrow = sub i32 %difference, %borrow"));
        assert!(ir.contains("%subtraction_length = select i1 %underflow"));
        #[cfg(feature = "llvm")]
        assert!(!export.nat_object(&unit, target).unwrap().is_empty());
    }
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/runtime-nat-sub-swap.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert!(ir.contains("%left_ptr = getelementptr i8, ptr %b"));
        #[cfg(feature = "llvm")]
        assert!(!export.nat_object(&unit, target).unwrap().is_empty());
    }
    let zero_seed = include_str!("../../book/src/examples/runtime-nat-sub.sigmal")
        .replace("Zero => a;", "Zero => 0;");
    let unit = Compiler::new().check(zero_seed.as_bytes()).unwrap();
    assert!(export.nat_ir(&unit, Target::X86_64).is_ok());
    let double_step = include_str!("../../book/src/examples/runtime-nat-sub.sigmal")
        .replace("S k => pred (sub a k);", "S k => pred (pred (sub a k));");
    let unit = Compiler::new().check(double_step.as_bytes()).unwrap();
    assert!(export.nat_ir(&unit, Target::X86_64).is_err());
}

#[test]
fn buffered_nat_export_adds_after_checked_two_input_results() {
    for (source, producer, carry) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-sub-plus1.sigmal").as_slice(),
            "%with_borrow = sub i32",
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-mul-plus1.sigmal").as_slice(),
            "%partial = mul i32",
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-sub-swap-plus1.sigmal").as_slice(),
            "%left_ptr = getelementptr i8, ptr %b",
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-mul-plus511.sigmal").as_slice(),
            "%partial = mul i32",
            511,
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("runtimePost", 2);
        for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains(producer));
            assert!(ir.contains(&format!("%post_carry = phi i64 [ {carry}, %complete ]")));
            assert!(ir.contains(&format!("%fits = icmp ule {width} %post_i, %output_cap")));
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
}

#[test]
fn buffered_nat_export_lowers_closed_constants() {
    for (source, length) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-constant0.sigmal").as_slice(),
            0,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-constant5.sigmal").as_slice(),
            1,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-constant64.sigmal").as_slice(),
            8,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-constant300.sigmal").as_slice(),
            301,
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        for (target, width) in [(Target::X86_64, "i64"), (Target::Wasm32, "i32")] {
            let ir = Export::new("constantNat", 1).nat_ir(&unit, target).unwrap();
            assert!(ir.contains(&format!("%has_input = icmp ult {width} %index, {length}")));
            assert!(ir.contains("%carry = phi i64 [ 0, %start ]"));
        }
    }
    let export = Export::new("constantNat", 1);
    for (source, length) in [
        ("Nat.S 0", 1),
        ("256", 2),
        ("Nat.S 18446744073709551615", 9),
        ("0x100000000000000000000000000000000", 17),
    ] {
        let source = format!("Nat = .std.core.Nat; \\ (n : Nat) -> Nat = {source}");
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        let ir = export.nat_ir(&unit, Target::X86_64).unwrap();
        assert!(ir.contains(&format!("%has_input = icmp ult i64 %index, {length}")));
        if source.ends_with("= 256") {
            assert!(ir.contains("[2 x i8] c\"\\00\\01\""));
        }
    }
    let source = "Nat = .std.core.Nat; f = \\ (n : Nat) -> Nat = ^ n { Zero => 5; S k => f k; }; f";
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    assert!(export.nat_ir(&unit, Target::X86_64).is_err());
}

#[test]
fn buffered_nat_export_lowers_checked_affine_folds() {
    for (source, seed, stride) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-double.sigmal").as_slice(),
            0,
            2,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-triple5.sigmal").as_slice(),
            5,
            3,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-stride257.sigmal").as_slice(),
            0,
            257,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-twice.sigmal").as_slice(),
            0,
            2,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-fourfold.sigmal").as_slice(),
            0,
            4,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-three-plus1.sigmal").as_slice(),
            1,
            3,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-nine-plus20.sigmal").as_slice(),
            20,
            9,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-four-plus2.sigmal").as_slice(),
            2,
            4,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-plus-max.sigmal").as_slice(),
            u64::MAX,
            1,
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let ir = Export::new("linearNat", 1)
            .nat_ir(&unit, Target::X86_64)
            .unwrap();
        assert!(ir.contains(&format!("%carry = phi i64 [ {seed}, %start ]")));
        assert!(ir.contains(&format!("%product = mul i64 %digit, {stride}")));
    }
    let shifted = r"Nat = .std.core.Nat;
        S = Nat.S;
        f = \ (n : Nat) -> Nat = ^ n {
            Zero => 5;
            S k => S (S (S (f k)));
        };
        \ (n : Nat) -> Nat = S (f (S n))";
    let unit = Compiler::new().check(shifted.as_bytes()).unwrap();
    let ir = Export::new("shifted", 1)
        .nat_ir(&unit, Target::X86_64)
        .unwrap();
    assert!(ir.contains("%carry = phi i64 [ 9, %start ]"));
    assert!(ir.contains("%product = mul i64 %digit, 3"));

    let seed = r"Nat = .std.core.Nat;
        S = Nat.S;
        f = \ (n : Nat) -> Nat = ^ n {
            Zero => 18446744073709551615;
            S k => S (f k);
        };
        f";
    let unit = Compiler::new().check(seed.as_bytes()).unwrap();
    let export = Export::new("seed", 1);
    assert!(
        export
            .nat_ir(&unit, Target::X86_64)
            .unwrap()
            .contains("%carry = phi i64 [ 18446744073709551615, %start ]")
    );
    for source in [
        format!(
            "{}\\ (n : Nat) -> Nat = S (f n)",
            seed.strip_suffix('f').unwrap()
        ),
        seed.replace("18446744073709551615", "18446744073709551616"),
    ] {
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        assert!(
            export
                .nat_ir(&unit, Target::X86_64)
                .unwrap()
                .contains("@seed.nat_op_")
        );
    }

    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/runtime-nat-wide-scale.sigmal"
        ))
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = export.nat_ir(&unit, target).unwrap();
        assert_eq!(
            ir.lines()
                .filter(
                    |line| line.starts_with("define internal ") && line.contains("@seed.nat_op_")
                )
                .count(),
            4
        );
    }

    let near_max = r"Nat = .std.core.Nat;
        S = Nat.S;
        advance = \ (n : Nat) (count : Nat) -> Nat = ^ count {
            Zero => n; S k => S (advance n k);
        };
        a = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => advance (a k) 256; };
        b = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => advance (b k) 255; };
        \ (n : Nat) -> Nat = a (a (a (b (advance 0 n))))";
    let unit = Compiler::new().check(near_max.as_bytes()).unwrap();
    assert!(
        export
            .nat_ir(&unit, Target::X86_64)
            .unwrap()
            .contains("%product = mul i64 %digit, 4278190080")
    );

    for (source, carry) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-square.sigmal").as_slice(),
            None,
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-square-plus511.sigmal").as_slice(),
            Some(511),
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(ir.contains("%b = getelementptr i8, ptr %a,"));
            assert!(ir.contains("%b_len = add"));
            assert!(ir.contains("%partial = mul i32 %a_digit, %b_digit"));
            assert!(
                !ir.lines()
                    .find(|line| line.starts_with("define i32 "))
                    .unwrap()
                    .contains("ptr %b")
            );
            assert_eq!(
                ir.contains("%post_carry = phi i64 [ 511, %complete ]"),
                carry.is_some()
            );
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }

    let triangular = r"Nat = .std.core.Nat;
        S = Nat.S;
        add = \ (a : Nat) (b : Nat) -> Nat = ^ b { Zero => a; S k => S (add a k); };
        tri = \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => add n (tri k); };
        tri";
    let unit = Compiler::new().check(triangular.as_bytes()).unwrap();
    assert!(export.nat_ir(&unit, Target::X86_64).is_err());

    let predecessor = r"Nat = .std.core.Nat;
        S = Nat.S;
        \ (n : Nat) -> Nat = ^ n { Zero => 0; S k => S (S k); }";
    let unit = Compiler::new().check(predecessor.as_bytes()).unwrap();
    assert!(export.nat_ir(&unit, Target::X86_64).is_ok());
}

#[test]
fn buffered_nat_export_combines_one_checked_result_with_inputs() {
    for (source, arity, expected) in [
        (
            include_bytes!("../../book/src/examples/runtime-nat-product-affine.sigmal").as_slice(),
            2,
            [
                "%post_from_input, 2",
                "%post_a_digit, 3",
                "%post_b_digit, 1",
            ],
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-sub-affine.sigmal").as_slice(),
            2,
            [
                "%post_from_input, 1",
                "%post_a_digit, 0",
                "%post_b_digit, 1",
            ],
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-sub-swap-affine.sigmal").as_slice(),
            2,
            [
                "%post_from_input, 1",
                "%post_a_digit, 1",
                "%post_b_digit, 0",
            ],
        ),
        (
            include_bytes!("../../book/src/examples/runtime-nat-square-affine.sigmal").as_slice(),
            1,
            [
                "%post_from_input, 1",
                "%post_a_digit, 1",
                "%post_b_digit, 0",
            ],
        ),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("composedNat", arity);
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = export.nat_ir(&unit, target).unwrap();
            for piece in expected {
                assert!(ir.contains(piece), "missing {piece}");
            }
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
}

#[test]
fn buffered_nat_export_plans_nested_checked_operations() {
    for source in [
        include_bytes!("../../book/src/examples/runtime-nat-abs-difference.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/runtime-nat-nested-product.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/runtime-nat-nested-pred.sigmal").as_slice(),
        include_bytes!("../../book/src/examples/runtime-nat-products-sub.sigmal").as_slice(),
    ] {
        let unit = Compiler::new().check(source).unwrap();
        let export = Export::new("plannedNat", 2);
        for target in [Target::X86_64, Target::Wasm32] {
            let ir = export.nat_ir(&unit, target).unwrap();
            assert!(
                ir.lines()
                    .filter(|line| line.starts_with("define internal i"))
                    .count()
                    >= 2
            );
            assert!(ir.contains("%slot"));
            #[cfg(feature = "llvm")]
            assert!(!export.nat_object(&unit, target).unwrap().is_empty());
        }
    }
}
