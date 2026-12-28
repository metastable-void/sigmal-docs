// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Operation, Scalar::*, Startup};

const SERVER: &str = include_str!("../../book/src/examples/serve.sigmal");
const ZERO_SCAN: &str = include_str!("../../book/src/examples/bounded-zero-scan.sigmal");
const WORD_NAT: &str = include_str!("../../book/src/examples/repeat-word-nat.sigmal");

#[test]
fn two_word_backed_folds_supply_ordered_repeat_state() {
    let entry = Compiler::new().check(WORD_NAT.as_bytes()).unwrap();
    let binding = Export::new("repeatFold", 2)
        .with_operations(&[("again", Operation::Repeat)])
        .unwrap();
    let ir = binding.llvm_ir(&entry).unwrap();
    assert!(ir.contains("nat_test"));
    assert!(ir.contains("choice_join"));
    assert!(ir.contains("%state0 = phi i32 [ %arg0, %entry ], [ %choice_value0, %nat_done2 ]"));
    assert!(ir.contains("%state1 = phi i32 [ %arg1, %entry ], [ %nat_acc2, %nat_done2 ]"));
    assert!(ir.contains("nat_done2:\n  br label %repeat"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&entry, target).unwrap();
    }
    let predecessor = WORD_NAT.replace(
        "S k => wrapAdd (twice k) 2;",
        "S k => ^ k { Zero => 1; S _ => wrapAdd (twice k) 2; };",
    );
    assert_ne!(predecessor, WORD_NAT);
    let entry = Compiler::new().check(predecessor.as_bytes()).unwrap();
    let ir = binding.llvm_ir(&entry).unwrap();
    assert!(ir.contains("icmp ne i64 %nat_i1, 0"));
}

#[test]
fn a_bounded_scan_loops_only_after_a_nonzero_byte() {
    let entry = Compiler::new().check(ZERO_SCAN.as_bytes()).unwrap();
    let binding = Export::new("scanZero", 2)
        .with_operations(&[("load", Operation::LoadU8), ("again", Operation::Repeat)])
        .unwrap();
    let ir = binding.llvm_ir(&entry).unwrap();
    assert_eq!(ir.matches("load i8").count(), 1);
    assert_eq!(ir.matches("phi i32").count(), 2);
    assert!(ir.contains("icmp ult i32"));
    assert!(ir.contains("icmp eq i32"));
    assert!(ir.contains("br label %repeat"));
    let missing_repeat = Export::new("scanZero", 2)
        .with_operations(&[("load", Operation::LoadU8)])
        .unwrap()
        .llvm_ir(&entry)
        .unwrap_err();
    assert_eq!(missing_repeat.kind, ErrorKind::Unsupported);
    assert!(
        missing_repeat.message.contains("exact operation record"),
        "{missing_repeat}"
    );
    let proof = include_str!("../../book/src/examples/bounded-zero-scan-proof.sigmal");
    let mut compiler = Compiler::new();
    compiler.add_unit("scan", ZERO_SCAN.as_bytes()).unwrap();
    compiler.check(proof.as_bytes()).unwrap();
    let wrong = proof.replace(
        "two_steps : Eq (run 2 5 0) (&{ result = 1; loads = 2; })",
        "two_steps : Eq (run 2 5 0) (&{ result = 1; loads = 3; })",
    );
    assert_ne!(wrong, proof);
    assert_eq!(
        compiler.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_pure_handler_observes_one_step_and_the_runtime_binding_can_repeat_it() {
    let proof = include_bytes!("../../book/src/examples/serve-proof.sigmal");
    let mut compiler = Compiler::new();
    compiler.add_unit("serve", SERVER.as_bytes()).unwrap();
    compiler.check(proof).unwrap();
    let mut bad = Compiler::new();
    let no_close = SERVER.replace(r"io.closeOne c \ (_ : Unit) -> R =", "");
    bad.add_unit("serve", no_close.as_bytes()).unwrap();
    assert_eq!(bad.check(proof).unwrap_err().kind, ErrorKind::Invalid);

    let entry = compiler.check(b".serve").unwrap();
    let bind = || {
        Export::new("serve", 1)
            .with_operations(&[("acceptOne", Operation::CallbackU32(0))])
            .unwrap()
            .with_callback("handleOne", &[U32, U32], U32)
            .unwrap()
            .with_callback("closeOne", &[U32], Unit)
            .unwrap()
    };
    assert!(bind().llvm_ir(&entry).is_err());
    assert!(
        bind()
            .with_call("again", &[U32], U32)
            .unwrap()
            .llvm_ir(&entry)
            .is_err()
    );
    let ir = bind()
        .with_operation("again", Operation::Repeat)
        .unwrap()
        .llvm_ir(&entry)
        .unwrap();
    assert_eq!(ir.matches("call ").count(), 3);
    assert_eq!(ir.matches("phi i32").count(), 1);
    assert!(!ir.contains("@again"));
    assert!(ir.contains("call void %ptr4(ptr %ptr5, i32 %import)"));
}

#[test]
fn a_call_can_resume_directly_at_the_next_step() {
    let source = br"&{ U32; eqWord; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R)
          (io : &{ again : U32 -> R; read : U32 -> (U32 -> R) -> R; })
          (x : U32) -> R = ^ eqWord x 0 { True => done x; False => io.read x io.again; }";
    let entry = Compiler::new().check(source).unwrap();
    let ir = Export::new("drive", 1)
        .with_operations(&[
            ("read", Operation::CallU32(1)),
            ("again", Operation::Repeat),
        ])
        .unwrap()
        .llvm_ir(&entry)
        .unwrap();
    assert!(ir.contains("call i32 @read(i32 %state0)"));
    assert!(ir.contains("[ %import, %b0 ]"));
}

#[test]
fn a_stateless_restart_needs_no_arguments_or_host_call() {
    let entry = Compiler::new()
        .check(br"\ (R : $ { 0 }) (_ : .machine.U32 -> R) (ops : &{ again : R; }) -> R = ops.again")
        .unwrap();
    let bind = Export::new("run", 0)
        .with_operations(&[("again", Operation::Repeat)])
        .unwrap();
    Startup::Linux.validate(&bind).unwrap();
    let ir = bind.llvm_ir(&entry).unwrap();
    assert!(!ir.contains("call ") && !ir.contains("ret "));
    assert!(ir.contains("br label"));
}

#[test]
fn the_restart_takes_every_scalar_in_the_declared_order() {
    let src = r"&{ Float64; U8; } = .machine;
        \ (R : $ { 0 }) (done : U8 -> R) (io : &{ again : U8 -> Float64 -> R; })
          (i : U8) (_ : Float64) -> R = done i";
    let bind = Export::new("step", 2)
        .with_scalars(&[U8, Float64], U8)
        .unwrap()
        .with_operation("again", Operation::Repeat)
        .unwrap();
    for ty in [
        "Float64 -> U8 -> R",
        "U8 -> R",
        "U8 -> Float64 -> (U8 -> R) -> R",
    ] {
        let entry = Compiler::new()
            .check(src.replace("U8 -> Float64 -> R", ty).as_bytes())
            .unwrap();
        assert_eq!(
            bind.llvm_ir(&entry).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    let entry = Compiler::new().check(src.as_bytes()).unwrap();
    bind.llvm_ir(&entry).unwrap();
    assert!(
        Export::new("x", 0)
            .with_operations(&[("again", Operation::Repeat), ("again", Operation::LoadU8)])
            .is_err()
    );
    assert!(
        Export::new("x", 0)
            .with_operations(&[("again", Operation::LoadU8), ("again", Operation::Repeat)])
            .is_err()
    );
}
