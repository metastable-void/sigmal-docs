// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{
    Compiler, ErrorKind, Export,
    Operation::{self, *},
};

const DELTA: &str = include_str!("../../book/src/examples/store-delta.sigmal");
const SECOND: &str = include_str!("../../book/src/examples/read-second.sigmal");
const PROOF: &[u8] = include_bytes!("../../book/src/examples/machine-proof.sigmal");

fn model(delta: &str, second: &str) -> Compiler {
    let mut compiler = Compiler::new();
    compiler.add_unit("delta", delta.as_bytes()).unwrap();
    compiler.add_unit("second", second.as_bytes()).unwrap();
    compiler
}

#[test]
fn both_read_results_and_state_changes_matter() {
    model(DELTA, SECOND).check(PROOF).unwrap();
    for wrong in [
        DELTA.replace("ram.store 0", "ram.store 1"),
        DELTA.replace("(widen after)", "(widen before)"),
    ] {
        let error = model(&wrong, SECOND).check(PROOF).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(&PROOF[error.span], b"Eq.Refl Result (run 4 (initial old))");
    }
    for body in [
        "take done",
        r"take \ (v : U32) -> R = take \ (_ : U32) -> R = done v",
    ] {
        let wrong = SECOND.replace(r"take \ (_ : U32) -> R = take done", body);
        let error = model(DELTA, &wrong).check(PROOF).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(&PROOF[error.span], b"Eq.Refl Seen (consume a b 0)");
    }
}

const VISIT: &str = include_str!("../../book/src/examples/visit-byte.sigmal");

#[test]
fn memory_requests_have_an_explicit_byte_width_and_no_alias_promise() {
    let compiler = Compiler::new();
    let ram = compiler.check(DELTA.as_bytes()).unwrap();
    let export = Export::new("store_delta", 0);
    let bind =
        |ops: &[(&'static str, Operation)]| export.with_operations(ops).unwrap().llvm_ir(&ram);
    let ir = bind(&[("load", LoadU8), ("store", StoreU8)]).unwrap();
    let reordered = DELTA.replace(
        "    load : U32 -> (U8 -> R) -> R;\n    store : U32 -> U8 -> (Unit -> R) -> R;",
        "    store : U32 -> U8 -> (Unit -> R) -> R;\n    load : U32 -> (U8 -> R) -> R;",
    );
    assert_ne!(reordered, DELTA);
    let swapped = compiler.check(reordered.as_bytes()).unwrap();
    let same = export
        .with_operations(&[("load", LoadU8), ("store", StoreU8)])
        .unwrap();
    assert_eq!(ir, same.llvm_ir(&swapped).unwrap());
    let (before, after) = ir.split_once("store i8 42").unwrap();
    for part in [before, after] {
        assert_eq!(part.matches("load i8").count(), 1);
        assert!(part.contains("getelementptr i8, ptr %ptr0"));
    }
    assert!(before.contains("getelementptr i8, ptr %ptr1"));
    assert!(!ir.contains("noalias") && !ir.contains("inbounds"));
    let reversed = bind(&[("store", StoreU8), ("load", LoadU8)]).unwrap();
    assert_eq!(reversed.matches("getelementptr i8, ptr %ptr1").count(), 2);
    for ops in [
        [("load", CallU32(1)), ("store", StoreU8)],
        [("load", LoadU8), ("store", CallbackU32(2))],
        [("load", StoreU8), ("store", LoadU8)],
    ] {
        assert_eq!(bind(&ops).unwrap_err().kind, ErrorKind::Unsupported);
    }
}

#[test]
fn mixed_bindings_keep_parameter_order_and_check_the_complete_abi() {
    let compiler = Compiler::new();
    let visit = compiler.check(VISIT.as_bytes()).unwrap();
    let ops = [("visit", CallbackU32(2)), ("load", LoadU8)];
    let binding = Export::new("probe", 2).with_operations(&ops).unwrap();
    let ir = binding.llvm_ir(&visit).unwrap();
    assert!(ir.contains("@probe(ptr %ptr0, ptr %ptr1, ptr %ptr2, i32 %arg0, i32 %arg1)"));
    assert_eq!(ir.matches("zext i32 %arg0 to i64").count(), 2);
    let (before, after) = ir
        .split_once("call i32 %ptr0(ptr %ptr1, i32 %arg0, i32 ")
        .unwrap();
    assert!(before.contains("br i1"));
    for part in [before, after] {
        assert!(part.contains("getelementptr i8, ptr %ptr2"));
        assert!(part.contains("load i8"));
    }
    let export = Export::new("probe", 0);
    for n in [64, usize::MAX] {
        assert!(export.with_operations(&[("x", CallbackU32(n))]).is_err());
        assert!(Export::new("f", n).with_operations(&ops).is_err());
    }
    assert!(export.with_operations(&[("x", CallbackU32(63))]).is_ok());
    assert!(Export::new("probe", 61).with_operations(&ops).is_ok());
    assert!(Export::new("probe", 62).with_operations(&ops).is_err());
    assert!(
        export
            .with_operations(&[("x", LoadU8), ("x", CallU32(0))])
            .is_err()
    );
    assert!(
        Export {
            import_u32: Some("foo"),
            ..export
        }
        .with_operations(&ops)
        .is_err()
    );
    let named = compiler
        .check(VISIT.replace("visit", "訪問").as_bytes())
        .unwrap();
    let local = Export::new("probe", 2)
        .with_operations(&[("訪問", CallbackU32(2)), ("load", LoadU8)])
        .unwrap();
    assert_eq!(local.llvm_ir(&named).unwrap(), ir);
    assert!(local.llvm_ir(&visit).is_err());
}

#[test]
fn both_branches_resume_with_one_byte_or_with_unit() {
    let source = include_bytes!("../../book/src/examples/byte-views.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("simulate", 1)
        .with_operations(&[("get", LoadU8), ("put", StoreU8), ("send", CallbackU32(2))])
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("select i1").count(), 4);
    assert_eq!(ir.matches("phi i8").count(), 4);
    assert_eq!(ir.matches("store i8").count(), 8);
    assert_eq!(ir.matches("phi ").count(), 4);
    assert_eq!(ir.matches("ret i32").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        entry.object(&unit, target).unwrap();
    }
}

#[test]
fn a_callback_can_share_a_continuation_with_a_direct_call() {
    let source = br"&{ U32; eqWord; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (ops : &{
            linked : (U32 -> R) -> R;
            supplied : (U32 -> R) -> R;
        }) (x : U32) -> R = ^ eqWord x 0 {
            True => ops.linked done;
            False => ops.supplied done;
        }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("pick", 1)
        .with_operations(&[("linked", CallU32(0)), ("supplied", CallbackU32(0))])
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert!(ir.contains("call i32 @linked()"));
    assert!(ir.contains("call i32 %ptr0(ptr %ptr1)"));
    assert_eq!(ir.matches("phi i32").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        entry.object(&unit, target).unwrap();
    }
}

#[cfg(feature = "llvm")]
#[test]
fn plain_relink_preserves_the_entrys_callback_table() {
    use sigmal::{LinkInput, Target};
    let unused = SECOND.replace(r"take \ (_ : U32) -> R = take done", "done 7");
    assert_ne!(unused, SECOND);
    for (name, arity, source, ops) in [
        ("read_second", 0, SECOND, &[("read", CallbackU32(0))][..]),
        ("unused", 0, &unused, &[("read", CallbackU32(0))]),
        (
            "observe",
            2,
            VISIT,
            &[("visit", CallbackU32(2)), ("load", LoadU8)],
        ),
    ] {
        let program = Compiler::new().check(source.as_bytes()).unwrap();
        let entry = Export::new(name, arity).with_operations(ops).unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            let object = entry.object(&program, target).unwrap();
            let inputs = [LinkInput {
                key: "entry",
                bytes: Some(&object),
            }];
            // The same entry and compiler supply both inputs.
            let first = unsafe { entry.link(&program, target, &[]) }.unwrap();
            let saved = unsafe { sigmal::link_objects(target, name, &inputs) }.unwrap();
            assert_eq!(saved, first);
            if target == Target::Wasm32 {
                let name = b"__indirect_function_table";
                assert!(saved.windows(name.len()).any(|part| part == name));
            }
        }
    }
}

#[test]
fn one_ignored_parameter_can_accept_different_reply_types() {
    let source = br"&{ U8; U32; eqWord; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (ops : &{
            read : (U32 -> R) -> R;
            load : U32 -> (U8 -> R) -> R;
        }) (x : U32) -> R = {
            ignore = \ (A : $ { 0 }) (_ : A) -> R = done 7;
            ^ eqWord x 0 { True => ops.load 0 (ignore U8); False => ops.read (ignore U32); }
        }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("probe", 1)
        .with_operations(&[("load", LoadU8), ("read", CallbackU32(0))])
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("ret i32 7").count(), 2);
    assert!(ir.contains("load i8"));
    assert!(ir.contains("call i32 %ptr1(ptr %ptr2)"));
    assert!(!ir.contains("phi "));
}
