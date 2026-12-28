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

const PATCH: &str = include_str!("../../book/src/examples/fold-patch.sigmal");
const CHOICE: &str = include_str!("../../book/src/examples/fold-choice.sigmal");
const RAM_FOLD_BOUNDS: &str = include_str!("../../book/src/examples/ram-fold-bounds.sigmal");

#[test]
fn a_ram_fold_accepts_word_backed_bounds_and_seed() {
    let unit = Compiler::new().check(RAM_FOLD_BOUNDS.as_bytes()).unwrap();
    let binding = Export::new("ramFoldBounds", 3)
        .with_operations(&[("scan", FoldU8)])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("%start0 = zext i32 %nat_acc"));
    assert!(ir.contains("%len0 = zext i32 %nat_acc"));
    assert!(ir.contains("phi i32 [ %nat_acc"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::X86_64, sigmal::Target::Wasm32] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn the_pure_patch_model_observes_both_folds_and_the_store() {
    let check = |source: &str| {
        let mut compiler = Compiler::new();
        compiler.add_unit("patch", source.as_bytes()).unwrap();
        compiler.check(include_bytes!(
            "../../book/src/examples/fold-patch-proof.sigmal"
        ))
    };
    check(PATCH).unwrap();
    for wrong in [
        PATCH.replace("after before", "after after"),
        PATCH.replace("store 0", "store 1"),
        PATCH.replace(
            "True => done before",
            r"True => ram.store 0 1 \ (_ : Unit) -> R = done before",
        ),
    ] {
        assert_eq!(check(&wrong).unwrap_err().kind, ErrorKind::Invalid);
    }
}

#[test]
fn a_fold_is_one_pointer_and_each_request_names_its_range() {
    let c = Compiler::new();
    let unit = c.check(PATCH.as_bytes()).unwrap();
    let ops = [("scan", FoldU8), ("store", StoreU8)];
    let export = Export::new("patchDelta", 3);
    let bound = export.with_operations(&ops).unwrap();
    let ir = bound.llvm_ir(&unit).unwrap();
    assert!(ir.contains("@patchDelta(ptr %ptr0, ptr %ptr1, i32 %arg0, i32 %arg1, i32 %arg2)"));
    let (before, after) = ir.split_once("store i8").unwrap();
    for section in [before, after] {
        assert!(section.contains("zext i32 %arg0 to i64"));
        assert!(section.contains("zext i32 %arg1 to i64"));
        assert!(section.contains("getelementptr i8, ptr %ptr0, i64"));
        assert!(section.contains("icmp ult i64"));
        assert!(section.contains("load i8"));
    }
    assert!(!ir.contains("noalias") && !ir.contains("inbounds"));
    let wrong = export
        .with_operations(&[("scan", LoadU8), ("store", StoreU8)])
        .unwrap();
    assert_eq!(
        wrong.llvm_ir(&unit).unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert!(Export::new("f", 62).with_operations(&ops).is_ok());
    assert!(Export::new("f", 63).with_operations(&ops).is_err());
}

#[test]
fn a_common_continuation_joins_the_actual_loop_exit_blocks() {
    let c = Compiler::new();
    let binding = Export::new("mix", 3)
        .with_operations(&[("read", FoldU8), ("fetch", CallbackU32(1))])
        .unwrap();
    let unit = c.check(CHOICE.as_bytes()).unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("phi i32 [ %acc0, %done0 ], [ %import1, %no0 ]"));
    assert!(ir.contains("phi i32 [ %acc2, %done2 ], [ %acc3, %done3 ]"));
    assert_eq!(ir.matches("load i8").count(), 3);
}

#[test]
fn a_branch_local_reply_can_feed_the_last_fold_or_store() {
    let src = CHOICE.replace(
        "ops.read 0 n add seed finish",
        r"ops.fetch n \ (len : U32) -> R = ops.read 0 len add seed finish",
    );
    let binding = Export::new("mix", 3)
        .with_operations(&[("read", FoldU8), ("fetch", CallbackU32(1))])
        .unwrap();
    let unit = Compiler::new().check(src.as_bytes()).unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert!(ir.contains("%len1 = zext i32 %import to i64"));
    assert!(ir.contains("phi i32 [ %acc1, %done1 ], [ %import2, %no0 ]"));
    assert_eq!(ir.matches("ret i32").count(), 1);

    let src = br"&{ U8; U32; eqWord; } = .machine;
        Unit = .std.core.Unit;
        \ (R : $ { 0 }) (done : U32 -> R) (io : &{
            get : U32 -> (U8 -> R) -> R;
            put : U32 -> U8 -> (Unit -> R) -> R;
        }) (x : U32) -> R = {
            finish = \ (_ : Unit) -> R = done x;
            ^ eqWord x 0 {
                True => io.get 1 \ (b : U8) -> R = io.put 2 b finish;
                False => io.put 3 4 finish;
            }
        }";
    let ops = Export::new("write", 1)
        .with_operations(&[("get", LoadU8), ("put", StoreU8)])
        .unwrap();
    let stores = Compiler::new().check(src).unwrap();
    let ir = ops.llvm_ir(&stores).unwrap();
    assert!(ir.contains("store i8 %import, ptr %addr1"));
    assert!(ir.contains("store i8 4, ptr %addr2"));
    assert_eq!(ir.matches("ret i32").count(), 1);
    assert!(!ir.contains("phi "));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        binding.object(&unit, target).unwrap();
        ops.object(&stores, target).unwrap();
    }
}

#[test]
fn nested_folds_pass_replies_from_the_loop_exits_and_stores_return_unit() {
    let source = br"&{ U8; U32; eqWord; wrapAdd; widen; } = .machine;
        Unit = .std.core.Unit;
        \ (R : $ { 0 }) (done : U32 -> R) (io : &{
            scan : U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R;
            put : U32 -> U8 -> (Unit -> R) -> R;
        }) (x : U32) -> R = {
            add = \ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b);
            finish = \ (v : U32) -> R = {
                after = \ (_ : Unit) -> R = done v;
                ^ eqWord v 0 {
                    True => io.put 0 1 after;
                    False => ^ eqWord v 1 {
                        True => io.put 0 2 after;
                        False => io.put 0 3 after;
                    };
                }
            };
            ^ eqWord x 0 {
                True => io.scan 0 0 add 0 finish;
                False => ^ eqWord x 1 {
                    True => io.scan 0 1 add 0 finish;
                    False => io.scan 0 2 add 0 finish;
                };
            }
        }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("count", 1)
        .with_operations(&[("scan", FoldU8), ("put", StoreU8)])
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert!(ir.contains("phi i32 [ %acc0, %done0 ], [ %acc1, %done1 ], [ %acc2, %done2 ]"));
    assert_eq!(ir.matches("store i8").count(), 3);
    assert_eq!(ir.matches("ret i32").count(), 1);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        entry.object(&unit, target).unwrap();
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

#[test]
fn pending_branches_keep_bytes_and_words_separate() {
    let source = br"&{ U8; U32; eqWord; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (ops : &{
            read : (U32 -> R) -> R;
            load : U32 -> (U8 -> R) -> R;
        }) (x : U32) -> R = {
            ignore = \ (A : $ { 0 }) (_ : A) -> R = done 7;
            ^ eqWord x 0 {
                True => ops.read (ignore U32);
                False => ^ eqWord x 1 {
                    True => ops.load 0 (ignore U8);
                    False => ops.load 1 (ignore U8);
                };
            }
        }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("probe", 1)
        .with_operations(&[("load", LoadU8), ("read", CallbackU32(0))])
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("ret i32 7").count(), 2);
    assert_eq!(ir.matches("load i8").count(), 2);
    assert_eq!(ir.matches("phi i8").count(), 1);
    assert!(!ir.contains("phi i32"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        entry.object(&unit, target).unwrap();
    }
}

const BITS: &[u8] = include_bytes!("../../book/src/examples/word-shifts.sigmal");
const READER: &str = include_str!("../../book/src/examples/read-word.sigmal");
const WORD_PROOF: &[u8] = include_bytes!("../../book/src/examples/word-proof.sigmal");

fn words(reader: &str) -> Compiler {
    let mut compiler = Compiler::new();
    compiler.add_unit("bits", BITS).unwrap();
    compiler.add_unit("reader", reader.as_bytes()).unwrap();
    compiler
}

#[test]
fn byte_order_and_rejections_are_observable_in_the_trace() {
    let compiler = words(READER);
    compiler.check(WORD_PROOF).unwrap();
    let checked = compiler.check(READER.as_bytes()).unwrap();
    let ir = Export::new("readWord", 4)
        .with_operations(&[("load", LoadU8), ("fail", CallbackU32(1))])
        .unwrap()
        .llvm_ir(&checked)
        .unwrap();
    assert!(ir.contains("zext i32 %arg1 to i64"));
    assert_eq!(
        ir.matches("getelementptr i8, ptr %ptr0, i64 %offset")
            .count(),
        4
    );
    for wrong in [
        READER.replace("pack d c b a", "pack a b c d"),
        READER.replace("bitAnd i 3", "bitAnd i 0"),
        READER.replace("eqWord order 0", "eqWord (bitAnd order 1) 0"),
        READER.replace("eqWord aligned 0", "eqWord (bitAnd aligned 1) 0"),
        READER.replace("ltWord (wrapSub len i) 4", "ltWord len (wrapAdd i 4)"),
        READER.replace(
            "ram.fail 1 done",
            r"ram.load i \ (_ : U8) -> R = ram.fail 1 done",
        ),
    ] {
        let error = words(&wrong).check(WORD_PROOF).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(WORD_PROOF[error.span].starts_with(b"saw "));
    }
}

#[test]
fn shifts_mask_counts_inside_a_choice_and_share_nested_rotations() {
    let compiler = words(READER);
    let choice = compiler
        .check(
            br"&{ U32; ltWord; shiftLeft; shiftRight; } = .machine;
        \ (x : U32) (n : U32) -> U32 = ^ ltWord x 128 {
            True => shiftLeft x n;
            False => shiftRight x n;
        }",
        )
        .unwrap();
    let entry = Export::new("choose", 2);
    let ir = entry.llvm_ir(&choice).unwrap();
    assert!(ir.contains("select i1"));
    assert_eq!(ir.matches("and i32 %arg1, 31").count(), 2);
    assert!(ir.contains("shl i32 %arg0, %v"));
    assert!(ir.contains("lshr i32 %arg0, %v"));
    let nested = (0..8).fold("x".to_owned(), |x, _| format!("turn ({x}) n"));
    let program = format!(
        r"&{{ U32; }} = .machine; turn = .bits.rotateLeft;
        \ (x : U32) (n : U32) -> U32 = {nested}"
    );
    let turns = compiler.check(program.as_bytes()).unwrap();
    let ir = entry.llvm_ir(&turns).unwrap();
    assert_eq!(ir.matches("shl i32").count(), 8);
    assert_eq!(ir.matches("lshr i32").count(), 8);
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        entry.object(&choice, target).unwrap();
        entry.object(&turns, target).unwrap();
    }
}

#[test]
fn constant_shifts_and_rotations_agree_with_word_arithmetic() {
    let compiler = words(READER);
    let proof = core::str::from_utf8(WORD_PROOF).unwrap();
    let wrong = proof.replace("shiftLeft 1 32", "shiftLeft 1 33");
    assert_eq!(
        compiler.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    for bad in [
        b"&{ shiftLeft; lowByte; } = .machine; shiftLeft (lowByte 7) 1".as_slice(),
        b"&{ shiftRight; lowByte; } = .machine; shiftRight 7 (lowByte 1)",
    ] {
        assert_eq!(compiler.check(bad).unwrap_err().kind, ErrorKind::Invalid);
    }
    for x in [0u32, 1, 0x7fff_ffff, 0x8000_0000, 0x8123_4567, u32::MAX] {
        for n in [0, 1, 31, 32, 33, 63, 64, 0x8000_0000, u32::MAX] {
            let k = n % 32;
            for (operation, result) in [
                (".machine.shiftLeft", x << k),
                (".machine.shiftRight", x >> k),
                (".bits.signedRight", ((x as i32) >> k) as u32),
                (".bits.rotateLeft", x.rotate_left(k)),
                (".bits.rotateRight", x.rotate_right(k)),
            ] {
                let source = format!("{operation} {x} {n}");
                let value = compiler.check(source.as_bytes()).unwrap();
                assert_eq!(value.as_u32(), Some(result), "{source}");
            }
        }
    }
}

#[test]
fn sibling_patterns_reuse_calculations_from_before_their_fields() {
    for pattern in ["W _ => prev", "W b => ^ b { True => prev; False => 0; }"] {
        let mut source = String::from(
            r"&{ U32; wrapAdd; } = .machine;
            Bool = .std.core.Bool;
            Wrap = #{ W(b : Bool); };
            f = \ (w : Wrap) (v : Wrap) -> U32 = {
                a0 : U32 = ^ w { W b => ^ b { True => 1; False => 0; }; };
            ",
        );
        for i in 1..=23 {
            let arm = pattern.replace("prev", &format!("a{}", i - 1));
            source.push_str(&format!(
                "a{i} = wrapAdd (^ w {{ {arm}; }}) (^ v {{ {arm}; }});\n"
            ));
        }
        source.push_str("a23 }; f (Wrap.W Bool.True) (Wrap.W Bool.True)");
        let c = Compiler::new();
        assert_eq!(c.check(source.as_bytes()).unwrap().as_u32(), Some(1 << 23));
    }
}

#[test]
fn a_checksum_reuses_the_word_from_each_of_64_matches() {
    let source = include_bytes!("../../book/src/examples/crc32.sigmal");
    let mut compiler = Compiler::new();
    compiler.add_unit("crc", source).unwrap();
    let ir = compiler
        .check(b".crc")
        .unwrap()
        .llvm_ir("crc32Words", 2)
        .unwrap();
    assert_eq!(ir.matches("select i1").count(), 64);
    assert_eq!(ir.matches("lshr i32").count(), 64);
    for (lo, hi, expected) in [
        (0x3433_3231u32, 0x3837_3635u32, 0x9ae0_daafu32),
        (0, 0, 0x6522_df69),
        (u32::MAX, u32::MAX, 0x2144_df1c),
    ] {
        let call = format!(".crc {lo} {hi}");
        assert_eq!(
            compiler.check(call.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
    let proof = br"U = .machine.U32;
        Eq = \ (x : U) (y : U) -> $ { 0 } = #{ Refl : Eq x x; };
        witness : Eq (.crc 0x3433_3231 0x3837_3635) 0x9ae0_daaf = Eq.Refl 0x9ae0_daaf;
        witness";
    compiler.check(proof).unwrap();
    let mut wrong = Compiler::new();
    let altered = core::str::from_utf8(source)
        .unwrap()
        .replace("0xedb8_8320", "0xedb8_8321");
    wrong.add_unit("crc", altered.as_bytes()).unwrap();
    let error = wrong.check(proof).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert_eq!(&proof[error.span], b"Eq.Refl 0x9ae0_daaf");
}

#[test]
fn byte_conversions_survive_composition_and_open_comparison() {
    let source = r"&{ U32; wrapAdd; lowByte; widen; } = .machine;
twice = \ (f : U32 -> U32) (x : U32) -> U32 = f (f x);
\ (b : U32) (x : U32) -> U32 = {
    f = \ (a : U32) -> U32 = widen (lowByte (wrapAdd a b));
    twice (twice (twice (twice (twice f)))) x
}";
    let mut compiler = Compiler::new();
    compiler.add_unit("step", source.as_bytes()).unwrap();
    let f = compiler.check(b".step").unwrap();
    let ir = f.llvm_ir("repeat", 2).unwrap();
    assert_eq!(ir.matches("trunc i32").count(), 32);
    assert_eq!(ir.matches("zext i8").count(), 32);
    assert_eq!(compiler.check(b".step 7 255").unwrap().as_u32(), Some(223));
    let witness = r"U = .machine.U32;
        Eq = \ (x : U) (y : U) -> $ { 0 } = #{ Refl : Eq x x; };
        \ (b : U) (x : U) -> Eq (.step b x) (.step b x) = Eq.Refl (.step b x)";
    compiler.check(witness.as_bytes()).unwrap();
    let wrong = witness.replace("Refl (.step b x)", "Refl (.step b b)");
    assert_eq!(
        compiler.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

fn division() -> Compiler {
    let mut compiler = Compiler::new();
    for (key, source) in [
        (
            "types",
            include_bytes!("../../book/src/examples/option-inputs.sigmal").as_slice(),
        ),
        (
            "division",
            include_bytes!("../../book/src/examples/word-division.sigmal"),
        ),
        (
            "entry",
            include_bytes!("../../book/src/examples/division-entry.sigmal"),
        ),
    ] {
        compiler.add_unit(key, source).unwrap();
    }
    compiler
}

#[test]
fn signed_quotient_overflow_does_not_make_the_remainder_fail() {
    let compiler = division();
    let proof = include_str!("../../book/src/examples/division-proof.sigmal");
    compiler.check(proof.as_bytes()).unwrap();
    for wrong in [
        proof.replace("remainder 0x8000_0000", "quotient 0x8000_0000"),
        proof.replace("quotient 0xffff_fff9 3", "quotient 0xffff_fff9 2"),
        proof.replace("Fault.Overflow", "Fault.ByZero"),
        proof.replace("remainder 7 0xffff_fffd", "remainder 0xffff_fff9 3"),
    ] {
        let error = compiler.check(wrong.as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(wrong[error.span].starts_with("refl "));
    }
}

#[test]
fn a_quotient_witness_must_use_the_same_inputs_in_order() {
    let mut compiler = division();
    let proof = include_str!("../../book/src/examples/division-proof.sigmal");
    compiler.add_unit("proofs", proof.as_bytes()).unwrap();
    let entry = Export::new("wordQuotient", 2)
        .with_operations(&[("fail", CallbackU32(1))])
        .unwrap();
    let direct = compiler.check(b".entry (.division.quotient)").unwrap();
    let projected = compiler.check(b".entry (.proofs.checkedQuotient)").unwrap();
    assert_eq!(
        entry.llvm_ir(&direct).unwrap(),
        entry.llvm_ir(&projected).unwrap()
    );
    for wrong in [
        proof.replace("value = quotient x d", "value = quotient d x"),
        proof.replace("value = quotient x d", "value = remainder x d"),
        proof.replace("proof = refl (quotient x d)", "proof = refl (quotient x x)"),
    ] {
        let error = compiler.check(wrong.as_bytes()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(wrong[error.span].contains("refl"));
    }
}

#[test]
fn a_signed_division_export_keeps_one_copy_of_each_step() {
    let compiler = division();
    for op in ["quotient", "remainder"] {
        let source = format!(".entry (.division.{op})");
        let checked = compiler.check(source.as_bytes()).unwrap();
        let export = Export::new("probe", 2)
            .with_operations(&[("fail", CallbackU32(1))])
            .unwrap();
        let ir = export.llvm_ir(&checked).unwrap();
        assert_eq!(ir.matches("icmp ult").count(), 32);
        assert!(ir.lines().count() < 512);
        assert!(!ir.contains("sdiv") && !ir.contains("srem"));
        #[cfg(feature = "llvm")]
        for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
            export.object(&checked, target).unwrap();
        }
    }
}

#[test]
fn a_runtime_choice_can_pick_the_fold_and_the_step() {
    let src = CHOICE
        .replace(
            "    fetch :",
            "    other : U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R;\n    fetch :",
        )
        .replace(
            "ops.read n 2 step",
            "(^ eqWord mode 0 { True => ops.read; False => ops.other; }) n 2 \
            (^ eqWord n 0 { True => step; False => add; })",
        );
    let unit = Compiler::new().check(src.as_bytes()).unwrap();
    let binding = Export::new("mix", 3)
        .with_operations(&[
            ("read", FoldU8),
            ("fetch", CallbackU32(1)),
            ("other", FoldU8),
        ])
        .unwrap();
    let ir = binding.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("getelementptr i8, ptr %ptr0").count(), 3);
    assert_eq!(ir.matches("getelementptr i8, ptr %ptr3").count(), 1);
    assert_eq!(ir.matches("select i1").count(), 2);
    assert!(ir.contains("phi i32 [ %acc3, %done3 ], [ %acc4, %done4 ]"));
    #[cfg(feature = "llvm")]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        binding.object(&unit, target).unwrap();
    }
}

#[test]
fn an_unused_scan_still_needs_the_exact_field_type() {
    let binding = Export::new("f", 0)
        .with_operations(&[("scan", FoldU8)])
        .unwrap();
    let source = r"&{ U8; U32; } = .machine; \ (R : $ { 0 }) (done : U32 -> R)
        (ops : &{ scan : U32 -> U32 -> (U32 -> U8 -> U32) -> U32 -> (U32 -> R) -> R; }) -> R = done 0";
    let c = Compiler::new();
    binding
        .llvm_ir(&c.check(source.as_bytes()).unwrap())
        .unwrap();
    for (part, wrong) in [
        ("scan : U32", "scan : U8"),
        ("U32 -> U32 -> (", "U32 -> U8 -> ("),
        ("U32 -> U8", "U8 -> U32"),
        ("U8 -> U32)", "U8 -> U8)"),
        ("U8 -> U32)", "U8 -> R)"),
        (") -> U32 -> (", ") -> U8 -> ("),
        ("(U32 -> R)", "(U8 -> R)"),
    ] {
        let invalid = source.replace(part, wrong);
        let unit = c.check(invalid.as_bytes()).unwrap();
        assert_eq!(
            binding.llvm_ir(&unit).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn register_requests_are_volatile_words_with_exact_types() {
    let source = include_bytes!("../../book/src/examples/register-u32.sigmal");
    let mut compiler = Compiler::new();
    compiler.add_unit("register", source).unwrap();
    let proof = br"&{ Unit; unit; } = .std.core.prelude;
        &{ U32; } = .machine;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        Result = &{ read : U32; writeAt : U32; written : U32; };
        State = U32 -> U32 -> Result;
        run = .register State
            (\ (read : U32) (writeAt : U32) (written : U32) -> Result =
                &{ read = read; writeAt = writeAt; written = written; })
            (&{
                read = \ (offset : U32) (k : U32 -> State) -> State = k offset;
                write = \ (offset : U32) (value : U32) (k : Unit -> State) -> State =
                    \ (_ : U32) (_ : U32) -> Result = k unit offset value;
            }) 0 0;
        witness : Eq Result run (&{ read = 4; writeAt = 8; written = 5; }) = Eq.Refl Result run;
        witness";
    compiler.check(proof).unwrap();
    let mut wrong = Compiler::new();
    let wrong_source = include_str!("../../book/src/examples/register-u32.sigmal")
        .replace("registers.write 8", "registers.write 4");
    wrong.add_unit("register", wrong_source.as_bytes()).unwrap();
    assert_eq!(wrong.check(proof).unwrap_err().kind, ErrorKind::Invalid);
    let unit = compiler.check(source).unwrap();
    let export = Export::new("registerU32", 0);
    let ops = [("read", ReadRegisterU32), ("write", WriteRegisterU32)];
    let ir = export
        .with_operations(&ops)
        .unwrap()
        .llvm_ir(&unit)
        .unwrap();
    assert_eq!(ir.matches("load volatile i32").count(), 1);
    assert_eq!(ir.matches("store volatile i32").count(), 1);
    assert!(ir.contains("getelementptr i8, ptr %ptr0"));
    assert!(ir.contains("getelementptr i8, ptr %ptr1"));
    for line in ir.lines().filter(|line| line.contains("volatile i32")) {
        assert!(line.contains("align 4"), "{line}");
    }
    let windows = export
        .with_operations(&ops)
        .unwrap()
        .llvm_ir_for(&unit, sigmal::Target::WindowsX86_64)
        .unwrap();
    assert_eq!(windows.matches("load volatile i32").count(), 1);
    assert_eq!(windows.matches("store volatile i32").count(), 1);
    assert_eq!(
        export
            .with_operations(&ops)
            .unwrap()
            .llvm_ir_for(&unit, sigmal::Target::Wasm32)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    for wrong in [
        [("read", LoadU8), ("write", WriteRegisterU32)],
        [("read", ReadRegisterU32), ("write", StoreU8)],
    ] {
        assert_eq!(
            export
                .with_operations(&wrong)
                .unwrap()
                .llvm_ir(&unit)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
    #[cfg(feature = "llvm")]
    export
        .with_operations(&ops)
        .unwrap()
        .object(&unit, sigmal::Target::X86_64)
        .unwrap();
    #[cfg(feature = "llvm-coff")]
    {
        export
            .with_operations(&ops)
            .unwrap()
            .object(&unit, sigmal::Target::WindowsX86_64)
            .unwrap();
    }
}
