// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Operation, RecordExports, Scalar::*};

const LOG: &str = include_str!("../../book/src/examples/log-sample.sigmal");

#[test]
fn the_model_checks_both_traces_and_detects_a_wrong_reader_or_a_duplicate_write() {
    let proof = include_bytes!("../../book/src/examples/log-sample-proof.sigmal");
    let check = |program: &str| {
        let mut compiler = Compiler::new();
        compiler.add_unit("logSample", program.as_bytes()).unwrap();
        compiler.check(proof)
    };
    check(LOG).unwrap();
    for wrong in [
        LOG.replace(
            "io.lastSample channel save",
            "io.readSample channel slot save",
        ),
        LOG.replace(
            "io.record slot value done",
            r"io.record slot value \ (_ : I16) -> R = io.record slot value done",
        ),
    ] {
        let error = check(&wrong).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(error.unit, None);
        assert!(error.message.contains("expected type"), "{error}");
    }
}

#[test]
fn exact_signatures_cover_every_field_even_when_a_branch_is_dead() {
    let bind = |channel, result, last, report| {
        Export::new("logSample", 3)
            .with_scalars(&[U32, channel, U16], result)
            .unwrap()
            .with_call("readSample", &[I8, U16], Float64)
            .unwrap()
            .with_callback("record", &[U16, Float64], report)
            .unwrap()
            .with_call("lastSample", &[last], Float64)
            .unwrap()
    };
    for source in [LOG.to_owned(), LOG.replace("eqWord live 0", "eqWord 1 0")] {
        let mut compiler = Compiler::new();
        compiler.add_unit("logger", source.as_bytes()).unwrap();
        let unit = compiler.check(b".logger").unwrap();
        let record = compiler.check(b"&{ logSample = .logger; }").unwrap();
        for bad in [
            bind(U8, I16, I8, I16),
            bind(I8, U16, I8, I16),
            bind(I8, I16, U8, I16),
            bind(I8, I16, I8, U16),
        ] {
            assert_eq!(bad.llvm_ir(&unit).unwrap_err().kind, ErrorKind::Unsupported);
            let fields = RecordExports::new(vec![bad]).unwrap();
            assert_eq!(
                fields.llvm_ir(&record).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
        let valid = bind(I8, I16, I8, I16);
        let ir = valid.llvm_ir(&unit).unwrap();
        assert!(
            ir.contains("declare hidden double @readSample(i8 signext, i16 zeroext) nobuiltin")
        );
        assert_eq!(
            ir.matches("call signext i16 %ptr0(ptr %ptr1, i16 zeroext")
                .count(),
            1
        );
        assert_eq!(ir.contains("phi i64"), source == LOG);
        assert_eq!(ir.contains("call double @lastSample"), source == LOG);
        let fields = RecordExports::new(vec![valid]).unwrap();
        assert_eq!(fields.llvm_ir(&record).unwrap(), ir);
    }
}

#[test]
fn replies_keep_their_type_and_width_through_shared_continuations() {
    for (scalar, width) in [
        (Bool, "i1"),
        (U8, "i8"),
        (I8, "i8"),
        (U16, "i16"),
        (I16, "i16"),
        (U32, "i32"),
        (I32, "i32"),
        (U64, "i64"),
        (I64, "i64"),
        (Float32, "i32"),
        (Float64, "i64"),
    ] {
        let source = format!(
            r"&{{ ... }} = .machine; Bool = .std.core.Bool; T = {scalar:?};
            \ (R : $ {{ 0 }}) (done : T -> R)
              (io : &{{ left : T -> (T -> R) -> R; right : (T -> R) -> R; save : T -> (T -> R) -> R; }})
              (flag : U32) (input : T) -> R = {{
                next = \ (x : T) -> R = io.save x done;
                ^ eqWord flag 0 {{ True => io.left input next; False => io.right next; }}
            }}"
        );
        let unit = Compiler::new().check(source.as_bytes()).unwrap();
        let binding = Export::new("run", 2)
            .with_scalars(&[U32, scalar], scalar)
            .unwrap()
            .with_call("left", &[scalar], scalar)
            .unwrap()
            .with_callback("right", &[], scalar)
            .unwrap()
            .with_callback("save", &[scalar], scalar)
            .unwrap();
        let ir = binding.llvm_ir(&unit).unwrap();
        if scalar == Bool {
            assert!(ir.contains("declare hidden zeroext i1 @left(i1 zeroext)"));
            assert!(ir.contains("call zeroext i1 @left(i1 zeroext"));
            assert!(ir.contains("call zeroext i1 %ptr2(ptr %ptr3, i1 zeroext"));
        }
        assert_eq!(ir.matches(&format!("phi {width} ")).count(), 1, "{ir}");
        assert_eq!(ir.matches("%ptr2(ptr %ptr3, ").count(), 1, "{ir}");
        verify(&binding, &unit);
    }
}

#[test]
fn void_is_an_exact_result_and_never_a_parameter() {
    let bind = || Export::new("run", 0).with_scalars(&[], Unit).unwrap();
    let check = |source: &str| Compiler::new().check(source.as_bytes()).unwrap();
    assert!(Export::new("run", 1).with_scalars(&[Unit], Unit).is_err());
    assert!(bind().with_call("send", &[U8, Unit], Unit).is_err());
    assert!(bind().with_callback("send", &[Unit, U8], U32).is_err());
    assert!(sigmal::Startup::QemuPvh.validate(&bind()).is_err());
    for bad in [
        "Copy = #{ unit; }; Copy.unit",
        "x : .machine.U32 = 0; x",
        "&{}",
    ] {
        assert_eq!(
            bind().llvm_ir(&check(bad)).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    let unit = check("{}");
    assert!(bind().llvm_ir(&unit).unwrap().contains("ret void"));
    verify(&bind(), &unit);
    let record = check("&{ run = .std.core.unit; }");
    let entries = RecordExports::new(vec![bind()]).unwrap();
    assert!(
        entries
            .llvm_ir(&record)
            .unwrap()
            .contains("define void @run()")
    );
}

#[test]
fn both_void_writers_resume_with_unit_and_share_one_flush() {
    let source = include_bytes!("../../book/src/examples/route-byte.sigmal");
    let unit = Compiler::new().check(source).unwrap();
    let bind = |output, ack| {
        Export::new("route", 2)
            .with_scalars(&[Bool, U8], output)
            .unwrap()
            .with_call("sendByte", &[U8], Unit)
            .unwrap()
            .with_callback("alternate", &[U8], ack)
            .unwrap()
            .with_call("flush", &[], Unit)
            .unwrap()
    };
    assert!(bind(U32, Unit).llvm_ir(&unit).is_err());
    assert!(bind(Unit, Bool).llvm_ir(&unit).is_err());
    let entry = bind(Unit, Unit);
    let ir = entry.llvm_ir(&unit).unwrap();
    assert!(ir.contains("declare hidden void @flush()"));
    for call in [
        "@sendByte(i8 zeroext %arg1)",
        "%ptr0(ptr %ptr1, i8 zeroext %arg1)",
        "@flush()",
    ] {
        assert_eq!(ir.matches(&format!("call void {call}")).count(), 1, "{ir}");
    }
    assert_eq!(ir.matches("ret void").count(), 1);
    assert!(!ir.contains(" = call void") && !ir.contains("phi "));
    verify(&entry, &unit);
}

#[test]
fn a_void_callback_and_a_store_can_resume_the_same_word_computation() {
    let source = br"&{ Unit; Bool; } = .std.core; &{ U32; U8; widen; } = .machine;
        \ (R : $ { 0 }) (done : U32 -> R) (io : &{
            put : U32 -> U8 -> (Unit -> R) -> R;
            write : U8 -> (Unit -> R) -> R;
        }) (ram : Bool) (x : U8) -> R = {
            next = \ (ack : Unit) -> R = ^ ack { unit => done (widen x); };
            ^ ram { True => io.put 0 x next; False => io.write x next; }
        }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("writeByte", 2)
        .with_scalars(&[Bool, U8], U32)
        .unwrap()
        .with_operation("put", Operation::StoreU8)
        .unwrap()
        .with_callback("write", &[U8], Unit)
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert!(ir.contains("store i8") && ir.contains("call void %ptr1"));
    assert!(!ir.contains("phi "));
    assert_eq!(ir.matches("ret i32").count(), 1);
    verify(&entry, &unit);
}

#[test]
fn separate_float_exits_get_distinct_registers() {
    let source = br"&{ ... } = .machine;
        \ (R : $ { 0 }) (done : Float32 -> R) (io : &{ read : (Float32 -> R) -> R; })
          (flag : U32) (fallback : Float32) -> R = ^ eqWord flag 0 {
              True => done fallback;
              False => io.read done;
          }";
    let unit = Compiler::new().check(source).unwrap();
    let entry = Export::new("selectValue", 2)
        .with_scalars(&[U32, Float32], Float32)
        .unwrap()
        .with_callback("read", &[], Float32)
        .unwrap();
    let ir = entry.llvm_ir(&unit).unwrap();
    assert_eq!(ir.matches("ret float ").count(), 2);
    verify(&entry, &unit);
}

fn verify(binding: &sigmal::BoundExport<'_>, unit: &sigmal::Checked) {
    #[cfg(any(feature = "llvm-x86", feature = "llvm-wasm"))]
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        if target.require_backend().is_ok() {
            binding.object(unit, target).unwrap();
        }
    }
    #[cfg(not(any(feature = "llvm-x86", feature = "llvm-wasm")))]
    let _ = (binding, unit);
}

#[test]
fn argument_limits_include_pointers_and_state() {
    let entry = |n| {
        Export::new("run", n)
            .with_scalars(&vec![I16; n], U64)
            .unwrap()
    };
    assert!(entry(64).with_call("linked", &[Float32; 64], I16).is_ok());
    assert!(entry(0).with_call("linked", &[U8; 65], I16).is_err());
    assert!(entry(62).with_callback("cb", &[Float32; 63], I16).is_ok());
    assert!(entry(62).with_callback("cb", &[U8; 64], I16).is_err());
    assert!(entry(63).with_callback("cb", &[], I16).is_err());
    assert!(
        entry(62)
            .with_callback("cb", &[], I16)
            .unwrap()
            .with_operation("load", Operation::LoadU8)
            .is_err()
    );
    assert!(entry(0).with_call("run", &[], U32).is_err());
    assert!(entry(0).with_call("bad-name", &[], U32).is_err());
    assert!(
        entry(0)
            .with_call("same", &[], U32)
            .unwrap()
            .with_callback("same", &[], U32)
            .is_err()
    );
    let import = Export {
        import_u32: Some("other"),
        ..Export::new("entry", 1)
    };
    assert!(
        import
            .with_calls(&[])
            .unwrap()
            .with_call("more", &[], U32)
            .is_err()
    );
}

#[test]
fn word_calls_and_typed_calls_have_one_lowering() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/port-transfer.sigmal"
        ))
        .unwrap();
    let entry = Export::new("transfer", 2);
    let old = entry
        .with_calls(&[("finishTransfer", 0), ("sendWord", 2), ("samplePort", 1)])
        .unwrap();
    let typed = entry
        .with_scalars(&[U32, U32], U32)
        .unwrap()
        .with_call("samplePort", &[U32], U32)
        .unwrap()
        .with_call("sendWord", &[U32, U32], U32)
        .unwrap()
        .with_call("finishTransfer", &[], U32)
        .unwrap();
    assert_eq!(old.llvm_ir(&unit).unwrap(), typed.llvm_ir(&unit).unwrap());
}
