// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{
    BoundExport, Compiler, ErrorKind, Export, FieldExport, Operation, RecordExports, Scalar, Target,
};

const SOURCE: &[u8] = include_bytes!("../../book/src/examples/arithmetic-exports.sigmal");

fn words(name: &str, arity: usize) -> BoundExport<'_> {
    Export::new(name, arity).with_calls(&[]).unwrap()
}

fn selection() -> RecordExports<'static> {
    RecordExports::new(vec![
        words("answer", 0),
        words("add", 2),
        Export::new("echo", 1)
            .with_scalars(&[Scalar::I8], Scalar::I8)
            .unwrap(),
    ])
    .unwrap()
}

const CHECKSUMS: &[u8] = include_bytes!("../../book/src/examples/checksum-exports.sigmal");

fn checksums() -> RecordExports<'static> {
    RecordExports::from_fields(vec![
        FieldExport::ByteFold {
            name: "sum",
            words: 0,
        },
        FieldExport::Scalar(words("combine", 2)),
        FieldExport::ByteFold {
            name: "update",
            words: 1,
        },
    ])
    .unwrap()
}

#[test]
fn byte_fold_fields_share_one_target_and_marker() {
    let unit = Compiler::new().check(CHECKSUMS).unwrap();
    let plan = checksums();
    assert!(plan.llvm_ir(&unit).is_err());
    for (target, width) in [(Target::Wasm32, "i32"), (Target::X86_64, "i64")] {
        let ir = plan.llvm_ir_for(&unit, target).unwrap();
        assert_eq!(ir.matches("define ").count(), 3);
        assert_eq!(ir.matches(&format!("ptr %data, {width} %len")).count(), 2);
        assert_eq!(
            ir.matches("!wasm.custom_sections").count(),
            usize::from(target == Target::Wasm32)
        );
        assert_eq!(ir.contains("!\"sum,update\""), target == Target::Wasm32);
    }
}

#[test]
fn a_single_fold_field_keeps_the_standalone_abi_and_marker() {
    let mut c = Compiler::new();
    c.add_unit(
        "wide",
        include_bytes!("../../book/src/examples/fold-arguments.sigmal"),
    )
    .unwrap();
    let plain = c.check(b".wide").unwrap();
    let record = c.check(b"&{ many = .wide; }").unwrap();
    let field = |words| {
        RecordExports::from_fields(vec![FieldExport::ByteFold {
            name: "many",
            words,
        }])
    };
    assert!(field(63).is_err());
    for target in [Target::Wasm32, Target::X86_64] {
        let expected = Export::new("many", 62)
            .byte_fold_ir(&plain, target)
            .unwrap();
        assert_eq!(
            field(62).unwrap().llvm_ir_for(&record, target).unwrap(),
            expected
        );
    }
}

#[cfg(feature = "llvm-wasm")]
#[test]
fn only_selected_byte_folds_require_the_exchange_buffer() {
    use sigmal::{LinkInput, LinkOptions};
    let c = Compiler::new();
    let unit = c.check(CHECKSUMS).unwrap();
    let t = Target::Wasm32;
    let object = checksums().object(&unit, t).unwrap();
    let other = c
        .check(b".machine.wrapAdd")
        .unwrap()
        .object("other", 2, t)
        .unwrap();
    let link = |bytes: &[u8], names: &[&str], count: usize| {
        let inputs = [
            LinkInput {
                key: "entry",
                bytes: Some(bytes),
            },
            LinkInput {
                key: "other",
                bytes: Some(&other),
            },
        ];
        // Both objects came from this compiler. The negative cases below
        // change only the same-length payload of a custom section.
        unsafe { LinkOptions::default().link_object_exports(t, names, &inputs[..count]) }
    };
    link(&object, &["combine"], 2).unwrap();
    for name in ["sum", "update"] {
        link(&object, &[name], 1).unwrap();
        let err = link(&object, &["combine", name], 2).unwrap_err();
        assert!(err.message.contains("one self-contained object"));
    }
    let key = b"sum,update";
    let pos = object.windows(key.len()).position(|s| s == key).unwrap();
    for bad in [b"sum,absent", b"sum,,pdate", b"sum,sum,zz"] {
        let mut malformed = object.clone();
        malformed[pos..pos + key.len()].copy_from_slice(bad);
        let err = link(&malformed, &["sum"], 1).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Backend);
        assert!(err.message.contains("byte fold"), "{err}");
    }
}

#[test]
fn record_fields_lower_like_independent_projections_in_request_order() {
    let mut compiler = Compiler::new();
    compiler.add_unit("api", SOURCE).unwrap();
    let unit = compiler.check(b".api").unwrap();
    let expected = [
        compiler
            .check(b".api.answer")
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap(),
        compiler
            .check(b".api.add")
            .unwrap()
            .llvm_ir("add", 2)
            .unwrap(),
        Export::new("echo", 1)
            .with_scalars(&[Scalar::I8], Scalar::I8)
            .unwrap()
            .llvm_ir(&compiler.check(b".api.echo").unwrap())
            .unwrap(),
    ]
    .concat();
    let ir = selection().llvm_ir(&unit).unwrap();
    assert_eq!(ir, expected);
    assert_eq!(ir.matches("define ").count(), 3);
    assert!(!ir.contains("@private") && !ir.contains("@difference"));
    assert_eq!(selection().llvm_ir(&unit).unwrap(), ir);
}

#[test]
fn record_wrappers_and_dependent_fields_use_ordinary_projection() {
    let c = Compiler::new();
    let export = RecordExports::new(vec![words("keep", 1)]).unwrap();
    let plain = c
        .check(br"\ (x : .machine.U32) -> .machine.U32 = x")
        .unwrap();
    for intro in ["&", "&@{}"] {
        let source = format!(
            r"Api : $ {{ 1 }} = {intro} {{ T : $ {{ 0 }}; keep : T -> T; }};
            api : Api = &{{ T = .machine.U32; keep = \ (x : T) -> T = x; }}; api"
        );
        let unit = c.check(source.as_bytes()).unwrap();
        assert_eq!(
            export.llvm_ir(&unit).unwrap(),
            plain.llvm_ir("keep", 1).unwrap()
        );
    }
}

#[test]
fn validate_the_entire_selection_before_returning_ir() {
    for entries in [
        vec![],
        vec![words("add", 2), words("add", 1)],
        vec![
            Export {
                name: "run",
                arity: 0,
                import_u32: Some("read"),
            }
            .with_calls(&[])
            .unwrap(),
        ],
        vec![
            Export::new("run", 0)
                .with_operations(&[("get", Operation::LoadU8)])
                .unwrap(),
        ],
    ] {
        assert_eq!(
            RecordExports::new(entries).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
    let c = Compiler::new();
    let unit = c.check(SOURCE).unwrap();
    for last in ["private", "missing", "echo"] {
        let bindings = RecordExports::new(vec![words("add", 2), words(last, 0)]).unwrap();
        let err = bindings.llvm_ir(&unit).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Unsupported);
        assert!(err.message.contains(last), "{err}");
    }
    for input in ["42", ".std.core.Nat", "&{ keep : .machine.U32; }"] {
        let unit = c.check(input.as_bytes()).unwrap();
        assert_eq!(
            selection().llvm_ir(&unit).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[cfg(any(feature = "llvm-x86", feature = "llvm-wasm"))]
#[test]
fn relinking_checks_every_name_on_the_first_object_and_respects_the_limit() {
    use sigmal::{LinkInput, LinkOptions};
    let unit = Compiler::new().check(SOURCE).unwrap();
    let plan = selection();
    for target in [Target::Wasm32, Target::X86_64] {
        if target.require_backend().is_err() {
            continue;
        }
        let image = plan.link(&unit, target).unwrap();
        let object = plan.object(&unit, target).unwrap();
        let extra = Compiler::new()
            .check(b".machine.wrapSub")
            .unwrap()
            .object("extra", 2, target)
            .unwrap();
        let inputs = [
            LinkInput {
                key: "entry",
                bytes: Some(&object),
            },
            LinkInput {
                key: "other",
                bytes: Some(&extra),
            },
        ];
        let link = |names: &[&str], objects: &[LinkInput<'_>]| unsafe {
            LinkOptions::default().link_object_exports(target, names, objects)
        };
        for names in [&[][..], &["echo", "echo"], &["add", "bad-name"]] {
            assert_eq!(
                link(names, &inputs).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
        let error = link(&["answer", "extra"], &inputs).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Backend);
        assert_eq!(error.unit.as_deref(), Some("entry"));
        assert!(error.message.contains("extra"));
        let saved = link(&["answer", "add", "echo"], &inputs[..1]).unwrap();
        assert_eq!(saved.as_bytes(), image);
        for size in [image.len() - 1, image.len()] {
            let result = LinkOptions {
                output_bytes: size,
                ..Default::default()
            }
            .link_record(&plan, &unit, target);
            if size < image.len() {
                assert_eq!(result.unwrap_err().kind, ErrorKind::Backend);
            } else {
                assert_eq!(result.unwrap().as_bytes(), image);
            }
        }
    }
}
