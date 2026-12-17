// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{BoundExport, Compiler, ErrorKind, Export, Operation, RecordExports, Scalar};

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
    use sigmal::{LinkInput, LinkOptions, Target};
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
