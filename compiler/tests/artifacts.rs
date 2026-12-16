// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Artifact, Compiler, ErrorKind};

const SOURCE: &[u8] = b"answer : .machine.U32 = 42; answer";

#[test]
fn an_artifact_keeps_the_ir_allocation_after_the_compiler_drops() {
    let (owner, original) = {
        let compiler = Compiler::new();
        let ir = compiler
            .check(SOURCE)
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap();
        let original = ir.as_ptr();
        (Artifact::from(ir.into_bytes()), original)
    };
    std::thread::scope(|scope| {
        let bytes = owner.as_bytes();
        scope.spawn(move || assert!(std::str::from_utf8(bytes).unwrap().contains("ret i32 42")));
        let error = Compiler::new().check(b".absent").unwrap_err();
        assert_eq!(error.kind, ErrorKind::InputMissing);
    });
    assert_eq!(owner.as_bytes().as_ptr(), original);
    let bytes = owner.into_vec();
    assert_eq!(bytes.as_ptr(), original);
}

#[test]
fn delivery_can_fail_before_or_after_the_offer() {
    let emit = |src: &[u8]| -> Result<_, sigmal::Diagnostic> {
        let ir = Compiler::new().check(src)?.llvm_ir("answer", 0)?;
        Ok(Artifact::from(ir.into_bytes()))
    };
    let error = emit(b"missing")
        .and_then(|a| a.deliver(|_| panic!("unexpected offer")))
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    let expected = emit(SOURCE).unwrap();
    let mut offers = 0;
    for accept in [false, true] {
        let result = emit(SOURCE).unwrap().deliver(|bytes| {
            offers += 1;
            assert_eq!(bytes, expected.as_bytes());
            accept.then_some(()).ok_or("full")
        });
        if accept {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err(), "full");
        }
    }
    assert_eq!(offers, 2);
}

#[cfg(feature = "llvm")]
#[test]
fn link_inside_a_receiver_and_retain_the_outer_view() {
    let unit = Compiler::new().check(SOURCE).unwrap();
    for target in [sigmal::Target::Wasm32, sigmal::Target::X86_64] {
        let produce = || unit.link_artifact("answer", 0, target);
        produce()
            .unwrap()
            .deliver(|outer| {
                let inner = produce().unwrap();
                assert_ne!(outer.as_ptr(), inner.as_bytes().as_ptr());
                assert_eq!(outer, inner.as_bytes());
                Ok::<(), ()>(())
            })
            .unwrap();
    }
}
