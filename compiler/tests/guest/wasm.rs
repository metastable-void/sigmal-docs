// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Exercise the Rust compiler inside a bare 32-bit Wasm instance.
#![no_std]
mod arena;

use sigmal::{Compiler, ErrorKind, Export, Scalar, Target};

const _: () = assert!(usize::BITS == 32);
const CLAIM: &[u8] = include_bytes!("../../../book/src/examples/wide-offset-claim.sigmal");
const PROOF: &[u8] = include_bytes!("../../../book/src/examples/wide-offset-proof.sigmal");
const NATIVE: &[u8] = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/offset.cbor"));

fn log(_: &[u8]) {}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

#[unsafe(no_mangle)]
pub extern "C" fn verify() -> u32 {
    let mut compiler = Compiler::new();
    compiler.add_unit("claim", CLAIM).unwrap();
    let package = compiler.check(PROOF).unwrap().into_proof_package().unwrap();
    assert!(package == NATIVE);
    let reader = Compiler::new();
    let wrong = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/wrong.sigmal"));
    let error = reader.replay(NATIVE, wrong).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Invalid);
    assert!(error.message.contains("proof claim differs"));
    reader.replay(NATIVE, CLAIM).unwrap();

    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/from-bits.cbor"));
    let cast = reader.check(b".machine.fromBits64").unwrap();
    assert!(cast.into_proof_library().unwrap() == native);
    compiler
        .add_unit("decode", b".machine.U64 -> .machine.Float64")
        .unwrap();
    compiler.add_evidence("decode", native).unwrap();
    for (source, bits) in [
        (b".decode 0xfff8000000000042", 0xfff8000000000042),
        (b".decode 0x7ff0000000000001", 0x7ff0000000000001),
    ] {
        assert_eq!(compiler.check(source).unwrap().as_f64_bits(), Some(bits));
    }
    let wrong = reader
        .replay(native, b".machine.U64 -> .machine.Float32")
        .unwrap_err();
    assert_eq!(wrong.kind, ErrorKind::Invalid);

    let page = include_bytes!("../../../book/src/examples/page-advance-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/page-advance-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/page.cbor"));
    assert!(compiler.check(page).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let last = include_bytes!("../../../book/src/examples/last-byte-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/last-byte-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/last.cbor"));
    assert!(compiler.check(last).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let top = include_bytes!("../../../book/src/examples/last-position-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/last-position-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/top.cbor"));
    assert!(compiler.check(top).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let page = include_bytes!("../../../book/src/examples/page-index-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/page-index-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/page-index.cbor"));
    assert!(compiler.check(page).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let range = include_bytes!("../../../book/src/examples/index-range-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/index-range-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/range.cbor"));
    assert!(compiler.check(range).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    compiler
        .add_unit(
            "laws",
            include_bytes!("../../../book/src/examples/vector-lookup-proof.sigmal"),
        )
        .unwrap();
    let laws = include_bytes!("../../../book/src/examples/index-laws-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/index-laws-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/index-laws.cbor"));
    assert!(compiler.check(laws).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    compiler
        .add_unit(
            "wire",
            include_bytes!("../../../book/src/examples/c-string.sigmal"),
        )
        .unwrap();
    let label = include_bytes!("../../../book/src/examples/label-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/label-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/label.cbor"));
    assert!(compiler.check(label).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let proof = include_bytes!("../../../book/src/examples/encoder-proof.sigmal");
    let claim = include_bytes!("../../../book/src/examples/encoder-claim.sigmal");
    let native = include_bytes!(concat!(env!("SIGMAL_FIXTURES"), "/encoder.cbor"));
    compiler.add_unit("contract", claim).unwrap();
    assert!(compiler.check(proof).unwrap().into_proof_package().unwrap() == native);
    reader.replay(native, claim).unwrap();

    let claim = include_bytes!("../../../book/src/examples/identity-claim.sigmal");
    let evidence = include_bytes!("../../../book/src/examples/identity-client.cbor");
    let library = include_bytes!("../../../book/src/examples/identity-library.cbor");
    let client = include_bytes!("../../../book/src/examples/imported-identity.sigmal");
    compiler.add_unit("theorem", claim).unwrap();
    compiler.add_evidence("theorem", evidence).unwrap();
    compiler.add_unit("step", client).unwrap();
    let result = compiler
        .check_with_packages(b".step 40", |_, offer| offer(library))
        .unwrap();
    assert_eq!(result.as_u32(), Some(42));
    drop(result);
    assert_eq!(
        compiler.check(b".step 40").unwrap_err().kind,
        ErrorKind::InputMissing
    );

    // The target determines the length argument's width.
    compiler
        .add_unit(
            "checksumInputs",
            include_bytes!("../../../book/src/examples/checksum-inputs.sigmal"),
        )
        .unwrap();
    let sum = compiler
        .check(include_bytes!("../../../book/src/examples/checksum.sigmal"))
        .unwrap();
    for (target, expected) in [
        (
            Target::Wasm32,
            include_str!(concat!(env!("SIGMAL_FIXTURES"), "/wasm32.ll")),
        ),
        (
            Target::X86_64,
            include_str!(concat!(env!("SIGMAL_FIXTURES"), "/x86_64.ll")),
        ),
    ] {
        let ir = sum.byte_fold_ir("sum", target).unwrap();
        assert!(ir == expected);
    }
    // The target's writers and callbacks need no host imports during compilation.
    {
        use Scalar::{Bool, U8, Unit};
        let route = compiler
            .check(include_bytes!(
                "../../../book/src/examples/route-byte.sigmal"
            ))
            .unwrap();
        let binding = Export::new("route", 2)
            .with_scalars(&[Bool, U8], Unit)
            .unwrap()
            .with_call("sendByte", &[U8], Unit)
            .unwrap()
            .with_callback("alternate", &[U8], Unit)
            .unwrap()
            .with_call("flush", &[], Unit)
            .unwrap();
        let expected = include_str!(concat!(env!("SIGMAL_FIXTURES"), "/route.ll"));
        assert!(binding.llvm_ir(&route).unwrap() == expected);
    }

    compiler.add_unit("table", PROOF).unwrap();
    let answer = compiler.check(b".table.offset 39 1").unwrap();
    u32::try_from(answer.as_nat().unwrap()).unwrap()
}
