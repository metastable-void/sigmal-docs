// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Target};

#[test]
fn bytes_are_unsigned_and_widen_only_on_request() {
    let c = Compiler::new();
    let check = |expr: &str| c.check(format!("&{{ ... }} = .machine; {expr}").as_bytes());
    for n in 0..=u8::MAX {
        let b = check(&format!("b : U8 = {n}; b")).unwrap();
        assert_eq!(b.as_u8(), Some(n));
        assert_eq!(b.as_u32(), None);
        let word = check(&format!("widen {n}.0")).unwrap();
        assert_eq!(word.as_u32(), Some(u32::from(n)));
    }
    for (expr, n) in [
        ("b : U8 = 255; widen b", 255),
        (r"(\ (b : U8) -> U32 = widen b) 255", 255),
        ("widen (^ eqWord 0 0 { False => 1; True => 2; })", 2),
    ] {
        assert_eq!(check(expr).unwrap().as_u32(), Some(n));
    }
    for (source, reason) in [
        ("b : U8 = 256; b", "exceeds U8"),
        ("widen 256", "exceeds U8"),
        ("widen 2.5", "fractional"),
        ("b : U8 = 0; wrapAdd b 0", "expected type"),
        ("w : U32 = 0; widen w", "expected type"),
        ("widen b\"a\"", "expected type"),
    ] {
        let error = check(source).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(error.message.contains(reason), "{error}");
    }
    for (expr, arity) in [
        ("b : U8 = 200; b", 0),
        (r"\ (b : U8) -> U32 = widen b", 1),
        (
            r"\ (n : U32) -> U8 = ^ eqWord n 0 { False => 128; True => 255; }",
            1,
        ),
    ] {
        let unit = check(expr).unwrap();
        assert_eq!(
            unit.llvm_ir("wrong", arity).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn widen_after_a_runtime_choice() {
    let source = br"&{ ... } = .machine;
        choose = \ (x : U32) -> U8 = ^ eqWord x 0 { False => 128; True => 255; };
        \ (n : U32) -> U32 = widen (choose n)";
    let input = Compiler::new().check(source).unwrap();
    let ir = input.llvm_ir("pick", 1).unwrap();
    assert!(ir.contains("select i1") && ir.contains("i8 255, i8 128"));
    assert!(ir.contains("zext i8"));
}

const CHECKSUM: &str = include_str!("../../book/src/examples/checksum.sigmal");
const INPUTS: &[u8] = include_bytes!("../../book/src/examples/checksum-inputs.sigmal");

fn fixture() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("checksumInputs", INPUTS).unwrap();
    c
}

#[test]
fn lowering_follows_the_checked_action_and_the_target() {
    let c = fixture();
    let checksum = c.check(CHECKSUM.as_bytes()).unwrap();
    let partial = CHECKSUM.replace(
        r"\ (input : Bytes) -> M U32 = bytes.foldLeft step 0 input",
        "f = bytes.foldLeft; f step 0",
    );
    let alias = c.check(partial.as_bytes()).unwrap();
    for (target, size) in [(Target::Wasm32, "i32"), (Target::X86_64, "i64")] {
        let ir = checksum.byte_fold_ir("sum", target).unwrap();
        assert_eq!(alias.byte_fold_ir("sum", target).unwrap(), ir);
        assert!(ir.contains(&format!("@sum(ptr %data, {size} %len)")));
        assert!(ir.contains(&format!("icmp ult {size} %i, %len")));
        assert_eq!(ir.matches("load i8").count(), 1);
        assert!(ir.contains("zext i8 %byte to i32"));
        assert!(ir.contains("add i32 %acc"));
    }
    for body in ["acc", "widen byte", "7", "wrapAdd acc (widen byte)"] {
        let src = CHECKSUM.replace("wrapAdd acc (widen byte)", body);
        c.check(src.as_bytes())
            .unwrap()
            .byte_fold_ir("example", Target::Wasm32)
            .unwrap();
    }
}

#[test]
fn a_byte_grant_requires_the_exact_profile() {
    let c = fixture();
    for (a, b) in [
        ("(widen byte)", "widen byte"),
        ("widen byte", "widen acc"),
        ("-> M U32", "-> U32"),
        ("input : Bytes", "input : .std.core.ByteString"),
    ] {
        let bad = CHECKSUM.replace(a, b);
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid,
            "{bad}"
        );
    }
    let checked = c.check(CHECKSUM.as_bytes()).unwrap();
    assert!(checked.llvm_ir("sum", 2).is_err());
    assert!(checked.byte_fold_ir("memory", Target::Wasm32).is_err());
    for src in [
        include_str!("../../book/src/examples/add-two.sigmal"),
        r"&{ ... } = .machine;
          Pure = \ (A : $ { 0 }) -> $ { 0 } = A;
          foldLeft = \ (seed : U32) (_ : Bytes) -> Pure U32 = seed;
          foldLeft 0",
    ] {
        let checked = c.check(src.as_bytes()).unwrap();
        assert_eq!(
            checked
                .byte_fold_ir("checksum", Target::Wasm32)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn the_fold_step_shares_reused_arithmetic() {
    let mut step = String::from("{ a0 = widen byte; ");
    for i in 0..40 {
        step += &format!("a{} = wrapAdd a{i} a{i}; ", i + 1);
    }
    step += "wrapAdd acc a40 }";
    let source = CHECKSUM.replace("wrapAdd acc (widen byte)", &step);
    let checked = fixture().check(source.as_bytes()).unwrap();
    let ir = checked.byte_fold_ir("sum", Target::X86_64).unwrap();
    assert_eq!(ir.matches("add i32").count(), 41);
}

#[test]
fn qualified_operations_can_fill_an_inferred_parameter() {
    let c = Compiler::new();
    let check = |ty: &str, value: &str| {
        let src = format!(
            r"&{{ U32; U8; M; Bytes; }} = .machine;
            step = \ (a : U32) (b : U8) -> U32 = .machine.wrapAdd a (.machine.widen b);
            F = {ty};
            Box = \ (op : F) -> $ {{ 0 }} = #{{ Mk : Box op; }};
            unbox = \ (op : F) (x : Box op) -> F = op;
            unbox _ (Box.Mk ({value}))"
        );
        c.check(src.as_bytes())
    };
    let fold = "(U32 -> U8 -> U32) -> U32 -> Bytes -> M U32";
    let compare = "U32 -> U32 -> .std.core.Bool";
    for (ty, value) in [
        (fold, ".machine.foldBytes"),
        ("U32 -> Bytes -> M U32", ".machine.foldBytes step"),
        ("U32 -> U32 -> U32", ".machine.wrapAdd"),
        (compare, ".machine.ltWord"),
        ("U8 -> U32", ".machine.widen"),
        (".std.core.Nat -> .std.core.Sym", ".std.core.NatSym"),
    ] {
        check(ty, value).unwrap();
    }
    for (ty, value) in [(fold, ".machine.widen"), (compare, ".machine.wrapAdd")] {
        let error = check(ty, value).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(error.message.contains("expected type"), "{error}");
    }
}
