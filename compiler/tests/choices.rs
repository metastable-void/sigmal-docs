// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Target};

#[test]
fn scalar_results_of_selected_functions_records_and_constructors() {
    let c = Compiler::new();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("run", 2).unwrap();
    let function = r"&{ ... } = .machine;
choose = \ (flag : U32) -> U32 -> U32 = ^ eqWord flag 0 {
    True => wrapAdd 2;
    False => wrapSub 42;
};
\ (f : U32) (n : U32) -> U32 = choose f n";
    let record = r"&{ ... } = .machine;
R = &{ f : U32 -> U32; };
choose = \ (flag : U32) -> R = ^ eqWord flag 0 {
    True => &{ f = wrapAdd 2; };
    False => &{ f = wrapSub 42; };
};
\ (f : U32) (n : U32) -> U32 = (choose f).f n";
    let explicit = r"&{ ... } = .machine;
        \ (f : U32) (n : U32) -> U32 = ^ eqWord f 0 {
            True => wrapAdd 2 n;
            False => wrapSub 42 n;
        }";
    assert_eq!(ir(function), ir(explicit));
    assert_eq!(ir(record), ir(explicit));
    let constructor = r"&{ ... } = .machine;
Value = #{ Here(n : U32); Absent; };
choose = \ (x : U32) -> Value = ^ eqWord x 0 {
    True => Value.Absent;
    False => Value.Here x;
};
\ (f : U32) (n : U32) -> U32 = ^ choose f { Absent => n; Here(v) => wrapAdd n v; }";
    assert_eq!(
        ir(constructor),
        ir(r"&{ ... } = .machine;
        \ (f : U32) (n : U32) -> U32 = ^ eqWord f 0 {
            True => n;
            False => wrapAdd n f;
        }")
    );
    let invalid = record.replace("wrapSub 42", "42");
    assert_eq!(
        c.check(invalid.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_dependent_choice_cannot_reuse_an_argument_in_both_arms() {
    let src = r"&{ ... } = .machine;
Bool = .std.core.Bool;
T = \ (b : Bool) -> $ { 0 } = ^ b { True => U8; False => U32; };
F = \ (b : Bool) -> $ { 0 } = T b -> U32;
\ (x : U32) -> U32 = {
    b = eqWord x 0;
    f = ^ b : F { True => widen; False => wrapAdd 1; };
    arg = ^ b : T { True => 255; False => x; };
    f arg
}";
    let c = Compiler::new();
    let choice = c.check(src.as_bytes()).unwrap();
    let err = choice.llvm_ir("choose", 1).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported);
    assert!(err.message.contains("dependent intermediate"), "{err}");
    for (input, expected) in [(0, 255), (1, 2)] {
        let applied = format!("{{ {src} }} {input}");
        assert_eq!(
            c.check(applied.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
}

#[test]
fn the_step_can_choose_a_function_before_receiving_the_byte() {
    let src = include_str!("../../book/src/examples/first-nonzero.sigmal");
    let explicit = r"&{ ... } = .machine;
        step = \ (a : U32) (b : U8) -> U32 = ^ eqWord a 0 {
            True => widen b; False => a;
        };
        foldBytes step 0";
    let ir = |source: &str| {
        Compiler::new()
            .check(source.as_bytes())
            .unwrap()
            .byte_fold_ir("first", Target::Wasm32)
            .unwrap()
    };
    assert_eq!(ir(src), ir(explicit));
}

#[test]
fn each_replayed_use_spends_the_same_request_budget() {
    let mut src = String::from(
        r"&{ ... } = .machine; \ (flag : U32) -> U32 = {
        f0 = wrapAdd flag; ",
    );
    for i in 0..22 {
        src += &format!(
            r"f{} = ^ eqWord flag {i} {{
            True => \ (x : U32) -> U32 = f{i} (wrapAdd 1 x);
            False => \ (x : U32) -> U32 = f{i} (wrapAdd 2 x);
        }}; ",
            i + 1
        );
    }
    src += "f22 0 }";
    let mut compiler = Compiler::new();
    compiler.limits.steps = 50_000;
    let checked = compiler.check(src.as_bytes()).unwrap();
    assert_eq!(
        checked.llvm_ir("branch", 1).unwrap_err().kind,
        ErrorKind::Limit
    );
}

const CODEC: &str = include_str!("../../book/src/examples/option-codec.sigmal");

fn wire(codec: &str) -> Compiler {
    let mut compiler = Compiler::new();
    for (key, src) in [
        (
            "wireInputs",
            include_str!("../../book/src/examples/option-inputs.sigmal"),
        ),
        ("codec", codec),
        (
            "words",
            include_str!("../../book/src/examples/option-words.sigmal"),
        ),
    ] {
        compiler.add_unit(key, src.as_bytes()).unwrap();
    }
    compiler
}

#[test]
fn the_codec_must_prove_the_claim_about_its_exported_functions() {
    let c = wire(CODEC);
    c.check(b".codec.roundTrip (.wireInputs.Option.Some (.machine.U8) 255)")
        .unwrap();
    for (before, after) in [
        ("tag = 1;", "tag = 2;"),
        ("ok (some w.payload)", "ok none"),
        ("False => invalid;", "False => Result.Err U8 Unit unit;"),
    ] {
        let bad = wire(&CODEC.replace(before, after));
        let err = bad.check(b".words").unwrap_err();
        assert_eq!(err.unit.as_deref(), Some("codec"));
        assert_eq!(err.kind, ErrorKind::Invalid);
    }
    let different = wire(&CODEC.replace(
        "encode = encode;",
        r"encode = \ (_ : MaybeByte) -> Wire = &{ tag = 2; payload = 0; };",
    ));
    different.check(b".codec").unwrap();
    let err = different.check(b".words").unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("words"));
    assert!(err.message.contains("expected type"), "{err}");

    let weaker = wire(&CODEC.replace("(decode (encode x))", "(ok x)"));
    weaker.check(b".codec").unwrap();
    let err = weaker.check(b".words").unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("words"));
    assert!(err.message.contains("expected type"), "{err}");
}

#[test]
fn byte_extraction_and_both_wire_directions_compute_before_export() {
    let c = wire(CODEC);
    for (source, expected) in [
        (".machine.widen (.machine.lowByte 4294967295)", 255),
        (".machine.widen (.machine.lowByte 256)", 0),
        (".machine.widen (.machine.lowByte 511)", 255),
        (".words.encodePair 255", 511),
        (".words.encodePair 256", 0),
        (".words.encodePair 300", 65536),
        (".words.decodePair 1 255", 255),
        (".words.decodePair 0 0", 256),
        (".words.decodePair 0 1", 257),
        (".words.decodePair 257 0", 257),
        (".words.decodePair 1 256", 257),
    ] {
        assert_eq!(
            c.check(source.as_bytes()).unwrap().as_u32(),
            Some(expected),
            "{source}"
        );
    }
    for (field, arity) in [("encodePair", 1), ("decodePair", 2)] {
        let checked = c.check(format!(".words.{field}").as_bytes()).unwrap();
        let ir = checked.llvm_ir(field, arity).unwrap();
        assert!(ir.contains("trunc i32") && ir.contains("select i1"));
    }
    let padded = wire(&CODEC.replacen("False => invalid;", "False => ok none;", 1));
    assert_eq!(
        padded.check(b".words.decodePair 0 1").unwrap().as_u32(),
        Some(256)
    );
}
