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
\ (f : U32) (n : U32) -> U32 = ^ choose f { Absent => n; Here v => wrapAdd n v; }";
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
fn a_selected_function_receives_the_argument_for_its_own_domain() {
    let src = r"&{ ... } = .machine;
Bool = .std.core.Bool;
T = \ (b : Bool) -> $ { 0 } = ^ b { True => U8; False => U32; };
F = \ (b : Bool) -> $ { 0 } = T b -> U32;
\ (x : U32) -> U32 = {
    b = eqWord x 0;
    f = ^ b : F { True => widen; False => wrapAdd 1; };
    arg = ^ b : T { True => lowByte x; False => x; };
    f arg
}";
    let c = Compiler::new();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("choose", 1).unwrap();
    let direct = ir(r"&{ ... } = .machine;
        \ (x : U32) -> U32 = ^ eqWord x 0 { True => widen (lowByte x); False => wrapAdd 1 x; }");
    assert_eq!(ir(src), direct);
    // Equivalent tests can have different slots in the checked term.
    assert_eq!(ir(&src.replace("arg = ^ b", "arg = ^ eqWord x 0")), direct);
    let wrong = src.replace("arg = ^ b", "arg = ^ eqWord x 1");
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    for (input, expected) in [(0, 0), (1, 2), (u32::MAX, 0)] {
        let applied = format!("{{ {src} }} {input}");
        assert_eq!(
            c.check(applied.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
}

#[test]
fn a_later_application_can_reveal_an_earlier_test() {
    // Only after choosing get or other and substituting x for y can
    // the compiler see that the innermost test is the original b.
    let src = r"&{ ... } = .machine;
Bool = .std.core.Bool;
T = \ (b : Bool) -> $ { 0 } = ^ b { True => U8; False => U32; };
F = \ (b : Bool) -> $ { 0 } = T b -> U32;
Get = \ (y : U32) -> F (eqWord y 0);
G = \ (c : Bool) -> $ { 0 } = T c -> Get;
get = \ (y : U32) -> F (eqWord y 0) = ^ eqWord y 0 : F { True => widen; False => wrapAdd 1; };
other = \ (y : U32) -> F (eqWord y 0) = ^ eqWord y 0 : F { True => widen; False => wrapAdd 2; };
\ (x : U32) -> U32 = {
    b = eqWord x 0;
    choose = ^ ltWord x 10 { True => get; False => other; };
    k = ^ b : G {
        True => \ (_ : U8) -> Get = choose;
        False => \ (_ : U32) -> Get = choose;
    };
    arg = ^ b : T { True => lowByte x; False => x; };
    k arg x arg
}";
    let direct = r"&{ ... } = .machine;
\ (x : U32) -> U32 = {
    byte = lowByte x;
    ^ eqWord x 0 {
        True => ^ ltWord x 10 { True => widen byte; False => widen byte; };
        False => ^ ltWord x 10 { True => wrapAdd 1 x; False => wrapAdd 2 x; };
    }
}";
    let c = Compiler::new();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("choose", 1).unwrap();
    assert_eq!(ir(src), ir(direct));
    for (input, expected) in [(0, 0), (1, 2), (10, 12)] {
        let applied = format!("{{ {src} }} {input}");
        assert_eq!(
            c.check(applied.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
    let wrong = src.replace("k arg x arg", "k arg (wrapAdd x 1) arg");
    assert_eq!(
        c.check(wrong.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn the_condition_can_itself_select_a_comparison_or_an_operand() {
    let shared = r"&{ ... } = .machine;
Bool = .std.core.Bool;
T = \ (b : Bool) -> $ { 0 } = ^ b { True => U8; False => U32; };
F = \ (b : Bool) -> $ { 0 } = T b -> U32;
\ (x : U32) -> U32 = {
    c = ltWord x 512;
    flag = \ (d : Bool) -> Bool = ^ d { True => Bool.True; False => Bool.False; };
    pick = \ (d : Bool) -> Bool = ^ flag d { True => eqWord x 298; False => eqWord x 600; };
";
    let nested = shared.to_owned()
        + r"    M = \ (d : Bool) -> $ { 0 } = F (pick d);
    g = ^ c : M {
        True => ^ eqWord x 298 : F { True => widen; False => wrapAdd 1; };
        False => ^ eqWord x 600 : F { True => widen; False => wrapAdd 1; };
    };
    arg = ^ pick c : T { True => lowByte x; False => x; };
    g arg
}";
    let reversed = shared.to_owned()
        + r"    M = \ (d : Bool) -> $ { 0 } = T (pick d);
    g = ^ pick c : F { True => widen; False => wrapAdd 1; };
    arg = ^ c : M {
        True => ^ eqWord x 298 : T { True => lowByte x; False => x; };
        False => ^ eqWord x 600 : T { True => lowByte x; False => x; };
    };
    g arg
}";
    let operand = nested
        .replace(
            "^ flag d { True => eqWord x 298; False => eqWord x 600; }",
            "eqWord (^ d { True => x; False => wrapAdd 1 x; }) 298",
        )
        .replace("eqWord x 600 : F", "eqWord (wrapAdd 1 x) 298 : F");

    let direct = r"&{ ... } = .machine;
\ (x : U32) -> U32 = ^ ltWord x 512 {
    True => ^ eqWord x 298 { True => widen (lowByte x); False => wrapAdd 1 x; };
    False => ^ eqWord x 600 { True => widen (lowByte x); False => wrapAdd 1 x; };
}";
    let c = Compiler::new();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("choose", 1).unwrap();
    // DECISION(2026-12-29): Compare expanded pure SSA results. Why: equivalent branches can share instructions without changing their wiring. Rejected: exact IR text (it depends on instruction sharing).
    let expanded = |source: &str| {
        let code = ir(source);
        let mut definitions = Vec::new();
        let mut result = None;
        for line in code.lines().map(str::trim) {
            if let Some((name, rhs)) = line.split_once(" = ") {
                assert_eq!(name, format!("%v{}", definitions.len()));
                assert!(
                    ["icmp ", "trunc ", "zext ", "add ", "select "]
                        .iter()
                        .any(|op| rhs.starts_with(op))
                );
                definitions.push(rhs.to_owned());
            } else if let Some(value) = line.strip_prefix("ret i32 ") {
                result = Some(value.to_owned());
            } else {
                assert!(line.starts_with("define i32 ") || line == "entry:" || line == "}");
            }
        }
        let mut result = result.unwrap();
        for (index, rhs) in definitions.iter().enumerate().rev() {
            result = result.replace(&format!("%v{index}"), &format!("({rhs})"));
        }
        result
    };
    for src in [&nested, &reversed] {
        assert_eq!(expanded(src), expanded(direct));
        for (input, expected) in [(298, 42), (299, 300), (600, 88), (601, 602)] {
            let applied = format!("{{ {src} }} {input}");
            assert_eq!(
                c.check(applied.as_bytes()).unwrap().as_u32(),
                Some(expected)
            );
        }
    }
    let expected = direct.replace("eqWord x 600", "eqWord (wrapAdd 1 x) 298");
    assert_eq!(expanded(&operand), expanded(&expected));
    for input in [297, 298, 600, 601] {
        let applied = |source: &str| format!("{{ {source} }} {input}");
        assert_eq!(
            c.check(applied(&operand).as_bytes()).unwrap().as_u32(),
            c.check(applied(&expected).as_bytes()).unwrap().as_u32()
        );
    }
}

#[test]
fn a_selected_record_supplies_both_the_item_and_its_reader() {
    let src = include_str!("../../book/src/examples/read-packet.sigmal");
    let mut c = Compiler::new();
    c.add_unit("read", src.as_bytes()).unwrap();
    let ir = |s: &str| {
        c.check(s.as_bytes())
            .unwrap()
            .llvm_ir("readPacket", 1)
            .unwrap()
    };
    let direct = r"&{ ... } = .machine;
        \ (x : U32) -> U32 = ^ ltWord x 512 {
            True => widen (lowByte x);
            False => wrapAdd 1 x;
        }";
    assert_eq!(ir(".read"), ir(direct));
    for (input, expected) in [(0, 0), (298, 42), (511, 255), (512, 513), (u32::MAX, 0)] {
        let applied = format!(".read {input}");
        assert_eq!(
            c.check(applied.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
    for wrong in [
        src.replace("read = widen", "read = wrapAdd 2"),
        src.replace("p.read p.item", "p.read x"),
        src.replace("p.read p.item", "p.read (lowByte x)"),
    ] {
        let err = c.check(wrong.as_bytes()).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid);
        assert!(!err.span.is_empty());
    }
}

#[test]
fn projecting_a_selected_record_preserves_the_previous_word() {
    let source = r"&{ U32; eqWord; wrapAdd; } = .machine;
twice = \ (f : U32 -> U32) (x : U32) -> U32 = f (f x);
R = &{ v : U32; unused : U32; };
f = \ (x : U32) -> U32 = {
    r : R = ^ eqWord x 0 {
        True => &{ unused = 123; v = x; };
        False => &{ v = wrapAdd x 1; unused = 456; };
    };
    r.v
};
\ (x : U32) -> U32 = twice (twice (twice (twice (twice (twice (twice f)))))) x";
    let compiler = Compiler::new();
    for (x, expected) in [
        (0u32, 0u32),
        (1, 129),
        (u32::MAX - 128, u32::MAX),
        (u32::MAX - 127, 0),
        (u32::MAX, 0),
    ] {
        let call = format!("step = {{ {source} }}; step {x}");
        assert_eq!(
            compiler.check(call.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
    let checked = compiler.check(source.as_bytes()).unwrap();
    let ir = checked.llvm_ir("project", 1).unwrap();
    assert_eq!(ir.matches("select i1").count(), 128);
    assert_eq!(ir.matches("add i32").count(), 128);
}

#[test]
fn projected_fields_keep_their_scalar_widths_and_ignore_function_fields() {
    let source = r"&{ ... } = .machine;
\ (x : U32) -> U32 = {
    p = ^ eqWord x 0 {
        True => &{ small = lowByte x; keep = x; test = ltWord 0 x; other = widen; };
        False => &{ small = lowByte (wrapAdd x 1); keep = x; test = eqWord x 5; other = widen; };
    };
    OUTPUT
}";
    let ir = |output: &str| {
        Compiler::new()
            .check(source.replace("OUTPUT", output).as_bytes())
            .unwrap()
            .llvm_ir("field", 1)
            .unwrap()
    };
    let byte = ir("widen p.small");
    assert!(byte.contains("select i1 %v0, i8 "));
    assert!(byte.contains("zext i8"));
    assert!(ir("^ p.test { True => 15; False => 0; }").contains("select i1 %v0, i1 "));
    let same = ir("p.keep");
    assert!(!same.contains("select"));
    assert!(same.contains("ret i32 %arg0"));
}

#[test]
fn the_reader_can_capture_an_input_and_unpack_a_pair() {
    let src = r"&{ ... } = .machine;
Pair = &{ byte : U8; offset : U32; };
Packet = &{ A : $ { 0 }; item : A; read : A -> U32; };
\ (x : U32) -> U32 = {
    p : Packet = ^ ltWord x 512 {
        True => &{
            A = Pair;
            item = &{ byte = lowByte x; offset = 1; };
            read = \ (r : Pair) -> U32 = wrapAdd x (wrapAdd r.offset (widen r.byte));
        };
        False => &{ A = U32; item = x; read = wrapAdd 1; };
    };
    p.read p.item
}";
    let direct = r"&{ ... } = .machine;
        \ (x : U32) -> U32 = ^ ltWord x 512 {
            True => wrapAdd x (wrapAdd 1 (widen (lowByte x)));
            False => wrapAdd 1 x;
        }";
    let c = Compiler::new();
    let ir = |s: &str| c.check(s.as_bytes()).unwrap().llvm_ir("read", 1).unwrap();
    assert_eq!(ir(src), ir(direct));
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
fn an_open_word_under_a_match_preserves_the_original_branch_values() {
    let source = r"&{ U32; eqWord; wrapAdd; } = .machine;
        choose = \ (x : U32) -> U32 = ^ eqWord x 0 {
            True => 10;
            False => ^ eqWord x 1 { True => x; False => wrapAdd x 2; };
        };
        shifted = \ (y : U32) -> U32 = choose (wrapAdd y 1);
        direct = \ (y : U32) -> U32 = {
            n = wrapAdd y 1;
            ^ eqWord n 0 {
                True => 10;
                False => ^ eqWord n 1 { True => n; False => wrapAdd n 2; };
            }
        };
        Same = \ (a : U32 -> U32) (b : U32 -> U32) -> $ { 0 } = #{ Refl : Same a a; };
        proof : Same shifted direct = Same.Refl shifted;
        shifted";
    let c = Compiler::new();
    for (input, result) in [(0, 1), (1, 4), (u32::MAX, 10)] {
        let value = c.check(format!("{source} {input}").as_bytes()).unwrap();
        assert_eq!(value.as_u32(), Some(result));
    }
    // The branch condition does not add a new conversion rule.
    let changed = source.replace("True => n;", "True => 1;");
    assert_eq!(
        c.check(changed.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
    let ir = c
        .check(source.as_bytes())
        .unwrap()
        .llvm_ir("run", 1)
        .unwrap();
    assert_eq!(ir.matches("select i1").count(), 2);
}

#[test]
fn a_chain_of_shared_functions_stays_within_the_request_budget() {
    let mut src = String::from(
        r"&{ ... } = .machine; \ (x : U32) -> U32 = {
        f0 = wrapAdd 1; ",
    );
    for i in 0..20 {
        src += &format!(
            "f{} = ^ eqWord x {i} {{ True => f{i}; False => f{i}; }}; ",
            i + 1
        );
    }
    src += "test = ^ eqWord x 2 { True => eqWord x 0; False => eqWord x 1; };
            g = ^ test { True => f20; False => f20; }; g x }";
    let c = Compiler::new();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("shared", 1)
        .unwrap();
    assert_eq!(ir.matches("add i32").count(), 1);

    let shifted = format!(
        r"f = {{ {src} }}; \ (y : .machine.U32) -> .machine.U32 = f (.machine.wrapAdd y 1)"
    );
    let ir = c
        .check(shifted.as_bytes())
        .unwrap()
        .llvm_ir("shared", 1)
        .unwrap();
    assert_eq!(ir.matches("add i32").count(), 2);
}

#[test]
fn a_match_can_return_or_increment_the_value_its_test_inspects() {
    let mut src = String::from(
        r"&{ U32; ltWord; wrapAdd; } = .machine;
        grow = \ (x : U32) -> U32 = { n0 = x; ",
    );
    for i in 0..24 {
        src += &format!(
            "n{} = ^ ltWord n{i} {} {{ True => wrapAdd n{i} 1; False => n{i}; }}; ",
            i + 1,
            i + 2
        );
    }
    src += r"n24 }; \ (y : U32) -> U32 = grow (wrapAdd y 1)";
    let compiler = Compiler::new();
    let reversed = src
        .replace("True => wrapAdd", "False => wrapAdd")
        .replace("False => n", "True => n");
    for program in [&src, &reversed] {
        let ir = compiler
            .check(program.as_bytes())
            .unwrap()
            .llvm_ir("grow", 1)
            .unwrap();
        assert_eq!(ir.matches("select i1").count(), 24);
        assert_eq!(ir.matches("icmp ult").count(), 24);
        assert_eq!(ir.matches("add i32").count(), 25);
    }
    for (input, expected) in [(0, 25), (10, 25), (30, 31), (u32::MAX, 24)] {
        let call = format!("f = {{ {src} }}; f {input}");
        assert_eq!(
            compiler.check(call.as_bytes()).unwrap().as_u32(),
            Some(expected)
        );
    }
}

#[test]
fn different_paths_to_the_same_nested_match_share_its_result() {
    let mut src = String::from(
        r"&{ U32; wrapAdd; eqWord; } = .machine;
        share = \ (x : U32) -> U32 = { f0 = wrapAdd 1 x; ",
    );
    for i in 0..24 {
        src += &format!(
            "f{next} = ^ eqWord x {i} {{
                True => f{i};
                False => ^ eqWord x {next} {{ True => f{i}; False => x; }};
            }}; ",
            next = i + 1
        );
    }
    src += r"f24 }; \ (n : U32) -> U32 = share (wrapAdd n 1)";
    let ir = Compiler::new()
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("shared", 1)
        .unwrap();
    assert!(ir.matches("select i1").count() <= 3 * 24);
}

#[test]
fn joining_an_inner_choice_preserves_the_outer_decision() {
    let src = r"&{ ... } = .machine;
\ (x : U32) (y : U32) -> U32 = {
    b = eqWord x 0;
    first = ^ b { True => wrapAdd 1; False => wrapAdd 2; };
    payload : U32 = ^ b { True => 10; False => 20; };
    c = eqWord y 0;
    delta : U32 = ^ c { True => 3; False => 4; };
    second = ^ c { True => wrapAdd delta; False => wrapSub delta; };
    combined = second payload;
    first combined
}";
    let c = Compiler::new();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("nested", 2)
        .unwrap();
    for payload in [10, 20] {
        assert!(ir.contains(&format!("add i32 3, {payload}")));
        assert!(ir.contains(&format!("sub i32 4, {payload}")));
    }
}

#[test]
fn independent_results_are_shared_across_dependent_stages() {
    let mut src = String::from(
        r"&{ ... } = .machine;
        Bool = .std.core.Bool;
        T = \ (b : Bool) -> $ { 0 } = ^ b { True => U8; False => U32; };
        F = \ (b : Bool) -> $ { 0 } = T b -> U32;
        \ (x : U32) -> U32 = { y0 = x; ",
    );
    for i in 0..24 {
        src += &format!(
            "c{i} = ltWord x {next};
             f{i} = ^ c{i} : F {{ True => widen; False => wrapAdd 1; }};
             a{i} = ^ c{i} : T {{ True => lowByte y{i}; False => y{i}; }};
             y{next} = f{i} a{i}; ",
            next = i + 1
        );
    }
    src += "y24 }";
    let c = Compiler::new();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("stages", 1)
        .unwrap();
    assert_eq!(ir.matches("select i1").count(), 24);
    assert_eq!(ir.matches("add i32").count(), 24);

    // Inside either branch, all stages still depend on b. They can
    // share results within that branch but not with the other one.
    let outer = src
        .replace(
            "y0 = x;",
            "b = eqWord x 30;
            y0 : U32 = ^ b { True => wrapAdd 2 x; False => x; };",
        )
        .replace(
            "y24 }",
            "g = ^ b { True => wrapAdd 1; False => wrapAdd 2; }; g y24 }",
        );
    let ir = c
        .check(outer.as_bytes())
        .unwrap()
        .llvm_ir("stages", 1)
        .unwrap();
    assert_eq!(ir.matches("select i1").count(), 2 * 24 + 1);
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
    let mut compiler = Compiler::new();
    compiler.limits.steps = 50_000;
    let ir = |body: &str| {
        let program = format!("{src}{body} }}");
        compiler
            .check(program.as_bytes())
            .unwrap()
            .llvm_ir("branch", 1)
    };
    assert_eq!(ir("f22 0").unwrap_err().kind, ErrorKind::Limit);

    // Only the true branch reads guarded. Both a projected field and
    // a later comparison must preserve the decision that ruled out f22.
    for (body, expected) in [
        (
            "p : &{ v : U32; } = ^ b { True => &{ v = guarded; }; False => &{ v = 6; }; };",
            "i32 5, i32 6",
        ),
        (
            "a : U32 = ^ b { True => guarded; False => 6; };
          p : &{ v : U32; } = ^ eqWord a 5 { True => &{ v = 1; }; False => &{ v = 2; }; };",
            "i32 1, i32 2",
        ),
    ] {
        let code = ir(&format!(
            "b = eqWord flag 42;
             guarded : U32 = ^ b {{ True => 5; False => f22 0; }};
             {body} p.v",
        ))
        .unwrap();
        assert_eq!(code.matches("select i1").count(), 1);
        assert!(code.contains(expected));
    }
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
