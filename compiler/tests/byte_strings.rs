// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};
use std::fmt::Write;

const PROOF: &str = include_str!("../../book/src/examples/byte-string-proof.sigmal");
const CHOICE: &str = include_str!("../../book/src/examples/byte-choice.sigmal");
const PACKET: &str = include_str!("../../book/src/examples/byte-packet.sigmal");
const TAG: &str = include_str!("../../book/src/examples/byte-tag.sigmal");
const PRE: &str = r"&{ ByteString; BytesSym; bytes; Vec; Nat; Fin; List; lookup; } = .std.core;
    &{ U8; } = .machine;";

fn reject(c: &Compiler, src: &str) {
    let err = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid, "{src}\n{err}");
    assert!(!err.span.is_empty() && err.span.end <= src.len(), "{err}");
}

#[test]
fn a_byte_literal_preserves_the_solution_of_a_preceding_hole() {
    let source = format!(
        r#"{PRE}
        keep = \ (n : Nat) (data : ByteString) -> Nat = n;
        _ (Nat) = 42;
        keep _ b"x""#
    );
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(unit.as_nat(), Some(42));
}

#[test]
fn compact_and_constructed_strings_agree_across_units() {
    let mut c = Compiler::new();
    c.add_unit("literal", br#"b"\x00\x01""#).unwrap();
    c.add_unit(
        "built",
        format!(
            r"{PRE}
        O = Fin 256;
        one = Fin.Next 255 (Fin.First 254);
        xs = List.Cons O (Fin.First 255) (List.Cons O one (List.Nil O));
        ByteString.Wrap (&{{ octets = xs; }})"
        )
        .as_bytes(),
    )
    .unwrap();
    let src = format!(
        r#"{PRE}
        Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
        _witness1 : Eq ByteString (.literal) (.built) = Eq.Refl ByteString (.built);
        _witness2 : Eq (.std.core.Sym) (BytesSym (.built)) (BytesSym (.literal)) =
            Eq.Refl (.std.core.Sym) (BytesSym (.literal));
        c : .std.core.prelude.ByteString = .built;
        keys = &{{ @{{ BytesSym c }} = 42; @{{ BytesSym b"\0" }} = 17; }};
        keys.@{{ BytesSym (.literal) }}"#
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    for (expression, answer) in [
        (r"Wrap r = .literal; bytes.length (ByteString.Wrap r)", 2),
        (
            r"&{ octets; } = .built; .std.core.list.length (Fin 256) octets",
            2,
        ),
        (
            r#"s : ByteString = &{ octets = List.Nil (Fin 256); };
            t = &{ @{ BytesSym b"" } = 42; }; t.@{ BytesSym s }"#,
            42,
        ),
    ] {
        let program = format!("{PRE} {expression}");
        assert_eq!(c.check(program.as_bytes()).unwrap().as_nat(), Some(answer));
    }
    reject(
        &c,
        &src.replace(r#"BytesSym b"\0""#, r#"BytesSym b"\0\x01""#),
    );
    reject(
        &c,
        &format!(
            r"{PRE} Fake = &@{{}} {{ octets : List (Fin 256); }};
        x : Fake = .literal; x"
        ),
    );
    reject(
        &c,
        &format!(r"{PRE} x : ByteString = &{{ octets = List.Nil U8; }}; x"),
    );
    reject(&c, ".std.core.prelude.bytes");
}

#[test]
fn a_neutral_digit_or_tail_does_not_give_a_closed_symbol() {
    let c = Compiler::new();
    let src = format!(
        r#"{PRE}
        O = Fin 256;
        r = &{{ @{{ BytesSym b"" }} = 0; @{{ BytesSym b"\0" }} = 1; }};
        \ (x : O) (xs : List O) -> Nat = {{
            s : ByteString = &{{ octets = List.Cons O x xs; }};
            r.@{{ BytesSym s }}
        }}"#
    );
    reject(&c, &src.replace("O x xs", "O (Fin.First 255) xs"));
    reject(&c, &src.replace("O x xs", "O x (List.Nil O)"));
    c.check(
        src.replace("O x xs", "O (Fin.First 255) (List.Nil O)")
            .as_bytes(),
    )
    .unwrap();
}

#[test]
fn all_octets_agree_with_the_checked_definition_and_vector_constructors() {
    let c = Compiler::new();
    // Rewrap the same list so the second call uses ordinary elimination.
    // Compare both with independently written Vec constructors.
    for start in (0..256).step_by(16) {
        let mut src = format!(
            r"{PRE}
            Eq = \ (A : $ {{ 0 }}) (x : A) (y : A) -> $ {{ 0 }} = #{{ Refl : Eq A x x; }};
            v0 = Vec.Nil U8;
            l0 = List.Nil U8;"
        );
        let mut literal = String::new();
        for n in 0..16 {
            write!(literal, "\\x{:02x}", start + n).unwrap();
            writeln!(src, "v{} = Vec.Cons U8 {n} {} v{n};", n + 1, start + 15 - n).unwrap();
            writeln!(src, "l{} = List.Cons U8 {} l{n};", n + 1, start + 15 - n).unwrap();
        }
        write!(
            src,
            r#"
            s = b"{literal}";
            unpacked = ByteString.Wrap (&{{ octets = s.octets; }});
            T = Vec U8 16;
            _witness3 : Eq T (bytes.toVec s) v16 = Eq.Refl T v16;
            _witness4 : Eq T (bytes.toVec unpacked) v16 = Eq.Refl T v16;
            _witness5 : Eq Nat (bytes.length unpacked) (bytes.length s) = Eq.Refl Nat 16;
            L = List U8;
            _witness6 : Eq L (bytes.toList s) l16 = Eq.Refl L l16;
            _witness7 : Eq L (bytes.toList unpacked) l16 = Eq.Refl L l16;
            table = &{{ @{{ BytesSym unpacked }} = 42; }};
            table.@{{ BytesSym s }}"#
        )
        .unwrap();
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
        if start == 0 {
            reject(
                &c,
                &src.replace(
                    "Eq L (bytes.toList s) l16 =",
                    "Eq L (bytes.toList s) (List.Nil U8) =",
                ),
            );
        }
    }
}

#[test]
fn conversion_keeps_the_index_and_the_byte_order() {
    let c = Compiler::new();
    c.check(PROOF.as_bytes()).unwrap();
    reject(
        &c,
        &PROOF.replace("wrapAdd8 (low k j) 1", "wrapAdd8 (low k j) 2"),
    );
    reject(&c, &PROOF.replace("Fin.First 255", "Fin.First 254"));
    reject(&c, &PROOF.replace(r#"b"\0""#, r#"b"\x01""#));
    let result = c.check(PACKET.as_bytes()).unwrap();
    assert_eq!(result.as_u32(), Some(42));
    assert_eq!(
        result.llvm_ir("answer", 0).unwrap(),
        c.check(include_bytes!("../../book/src/examples/answer.sigmal"))
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap()
    );
    reject(&c, &PACKET.replace("Vec U8 3", "Vec U8 2"));
    reject(&c, &PACKET.replace("bytes.toVec ", ""));
    reject(&c, &PACKET.replace("b\"", "c\""));
    reject(&c, &PACKET.replace(r#"b"\0\x2a\xff""#, r#""abc""#));
    let src = format!(
        r#"{PRE}
        fake = &{{ length = \ (_ : ByteString) -> Nat = 42;
                   toVec = \ (_ : ByteString) -> Vec U8 0 = Vec.Nil U8; }};
        _witness6 : Vec U8 0 = fake.toVec b"abc";
        fake.length b"abc""#
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
}

#[test]
fn a_runtime_byte_string_can_change_length() {
    let c = Compiler::new();
    let ir = c
        .check(CHOICE.as_bytes())
        .unwrap()
        .llvm_ir("chooseByte", 1)
        .unwrap();
    assert_eq!(ir.matches("icmp").count(), 1);
    assert!(
        ir.contains("select i1") && ir.contains("i32 255") && ir.contains("i32 42"),
        "{ir}"
    );
    for (flag, result) in [(0, 255), (1, 42), (u32::MAX, 42)] {
        let src = format!("({{ {CHOICE} }}) {flag}");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u32(), Some(result));
    }
    reject(&c, &CHOICE.replace("U8 _ v", "U8 3 v"));
}

#[test]
fn each_position_agrees_with_the_partially_applied_lookup() {
    let c = Compiler::new();
    let vector = format!(
        r#"{PRE}
        xs = bytes.toVec b"\x11\0\xff\x19";
        read = lookup U8 4 xs;
        Eq = \ (x : U8) (y : U8) -> $ {{ 0 }} = #{{ Refl : Eq x x; }};"#
    );
    for (i, want) in [17, 0, 255, 25].into_iter().enumerate() {
        let src = format!(
            r"{vector}
            first = Fin.First 3;
            i = ^ .std.core.checkIndex 4 {i} {{ Ok j => j; Err _ => first; }};
            p : Eq (lookup U8 _ xs i) (read i) = Eq.Refl (read i);
            lookup U8 _ xs i"
        );
        assert_eq!(c.check(src.as_bytes()).unwrap().as_u8(), Some(want));
    }
    let mixed = format!(
        r"{vector}
        i = ^ .std.core.checkIndex 3 1 {{ Ok j => j; Err _ => Fin.First 2; }};
        lookup U8 _ xs (Fin.Next 3 i)"
    );
    assert_eq!(c.check(mixed.as_bytes()).unwrap().as_u8(), Some(255));
}

#[test]
fn a_local_lookup_keeps_its_own_equations() {
    let src = br#"
        &{ Vec; bytes; Fin; } = .std.core;
        U8 = .machine.U8;
        lookup = \ (_ : $ { 0 }) (_ : .std.core.Nat) (_ : Vec U8 1) (_ : Fin 1) -> U8 = 7;
        lookup U8 1 (bytes.toVec b"*") (Fin.First 0)
    "#;
    assert_eq!(Compiler::new().check(src).unwrap().as_u8(), Some(7));
}

#[test]
fn a_known_prefix_can_end_at_an_open_position_or_start_with_an_open_byte() {
    let c = Compiler::new();
    let src = format!(
        r#"{PRE} tail = bytes.toVec b"{}*";
        read = \ (b : U8) -> Fin 4096 -> U8 = lookup U8 _ (Vec.Cons U8 4095 b tail);
        i = ^ .std.core.checkIndex 4096 4095 {{ Ok j => j; Err _ => Fin.First 4095; }};
        read 17 i"#,
        "a".repeat(4094)
    );
    assert_eq!(c.check(src.as_bytes()).unwrap().as_u8(), Some(42));
    let two = format!(
        r#"{PRE} tail = bytes.toVec b"{}*";
        read = \ (x : U8) (y : U8) -> Fin 4096 -> U8 =
            lookup U8 _ (Vec.Cons U8 4095 x (Vec.Cons U8 4094 y tail));
        i = ^ .std.core.checkIndex 4096 4095 {{ Ok j => j; Err _ => Fin.First 4095; }};
        read 17 18 i"#,
        "a".repeat(4093)
    );
    for (position, want) in [("0", 17), ("1", 18), ("2", b'a'), ("4095", 42)] {
        let input = two.replace(
            "checkIndex 4096 4095",
            &format!("checkIndex 4096 {position}"),
        );
        assert_eq!(c.check(input.as_bytes()).unwrap().as_u8(), Some(want));
    }
    let shifted = format!(
        r#"{PRE} xs = bytes.toVec b"{}*";
        raise = \ (i : Fin 1) (n : Nat) -> Fin (Nat.S n) =
            ^ n : (\ (m : Nat) -> $ {{ 0 }} = Fin (Nat.S m)) {{
                Zero => i;
                S k => Fin.Next (Nat.S k) (raise i k);
            }};
        read = \ (j : Fin 1) -> U8 = lookup U8 _ xs (raise j 4095);
        read (Fin.First 0)"#,
        "a".repeat(4095)
    );
    assert_eq!(c.check(shifted.as_bytes()).unwrap().as_u8(), Some(42));
}

#[test]
fn a_reader_can_skip_past_a_known_prefix_into_a_parameter() {
    let grow = r"
        S = Nat.S;
        length = \ (n : Nat) -> Nat = ^ n { Zero => 2; S k => S (length k); };
        grow = \ (ys : Vec U8 2) (n : Nat) -> Vec U8 (length n) =
            ^ n : (\ (k : Nat) -> $ { 0 } = Vec U8 (length k)) {
                Zero => ys;
                S k => Vec.Cons U8 (length k) 0 (grow ys k);
            };
        raise = \ (i : Fin 2) (n : Nat) -> Fin (length n) =
            ^ n : (\ (m : Nat) -> $ { 0 } = Fin (length m)) {
                Zero => i;
                S k => Fin.Next (length k) (raise i k);
            };
    ";
    for (body, bound, answer) in [
        (
            r"\ (ys : Vec U8 2) (_ : Fin 1) -> U8 =
                lookup U8 _ (grow ys 4095) (raise (Fin.First 1) 4095)",
            0,
            17,
        ),
        (
            r"\ (ys : Vec U8 2) (j : Fin 1) -> U8 =
                lookup U8 _ (grow ys 4095) (raise (Fin.Next 1 j) 4095)",
            0,
            25,
        ),
        (
            r"\ (ys : Vec U8 2) -> Fin 202 -> U8 = lookup U8 _ (grow ys 200)",
            201,
            0,
        ),
    ] {
        let src = format!(
            r#"{PRE} {grow} read = {body}; read (bytes.toVec b"\x11\x19") (Fin.First {bound})"#
        );
        assert_eq!(
            Compiler::new().check(src.as_bytes()).unwrap().as_u8(),
            Some(answer)
        );
    }
}

#[test]
fn a_long_literal_uses_the_existing_budget() {
    let mut c = Compiler::new();
    let literal: String = (0..=255).rev().map(|b| format!("\\x{b:02x}")).collect();
    let src = format!(
        r#"{PRE} xs : Vec U8 4096 = bytes.toVec b"{}"; lookup U8 _ xs (Fin.First 4095)"#,
        literal.repeat(16)
    );
    // Enough for the vector, but not a recursive answer for every unused tail.
    c.limits.nodes = 32_768;
    assert_eq!(c.check(src.as_bytes()).unwrap().as_u8(), Some(255));
    let second = src.replace("Fin.First 4095", "Fin.Next 4095 (Fin.First 4094)");
    assert_eq!(c.check(second.as_bytes()).unwrap().as_u8(), Some(254));
    let last = src.replace(
        "lookup U8 _ xs (Fin.First 4095)",
        "read = lookup; i = ^ .std.core.checkIndex 4096 4095 { Ok j => j; Err _ => Fin.First 4095; }; read U8 _ xs i",
    );
    assert_eq!(c.check(last.as_bytes()).unwrap().as_u8(), Some(0));
    for reader in [
        "lookup U8 _ xs",
        r"\ (j : Fin 4096) -> U8 = lookup U8 _ xs j",
        r"(\ (v : Vec U8 4096) -> Fin 4096 -> U8 = lookup U8 _ v) xs",
    ] {
        let deferred = last
            .replace("read = lookup;", &format!("read = {reader};"))
            .replace("read U8 _ xs i", "read i");
        assert_eq!(c.check(deferred.as_bytes()).unwrap().as_u8(), Some(0));
    }
    let skip = src.replace(
        "lookup U8 _ xs (Fin.First 4095)",
        r"read = \ (j : Fin 4095) -> U8 = lookup U8 _ xs (Fin.Next 4095 j);
          read (Fin.First 4094)",
    );
    assert_eq!(c.check(skip.as_bytes()).unwrap().as_u8(), Some(254));

    let same = last.replace(
        "read = lookup;",
        r"Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
          read = lookup;
          f = read U8 _ xs;
          g = \ (j : Fin 4096) -> U8 = lookup U8 _ xs j;
          proof : Eq (Fin 4096 -> U8) f g = Eq.Refl (Fin 4096 -> U8) f;",
    );
    assert_eq!(c.check(same.as_bytes()).unwrap().as_u8(), Some(0));
    reject(&c, &same.replace("xs j;", "xs (Fin.First 4095);"));
    let different = same
        .replace(
            "f = read U8 _ xs;",
            r"f = \ (i : Fin 4096) (_ : Fin 4096) -> U8 = read U8 _ xs i;",
        )
        .replace(r"g = \ (j", r"g = \ (_ : Fin 4096) (j")
        .replace("(Fin 4096 -> U8)", "(Fin 4096 -> Fin 4096 -> U8)");
    reject(&c, &different);

    c.limits.nodes = 16_384;
    let err = c.check(src.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Limit);
    assert!(!err.span.is_empty());
    let direct = format!(r#"{PRE} bytes.length b"{}""#, literal.repeat(16));
    assert_eq!(c.check(direct.as_bytes()).unwrap().as_nat(), Some(4096));
}

#[test]
fn a_missing_arm_needs_a_real_byte_difference() {
    let c = Compiler::new();
    for (a, b) in [
        (r"\0", ""),
        (r"\xfe", r"\xff"),
        (r"\0", r"\0\0"),
        ("AB", "AC"),
    ] {
        let src = TAG
            .replace(r#"b"\0""#, &format!("b\"{a}\""))
            .replace("b\"\"", &format!("b\"{b}\""));
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
        reject(&c, &src.replace(&format!("b\"{b}\""), &format!("b\"{a}\"")));
    }
    reject(&c, &TAG.replace(r#"b"""#, r#"b"\x00""#));
    let binding = TAG.replace(
        "^ x { Nul => 42; }",
        "^ x { Nul => { answer = 42; answer }; }",
    );
    assert_eq!(c.check(binding.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&c, &binding.replace("Nul =>", "Blank =>"));
}

#[test]
fn a_digit_built_on_an_open_fin_zero_remains_unknown() {
    let source = r#"&{ ByteString; bytes; Fin; List; Vec; Nat; lookup; } = .std.core;
&{ U8; widen; } = .machine;

shift = \ (n : Nat) -> Fin 0 -> Fin n = ^ n {
    Zero => \ (i : Fin 0) -> Fin 0 = i;
    S k => \ (i : Fin 0) -> Fin (Nat.S k) = Fin.Next k (shift k i);
};
\ (i : Fin 0) -> Nat = {
    O = Fin 256;
    s : ByteString = &{ octets = List.Cons O (shift 256 i) (List.Nil O); };
    f = .std.core.BytesSym;
    r = &{ @{ f b"\0" } = 0; };
    r.@{ f s }
}"#;
    let c = Compiler::new();
    // Even an uninhabited parameter can occur in a well-typed body.
    c.check(source.replace("r.@{ f s }", "0").as_bytes())
        .unwrap();
    let err = c.check(source.as_bytes()).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.message.contains("concrete symbol"), "{err}");
}

#[test]
fn a_constructor_payload_compares_record_fields_by_key() {
    let src = r"&{ Nat; Bool; } = .std.core;
Header = &@{} { enabled : Bool; len : Nat; };
Code = \ (x : Header) -> $ { 0 } = #{
    Good : Code (&{ len = 3; enabled = Bool.True; });
    Empty : Code (&{ enabled = Bool.True; len = 0; });
    Off : Code (&{ enabled = Bool.False; len = 3; });
};
read = \ (x : Code (&{ enabled = Bool.True; len = 3; })) -> Nat = ^ x { Good => 42; };
read Code.Good";
    let c = Compiler::new();
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(42));
    reject(&c, &src.replace("len = 0", "len = 3"));
    reject(&c, &src.replace("Bool.False", "Bool.True"));
}

#[test]
fn inferring_a_string_index_preserves_scope_for_both_spellings() {
    let c = Compiler::new();
    let declarations = r#"&{ ByteString; bytes; Nat; } = .std.core;
        At = \ (s : ByteString) -> $ { 0 } = #{ Key; };
        read = \ (s : ByteString) (_ : At s) -> Nat = bytes.length s;
        _ (ByteString) = b"other";"#;
    for value in [
        r#"b"\xff""#,
        r#"ByteString.Wrap (&{ octets = b"\xff".octets; })"#,
    ] {
        let src = format!("{declarations} read _ (At.Key ({value}))");
        assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(1));
    }
    let open = r"get = \ (s : ByteString) -> Nat =
        read _ (At.Key (ByteString.Wrap (&{ octets = s.octets; })));";
    let src = format!(r#"{declarations} {open} get b"xy""#);
    assert_eq!(c.check(src.as_bytes()).unwrap().as_nat(), Some(2));
    reject(&c, &src.replace("s.octets", "s"));
    let escaping = r"constant = \ (s : ByteString) (f : \ (t : ByteString) -> At s) -> Nat = bytes.length s;
        \ (f : \ (t : ByteString) -> At (ByteString.Wrap (&{ octets = t.octets; }))) -> Nat =
          constant _ f";
    reject(&c, &format!("{declarations} {escaping}"));
}
