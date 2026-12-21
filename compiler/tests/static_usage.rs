// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Diagnostic};

const GENERIC: &str = include_str!("../../book/src/examples/generic-handle.sigmal");
const CLIENT: &str = include_str!("../../book/src/examples/specialize-handle.sigmal");

fn compiler() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("generic", GENERIC.as_bytes()).unwrap();
    c.add_unit(
        "handles",
        include_bytes!("../../book/src/examples/handles.sigmal"),
    )
    .unwrap();
    c
}

fn check(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let (start, _) = CLIENT.split_once("    send =").unwrap();
    let (_, end) = CLIENT.split_once("\n};").unwrap();
    compiler().check(format!("{start}{body}\n}};{end}").as_bytes())
}

#[test]
fn explicit_inferred_and_partial_type_arguments_keep_the_same_grants() {
    let mut c = compiler();
    c.add_unit("forward", CLIENT.as_bytes()).unwrap();
    let item = c
        .check(
            br"\ (n : .machine.U32) -> .machine.U32 =
        .handles.tag (.forward (&{ number = n; }))",
        )
        .unwrap();
    assert!(
        item.llvm_ir("forward", 1)
            .unwrap()
            .contains("ret i32 %arg0")
    );
    for body in [
        "pass H h",
        "p = pass; p _ h",
        "pass _ (pass _ h)",
        "send = pass H; _ = tag (lend _ h); send h",
        "send = pass H; moved = send h; send moved",
        "_ (H) = h; pass H _",
        "f = ^ 0 { Zero => pass H; S(_) => .handles.pass; }; f h",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, reason) in [
        ("moved = pass _ h; pass H h", "moved"),
        ("v = lend _ h; pass _ h", "live shared"),
        ("pass H (lend _ h)", "ownership"),
        ("f = lend H; v = f h; pass _ h", "live shared"),
        ("_ (H) = h; moved = pass H _; pass H _", "moved"),
        ("pass (.machine.U32) h", "expected type"),
        ("_ = pass (.machine.U32) 7; h", "ownership"),
        ("_ = pass _ (&{ left = h; }); h", "ownership"),
        (
            "f = ^ 0 { Zero => pass H; S(_) => lend H; }; f h",
            "incompatible",
        ),
    ] {
        let err = check(body).expect_err("bad use");
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn static_parameters_do_not_supply_authority_or_copyability() {
    for (from, to, reason) in [
        ("from = 1", "from = 0", "exceeds"),
        ("uses Use.Move", "uses Use.Copy", "parameter use"),
        ("Use.Static", "Use.Move", "type parameter must use Static"),
        (
            "keeps = List.Nil Nat",
            "keeps = List.Cons Nat 0 (List.Nil Nat)",
            "keeps must name the moved parameter",
        ),
        ("Contract 1 T pass", "Contract 0 T pass", "expected type"),
        (
            "(x : A) -> A = x;",
            "(x : A) -> A = { _ = A; x };",
            "static parameter",
        ),
    ] {
        let err = compiler()
            .check(GENERIC.replace(from, to).as_bytes())
            .expect_err("invalid contract");
        assert!(err.message.contains(reason), "{to}: {err}");
    }
    let higher = GENERIC.replace("$ { 0 }", "$ { 1 }").replace("1 T", "2 T");
    compiler().check(higher.as_bytes()).unwrap();
}

#[test]
fn a_static_handle_can_be_mentioned_after_it_moves_but_cannot_be_read() {
    let header = r"&{ Contract; Use; Entries; Loan; Outcome; transfer; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        &{ H; tag; pass; } = .handles;
        W = .machine.U32;
        T = H -> W;
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        stamp = \ (x : H) -> W = 7;
        _ (Contract 0 T stamp) = Contract.Publish 0 T stamp (List.Cons Use Use.Static (List.Nil Use))
            done done Entries.NoCallbacks;
        f = \ (h : H) -> H = { moved = pass h; _ = stamp h; moved };
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    let c = compiler();
    c.check(header.as_bytes()).unwrap();
    c.check(header.replace("stamp h", "stamp (pass h)").as_bytes())
        .unwrap();
    let direct = header.replace("stamp h", "pass h");
    assert!(
        c.check(direct.as_bytes())
            .unwrap_err()
            .message
            .contains("moved")
    );
    for expr in [
        "tag x",
        "x.number",
        "{ _ = pass x; 7 }",
        r"{ read = \ (_ : W) -> W = tag x; read 0 }",
        "^ x { Wrap(_) => 7; }",
        "^ 0 { Zero => 7; S(_) => tag x; }",
    ] {
        let bad = header.replace("W = 7;", &format!("W = {expr};"));
        let err = c.check(bad.as_bytes()).expect_err("static read");
        assert!(err.message.contains("static parameter"), "{expr}: {err}");
    }
    let read = header.replace("stamp h", "tag h");
    assert!(
        c.check(read.as_bytes())
            .unwrap_err()
            .message
            .contains("moved")
    );
}

#[test]
fn static_arguments_are_checked_but_emit_no_work() {
    let src = r"&{ Contract; Use; Entries; Loan; Outcome; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        W = .machine.U32;
        T = W -> W;
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        stamp = \ (x : W) -> W = 7;
        _ (Contract 0 T stamp) = Contract.Publish 0 T stamp (List.Cons Use Use.Static (List.Nil Use))
            done done Entries.NoCallbacks;
        \ (n : W) -> W = stamp (.machine.wrapAdd n 1)";
    let c = compiler();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("stamp", 1)
        .unwrap();
    assert!(
        ir.contains("ret i32 7") && !ir.contains("add i32") && !ir.contains("call "),
        "{ir}"
    );
    let bad = src.replace("n 1", "n (.handles.H)");
    let err = c.check(bad.as_bytes()).unwrap_err();
    assert!(err.message.contains("expected type"), "{err}");
    let (decl, _) = src.split_once(r"\ (n : W)").unwrap();
    let direct = c.check(format!("{decl} stamp").as_bytes()).unwrap();
    let ir = direct.llvm_ir("stamp", 1).unwrap();
    assert!(
        ir.contains("@stamp(i32 %arg0)") && ir.contains("ret i32 7"),
        "{ir}"
    );
}

#[test]
fn a_recursive_call_does_not_capture_a_static_argument() {
    let src = r"&{ Contract; Use; Entries; Loan; Outcome; transfer; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        &{ H; pass; tag; } = .handles;
        W = .machine.U32;
        T = W -> Nat -> W;
        spin = \ (x : W) (n : Nat) -> W = ^ n {
            Zero => 7;
            S(m) => spin x m;
        };
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 T spin) = Contract.Publish 0 T spin
            (List.Cons Use Use.Static (List.Cons Use Use.Copy (List.Nil Use))) done done Entries.NoCallbacks;
        f = \ (h : H) -> H = {
            later = \ (n : Nat) -> W = spin (tag h) n;
            moved = pass h;
            _ = later 2;
            moved
        };
        _ (Contract 0 (H -> H) f) = transfer H f;
        \ (n : W) -> W = tag (f (&{ number = n; }))";
    let c = compiler();
    let ir = c
        .check(src.as_bytes())
        .unwrap()
        .llvm_ir("later", 1)
        .unwrap();
    assert!(
        ir.contains("ret i32 %arg0") && !ir.contains("call "),
        "{ir}"
    );
    for (from, to, reason) in [
        ("Use.Static", "Use.Copy", "live shared"),
        ("Zero => 7", "Zero => x", "static parameter"),
    ] {
        let err = c.check(src.replace(from, to).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{err}");
    }
}

#[test]
fn a_type_is_never_a_runtime_owner() {
    let src = r"&{ Contract; Use; Entries; Loan; Outcome; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        F = $ { 0 };
        T = F -> F;
        idT = \ (A : F) -> F = A;
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 1 T idT) = Contract.Publish 1 T idT
            (List.Cons Use Use.Move (List.Nil Use)) done done Entries.NoCallbacks;
        idT";
    let c = compiler();
    for domain in ["$ { 0 }", "$ { 0 } -> $ { 0 }", "Nat -> Nat -> $ { 0 }"] {
        let case = src.replace("$ { 0 }", domain);
        let err = c.check(case.as_bytes()).unwrap_err();
        assert!(
            err.message.contains("type parameter must use Static"),
            "{domain}: {err}"
        );
    }
    let ordinary = src.replace("$ { 0 }", "Nat -> Nat").replace("1 T", "0 T");
    c.check(ordinary.as_bytes()).unwrap();
}

#[test]
fn a_static_length_can_index_a_moved_argument() {
    let src = r"&{ Contract; Use; Entries; Loan; Outcome; } = .std.ownership;
        &{ List; Nat; Vec; } = .std.core;
        H = .handles.H;
        T = \ (n : Nat) -> Vec H n -> Vec H n;
        pass = \ (n : Nat) (x : Vec H n) -> Vec H n = x;
        uses = List.Cons Use Use.Static (List.Cons Use Use.Move (List.Nil Use));
        empty : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 T pass) = Contract.Publish 0 T pass uses empty empty Entries.NoCallbacks;
        pass";
    let c = compiler();
    c.check(src.as_bytes()).unwrap();
    let copied = src.replace("Use.Static", "Use.Copy");
    let err = c.check(copied.as_bytes()).unwrap_err();
    assert!(err.message.contains("depend only on static"), "{err}");
}

#[test]
fn different_static_parameters_are_distinct_before_specialization() {
    let src = r"&{ Contract; Use; Entries; Loan; Outcome; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        T = \ (A : $ { 0 }) (B : $ { 0 }) -> A -> B -> A;
        first = \ (A : $ { 0 }) (B : $ { 0 }) (x : A) (y : B) -> A = x;
        static = List.Cons Use Use.Static;
        uses = static (static (List.Cons Use Use.Move (static (List.Nil Use))));
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 1 T first) = Contract.Publish 1 T first uses done done Entries.NoCallbacks;
        first";
    let c = compiler();
    c.check(src.as_bytes()).unwrap();
    let bad = src
        .replace("B -> A;", "B -> B;")
        .replace("A = x;", "B = y;");
    let err = c.check(bad.as_bytes()).unwrap_err();
    assert!(err.message.contains("must return the owner"), "{err}");
}
