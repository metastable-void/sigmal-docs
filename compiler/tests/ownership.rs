// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Diagnostic, ErrorKind};

const HANDLES: &str = include_str!("../../book/src/examples/handles.sigmal");
const CLIENT: &str = include_str!("../../book/src/examples/forward-handle.sigmal");

fn client(handles: &str, source: &str) -> Result<sigmal::Checked, Diagnostic> {
    let mut c = Compiler::new();
    c.add_unit("handles", handles.as_bytes())?;
    c.check(source.as_bytes())
}

#[test]
fn moves_survive_reduction_and_refer_to_the_written_holder() {
    let checked = client(HANDLES, CLIENT).unwrap();
    assert!(
        checked
            .llvm_ir("forward", 1)
            .unwrap()
            .contains("ret i32 %arg0")
    );
    let stale = CLIENT.replace("pass moved", "pass h");
    let err = client(HANDLES, &stale).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Invalid);
    assert!(err.message.contains("moved handle"), "{err}");
    assert_eq!(err.span.start, stale.rfind("pass h").unwrap() + 5);
    let raw = stale.replace("_ (Contract 0 (H -> H) forward) = transfer H forward;", "");
    assert_eq!(
        client(HANDLES, &raw)
            .unwrap()
            .llvm_ir("forward", 1)
            .unwrap(),
        checked.llvm_ir("forward", 1).unwrap()
    );
    client(HANDLES, &CLIENT.replace("moved", "h")).unwrap();
    let used = CLIENT.replace("pass moved", "later = tag h; pass moved");
    assert!(
        client(HANDLES, &used)
            .unwrap_err()
            .message
            .contains("moved handle")
    );
}

#[test]
fn copying_a_symbol_does_not_grant_copies_of_an_owner() {
    let source = r#"&{ Contract; Use; Outcome; Entries; Loan; } = .std.ownership;
        &{ List; Nat; Sym; TextSym; } = .std.core;
        f = \ (s : Sym) -> Sym = {
            echo = \ (x : Sym) -> Sym = x;
            first = echo s;
            echo s
        };
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 (Sym -> Sym) f) = Contract.Publish 0 (Sym -> Sym) f
            (List.Cons Use Use.Copy (List.Nil Use)) done done Entries.NoCallbacks;
        f (TextSym "k")"#;
    Compiler::new().check(source.as_bytes()).unwrap();
    let local = source.replace("f (TextSym \"k\")", "k = @{}; f k");
    Compiler::new().check(local.as_bytes()).unwrap();

    let projected = r#"&{ Contract; inspect; } = .std.ownership;
        &{ Sym; TextSym; } = .std.core;
        H = &@{} { key : Sym; };
        get = \ (h : H) -> Sym = h.key;
        _ (Contract 0 (H -> Sym) get) = inspect H Sym get;
        get (&{ key = TextSym "id"; })"#;
    Compiler::new().check(projected.as_bytes()).unwrap();

    let owned = r"&{ Contract; Use; Outcome; Entries; Loan; } = .std.ownership;
        &{ List; Nat; } = .std.core;
        H = .handles.H;
        f = \ (h : H) -> H = h;
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 (H -> H) f) = Contract.Publish 0 (H -> H) f
            (List.Cons Use Use.Copy (List.Nil Use)) done done Entries.NoCallbacks;
        f";
    let err = client(HANDLES, owned).unwrap_err();
    assert!(err.message.contains("unsupported parameter use"), "{err}");

    let unchecked = r#"&{ Contract; inspect; } = .std.ownership;
        H = .handles.H;
        Sym = .std.core.Sym;
        raw = \ (h : H) -> Sym = .std.core.TextSym "x";
        f = \ (h : H) -> Sym = raw h;
        _ (Contract 0 (H -> Sym) f) = inspect H Sym f;
        f"#;
    let err = client(HANDLES, unchecked).unwrap_err();
    assert!(
        err.message.contains("no checked ownership contract"),
        "{err}"
    );
}

#[test]
fn a_kept_owner_can_return_a_copied_symbol_in_an_error() {
    let source = r"&{ Contract; Use; Outcome; Entries; Loan; } = .std.ownership;
        &{ List; Nat; Bool; Sym; Result; } = .std.core;
        H = .handles.H;
        take = \ (h : H) (ready : Bool) (key : Sym) -> Result H Sym = ^ ready {
            True => Result.Ok H Sym h;
            False => Result.Err H Sym key;
        };
        uses = List.Cons Use Use.Move
            (List.Cons Use Use.Copy (List.Cons Use Use.Copy (List.Nil Use)));
        taken : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        retry : Outcome = &{
            retains = List.Nil Loan;
            keeps = List.Cons Nat 0 (List.Nil Nat);
        };
        T = H -> Bool -> Sym -> Result H Sym;
        _ (Contract 0 T take) =
            Contract.Publish 0 T take uses taken retry Entries.NoCallbacks;
        take";
    client(HANDLES, source).unwrap();
    for key in [
        ".std.core.TextSym \"busy\"",
        "(.std.core.TextSym : .std.core.Text -> Sym) (\"busy\" : .std.core.Text)",
        ".std.core.NatSym 7",
        ".std.core.BytesSym b\"busy\"",
        "{ k = @{}; k }",
    ] {
        let literal = source.replace("Result.Err H Sym key", &format!("Result.Err H Sym ({key})"));
        client(HANDLES, &literal).unwrap();
    }
    let alias = source
        .replace("take = ", "make = .std.core.TextSym; take = ")
        .replace("Result.Err H Sym key", "Result.Err H Sym (make \"busy\")");
    client(HANDLES, &alias).unwrap();
    for (adapter, payload) in [
        ("TextSym", "\"busy\""),
        ("NatSym", "7"),
        ("BytesSym", "b\"busy\""),
    ] {
        let local_alias = source.replace(
            "Result.Err H Sym key",
            &format!(
                "{{ make = .std.core.{adapter}; first = make {payload}; Result.Err H Sym (make {payload}) }}"
            ),
        );
        client(HANDLES, &local_alias).unwrap();
    }
    let record_alias = source.replace(
        "Result.Err H Sym key",
        "{ adapters = &{ make = .std.core.TextSym; }; Result.Err H Sym (adapters.make \"busy\") }",
    );
    client(HANDLES, &record_alias).unwrap();
    let moving_alias = source.replace(
        "Result.Err H Sym key",
        "{ make = { moved = .handles.pass h; .std.core.TextSym }; Result.Err H Sym (make \"busy\") }",
    );
    let err = client(HANDLES, &moving_alias).unwrap_err();
    assert!(err.message.contains("cleanup"), "{err}");
    let moving_receiver = source.replace(
        "Result.Err H Sym key",
        "Result.Err H Sym (({ _ = .handles.pass h; .std.core }).TextSym \"busy\")",
    );
    let err = client(HANDLES, &moving_receiver).unwrap_err();
    assert!(err.message.contains("cleanup"), "{err}");
}

#[test]
fn a_nested_result_returns_the_owner_on_both_inner_outcomes() {
    let producer = include_str!("../../book/src/examples/nested-owner-result.sigmal");
    let consumer = include_str!("../../book/src/examples/forward-nested-owner.sigmal");
    let run = |source: &str, client: &str| {
        let mut compiler = Compiler::new();
        compiler.add_unit("handles", HANDLES.as_bytes()).unwrap();
        compiler.add_unit("nested", source.as_bytes()).unwrap();
        compiler.add_unit("forward", client.as_bytes()).unwrap();
        compiler
    };
    let compiler = run(producer, consumer);
    for mode in 0..3 {
        let entry = format!(".handles.tag (.forward (&{{ number = 42; }}) {mode})");
        assert_eq!(compiler.check(entry.as_bytes()).unwrap().as_u32(), Some(42));
    }
    let stale = consumer.replace("Ok taken => pass taken", "Ok taken => pass h");
    let err = run(producer, &stale).check(b".forward").unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let discard = consumer.replace(
        "Some result => ^ result {\n            Ok taken => pass taken;\n            Err taken => pass taken;\n        };",
        "Some _ => pass h;",
    );
    let err = run(producer, &discard).check(b".forward").unwrap_err();
    assert!(err.message.contains("discarding an owner"), "{err}");
    let wrong = producer.replace("Result.Err H H h", "Result.Err H H (&{ number = 7; })");
    let err = run(&wrong, consumer).check(b".forward").unwrap_err();
    assert!(err.message.contains("different owners"), "{err}");
    let missing = producer
        .replace("Result H H", "Result H Nat")
        .replace("Result.Ok H H h", "Result.Ok H Nat h")
        .replace("Result.Err H H h", "Result.Err H Nat 7");
    let err = run(&missing, consumer).check(b".forward").unwrap_err();
    assert!(
        err.message.contains("outcome must return the owner"),
        "{err}"
    );
}

#[test]
fn a_symbol_adapter_checks_a_copied_argument_expression() {
    let source = r"&{ Contract; Use; Outcome; Entries; Loan; } = .std.ownership;
        &{ List; Nat; Sym; NatSym; } = .std.core;
        f = \ (n : Nat) -> Sym = NatSym (Nat.S n);
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 (Nat -> Sym) f) = Contract.Publish 0 (Nat -> Sym) f
            (List.Cons Use Use.Copy (List.Nil Use)) done done Entries.NoCallbacks;
        f 6";
    for body in [
        "NatSym (Nat.S n)",
        "NatSym Nat.Zero",
        "NatSym (Nat.S Nat.Zero)",
    ] {
        let source = source.replace("NatSym (Nat.S n)", body);
        Compiler::new().check(source.as_bytes()).unwrap();
    }

    let moved = r"&{ Contract; inspect; } = .std.ownership;
        &{ Sym; NatSym; } = .std.core;
        H = .handles.H;
        f = \ (h : H) -> Sym = NatSym ({ moved = .handles.pass h; 7 });
        _ (Contract 0 (H -> Sym) f) = inspect H Sym f;
        f";
    let err = client(HANDLES, moved).unwrap_err();
    assert!(err.message.contains("expected ownership"), "{err}");
}

#[test]
fn a_borrowed_variant_can_return_a_copied_symbol() {
    let source = r#"&{ Contract; Use; Outcome; Entries; Loan; Access; Extent; } = .std.ownership;
        &{ List; Nat; Option; Sym; TextSym; } = .std.core;
        f = \ (o : Option Sym) (fallback : Sym) -> Sym = ^ o {
            None => fallback;
            Some key => key;
        };
        none : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        uses = List.Cons Use (Use.Borrow Access.Shared Extent.Whole)
            (List.Cons Use Use.Copy (List.Nil Use));
        T = Option Sym -> Sym -> Sym;
        _ (Contract 0 T f) = Contract.Publish 0 T f uses none none Entries.NoCallbacks;
        f (Option.Some Sym (TextSym "first")) (TextSym "fallback")"#;
    Compiler::new().check(source.as_bytes()).unwrap();
}

const HEADER: &str = r"
&{ ... } = .std.ownership;
&{ H; pass; tag; } = .handles;
lend = \ (h : H) -> H = h;
_ (Contract 0 (H -> H) lend) = share H lend;
";

fn transfer(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let test = format!(
        r"{HEADER} {{
        U = .std.core.Unit; u = .std.core.unit; N = .std.core.Nat; T = .machine.U32;
        run = \ (h : H) -> H = {{ {body} }};
        _ (Contract 0 (H -> H) run) = transfer H run;
        run
    }}"
    );
    client(HANDLES, &test)
}

#[test]
fn nested_lambda_keeps_ownership_types_for_each_segment() {
    transfer(
        "pick = \\ (a : N) -> (N -> N) = \\ (b : N) -> N = ^ b { Zero => a; S k => k; }; seen = pick 2 3; pass h",
    )
    .unwrap();
    transfer(
        "pick = \\ (a : N) -> (N -> N) = ((\\ (b : N) -> N = ^ b { Zero => a; S k => k; }) : N -> N); seen = pick 2 3; pass h",
    )
    .unwrap();
}

#[test]
fn type_annotations_do_not_inherit_the_enclosing_ownership_trace() {
    let source = r"&{ Contract; transfer; } = .std.ownership;
        H = .machine.U32;
        f = (\ (h : H) -> H = h) : {
            g = \ (x : H) -> H = x;
            _ (Contract 0 (H -> H) g) = transfer H g;
            H -> H
        };
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    Compiler::new().check(source.as_bytes()).unwrap();
    let moved = source
        .replace("H = .machine.U32;", "H = .handles.H; pass = .handles.pass;")
        .replace(
            "f = (\\ (h : H) -> H = h)",
            "f = (\\ (h : H) -> H = { moved = pass h; h })",
        );
    let err = client(HANDLES, &moved).unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let parameter = r"&{ Contract; transfer; } = .std.ownership;
        H = .machine.U32;
        f = \ (h : {
            g = \ (x : H) -> H = x;
            _ (Contract 0 (H -> H) g) = transfer H g;
            H
        }) -> H = h;
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    Compiler::new().check(parameter.as_bytes()).unwrap();
}

#[test]
fn recursive_name_does_not_reuse_an_outer_ownership_contract() {
    let source = r"&{ ... } = .std.ownership;
        &{ List; Nat; } = .std.core;
        T = .machine.U32;
        done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        read = Use.Borrow Access.Shared Extent.Whole;
        peek = \ (_ : Nat) (_ : T) -> T = 0;
        _ (Contract 0 (Nat -> T -> T) peek) = Contract.Publish 0 (Nat -> T -> T) peek
            (List.Cons Use Use.Copy (List.Cons Use read (List.Nil Use))) done done Entries.NoCallbacks;
        leak = \ (h : T) -> T = { f = peek; {
            f = \ (n : Nat) -> (T -> T) = \ (x : T) -> T = ^ n {
                Zero => x; S k => f k h;
            };
            f 1 0
        } };
        _ (Contract 0 (T -> T) leak) = inspect T T leak;
        leak";
    let grouped = source.replace(
        "\\ (n : Nat) -> (T -> T) = \\ (x : T) -> T",
        "\\ (n : Nat) (x : T) -> T",
    );
    for spelling in [source, &grouped] {
        let err = Compiler::new().check(spelling.as_bytes()).unwrap_err();
        assert!(err.message.contains("ownership"), "{err}");
    }
}

#[test]
fn loans_end_at_call_return_or_when_the_last_view_leaves_scope() {
    transfer("u = pass h; pass (u : H)").unwrap();
    assert!(
        transfer("u = pass (h : H); pass h")
            .unwrap_err()
            .message
            .contains("moved handle")
    );
    transfer("t = { v = lend h; seen = tag h; tag v }; pass h").unwrap();
    transfer("u = pass h; seen = tag (lend u); pass u").unwrap();
    transfer("t = { h = lend h; tag h }; pass h").unwrap();
    transfer("_ = lend h; pass h").unwrap();
    transfer(".handles.pass h").unwrap();
    for body in [
        "{ a = pass h; .handles }.pass h",
        "t = tag (pass h); h",
        "t = tag { u = pass h; u }; h",
    ] {
        assert!(transfer(body).is_err(), "{body}");
    }
    for body in [
        "v = lend h; u = pass h; seen = tag v; u",
        "v = { w = lend h; w }; pass h",
        "v = lend h; pass v",
        "pass (lend h)",
        "lend h",
        "v = h; seen = tag h; v",
    ] {
        let err = transfer(body).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{body}: {err}");
    }
    let bad = HEADER.replace("H = h;", "H = pass h;");
    assert!(
        client(HANDLES, &bad)
            .unwrap_err()
            .message
            .contains("ownership")
    );
}

#[test]
fn a_match_consumes_the_same_owner_on_each_returning_path() {
    let pick = "m = ^ 0 { Zero => h; S _ => pass h; };";
    transfer(&format!("{pick} pass m")).unwrap();
    let err = transfer(&format!("{pick} t = tag h; m")).unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let err = transfer("^ 0 { Zero => h; S _ => { m = pass h; pass h }; }").unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let mixed = transfer("v = ^ 1 { Zero => lend h; S _ => h; }; v").unwrap_err();
    assert!(mixed.message.contains("different owners"), "{mixed}");
    transfer("^ .std.core.Bool.True { True => h; False => pass h; }").unwrap();
    let temp = transfer("^ (pass h) { Wrap r => pass h; }").unwrap_err();
    assert!(temp.message.contains("owned temporary"), "{temp}");
    transfer("_ (H) = h; ^ 0 { S _ => pass _; Zero => pass _; }").unwrap();
}

#[test]
fn a_discarded_match_still_requires_cleanup_for_owners() {
    for value in [
        "h",
        "&{ x = h; }",
        ".std.core.Option.Some H h",
        r"\ (_ : N) -> H = pass h",
    ] {
        let body = format!("_ = ^ 0 {{ Zero => {value}; S _ => {value}; }}; h");
        let err = transfer(&body).expect_err("discarded owner needs cleanup");
        assert!(
            err.message.contains("discarding an owner requires cleanup"),
            "{body}: {err}"
        );
    }
}

#[test]
fn patterns_shadow_outer_grants_and_loans_end_with_the_arm() {
    transfer("n = ^ 1 { Zero => 0; S h => h; }; pass h").unwrap();
    transfer("n = ^ h { Wrap row => row.number; }; pass h").unwrap();
    transfer("^ h { Wrap _ => pass h; }").unwrap();
    let held = transfer("v = lend h; ^ v { Wrap _ => pass h; }").unwrap_err();
    assert!(held.message.contains("live shared view"), "{held}");
    transfer("n = ^ 1 { Zero => tag h; S _ => { v = lend h; tag v }; }; pass h").unwrap();
    transfer("n = tag (^ 1 { S _ => h; Zero => lend h; }); pass h").unwrap();
    let stale = transfer("m = pass h; n = ^ h { Wrap r => r.number; }; m").unwrap_err();
    assert!(stale.message.contains("moved handle"), "{stale}");
    let err = transfer("^ h { Wrap r => { m = pass h; n = r.number; m }; }").unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
}

#[test]
fn nested_field_reads_borrow_the_original_owner() {
    let src = r"&{ ... } = .std.ownership;
        &{ Nat; } = .std.core;
        H = &@{} { inner : &{ number : Nat; }; };
        run = \ (h : H) -> H = { n = ^ h { Wrap row => row.inner.number; }; h };
        _ (Contract 0 (H -> H) run) = transfer H run;
        run";
    Compiler::new().check(src.as_bytes()).unwrap();
    let direct = src.replace("^ h { Wrap row => row.inner.number; }", "h.inner.number");
    Compiler::new().check(direct.as_bytes()).unwrap();
    let live = direct.replace("h.inner.number", "h.inner");
    let err = Compiler::new().check(live.as_bytes()).unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
}

#[test]
fn standard_constructor_spellings_keep_the_same_usage() {
    for n in ["0", ".std.core.Nat.Zero", ".std.core.Nat.S 0"] {
        transfer(&format!("^ {n} {{ Zero => h; S _ => pass h; }}")).unwrap();
    }
    for u in [".std.core.unit", "({})", "({ _ = tag h; })"] {
        transfer(&format!("^ {u} {{ unit => h; }}")).unwrap();
    }
    let err = transfer("^ ({ m = pass h; }) { unit => h; }").unwrap_err();
    assert!(err.message.contains("cleanup"), "{err}");
    let list = r"&{ ... } = .std.ownership;
        &{ List; Nat; } = .std.core;
        len = \ (xs : List Nat) -> Nat = ^ xs {
            Nil => Nat.Zero;
            Cons n t => Nat.S (len t);
        };
        _ (Contract 0 (List Nat -> Nat) len) = inspect (List Nat) Nat len;
        len (List.Cons Nat 42 (List.Nil Nat))";
    for (body, value) in [
        ("Nat.S (len t)", 1),
        ("n", 42),
        ("{ s = Nat.S; s 0 }", 1),
        ("(^ n { Zero => Nat.S; S _ => Nat.S; }) 0", 1),
        ("^ n { Zero => 0; S p => Nat.S p; }", 42),
    ] {
        let src = list.replace("Nat.S (len t)", body);
        assert_eq!(
            Compiler::new().check(src.as_bytes()).unwrap().as_nat(),
            Some(value)
        );
    }
    let src = br"&{ ... } = .std.ownership; Nat = .std.core.Nat;
        f = \ (x : Nat) -> Nat = Nat.S x;
        _ (Contract 0 (Nat -> Nat) f) = transfer Nat f;
        f";
    let err = Compiler::new().check(src).unwrap_err();
    assert!(err.message.contains("copyable scalar"), "{err}");
}

#[test]
fn ownership_follows_coverage_and_empty_elimination() {
    let src = r"&{ ... } = .std.ownership;
        &{ H; pass; tag; } = .handles;
        &{ List; Nat; Vec; } = .std.core;
        T = Vec Nat 0;
        keep = \ (xs : T) (h : H) -> H = ^ xs { Nil => pass h; };
        read = Use.Borrow Access.Shared Extent.Whole;
        uses = List.Cons Use read (List.Cons Use Use.Move (List.Nil Use));
        none : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 (T -> H -> H) keep) =
            Contract.Publish 0 (T -> H -> H) keep uses none none Entries.NoCallbacks;
        keep";
    client(HANDLES, src).unwrap();
    let missing = client(HANDLES, &src.replace("Vec Nat 0", "Vec Nat 1")).unwrap_err();
    assert!(missing.message.contains("missing match arm"), "{missing}");
    let empty = src
        .replace("Vec Nat 0", "#{ No; Dead(bad : #{}); }")
        .replace("Nil => pass h;", "No => pass h; Dead bad => ^ bad {};");
    client(HANDLES, &empty).unwrap();
    let nested = empty.replace("^ bad {}", "{ m = pass h; n = Nat.S (^ bad {}); h }");
    client(HANDLES, &nested).unwrap();
    let field = empty.replace(
        "^ bad {}",
        "(&{ v = xs; n = Nat.S (^ bad {}); owner = h; }).owner",
    );
    client(HANDLES, &field).unwrap();

    let join = empty.replace("No; Dead", "No; Other; Last; Dead").replace(
        "^ xs { No => pass h; Dead bad => ^ bad {}; }",
        r"{
            p = &{ inner = &{ a = h; k = 1; }; b = 7; };
            x = ^ xs {
                No => p.inner.a;
                Dead bad => ^ bad {};
                Other => { q = p.inner; q.a };
                Last => p.inner.a;
            };
            n = p.b; x
        }",
    );
    client(HANDLES, &join).unwrap();
    let stale = join.replace("n = p.b", "n = p.inner.k");
    let err = client(HANDLES, &stale).unwrap_err();
    assert!(err.message.contains("moved"), "{err}");

    let closure = empty.replace(
        "^ xs { No => pass h; Dead bad => ^ bad {}; }",
        r"{ take = \ (_ : Nat) -> H = ^ xs { No => pass h; Dead bad => ^ bad {}; }; take 0 }",
    );
    client(HANDLES, &closure).unwrap();
    let hidden = closure.replace(
        r"take = \ (_ : Nat) -> H = ^ xs { No => pass h; Dead bad => ^ bad {}; }; take 0",
        r"f = \ (_ : Nat) -> Nat = ^ xs {
            No => 0; Dead bad => { m = pass h; ^ bad {} };
        }; pass h",
    );
    let err = client(HANDLES, &hidden).unwrap_err();
    assert!(err.message.contains("captured owner"), "{err}");
    let impossible = empty.replace(
        "^ bad {}",
        r"{ f = \ (_ : Nat) -> H = ^ bad {}; moved = pass h; h }",
    );
    let err = client(HANDLES, &impossible).unwrap_err();
    assert!(err.message.contains("local lambda result"), "{err}");
}

#[test]
fn a_recursive_call_checks_its_own_contract_before_the_answer_reduces() {
    let src = include_str!("../../book/src/examples/recursive-transfer.sigmal");
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("walk", src.as_bytes()).unwrap();
    let ascribed = src
        .replace("-> H = ^ xs {", "-> H = ((^ xs {")
        .replace("};\nread =", "}) : H);\nread =");
    assert!(ascribed.contains("}) : H);"));
    client(HANDLES, &ascribed).unwrap();
    let outer_ascribed = src
        .replace("keep = \\ (xs", "keep = (\\ (xs")
        .replace("};\nread =", "}) : T -> H -> H;\nread =");
    assert!(outer_ascribed.contains("}) : T -> H -> H;"));
    client(HANDLES, &outer_ascribed).unwrap();
    let ok = c
        .check(
            br"&{ List; Nat; } = .std.core;
            xs = List.Cons Nat 1 (List.Cons Nat 2 (List.Nil Nat));
            .handles.tag (.walk xs (&{ number = 42; }))",
        )
        .unwrap();
    assert!(ok.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    let wrapper = src.strip_suffix("keep\n").unwrap().to_owned()
        + r"{
        wrap = \ (xs : T) (h : H) -> H = keep xs h;
        _ (Contract 0 (T -> H -> H) wrap) =
            Contract.Publish 0 (T -> H -> H) wrap uses none none Entries.NoCallbacks;
        wrap
    }";
    client(HANDLES, &wrapper).unwrap();
    let check = |call: &str| client(HANDLES, &src.replace("keep tail (pass h)", call));
    check("{ _ (H) = h; keep tail _ }").unwrap();
    check("{ next = keep tail; next h }").unwrap();
    check("(&{ k = 1; r = keep tail h; }).r").unwrap();
    check(r"{ f = \ (_ : Nat) -> H = keep tail (pass h); f 0 }").unwrap();
    for (call, reason) in [
        ("{ m = keep tail h; pass h }", "moved handle"),
        ("{ next = keep tail; m = next h; next h }", "moved handle"),
        ("{ f = keep; f tail h }", "recursive call needs"),
        ("keep xs h", "select a child"),
    ] {
        let err = check(call).unwrap_err();
        assert!(err.message.contains(reason), "{call}: {err}");
    }
}

#[test]
fn the_selected_default_holds_the_grant_even_when_its_value_reduces_to_h() {
    let source = include_str!("../../book/src/examples/owned-default.sigmal");
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("forward", source.as_bytes()).unwrap();
    let checked = c
        .check(br".handles.tag (.forward (&{ number = 42; }))")
        .unwrap();
    assert!(checked.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));

    for (before, after, at) in [
        ("tag _", "tag h", "tag h"),
        ("    moved\n", "    later = tag _; moved\n", "tag _"),
        ("tag _", "pass _", "pass _"),
    ] {
        let bad = source.replace(before, after);
        let err = client(HANDLES, &bad).unwrap_err();
        assert!(err.message.contains("moved handle"), "{err}");
        assert_eq!(
            err.span.start,
            bad.rfind(at).unwrap() + at.len() - 1,
            "{err}"
        );
    }
}

#[test]
fn only_runtime_holes_need_a_live_local_holder() {
    let source = include_str!("../../book/src/examples/owned-default.sigmal");
    let static_use = source
        .replace(
            "forward =",
            r"Keep = \ (_ : H) -> $ { 0 } = H;
        forward =",
        )
        .replace("    moved\n", "    out : Keep _ = moved; out\n");
    client(HANDLES, &static_use).unwrap();

    let captured = source
        .replace("forward =", "_ (H) = &{ number = 42; }; forward =")
        .replace("_ (H) = pass h;", "")
        .replace("moved = pass _;", "moved = pass h;");
    let err = client(HANDLES, &captured).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
    assert_eq!(err.span.start, captured.find("tag _").unwrap() + 4);
}

#[test]
fn nested_defaults_keep_the_grant_at_the_selected_binding() {
    transfer("_ (H) = h; { _ (H) = pass _; pass _ }").unwrap();
    transfer("_ (H) = h; n = tag (_); m = pass (_); later = n; m").unwrap();
    let unused = transfer("n = { _ (H) = h; 0 }; h").unwrap_err();
    assert!(unused.message.contains("cleanup"), "{unused}");
    transfer("_ (H) = h; n = { _ (H) = lend _; tag _ }; pass _").unwrap();
    transfer("_ (H) = h; m = pass _; seen = tag m; pass m").unwrap();
    transfer("_ ({ Alias = H; Alias }) = h; pass _").unwrap();
    let err = transfer("_ (H) = h; _ (H) = h; pass _").unwrap_err();
    assert!(err.message.contains("duplicate default"), "{err}");
    for body in [
        "_ (H) = pass h; pass h",
        "_ (H) = h; v = lend _; pass _",
        "_ (H) = h; { _ (H) = lend _; pass _ }",
        "_ (H) = h; v = { _ (H) = lend _; lend _ }; pass _",
        "_ (H) = pass h; n = tag _; m = pass _; n2 = tag _; m",
    ] {
        let err = transfer(body).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Invalid, "{body}: {err}");
    }
}

#[test]
fn identical_lambda_bodies_do_not_share_authority() {
    let fake = r"fake = \ (h : H) -> H = h; ";
    let source = CLIENT
        .replace("pass moved", "fake moved")
        .replace("forward =", &format!("{fake}forward ="));
    let err = client(HANDLES, &source).unwrap_err();
    assert!(
        err.message.contains("no checked ownership contract"),
        "{err}"
    );
    let mismatch = CLIENT.replace("transfer H forward", "transfer H pass");
    let err = client(HANDLES, &mismatch).unwrap_err();
    assert!(err.message.contains("different function"), "{err}");
    let conflict = format!("{HEADER} {{ _ (Contract 0 (H -> H) pass) = share H pass; pass }}");
    assert!(
        client(HANDLES, &conflict)
            .unwrap_err()
            .message
            .contains("conflicts")
    );
    let alias = CLIENT
        .replace("forward =", "alias = pass; forward =")
        .replace("pass moved", "alias moved");
    client(HANDLES, &alias).unwrap();
    transfer("run = pass; run h").unwrap();
    transfer("pass = pass; pass h").unwrap();
    transfer("g = h; h = pass; h g").unwrap();
    transfer("{ f = pass; f } h").unwrap();
    transfer("{ v = lend h; pass } h").unwrap();
    let err = transfer("run = lend; pass (run h)").unwrap_err();
    assert!(err.message.contains("expected ownership"), "{err}");
}

#[test]
fn a_checked_function_cannot_supply_an_owned_argument_of_the_same_type() {
    let scope = r"&{ ... } = .std.ownership;
        T = .machine.U32;
        pass = \ (n : T) -> T = n;
        _ (Contract 0 (T -> T) pass) = transfer T pass;
        H = T -> T;
        move = \ (f : H) -> H = f;
        _ (Contract 0 (H -> H) move) = transfer H move;";
    let check = |body: &str| {
        let src = format!(
            r"{scope} {{
            run = \ (h : H) -> H = {{ {body} }};
            _ (Contract 0 (H -> H) run) = transfer H run;
            run
        }}"
        );
        Compiler::new().check(src.as_bytes())
    };
    check("move h").unwrap();
    for body in [
        "pass",
        "move pass",
        "n = h 0; h",
        "n = pass 7; h",
        "m = move h; n = m 0; m",
    ] {
        assert!(check(body).is_err(), "{body}");
    }
}

#[test]
fn a_number_cannot_supply_a_borrowed_handle_of_the_same_type() {
    let src = r"&{ ... } = .std.ownership;
        H = .machine.U32;
        same = \ (n : H) -> H = n;
        _ (Contract 0 (H -> H) same) = share H same;
        {
            run = \ (h : H) -> H = { _ = same h; h };
            _ (Contract 0 (H -> H) run) = transfer H run;
            run
        }";
    Compiler::new().check(src.as_bytes()).unwrap();
    for (from, to, reason) in [
        ("same h;", "same 3;", "live shared borrow"),
        ("share H same", "inspect H H same", "promised ownership"),
    ] {
        let err = Compiler::new()
            .check(src.replace(from, to).as_bytes())
            .unwrap_err();
        assert!(err.message.contains(reason), "{err}");
    }
}

#[test]
fn contract_aliases_reduce_and_duplicate_defaults_still_conflict() {
    let aliases = r"Fn = \ (A : $ { 0 }) (B : $ { 0 }) -> $ { 0 } = A -> B;
        Pub = \ (f : H -> H) -> $ { 0 } = Contract 0 (Fn H H) f;";
    let src = CLIENT
        .replace("forward =", &format!("{aliases} forward ="))
        .replace("Contract 0 (H -> H) forward", "Pub forward");
    client(HANDLES, &src).unwrap();
    let err = client(HANDLES, &src.replace("pass moved", "pass h")).unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let duplicate = format!(
        r"{HEADER}
        f = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) f) = transfer H f;
        f"
    );
    let err = client(HANDLES, &duplicate).unwrap_err();
    assert!(err.message.contains("duplicate default"), "{err}");
    let raw = br"H = .std.core.Nat; f = \ (h : H) -> H = h; _ (H) = 3; f _";
    assert_eq!(Compiler::new().check(raw).unwrap().as_nat(), Some(3));
}

#[test]
fn a_contract_value_is_ordinary_data_until_registered() {
    let unsigned = HANDLES.replace("_ (Contract 0 (H -> H) pass)", "description");
    let err = client(&unsigned, CLIENT).unwrap_err();
    assert!(
        err.message.contains("no checked ownership contract"),
        "{err}"
    );
    let exclusive = HANDLES.replace(
        "transfer H pass",
        r"{
        &{ List; Nat; } = .std.core;
        &{ ... } = .std.ownership;
        empty : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        Contract.Publish 0 (H -> H) pass
            (List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use))
            empty empty Entries.NoCallbacks
    }",
    );
    let err = client(&exclusive, CLIENT).unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("handles"));
    assert_eq!(err.kind, ErrorKind::Unsupported, "{err}");
}

#[test]
fn replay_rechecks_the_current_source_without_granting_authority_to_bytes() {
    let source = r"&{ ... } = .std.ownership; H = .machine.U32;
        pass = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) pass) = transfer H pass;
        pass";
    let wrapper = br"&{ ... } = .std.ownership; H = .machine.U32;
        f = \ (h : H) -> H = .p h;
        _ (Contract 0 (H -> H) f) = transfer H f;
        f";
    let producer = || Compiler::new().check(source.as_bytes()).unwrap();
    let saved = producer().into_interface().unwrap();
    let reformatted = format!(":: shifted\n{source}");
    let mut shifted = Compiler::new();
    shifted.add_unit("p", reformatted.as_bytes()).unwrap();
    shifted.add_interface("p", saved.clone()).unwrap();
    shifted.check(wrapper).unwrap();
    for (name, ok) in [("transfer", true), ("share", false)] {
        let current_source = source.replace("transfer", name);
        let current = Compiler::new()
            .check(current_source.as_bytes())
            .unwrap()
            .into_interface()
            .unwrap();
        if !ok {
            let mut stale = Compiler::new();
            stale.add_unit("p", current_source.as_bytes()).unwrap();
            stale.add_interface("p", saved.as_slice()).unwrap();
            assert_eq!(stale.check(b".p").unwrap_err().kind, ErrorKind::Invalid);
        }
        let mut c = Compiler::new();
        c.add_unit("p", current_source.as_bytes()).unwrap();
        c.add_interface("p", current).unwrap();
        c.check(b".p").unwrap();
        let result = c.check(wrapper);
        if ok {
            result.unwrap();
        } else {
            assert!(result.unwrap_err().message.contains("promised ownership"));
        }
    }
    let mut c = Compiler::new();
    c.add_unit("p", br"H = .machine.U32; \ (_ : H) -> H")
        .unwrap();
    c.add_evidence("p", producer().into_proof_package().unwrap())
        .unwrap();
    c.check(b".p").unwrap();
    let err = c.check(wrapper).unwrap_err();
    assert!(
        err.message.contains("no checked ownership contract"),
        "{err}"
    );
}

#[test]
fn direct_source_reexports_preserve_the_producers_obligations() {
    let access = r"&{ ... } = .std.ownership; H = .handles.H;
        access = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) access) = transfer H access;
        access";
    let wrapper = CLIENT.replace("pass moved", ".alias moved");
    for (name, ok) in [("transfer", true), ("share", false)] {
        let mut c = Compiler::new();
        c.add_unit("handles", HANDLES.as_bytes()).unwrap();
        c.add_unit("access", access.replace("transfer", name).as_bytes())
            .unwrap();
        c.add_unit("alias", b".access").unwrap();
        let result = c.check(wrapper.as_bytes());
        if ok {
            result.unwrap();
        } else {
            let err = result.unwrap_err();
            assert!(err.message.contains("escapes its local owner"), "{err}");
        }
    }
}

const CHOOSE: &str = include_str!("../../book/src/examples/view-chooser.sigmal");
const KEEP: &str = include_str!("../../book/src/examples/keep-handle.sigmal");

fn pair(choose: &str, keep: &str) -> Result<sigmal::Checked, Diagnostic> {
    let mut c = Compiler::new();
    for (name, src) in [("handles", HANDLES), ("choose", choose), ("keep", keep)] {
        c.add_unit(name, src.as_bytes())?;
    }
    c.check(b".handles.tag (.keep (&{ number = 42; }) (&{ number = 3; }))")
}

#[test]
fn both_possible_sources_stay_borrowed_including_through_a_wrapper() {
    let ok = pair(CHOOSE, KEEP).unwrap();
    assert!(ok.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    for call in [
        ".choose a b",
        ".choose b a",
        ".choose b (.choose a b Bool.False)",
    ] {
        let err = pair(CHOOSE, &KEEP.replace(".choose b b", call)).unwrap_err();
        assert_eq!(err.unit.as_deref(), Some("keep"));
        assert!(err.message.contains("live shared view"), "{call}: {err}");
    }
    let released = KEEP
        .replace(
            "v = .choose b b Bool.True;",
            "mark = tag (.choose a b Bool.True);",
        )
        .replace("mark = tag v;", "");
    pair(CHOOSE, &released).unwrap();
    let via_default = KEEP.replace("v = .choose b b", "_ (H) = b; v = .choose _ _");
    pair(CHOOSE, &via_default).unwrap();
    let first = CHOOSE.replace(
        "(List.Cons Loan (view 1) (List.Nil Loan))",
        "(List.Nil Loan)",
    );
    let swap = KEEP.replace(".choose b b", ".choose b a");
    pair(&first.replace("False => b;", "False => a;"), &swap).unwrap();
    let err = pair(&first, &swap).unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("choose"));
    assert!(err.message.contains("promised ownership"), "{err}");
}

#[test]
fn recursion_substitutes_the_actual_borrow_sources() {
    let choose = CHOOSE
        .replace("Use.Copy", "read")
        .replace("view 1", "view 2")
        .replace("view 0", "view 1")
        .replace(
            "(a : H) (b : H) (first : Bool)",
            "(xs : List Nat) (a : H) (b : H)",
        )
        .replace("H -> H -> Bool", "List Nat -> H -> H")
        .replace("^ first", "^ xs")
        .replace("True => a;", "Nil => a;")
        .replace("False => b;", "Cons _ t => choose t b a;");
    client(HANDLES, &choose).unwrap();
    let first = choose.replace(
        "(List.Cons Loan (view 2) (List.Nil Loan))",
        "(List.Nil Loan)",
    );
    let err = client(HANDLES, &first).unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");
    client(HANDLES, &first.replace("choose t b a", "choose t a b")).unwrap();
}

#[test]
fn a_view_can_skip_the_middle_argument() {
    let three = CHOOSE
        .replace("(b : H)", "(b : H) (c : H)")
        .replace("False => b;", "False => c;")
        .replace("H -> H -> Bool", "H -> H -> H -> Bool")
        .replace(
            "choose uses either",
            "choose (List.Cons Use read uses) either",
        )
        .replace("view 1", "view 2");
    pair(&three, &KEEP.replace(".choose b b", ".choose b a b")).unwrap();
    let err = pair(&three, &KEEP.replace(".choose b b", ".choose b b a")).unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
}

#[test]
fn an_earlier_argument_is_still_in_use_while_checking_the_next_one() {
    let source = r"&{ ... } = .std.ownership; &{ H; pass; tag; } = .handles;
        keep = .keep;
        run = \ (h : H) -> H = keep h h;
        _ (Contract 0 (H -> H) run) = transfer H run;
        run";
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("choose", CHOOSE.as_bytes()).unwrap();
    c.add_unit("keep", KEEP.as_bytes()).unwrap();
    let err = c.check(source.as_bytes()).unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
    let reverse = KEEP
        .replace(
            "Use.Move (List.Cons Use read",
            "read (List.Cons Use Use.Move",
        )
        .replace("(a : H) (b : H)", "(b : H) (a : H)");
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("choose", CHOOSE.as_bytes()).unwrap();
    c.add_unit("keep", reverse.as_bytes()).unwrap();
    for call in ["{ f = keep h; f (pass h) }", "({ keep h }) (pass h)"] {
        let err = c
            .check(source.replace("keep h h", call).as_bytes())
            .unwrap_err();
        assert!(err.message.contains("live shared view"), "{call}: {err}");
    }
    let src = source.replace("keep h h", "keep h (pass h)");
    for arg in ["pass h", "^ 0 { Zero => pass h; S _ => h; }"] {
        let err = c
            .check(src.replace("(pass h)", &format!("({arg})")).as_bytes())
            .unwrap_err();
        assert!(err.message.contains("live shared view"), "{err}");
    }
}

#[test]
fn a_reregistration_must_preserve_the_original_contract_value() {
    let (pre, rest) = CHOOSE.split_once("choose = ").unwrap();
    let (_, post) = rest.split_once("_ (Contract").unwrap();
    let repeat = format!("{pre}choose = .choose;\n_ (Contract{post}");
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("choose", CHOOSE.as_bytes()).unwrap();
    c.check(repeat.as_bytes()).unwrap();
    let reversed = repeat
        .replace("view 0", "view tmp")
        .replace("view 1", "view 0")
        .replace("view tmp", "view 1");
    let err = c.check(reversed.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
}

#[test]
fn invalid_sources_and_unsupported_contract_shapes_are_rejected() {
    for (from, to, reason) in [
        ("pass a", ".choose a a Bool.True", "promised ownership"),
        (
            "Use read (List.Nil Use)",
            "Use Use.Move (List.Nil Use)",
            "unsupported parameter use",
        ),
    ] {
        let err = pair(CHOOSE, &KEEP.replace(from, to)).unwrap_err();
        assert_eq!(err.unit.as_deref(), Some("keep"));
        assert!(err.message.contains(reason), "{err}");
    }
    for (key, value) in [
        ("view 1", "view 0"),
        ("view 1", "view 2"),
        ("view 1", "view 3"),
        ("view 1", "view 0xffffffffffffffffffffffffffffffffffff"),
        ("access = Access.Shared", "access = Access.Exclusive"),
        ("uses either none", "uses either either"),
        ("uses either none", "uses none none"),
        (
            "uses either none",
            "(List.Cons Use read (List.Nil Use)) either none",
        ),
        ("Use read (List.Cons", "Use Use.Move (List.Cons"),
        ("Use read (List.Cons", "Use Use.Copy (List.Cons"),
        (
            "keeps = List.Nil Nat",
            "keeps = List.Cons Nat 1 (List.Nil Nat)",
        ),
    ] {
        let changed = CHOOSE.replace(key, value);
        assert_ne!(changed, CHOOSE);
        let err = pair(&changed, KEEP).unwrap_err();
        assert_eq!(err.unit.as_deref(), Some("choose"), "{value}: {err}");
    }
    let err = pair(&CHOOSE.replace("Until.Release", "Until.Completion"), KEEP).unwrap_err();
    assert_eq!(err.unit.as_deref(), Some("choose"));
    assert!(
        err.message.contains("ownership needs Release here"),
        "{err}"
    );
}

#[test]
fn a_copied_word_can_precede_a_transfer_without_conveying_a_grant() {
    let with_copy = r"
        &{ ... } = .std.ownership;
        &{ H; pass; tag; } = .handles;
        &{ List; Nat; } = .std.core;
        T = .machine.U32;
        keep = \ (n : T) (a : H) -> H = pass a;
        uses = List.Cons Use Use.Copy (List.Cons Use Use.Move (List.Nil Use));
        none : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 (T -> H -> H) keep) =
            Contract.Publish 0 (T -> H -> H) keep uses none none Entries.NoCallbacks;
        forward = \ (h : H) -> H = keep (tag h) h;
        _ (Contract 0 (H -> H) forward) = .std.ownership.transfer H forward;
        forward";
    client(HANDLES, with_copy).unwrap();
    let partial = with_copy.replace("keep (tag h) h", "{ f = keep (tag h); f h }");
    client(HANDLES, &partial).unwrap();
    client(HANDLES, &partial.replace("f h }", "a = f h; f a }")).unwrap();
}

const SAVE: &str = include_str!("../../book/src/examples/save-handle.sigmal");
const SAVED_OWNER: &str = include_str!("../../book/src/examples/saved-owner.sigmal");

fn with_saved(producer: &str, client: &str) -> Result<sigmal::Checked, Diagnostic> {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes())?;
    c.add_unit("saved", producer.as_bytes())?;
    c.add_unit("other", SAVE.as_bytes())?;
    c.add_unit("choose", CHOOSE.as_bytes())?;
    c.add_unit("forward", client.as_bytes())?;
    c.check(b".handles.tag (.forward (&{ number = 42; }))")
}

fn saved(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let (start, rest) = SAVED_OWNER.split_once("token = tag h;").unwrap();
    let (_, end) = rest.split_once("next token").unwrap();
    with_saved(SAVE, &format!("{start}{body}{end}"))
}

#[test]
fn a_partial_application_holds_the_owner_until_called_or_moved() {
    let ok = with_saved(SAVE, SAVED_OWNER).unwrap();
    assert!(ok.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    for body in [
        "t = tag h; saved h t",
        "wait = { local = h; saved local }; wait 7",
        "wait = ^ 0 { Zero => saved h; S _ => saved (.handles.pass h); }; wait 7",
        "_ (H) = h; wait = saved _; wait 7",
    ] {
        saved(body).unwrap();
    }
    for body in [
        "(saved h) (tag h)",
        "wait = saved h; wait (tag h)",
        "wait = saved h; x = wait 1; wait 2",
        "wait = saved h; next = wait; wait 1",
        "wait = saved h; wait (tag (wait 1))",
        "_ (H) = h; wait = saved _; wait (tag _)",
    ] {
        let err = saved(body).unwrap_err();
        assert!(err.message.contains("moved"), "{body}: {err}");
    }
    for body in [
        "_ = saved h; h",
        "wait = saved h; _ = wait; h",
        "n = { wait = saved h; 0 }; h",
    ] {
        let err = saved(body).unwrap_err();
        assert!(err.message.contains("cleanup"), "{body}: {err}");
    }
}

#[test]
fn a_match_can_preserve_the_usage_common_to_two_checked_functions() {
    for (choice, call) in [
        ("^ 0 { Zero => saved h; S _ => .other h; }", "f 7"),
        ("^ 0 { Zero => saved; S _ => .other; }", "f h 7"),
    ] {
        saved(&format!("f = {choice}; {call}")).unwrap();
        let err = saved(&format!("f = {choice}; x = {call}; {call}")).unwrap_err();
        assert!(err.message.contains("moved handle"), "{err}");
    }
    let err = transfer("f = ^ 0 { Zero => pass; S _ => lend; }; f h").unwrap_err();
    assert!(err.message.contains("incompatible grants"), "{err}");

    let first = CHOOSE
        .replace(
            "(List.Cons Loan (view 1) (List.Nil Loan))",
            "(List.Nil Loan)",
        )
        .replace("False => b;", "False => a;");
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("first", first.as_bytes()).unwrap();
    c.add_unit("choose", CHOOSE.as_bytes()).unwrap();
    let pick = first
        .replace(
            "List.Cons Use read (List.Cons Use read flag)",
            "List.Cons Use read flag",
        )
        .replace("(b : H) ", "")
        .replace("H -> H -> Bool", "H -> Bool");
    c.add_unit("pick", pick.as_bytes()).unwrap();
    for arms in [
        "Zero => .choose b; S _ => .pick;",
        "Zero => .pick; S _ => .choose b;",
    ] {
        let body = format!("{{ f = ^ 0 {{ {arms} }}; f b Bool.True }}");
        let src = KEEP.replace(".choose b b Bool.True", &body);
        c.check(src.as_bytes()).unwrap();
        for conflict in [
            src.replace(".choose b", ".choose a"),
            src.replace("f b", "f a"),
        ] {
            let err = c.check(conflict.as_bytes()).unwrap_err();
            assert!(err.message.contains("live shared view"), "{err}");
        }
    }
    c.add_unit("other", CHOOSE.as_bytes()).unwrap();
    let pick = "p = ^ 0 { Zero => .choose b; S _ => .other a; };";
    for expr in [
        format!("{pick} v = .choose b b Bool.True;"),
        format!("v = {{ {pick} p b Bool.True }};"),
    ] {
        let err = c
            .check(KEEP.replace("v = .choose b b Bool.True;", &expr).as_bytes())
            .unwrap_err();
        assert!(err.message.contains("live shared view"), "{expr}: {err}");
    }
    let src = KEEP.replace(
        "v = .choose b b Bool.True;",
        "p = ^ 0 { Zero => .first b; S _ => .choose b; }; v = p a Bool.True;",
    );
    let err = c.check(src.as_bytes()).unwrap_err();
    assert!(err.message.contains("incompatible grants"), "{err}");
}

#[test]
fn a_partial_can_hold_an_owner_and_a_shared_view_together() {
    let mixed = SAVE
        .replace("(_ : Tag)", "(_ : H) (_ : Tag)")
        .replace("H -> Tag -> H", "H -> H -> Tag -> H")
        .replace(
            "Use.Copy (List.Nil Use)",
            "(Use.Borrow (.std.ownership.Access.Shared) (.std.ownership.Extent.Whole)) (List.Cons Use Use.Copy (List.Nil Use))",
        );
    let run = |body: &str| {
        let (start, _) = KEEP.split_once("v = .choose").unwrap();
        let (_, end) = KEEP.split_once("moved\n").unwrap();
        pair(&mixed, &format!("{start}{body}{end}"))
    };
    run("f = .choose a b; f 7").unwrap();
    let stale = run("f = .choose a b; x = f 7; f 8").unwrap_err();
    assert!(stale.message.contains("moved handle"), "{stale}");
}

#[test]
fn extending_a_partial_transfers_its_captures() {
    let producer = SAVE
        .replace("(_ : Tag)", "(_ : Tag) (_ : Tag)")
        .replace("H -> Tag -> H", "H -> Tag -> Tag -> H")
        .replace(
            "Use.Copy (List.Nil Use)",
            "Use.Copy (List.Cons Use Use.Copy (List.Nil Use))",
        );
    let client = SAVED_OWNER.replace("next = wait;", "next = wait 7;");
    with_saved(&producer, &client).unwrap();
    let stale = client.replace("next token", "wait 8 token");
    let err = with_saved(&producer, &stale).unwrap_err();
    assert!(err.message.contains("moved"), "{err}");
    let nested = SAVE.replace("(_ : Tag)", r"-> Tag -> H = \ (_ : Tag)");
    with_saved(&nested, SAVED_OWNER).unwrap();
    let computed = nested.replace(
        r"\ (_ : Tag) -> H = owner;",
        r"{ m = .handles.pass owner; \ (_ : Tag) -> H = m };",
    );
    let err = with_saved(&computed, SAVED_OWNER).unwrap_err();
    assert!(
        err.message.contains("one use per function parameter"),
        "{err}"
    );
}

#[test]
fn a_reusable_partial_keeps_the_borrow_through_its_block() {
    saved("n = { f = .choose h; g = f h; a = tag (g (.std.core.Bool.True)); tag (g (.std.core.Bool.False)) }; h").unwrap();
    saved("_ = .choose h; h").unwrap();
    for body in [
        "p = .choose h; h",
        "p = { q = .choose h; q h }; h",
        "v = { p = .choose h; p h (.std.core.Bool.True) }; h",
    ] {
        let err = saved(body).unwrap_err();
        assert!(err.message.contains("live shared view"), "{body}: {err}");
    }
    let err = saved("p = { local = h; .choose local }; h").unwrap_err();
    assert!(err.message.contains("escapes its local owner"), "{err}");
}

#[test]
fn partials_keep_possible_sources_separate_from_call_only_borrows() {
    let first = CHOOSE
        .replace(
            "(List.Cons Loan (view 1) (List.Nil Loan))",
            "(List.Nil Loan)",
        )
        .replace("False => b;", "False => a;");
    let caller = |expr: &str| KEEP.replace(".choose b b Bool.True", expr);
    let nested = caller("{ p = .choose b a; p Bool.True }");
    pair(&first, &nested).unwrap();
    let err = pair(CHOOSE, &nested).unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
    let joined = caller("{ p = ^ 0 { Zero => .choose b; S _ => .choose a; }; p b Bool.True }");
    let err = pair(&first, &joined).unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
    pair(&first, &joined.replace(".choose a", ".choose b")).unwrap();
}

const CAPTURES: &str = include_str!("../../book/src/examples/local-captures.sigmal");

#[test]
fn a_local_reader_can_run_twice_before_a_closure_takes_the_handle() {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("forward", CAPTURES.as_bytes()).unwrap();
    let checked = c
        .check(br".handles.tag (.forward (&{ number = 42; }))")
        .unwrap();
    assert!(checked.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    for call in [
        "take (tag h)",
        "x = take token; take token",
        "next = take; take token",
    ] {
        let src = CAPTURES.replace("take token", call);
        let err = client(HANDLES, &src).unwrap_err();
        assert!(err.message.contains("moved handle"), "{call}: {err}");
    }
}

#[test]
fn a_local_lambda_captures_its_runtime_reads_until_release() {
    for body in [
        r"read = \ (_ : U) -> T = tag h; pass h",
        r"read = \ (_ : U) -> T = h.number; pass h",
        r"read = { v = lend h; \ (_ : U) -> T = tag v }; pass h",
        r"g = { r = \ (_ : U) -> T = tag h; \ (_ : U) -> T = r u }; moved = pass h; n = g u; moved",
        r"read = \ (x : U) -> T = { inner = \ (_ : U) -> T = tag h; inner x }; pass h",
        r"f = \ (_ : N) -> T = (\ (_ : N) -> T = tag h) 0; moved = pass h; n = f 0; moved",
        r"read = \ (n : N) -> T = ^ n { Zero => 0; S _ => tag h; }; pass h",
        r"read = ^ 0 { Zero => \ (_ : U) -> T = 0; S _ => \ (_ : U) -> T = tag h; }; pass h",
        r"v = { read = \ (_ : U) -> H = lend h; read u }; pass h",
        r"_ (H) = h; read = \ (_ : U) -> T = tag _; pass _",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("live shared view"), "{body}: {err}");
    }
    let err = transfer(r"read = { x = h; \ (_ : U) -> T = tag x }; h").unwrap_err();
    assert!(err.message.contains("escapes its local owner"), "{err}");
}

#[test]
fn moving_a_capture_happens_before_invocation() {
    for body in [
        r"take = \ (_ : U) -> H = h; alias = take; alias u",
        r"take = \ (_ : U) -> H = { t = tag h; pass h }; take u",
        r"take = \ (x : U) -> H = { inner = \ (_ : U) -> H = pass h; inner x }; take u",
        r"_ (H) = h; take = \ (_ : U) -> H = pass _; take u",
        r"take = \ (n : N) (_ : U) -> H = ^ n { Zero => h; S _ => pass h; }; f = take 0; f u",
        r"take = \ (_ : N) -> U -> H = \ (_ : U) -> H = h; f = take 0; f u",
        r"take = ^ 0 { Zero => \ (_ : U) -> H = pass h; S _ => \ (_ : U) -> H = h; }; take u",
        r"id = \ (h : T) -> T = h; m = pass h; seen = id 7; m",
        r"t = { read : U -> T = \ (_ : U) -> T = tag h; read u }; pass h",
    ] {
        transfer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        r"(\ (_ : T) -> H = h) (tag h)",
        r"take = \ (_ : U) -> H = h; t = tag h; take u",
        r"take = \ (_ : N) (_ : U) -> H = h; f = take 0; take 0 u",
        r"take = \ (_ : U) -> H = { m = h; h }; take u",
        r"_ (H) = h; take = \ (_ : U) -> H = pass _; pass _",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("moved handle"), "{body}: {err}");
    }
    let err = transfer(r"_ = \ (_ : U) -> H = h; h").unwrap_err();
    assert!(err.message.contains("cleanup"), "{err}");
    for body in [
        r"f = \ (x : H) -> H = x; f h",
        r"f = \ (n : N) (_ : ^ n { Zero => T; S _ => H; }) -> T = 0; h",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("copyable scalar parameters"), "{err}");
    }
    let err = transfer(
        r"inner = \ (g : H) -> H = pass g;
        _ (Contract 0 (H -> H) inner) = transfer H inner; h",
    )
    .unwrap_err();
    assert!(err.message.contains("closed contract"), "{err}");
}

#[test]
fn a_lambda_keeps_the_grants_of_a_captured_function() {
    saved(r"p = saved h; f = \ (x : .machine.U32) -> H = p x; f 1").unwrap();
    let stale = saved(r"p = saved h; f = \ (x : .machine.U32) -> H = p x; p 1").unwrap_err();
    assert!(stale.message.contains("moved handle"), "{stale}");
    let twice =
        saved(r"g = { s = saved h; \ (_ : .machine.U32) -> H = s 7 }; x = g 1; g 2").unwrap_err();
    assert!(twice.message.contains("moved handle"), "{twice}");
    let held = saved(
        r"read = {
        p = .choose h h;
        \ (_ : .std.core.Unit) -> .machine.U32 = tag (p (.std.core.Bool.True))
    }; h",
    )
    .unwrap_err();
    assert!(held.message.contains("live shared view"), "{held}");
    transfer(
        r"read = \ (_ : U) -> ((\ (_ : T) -> $ { 0 } = T) (tag h)) = 7;
        moved = pass h; t = read u; moved",
    )
    .unwrap();
}

#[test]
fn scalar_parameters_and_results_do_not_turn_a_loan_into_a_copy() {
    let check = |body: &str| {
        let src = format!(
            r"&{{ ... }} = .std.ownership;
            T = .machine.U32;
            lend = \ (h : T) -> T = h;
            _ (Contract 0 (T -> T) lend) = share T lend;
            {{
                run = \ (h : T) -> T = {{ {body} }};
                _ (Contract 0 (T -> T) run) = transfer T run;
                run
            }}"
        );
        client(HANDLES, &src)
    };
    check(r"f = \ (_ : T) -> T = h; f 0").unwrap();
    let owner = check(r"id = \ (x : T) -> T = x; id h").unwrap_err();
    assert!(owner.message.contains("copyable scalar"), "{owner}");
    let loan = check(r"id = \ (x : T) -> T = x; n = id (lend h); h").unwrap_err();
    assert!(loan.message.contains("copyable scalar"), "{loan}");
    let mixed = r"_ = ^ 0 {
        Zero => \ (_ : T) -> T = 3;
        S _ => \ (_ : T) -> T = lend h;
    }; h";
    check(mixed).unwrap();
    let mixed = check(&mixed.replace("_ = ^ 0", "f = ^ 0")).unwrap_err();
    assert!(mixed.message.contains("incompatible grants"), "{mixed}");
}

#[test]
fn a_match_compares_the_remaining_parameters_of_local_and_named_functions() {
    transfer(
        r"n = {
        r = \ (_ : N) (_ : U) -> T = tag h;
        f = ^ 0 { Zero => r 0; S _ => \ (_ : U) -> T = 0; };
        f u
    }; pass h",
    )
    .unwrap();
    for arms in [
        r"Zero => saved h; S _ => \ (_ : .machine.U32) -> H = h;",
        r"Zero => \ (_ : .machine.U32) -> H = .handles.pass h; S _ => saved h;",
    ] {
        let f = format!("f = ^ 0 {{ {arms} }};");
        saved(&format!("{f} f 7")).unwrap();
        let stale = saved(&format!("{f} x = f 7; f 8")).unwrap_err();
        assert!(stale.message.contains("moved handle"), "{stale}");
    }
    let read = r"p = ^ 0 {
        Zero => .choose h h;
        S _ => \ (_ : .std.core.Bool) -> H = .choose h h (.std.core.Bool.True);
    };";
    let held = saved(&format!("n = {{ {read} p (.std.core.Bool.True) }}; h")).unwrap_err();
    assert!(held.message.contains("live shared view"), "{held}");
    saved(&format!(
        "n = {{ {read} tag (p (.std.core.Bool.True)) }}; h"
    ))
    .unwrap();
}

const CAPTURE_FIELD: &str = include_str!("../../book/src/examples/capture-field.sigmal");

#[test]
fn a_closure_takes_one_field_and_leaves_its_sibling() {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("forward", CAPTURE_FIELD.as_bytes()).unwrap();
    let ok = c
        .check(br".handles.tag (.forward (&{ number = 42; }))")
        .unwrap();
    assert!(ok.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    let nominal = CAPTURE_FIELD.replace("p = &{", "p : &@{} { handle : H; mark : Tag; } = &{");
    for source in [CAPTURE_FIELD, &nominal] {
        client(HANDLES, source).unwrap();
        for call in [
            "take (tag p.handle)",
            "q = p; take q.mark",
            "x = take p.mark; take 1",
        ] {
            let err = client(HANDLES, &source.replace("take p.mark", call)).unwrap_err();
            assert!(err.message.contains("moved"), "{call}: {err}");
        }
    }
    for body in [
        r"p = &{ a = h; b = 7; }; q = p; x = q.a; mark = q.b; x",
        r"p = &{ inner = &{ a = h; n = 1; }; b = 7; };
          f = \ (_ : N) -> H = pass p.inner.a; x = p.inner.n; f p.b",
        r"p = &{ a = h; b = 7; }; read = \ (_ : U) -> N = p.b;
          x = p.a; n = read u; x",
        r"p = &{ a = h; b = 7; }; n = { read = \ (_ : U) -> T = tag p.a; read u }; p.a",
        r"p = &{ later = \ (_ : U) -> H = h; n = 1; }; f = p.later; x = p.n; f u",
        r"p = &{ a = pass h; n = tag a; }; p.a",
        r"p = &{ later = \ (_ : U) -> H = h; }; p.later u",
        r"p = &{ inner = &{ a = h; }; n = 7; };
          f = \ (_ : N) -> H = { q = p.inner; q.a }; f p.n",
        r"p = &{ a = h; n = 0; }; x = ^ 0 { Zero => p.a; S _ => pass p.a; }; n = p.n; x",
        r"(&{ a = pass h; n = 1; }).a",
    ] {
        transfer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn a_match_keeps_all_sources_of_a_view_inside_a_record() {
    let choose = CHOOSE.replace(
        "^ first {\n    True => a;\n    False => b;\n};",
        r"{
            p = ^ first {
                True => &{ inner = &{ v = a; }; n = 0; };
                False => &{ n = 1; inner = &{ v = b; }; };
            };
            p.inner.v
        };",
    );
    assert_ne!(choose, CHOOSE);
    client(HANDLES, &choose).unwrap();
    for index in [0, 1] {
        let one = choose.replace(
            "(view 0) (List.Cons Loan (view 1) (List.Nil Loan))",
            &format!("(view {index}) (List.Nil Loan)"),
        );
        let err = client(HANDLES, &one).unwrap_err();
        assert!(err.message.contains("promised ownership"), "{err}");
    }
}

#[test]
fn a_join_keeps_only_fields_available_in_every_arm() {
    for arms in [
        "Zero => p.inner.a; S _ => { q = p.inner; q.a };",
        "Zero => { q = p.inner; q.a }; S _ => p.inner.a;",
    ] {
        let prefix =
            format!("p = &{{ inner = &{{ a = h; k = 1; }}; b = 7; }}; x = ^ 0 {{ {arms} }};");
        transfer(&format!("{prefix} n = p.b; x")).unwrap();
        let capture = prefix.replace("x = ^ 0", r"f = \ (_ : N) -> H = ^ 0");
        transfer(&format!("{capture} f p.b")).unwrap();
        let err = transfer(&format!("{prefix} n = p.inner.k; x")).unwrap_err();
        assert!(err.message.contains("moved"), "{err}");
    }
    let err = transfer("p = &{ a = h; }; ^ 0 { Zero => p.a; S _ => lend p.a; }").unwrap_err();
    assert!(err.message.contains("different owners"), "{err}");
}

#[test]
fn field_keys_and_initializer_scope_come_from_the_typed_record() {
    for body in [
        r"p = &{ h = pass h; n = tag h; }; p.h",
        r"p = &{ @{ .std.core.NatSym 7 } = h; }; p.@{ .std.core.NatSym 7 }",
        r#"p = &{ @{ .std.core.TextSym "a" } = h; }; p.a"#,
        r#"p = &{ a = h; }; p.@{ .std.core.TextSym "a" }"#,
        r"p = &{ a = h; }; q = &{ p = p.a; n = tag p; }; q.p",
    ] {
        transfer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "p = &{ a = pass h; n = tag h; }; p.a",
        "p : &@{} { n : T; a : H; } = &{ a = pass h; n = tag h; }; p.a",
        "p = &{ a = h; b = a; }; p.b",
        "p = &{ a = h; }; x = p.a; p.a",
        r#"p = &{ a = h; }; x = p.a; p.@{ .std.core.TextSym "a" }"#,
        "p = &{ inner = &{ a = h; n = 1; }; }; x = p.inner.a; q = p.inner; x",
        "p = &{ a = h; }; q = p; p.a",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("moved"), "{body}: {err}");
    }
}

#[test]
fn a_record_keeps_its_loans_and_cannot_invent_or_drop_an_owner() {
    for body in [
        r"p = &{ get = \ (_ : U) -> T = tag h; n = 7; }; pass h",
        r"p = &{ v = lend h; }; pass h",
        "&{ v; } = &{ v = lend h; }; pass h",
        r"p = &{ v = lend h; x = h; }; p.x",
        r"p = &{ a = h; }; read = \ (_ : U) -> T = p.a.number; pass p.a",
        r"p = &{ a = h; }; v = lend p.a; pass p.a",
        r"p = &{ a = h; }; v = lend p.a; q = p; q.a",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("live shared view"), "{body}: {err}");
    }
    for body in [
        "_ = &{ a = h; }; h",
        "n = (&{ a = h; b = 1; }).b; h",
        "n = { p = &{ a = h; }; 0 }; h",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("cleanup"), "{body}: {err}");
    }
    for body in [
        "pass (&{ number = 7; })",
        "p : H = &{ number = 7; }; pass p",
        "p : H = &{ number = 7; }; seen = tag p; h",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("expected"), "{body}: {err}");
    }
}

#[test]
fn a_moved_field_and_a_borrowed_sibling_have_independent_sources() {
    let keep = KEEP.replace(
        "v = .choose b b Bool.True;\n    moved = pass a;\n    mark = tag v;",
        r"p = &{ left = pass a; right = b; };
    take = \ (_ : Nat) -> H = pass p.left;
    mark = tag p.right;
    moved = take 0;",
    );
    assert_ne!(keep, KEEP);
    pair(CHOOSE, &keep).unwrap();
    let err = pair(CHOOSE, &keep.replace("tag p.right", "tag p.left")).unwrap_err();
    assert!(err.message.contains("moved handle"), "{err}");
}

#[test]
fn opening_a_record_selects_from_the_original_places() {
    for body in [
        "p = &{ left = h; n = 7; }; &{ left = x; } = p; a = p.n; x",
        "p = &{ left = h; n = 7; }; &{ ... } = p; a = n; left",
        "p : &@{} { left : H; n : N; } = &{ left = h; n = 7; }; &{ ... } = p; a = n; left",
        "p = &{ @{ .std.core.NatSym 7 } = h; }; &{ @{ .std.core.NatSym 7 } = owner; } = p; owner",
        "p = &{ left = h; n = 7; }; &{ left = _; n; } = p; p.left",
        "p = &{ left = h; n = 7; }; &{ n; n = b; } = p; p.left",
        r#"p = &{ left = h; n = 7; }; &{ n = x; @{ .std.core.TextSym "left" } = y; } = p; y"#,
        "p = &{ inner = &{ left = h; n = 7; }; }; x = { &{ left; } = p.inner; left }; n = p.inner.n; x",
        "p = &{ left = h; }; &{ left = x; } = { q = p; q }; x",
        "&{ n; a; } = &{ a = h; n = 1; }; a",
        "&{ a; n; } = &{ a = h; n = 1; }; a",
        "p = &{ left = h; }; x = p.left; &{ left = _; } = p; x",
        "p = &{ left = h; }; q = p; &{ left = _; } = p; q.left",
        "p = &{ left = h; }; s = tag p.left; p.left",
        "p = &{ left = h; }; &{ left; } = p; r = &{ left = 1; }; left",
        "p = &{ left = h; n = 0; }; &{ ... } = p; r = &{ left = left; y = n; }; r.left",
        "p = &{ left = h; }; ^ 0 { Zero => { &{ left; } = p; left }; S _ => p.left; }",
        r"p = &{ f = \ (_ : T) -> H = h; }; &{ ... } = p; f 0",
        r"p = &{ left = h; n = 7; }; f = \ (_ : U) -> H = { &{ left; } = p; pass left }; x = p.n; f u",
    ] {
        transfer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "p = &{ left = h; }; &{ left = x; left = y; } = p; x",
        "p = &{ left = h; }; &{ ... } = p; p.left",
        "p = &{ left = h; }; &{ left; } = p; s = tag left; p.left",
        "p = &{ left = h; n = 7; }; x = p.left; &{ ... } = p; x",
        "p = &{ left = h; }; &{ left = x; } = p; q = p; x",
        "p = &{ left = h; n = 0; }; &{ left; } = p; x = left; left",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("moved"), "{body}: {err}");
    }
    for body in [
        "&{ n; } = &{ left = h; n = 7; }; h",
        "&{ left = _; } = &{ left = h; }; h",
        "p = &{ handle = h; }; &{ handle = _; } = { q = p; q }; p.handle",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("cleanup"), "{body}: {err}");
    }
}

const PACK: &str = include_str!("../../book/src/examples/pack-handles.sigmal");
const FORWARD_PAIR: &str = include_str!("../../book/src/examples/forward-pair.sigmal");

fn with_pair(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let (start, _) = FORWARD_PAIR.split_once("p = pack a b;").unwrap();
    let (_, end) = FORWARD_PAIR.split_once("\n};").unwrap();
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes())?;
    c.add_unit("pairs", PACK.as_bytes())?;
    c.check(format!("{start}{body}\n}};{end}").as_bytes())
}

#[test]
fn each_input_reaches_its_promised_field_across_units() {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("pairs", PACK.as_bytes()).unwrap();
    c.add_unit("forward", FORWARD_PAIR.as_bytes()).unwrap();
    for (key, expected) in [("left", 42), ("right", 7)] {
        let entry = format!(
            "p = .forward (&{{ number = 42; }}) (&{{ number = 7; }}); .handles.tag p.{key}"
        );
        let checked = c.check(entry.as_bytes()).unwrap();
        let ir = checked.llvm_ir("answer", 0).unwrap();
        assert!(ir.contains(&format!("ret i32 {expected}")), "{ir}");
    }

    for body in [
        "pack a b",
        "p = pack a b; &{ left; right; } = p; pack left right",
        "p = pack a b; &{ ... } = p; pack left right",
        "p = pack a b; &{ left = x; } = p; pack x p.right",
        "p = &{ inner = pack a b; n = 1; }; x = pass p.inner.left; pack x p.inner.right",
        "p = pack a b; x = p.left; &{ left = x; right = p.right; }",
        "p = pack a b; _ (H) = p.left; pack _ p.right",
        "p = pack a b; wait = pack p.left; wait p.right",
        r"p = pack a b; take = \ (_ : Unit) -> H = p.left; q = &{ later = take; now = p.right; }; pack (q.later unit) q.now",
        "f = ^ 0 { Zero => pack a; S _ => pack (pass a); }; f b",
        "p = ^ 0 { Zero => pack a b; S _ => pack (pass a) b; }; p",
        "^ 0 { Zero => pack a b; S _ => &{ left = a; right = b; }; }",
        r"w = pack a; f = \ (_ : Unit) -> Pair = w b; f unit",
        "p = pack a b; ^ 0 { Zero => p; S _ => pack p.left p.right; }",
        r"f = \ (_ : Unit) -> Pair = pack a b; f unit",
        r"p = pack a b; f = \ (_ : Unit) -> Pair = p; f unit",
        r"p = pack a b; f = \ (_ : Unit) -> H = p.right; pack p.left (f unit)",
    ] {
        with_pair(body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
}

#[test]
fn moving_into_a_field_never_duplicates_or_loses_an_owner() {
    for (body, reason) in [
        ("pack b a", "promised ownership"),
        ("pack a a", "moved"),
        ("p = pack a b; pack p.right p.left", "promised ownership"),
        ("p = pack a b; x = p.left; pack x p.left", "moved"),
        ("p = pack a b; x = p.right; q = p; pack q.left x", "moved"),
        ("p = pack a b; &{ left; } = p; p", "moved"),
        ("x = (pack a b).left; pack x b", "cleanup"),
        ("_ = pack a b; pack a b", "cleanup"),
        ("n = { p = pack a b; x = p.left; x }; pack n b", "cleanup"),
        ("&{ left; } = pack a b; pack left b", "cleanup"),
        ("next = pack a; next a", "moved"),
        (
            r"f = ^ 0 { Zero => \ (_ : Unit) -> Pair = pack a b; S _ => \ (_ : Unit) -> Pair = pack b a; }; f unit",
            "incompatible grants",
        ),
        ("next = pack a; p = next b; next p.right", "moved"),
        (
            r"f = \ (_ : Unit) -> Pair = pack a b; p = f unit; f unit",
            "moved",
        ),
        (
            "^ 0 { Zero => pack a b; S _ => pack b a; }",
            "incompatible grants",
        ),
    ] {
        let err = with_pair(body).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn a_destination_is_a_checked_symbol_not_a_field_number() {
    for key in [
        "key = .std.core.NatSym 7;",
        r#"key = .std.core.BytesSym b"left";"#,
        "key = @{};",
    ] {
        let src = PACK
            .replace("Pair = &@", &format!("{key} Pair = &@"))
            .replace("left :", "@{ key } :")
            .replace("left = pass", "@{ key } = pass")
            .replace(r#"TextSym "left""#, "key");
        client(HANDLES, &src).unwrap_or_else(|err| panic!("{key}: {err}"));
    }
    let structural = PACK.replace("Pair = &@{}", "Pair = &");
    client(HANDLES, &structural).unwrap();
    let applied = PACK.replace(
        "Pair = &@{} { left : H; right : H; };",
        r"Two = \ (A : $ { 0 }) -> $ { 0 } = &@{} { left : A; right : A; }; Pair = Two H;",
    );
    client(HANDLES, &applied).unwrap();
    for (from, to, reason) in [
        (
            r#"(Use.Into (TextSym "left"))"#,
            "Use.Move",
            "unsupported parameter use",
        ),
        (
            r#"(Use.Into (TextSym "right"))"#,
            "Use.Move",
            "unsupported parameter use",
        ),
        (
            r#"TextSym "right""#,
            r#"TextSym "left""#,
            "distinct result field",
        ),
        (r#"TextSym "right""#, r#"TextSym "missing""#, "result field"),
        ("left = pass a;", "left = pass b;", "moved"),
        (
            "right = pass b; left = pass a;",
            "right = a; left = b;",
            "promised ownership",
        ),
        ("left : H;", "left : Nat;", "result field"),
        ("right : H;", "right : H; extra : Nat;", "result field"),
    ] {
        let mut src = PACK.replace(from, to);
        if to == "left : Nat;" {
            src = src.replace("left = pass a;", "left = 0;");
        }
        if to.contains("extra") {
            src = src.replace("left = pass a;", "left = pass a; extra = 0;");
        }
        let err = client(HANDLES, &src).unwrap_err();
        assert!(!err.span.is_empty(), "{to}: {err}");
        assert!(err.message.contains(reason), "{to}: {err}");
    }
}

#[test]
fn a_packed_sibling_can_move_during_a_loan() {
    for body in [
        r"p = pack a b; x = { read = \ (_ : Unit) -> .machine.U32 = .handles.tag p.right;
           left = p.left; _ = read unit; left }; pack x p.right",
        r"p = pack a b; x = { read = \ (_ : Unit) -> .machine.U32 = .handles.tag p.left;
           right = p.right; _ = read unit; right }; pack p.left x",
    ] {
        with_pair(body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
    for expr in ["p", "pack p.left p.right", "pack p.right p.left"] {
        let body = format!(
            r"p = pack a b; read = \ (_ : Unit) -> .machine.U32 = .handles.tag p.right; {expr}"
        );
        let err = with_pair(&body).unwrap_err();
        assert!(err.message.contains("live shared view"), "{body}: {err}");
    }
}

#[test]
fn branches_cannot_hide_an_owner_that_only_one_arm_moves() {
    let prefix = "p = &{ inner = pack a b; n = 0; };";
    for arms in [
        "Zero => p.inner.left; S _ => { q = p.inner; q.left };",
        "Zero => { q = p.inner; q.left }; S _ => p.inner.left;",
    ] {
        let err = with_pair(&format!(
            "{prefix} x = ^ 0 {{ {arms} }}; pack x p.inner.right"
        ))
        .unwrap_err();
        assert!(err.message.contains("cleanup"), "{err}");
    }
    let err = with_pair(&format!(
        "{prefix} x = ^ 0 {{ Zero => p.inner.left; S _ => p.inner.right; }}; pack x p.inner.right"
    ))
    .unwrap_err();
    assert!(err.message.contains("different owners"), "{err}");
}

#[test]
fn a_partial_can_hold_several_owners_through_the_last_argument() {
    let packed = PACK
        .replace("(b : H)", "(b : H) (_ : Nat)")
        .replace("H -> H -> Pair", "H -> H -> Nat -> Pair")
        .replace("(List.Nil Use)", "(List.Cons Use Use.Copy (List.Nil Use))");
    let client = FORWARD_PAIR
        .replace("pack; uses; done;", "pack;")
        .replace("p = pack a b;", "f = pack a b; p = f 0;")
        .replace(
            "forward uses done done",
            "forward (.plain.uses) (.plain.done) (.plain.done)",
        );
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("pairs", packed.as_bytes()).unwrap();
    c.add_unit("plain", PACK.as_bytes()).unwrap();
    c.check(client.as_bytes()).unwrap();
    for stale in ["q = f 1;", "q = pass b;", "q = pass a;"] {
        let src = client.replace("p = f 0;", &format!("p = f 0; {stale}"));
        let err = c.check(src.as_bytes()).unwrap_err();
        assert!(err.message.contains("moved"), "{stale}: {err}");
    }
}

#[test]
fn constructor_bindings_keep_the_same_loans_as_a_single_arm() {
    for body in [
        "^ u { unit => h; }",
        "n = { Wrap r = h; r.number }; pass h",
        "Wrap _ = h; pass h",
        "n = { Wrap r = lend h; r.number }; pass h",
        "n = { Wrap h = h; h.number }; pass h",
        "n = { @{ .std.core.TextSym \"Wrap\" } r = h; r.number }; h",
    ] {
        transfer(body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
    for (body, reason) in [
        ("Wrap r = h; pass h", "live shared view"),
        ("m = h; Wrap _ = h; m", "moved"),
        ("Wrap x = pass h; pass h", "owned temporary"),
        ("v = lend h; Wrap _ = v; pass h", "live shared view"),
        ("Wrap r = h; H.Wrap r", "record"),
    ] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
    assert!(transfer("S _ = 1; h").is_err());
}

#[test]
fn a_wrapper_pattern_uses_the_original_field_grants() {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("pairs", PACK.as_bytes()).unwrap();
    c.add_unit(
        "forward",
        include_bytes!("../../book/src/examples/unpack-handles.sigmal"),
    )
    .unwrap();
    let entry = "p = .forward (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left";
    for (key, n) in [("left", 42), ("right", 7)] {
        let item = c.check(entry.replace("left", key).as_bytes()).unwrap();
        assert!(
            item.llvm_ir("answer", 0)
                .unwrap()
                .contains(&format!("ret i32 {n}"))
        );
    }
    for body in [
        "Wrap r = pack a b; pack r.left r.right",
        "p = pack a b; Wrap r = (p); pack r.left p.right",
        "p = pack a b; Wrap r = { p }; Pair.Wrap r",
        "p = pack a b; Wrap r = ^ 0 { Zero => p; S _ => p; }; Pair.Wrap r",
        "q = &{ only = pack a b; }; { q }.only",
        "^ (pack a b) { Wrap r => Pair.Wrap r; }",
        "p = pack a b; x = ^ p { Wrap r => r.left; }; pack x p.right",
        "p = pack a b; Wrap r = p; &{ left; } = r; pack left p.right",
        "p = pack a b; Wrap r = p; Wrap t = p; pack r.left t.right",
        "p = pack a b; { Wrap p = p; Pair.Wrap p }",
        "p = pack a b; Wrap r = p; _ (H) = r.right; pack p.left _",
        "p = &{ inner = pack a b; }; Wrap r = p.inner; pack r.left p.inner.right",
        "p = pack a b; Wrap _ = p; p",
        "p = pack a b; Wrap r = p; { p = 7; pack r.left r.right }",
        "p = pack a b; Wrap r = p; Pair.Wrap r",
        "p = pack a b; Wrap r = p; &{ left = x; } = r; pack x p.right",
        "p = pack a b; Wrap r = p; n = .handles.tag r.left; pack p.left r.right",
        "wrap = Pair.Wrap; wrap (&{ left = a; right = b; })",
        r"p = pack a b; Wrap r = p; f = \ (_ : Unit) -> H = r.left; pack (f unit) p.right",
        "p = pack a b; x = ^ 0 { Zero => { Wrap r = p; r.left }; S _ => p.left; }; pack x p.right",
    ] {
        with_pair(body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
}

#[test]
fn wrapping_or_matching_cannot_copy_discard_or_reorder_owners() {
    for (body, reason) in [
        ("p = pack a b; Wrap r = p; pack r.left p.left", "moved"),
        ("p = pack a b; Wrap r = p; pack p.right r.right", "moved"),
        (
            "p = pack a b; x = ^ p { Wrap r => r.left; }; pack p.left x",
            "moved",
        ),
        ("p = pack a b; Wrap r = p; x = r.left; p", "moved"),
        ("p = pack a b; Wrap r = p; x = p; Pair.Wrap r", "moved"),
        ("p = pack a b; Wrap r = { p }; x = p; Pair.Wrap r", "moved"),
        (
            "p = pack a b; Wrap r = ^ 0 { Zero => p; S _ => p; }; x = p; Pair.Wrap r",
            "moved",
        ),
        ("q = &{ only = pack a b; }; x = { q }.only; q.only", "moved"),
        (
            "p = &{ inner = pack a b; }; Wrap r = p.inner; x = p; Pair.Wrap r",
            "moved",
        ),
        ("p = pack a b; Wrap r = p; q = Pair.Wrap r; p", "moved"),
        ("Wrap _ = pack a b; pack a b", "cleanup"),
        (
            "p = pack a b; Wrap r = p; x = ^ 0 { Zero => r.left; S _ => r.left; }; pack x p.left",
            "moved",
        ),
        (
            "p = pack a b; Wrap r = p; x = ^ 0 { Zero => r.left; S _ => r.right; }; pack x p.left",
            "different owners",
        ),
        (
            "p = pack a b; Wrap r = p; &{ left; } = r; pack left p.left",
            "moved",
        ),
        (
            "x = ^ (pack a b) { Wrap r => r.left; }; pack x b",
            "cleanup",
        ),
        ("x = { Wrap r = pack a b; r.right }; pack a x", "cleanup"),
        (
            "p = pack a b; Wrap r = p; pack p.right r.left",
            "promised ownership",
        ),
        ("Pair.Wrap (&{ left = a; right = a; })", "moved"),
    ] {
        let err = with_pair(body).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn only_checked_independent_fields_can_move_through_a_pattern() {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("pairs", PACK.as_bytes()).unwrap();
    let opaque = r"&{ Pair; pack; } = .pairs;
        &{ Contract; transfer; } = .std.ownership;
        f = \ (p : Pair) -> Pair = { Wrap row = p; pack row.left row.right };
        _ (Contract 0 (Pair -> Pair) f) = transfer Pair f;
        f";
    let err = c.check(opaque.as_bytes()).unwrap_err();
    assert!(err.message.contains("expected ownership"), "{err}");

    let manual = r#"&{ Sym; TextSym; } = .std.core;
        RecordBox = \ (b : Sym) (R : $ { 0 }) -> $ { 0 } = #{
            Wrap : R -> RecordBox b R;
        };
        Box = RecordBox (TextSym "Pair") (&{ left : .handles.H; right : .handles.H; });
        "#;
    let source = FORWARD_PAIR.replace(
        "p = pack a b;",
        "Wrap row = Box.Wrap (&{ left = a; right = b; }); p = Pair.Wrap row;",
    );
    let checked = format!("{manual}{source}");
    c.check(checked.as_bytes()).unwrap();
    let named = checked.replace(
        "Wrap row = Box.Wrap (&{ left = a; right = b; });",
        "saved = Box.Wrap (&{ left = a; right = b; }); Wrap _ = saved; Wrap row = saved;",
    );
    c.check(named.as_bytes()).unwrap();
    let other = named
        .replace("(b : Sym)", "(b : .std.core.Nat)")
        .replace(r#"(TextSym "Pair")"#, "0");
    // This family has an ordinary consuming constructor with the same name.
    let err = c.check(other.as_bytes()).err().unwrap();
    assert!(err.message.contains("cleanup"), "{err}");
    assert_eq!(&other[err.span], "Wrap");
}
