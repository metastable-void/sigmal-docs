// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, Diagnostic};

const TRY: &str = include_str!("../../book/src/examples/try-lend.sigmal");
const RUN: &str = include_str!("../../book/src/examples/use-loan.sigmal");

fn compiler(producer: &str) -> Compiler {
    let mut c = Compiler::new();
    c.add_unit(
        "handles",
        include_bytes!("../../book/src/examples/handles.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "access",
        include_bytes!("../../book/src/examples/exclusive-borrow.sigmal"),
    )
    .unwrap();
    c.add_unit("tryLend", producer.as_bytes()).unwrap();
    c
}

fn check(body: &str) -> Result<Checked, Diagnostic> {
    let (start, _) = RUN.split_once("    result =").unwrap();
    let (_, end) = RUN.split_once("\n};\nT =").unwrap();
    compiler(TRY).check(format!("{start}{body}\n}};\nT ={end}").as_bytes())
}

#[test]
fn the_result_suspends_its_parent_until_the_matching_loan_ends() {
    let mut c = compiler(TRY);
    c.add_unit("run", RUN.as_bytes()).unwrap();
    for (flag, answer) in [("True", 42), ("False", 7)] {
        let input = format!(".run (&{{ number = 42; }}) (.std.core.Bool.{flag})");
        let ir = c
            .check(input.as_bytes())
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap();
        assert!(ir.contains(&format!("ret i32 {answer}")), "{ir}");
    }
    for (before, after) in [
        ("saved = result;", "_ = parent.number; saved = result;"),
        ("saved = result;", "saved = result; _ = sample parent 0;"),
        ("sample child 0", "sample parent 0"),
        ("sample parent 0", "sample h 0"),
        ("sample parent n", "sample h n"),
        ("saved = result;", "saved = result; _ = result;"),
        ("saved = result;", "saved = result; _ = sample h 0;"),
    ] {
        let err = c
            .check(RUN.replace(before, after).as_bytes())
            .expect_err("suspended access");
        assert!(
            err.message.contains("exclusive") || err.message.contains("moved"),
            "{after}: {err}"
        );
    }
}

#[test]
fn moving_the_holder_cannot_resurrect_an_old_loan() {
    for body in [
        "r = .tryLend parent ready; ^ r { Ok(c) => sample c 0; Err(n) => { _ = parent; sample h n }; }",
        "r = .tryLend parent ready; ^ r { Ok(v) => { w = lend v; _ = sample w 0; _ = w; sample v 0 }; Err(n) => n; }",
        "r = .tryLend parent ready; _ = { t = r; ^ t { Ok(v) => sample v 0; Err(n) => n; } }; sample parent 1",
        "r = { t = .tryLend parent ready; t }; ^ r { Ok(_) => sample parent 1; Err(_) => sample parent 2; }",
        "r = .tryLend parent ready; _ = ^ r { Ok(v) => { w = lend v; sample w 0 }; Err(n) => n; }; sample parent 1",
        "p = &{ slot = .tryLend parent ready; }; ^ p.slot { Ok(v) => sample v 0; Err(n) => sample parent n; }",
        "p = &{ slot = .tryLend parent ready; }; r = p.slot; ^ r { Ok(v) => sample v 0; Err(n) => sample parent n; }",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "r = .tryLend (&{ number = 42; }) ready; ^ r { Ok(c) => sample c 0; Err(n) => n; }",
        "p = &{ slot = .tryLend parent ready; }; r = p.slot; sample parent 0",
        "r = .tryLend parent ready; _ = { t = r; sample parent 0 }; 0",
        "r = .tryLend parent ready; ^ r { Ok(v) => { w = lend v; sample v 0 }; Err(n) => n; }",
        "r = .tryLend parent ready; ^ r { Ok(v) => { w = lend v; sample parent 0 }; Err(n) => n; }",
        "f = .tryLend parent; r = f ready; ^ r { Ok(v) => sample v 0; Err(n) => sample parent n; }",
    ] {
        let err = check(body).expect_err("overlapping exclusive access");
        assert!(err.message.contains("exclusive"), "{body}: {err}");
    }
}

#[test]
fn contracts_do_not_convert_shared_loans_to_exclusive_ones() {
    let bad = TRY.replace("Use.Borrow Access.Exclusive", "Use.Borrow Access.Shared");
    let err = compiler(&bad)
        .check(b".tryLend")
        .expect_err("loan exceeds input");
    assert!(err.message.contains("exceeds"), "{err}");
    let bad = TRY.replace("access = Access.Exclusive", "access = Access.Shared");
    let err = compiler(&bad)
        .check(b".tryLend")
        .expect_err("wrong permission");
    assert!(err.message.contains("promised ownership"), "{err}");
}

#[test]
fn a_replacement_or_returned_child_keeps_the_root_suspended() {
    for make in [
        "{ _ = ^ r { Ok(c) => sample c 0; Err(n) => n; }; .tryLend parent ready }",
        "^ r { Ok(c) => .tryLend c ready; Err(_) => .tryLend parent ready; }",
        "^ ready { True => r; False => { _ = r; .tryLend parent ready }; }",
        "{ t = r; t }",
    ] {
        let begin = format!("r = .tryLend parent ready; out = {make};");
        let consume =
            "_ = ^ out { Ok(c) => sample c 0; Err(n) => sample parent n; }; sample parent 0";
        check(&format!("{begin} {consume}")).unwrap_or_else(|e| panic!("{make}: {e}"));
        let err =
            check(&format!("{begin} _ = sample parent 0; {consume}")).expect_err("escaped child");
        assert!(err.message.contains("exclusive"), "{make}: {err}");
    }
    for step in [
        "p = &{ r = r; n = sample parent 0; }; p.n",
        "p = .std.core.List.Cons (.std.core.Result H (.machine.U32)) r { _ = sample parent 0; .std.core.List.Nil (.std.core.Result H (.machine.U32)) }; 0",
        r"f = \ (_ : Bool) -> .std.core.Result H (.machine.U32) = r; sample parent 0",
        r"f = \ (_ : Bool) -> .std.core.Result H (.machine.U32) = r; t = f ready; _ = f ready; 0",
        r"f = \ (_ : Bool) -> .std.core.Result H (.machine.U32) = r; t = f ready; ^ t { Ok(c) => { _ = f ready; sample c 0 }; Err(n) => n; }",
    ] {
        let err = check(&format!("r = .tryLend parent ready; {step}")).expect_err("in transit");
        assert!(err.message.contains("exclusive"), "{step}: {err}");
    }
}

#[test]
fn the_same_source_can_be_shared_on_one_outcome_and_exclusive_on_the_other() {
    let source = TRY.replace("Code = .machine.U32;", r"
        share = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) share) = .std.ownership.share H share;
        Code = H;")
        .replace("Result.Err H Code 7", "Result.Err H Code (share h)")
        .replace("uses held done", "uses held shared")
        .replace("done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };",
            "shared : Outcome = &{
                retains = List.Cons Loan
                    &{ from = 0; access = Access.Shared; until = Until.Release; narrowed = Option.None Extent; }
                    (List.Nil Loan);
                keeps = List.Nil Nat;
            };");
    let client = RUN.replace(
        "Err(code) => { _ = sample parent 0; code }",
        "Err(view) => { _ = .handles.tag parent; .handles.tag view }",
    );
    let c = compiler(&source);
    c.check(client.as_bytes()).unwrap();
    for (from, to, reason) in [
        (
            "saved = result;",
            "saved = result; _ = .handles.tag parent;",
            "exclusive",
        ),
        ("sample child 0", ".handles.tag parent", "exclusive"),
        (".handles.tag parent", "sample parent 0", "shared"),
        (".handles.tag view", "sample view 0", "exclusive"),
        (".handles.tag view", "sample (lend view) 0", "exclusive"),
    ] {
        let err = c
            .check(client.replace(from, to).as_bytes())
            .expect_err("invalid access");
        assert!(err.message.contains(reason), "{to}: {err}");
    }
}

#[test]
fn sibling_payloads_cannot_supply_two_exclusive_paths_to_one_owner() {
    let client = RUN
        .replace("run = ", "Pair = #@{} { Both(x : H)(y : H); };\nrun = ")
        .replace("(h : H) (ready : Bool)", "(h : H) (k : H) (ready : Bool)")
        .replace("H -> Bool", "H -> H -> Bool")
        .replace(
            "Use exclusive (List.Cons",
            "Use exclusive (List.Cons Use exclusive (List.Cons",
        )
        .replace("Use.Copy (List.Nil Use))", "Use.Copy (List.Nil Use)))");
    let start = client.split_once("    parent =").unwrap().0;
    let end = client.split_once("\n};\nT =").unwrap().1;
    let test = |expr: &str| {
        compiler(TRY).check(
            format!("{start}p = {expr}; Both(x, y) = p; sample x (.handles.tag y)\n}};\nT ={end}")
                .as_bytes(),
        )
    };
    test("Pair.Both (lend h) (lend k)").unwrap();
    for expr in [
        "Pair.Both (lend h) (lend h)",
        "^ ready { True => Pair.Both (lend h) (lend k); False => Pair.Both (lend k) (lend h); }",
    ] {
        let err = test(expr).expect_err("overlapping payloads");
        assert!(err.message.contains("exclusive"), "{expr}: {err}");
    }
}

#[test]
fn a_branch_can_transfer_a_view_but_cannot_assume_it_was_kept() {
    for producer in [
        TRY.replace("Ok H Code h", "Ok H Code (.access.lend h)"),
        TRY.replace(
            "True => Result.Ok H Code h;",
            "True => Result.Err H Code 7;",
        )
        .replace(
            "False => Result.Err H Code 7;",
            "False => Result.Ok H Code h;",
        ),
    ] {
        compiler(&producer).check(RUN.as_bytes()).unwrap();
    }
    let body = "r = ^ ready { True => .std.core.Result.Ok H (.machine.U32) parent; False => .std.core.Result.Err H (.machine.U32) 7; };";
    check(&format!(
        "{body} ^ r {{ Ok(v) => sample v 0; Err(n) => sample h n; }}"
    ))
    .unwrap();
    let err = check(&format!("{body} sample parent 0")).expect_err("possibly moved");
    assert!(err.message.contains("moved"), "{err}");
    for condition in [
        body,
        "r = ^ ready { False => .std.core.Result.Err H (.machine.U32) 7; True => .std.core.Result.Ok H (.machine.U32) parent; };",
    ] {
        let use_root =
            format!("{condition} _ = sample h 0; ^ r {{ Ok(v) => sample v 0; Err(n) => n; }}");
        let err = check(&use_root).expect_err("pending exclusive");
        assert!(err.message.contains("exclusive"), "{err}");
    }
    let fields = body.replace("parent", "p.slot");
    let fields = format!("p = &{{ slot = parent; mark = ready; }}; {fields}");
    check(&format!(
        "{fields} _ = p.mark; ^ r {{ Ok(v) => sample v 0; Err(n) => sample h n; }}"
    ))
    .unwrap();
    let err = check(&format!("{fields} sample p.slot 0")).expect_err("possibly moved field");
    assert!(err.message.contains("moved"), "{err}");
}
