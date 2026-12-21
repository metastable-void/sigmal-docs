// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, Diagnostic};

const TRY: &str = include_str!("../../book/src/examples/try-take.sigmal");
const CLIENT: &str = include_str!("../../book/src/examples/recover-handle.sigmal");
const PAIR: &str = include_str!("../../book/src/examples/recover-field.sigmal");

fn compiler(producer: &str) -> Compiler {
    let mut c = Compiler::new();
    c.add_unit(
        "handles",
        include_bytes!("../../book/src/examples/handles.sigmal"),
    )
    .unwrap();
    c.add_unit("tryTake", producer.as_bytes()).unwrap();
    c
}

fn check(body: &str) -> Result<Checked, Diagnostic> {
    let (head, _) = CLIENT.split_once("    result =").unwrap();
    let (_, tail) = CLIENT.split_once("\n};\nuses =").unwrap();
    compiler(TRY).check(format!("{head}{body}\n}};\nuses ={tail}").as_bytes())
}

#[test]
fn a_failed_transfer_restores_the_original_binding() {
    let mut c = compiler(TRY);
    c.add_unit("recover", CLIENT.as_bytes()).unwrap();
    for flag in ["True", "False"] {
        let source =
            format!(".handles.tag (.recover (&{{ number = 42; }}) (.std.core.Bool.{flag}))");
        let ir = c
            .check(source.as_bytes())
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap();
        assert!(ir.contains("ret i32 42"), "{ir}");
    }
    for body in [
        "^ .tryTake h ready { Err(_) => h; Ok(v) => v; }",
        "f = .tryTake h; ^ f ready { Ok(v) => v; Err(_) => h; }",
        "p = &{ entry = h; }; ^ .tryTake p.entry ready { Ok(v) => v; Err(_) => p.entry; }",
        "p = &{ entry = h; }; &{ entry; } = p; ^ .tryTake entry ready { Ok(v) => v; Err(_) => entry; }",
        "renamed = pass h; ^ .tryTake renamed ready { Ok(v) => v; Err(_) => renamed; }",
        "r = .tryTake h ready; out = ^ r { Err(_) => pass h; Ok(v) => pass v; }; pass out",
        "_ (H) = h; r = .tryTake _ ready; ^ r { Ok(v) => v; Err(_) => pass _; }",
        "r = &{ saved = .tryTake h ready; }; ^ r.saved { Ok(v) => v; Err(_) => h; }",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

fn pair_compiler() -> Compiler {
    let mut c = compiler(TRY);
    c.add_unit(
        "access",
        include_bytes!("../../book/src/examples/exclusive-borrow.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "pairs",
        include_bytes!("../../book/src/examples/pack-handles.sigmal"),
    )
    .unwrap();
    c
}

fn check_pair(body: &str) -> Result<Checked, Diagnostic> {
    let (head, _) = PAIR.split_once("    result =").unwrap();
    let (_, tail) = PAIR.split_once("\n};\nT =").unwrap();
    pair_compiler().check(format!("{head}{body}\n}};\nT ={tail}").as_bytes())
}

#[test]
fn a_failed_transfer_restores_only_the_selected_field() {
    pair_compiler().check(PAIR.as_bytes()).unwrap();
    for body in [
        "r = .tryTake p.left ready; Wrap(row) = p; ^ r { Ok(x) => pack x row.right; Err(_) => Pair.Wrap row; }",
        r"c = \ (b : Bool) -> .std.core.Result H (.machine.U32) = .tryTake p.left b; s = c ready; ^ s { Ok(x) => pack x p.right; Err(_) => p; }",
        "r = ^ .tryTake p.left ready {
             Ok(v) => .std.core.Result.Ok H (.machine.U32) v;
             Err(e) => .std.core.Result.Err H (.machine.U32) e;
         }; ^ r { Ok(x) => pack x p.right; Err(_) => p; }",
        r"c = \ (flag : Bool) -> .std.core.Result H (.machine.U32) = ^ flag {
             True => .std.core.Result.Ok H (.machine.U32) p.left;
             False => .std.core.Result.Err H (.machine.U32) 7;
         }; ^ c ready { Ok(x) => pack x p.right; Err(_) => p; }",
        "q = &{ inner = p; }; r = ^ ready {
             False => .std.core.Result.Err H (.machine.U32) 7;
             True => .std.core.Result.Ok H (.machine.U32) q.inner.left;
         }; ^ r { Ok(x) => pack x q.inner.right; Err(_) => q.inner; }",
        "s = .access.lend p.right; r = .tryTake p.left ready; x = ^ r { Ok(v) => v; Err(_) => p.left; }; _ = .access.sample s 0; _ = s; pack x p.right",
        "Wrap(row) = p; f = .tryTake row.left; ^ f ready { Ok(x) => pack x p.right; Err(_) => p; }",
        "q = &{ inner = p; }; r = { Wrap(row) = q.inner; .tryTake row.left ready };
         ^ r { Ok(x) => pack x q.inner.right; Err(_) => { complete = q; complete.inner }; }",
        "l = .tryTake p.left ready; r = .tryTake p.right ready;
         a1 = ^ l { Ok(x) => x; Err(_) => p.left; };
         b1 = ^ r { Ok(x) => x; Err(_) => p.right; }; pack a1 b1",
        r#"Wrap(row) = p; r = ^ ready {
             True => .tryTake row.left ready;
             False => .tryTake p.@{ .std.core.TextSym "left" } ready;
         }; ^ r { Ok(x) => pack x row.right; Err(_) => Pair.Wrap row; }"#,
        "l = .tryTake p.left ready; r = .tryTake p.right ready;
         ^ r {
             Ok(y) => ^ l { Ok(x) => pack x y; Err(_) => pack p.left y; };
             Err(_) => ^ l { Ok(x) => pack x p.right; Err(_) => p; };
         }",
        "q = ^ ready {
             True => ^ .tryTake p.left ready { Ok(x) => pack x p.right; Err(_) => p; };
             False => p;
         }; q",
    ] {
        check_pair(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn a_match_can_only_restore_the_original_field() {
    for (body, reason) in [
        (
            "r = ^ .tryTake p.left ready {
                 Ok(x) => ^ ready {
                     True => .std.core.Result.Ok H (.machine.U32) x;
                     False => .std.core.Result.Err H (.machine.U32) 7;
                 };
                 Err(e) => .std.core.Result.Err H (.machine.U32) e;
             }; ^ r { Ok(x) => pack x p.right; Err(_) => p; }",
            "incompatible owner destinations",
        ),
        (
            "s = .access.lend p.left; r = .tryTake p.left ready; _ = .access.sample s 0; _ = s; ^ r { Ok(x) => pack x p.right; Err(_) => p; }",
            "live exclusive",
        ),
        (
            "r = .tryTake p.left ready; Wrap(row) = p; _ = .handles.tag row.left; p",
            "moved",
        ),
        (
            "r = .tryTake p.left ready; Wrap(row) = p; Pair.Wrap row",
            "moved field",
        ),
        (
            "r = .tryTake p.left ready; _ = .handles.tag p.left; p",
            "moved",
        ),
        (
            "Wrap(row) = p; ^ .tryTake row.left ready { Ok(v) => pack p.left p.right; Err(_) => p; }",
            "moved",
        ),
        (
            "r = .tryTake p.left ready; spare = p.right; ^ r { Ok(v) => pack v spare; Err(_) => p; }",
            "moved field",
        ),
        (
            "r = .tryTake p.left ready; spare = p.right; ^ r { Ok(v) => pack v spare; Err(_) => pack p.left p.right; }",
            "moved",
        ),
        (
            "r = .tryTake p.left ready; ^ r { Ok(v) => p; Err(_) => p; }",
            "moved field",
        ),
    ] {
        let err = check_pair(body).expect_err("invalid field use");
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn a_pending_result_holds_the_grant_once() {
    for (body, reason) in [
        ("r = .tryTake h ready; pass h", "moved"),
        (
            "r = { p = &{ x = h; }; .tryTake p.x ready }; ^ r { Ok(v) => v; Err(_) => h; }",
            "original owner binding is unavailable",
        ),
        (
            "^ .tryTake (&{ x = h; }).x ready { Ok(v) => v; Err(_) => h; }",
            "conditional moves need a named binding",
        ),
        ("r = .tryTake h ready; _ = .handles.tag h; h", "moved"),
        (
            "p = &{ entry = h; }; ^ .tryTake p.entry ready { Ok(v) => p.entry; Err(_) => p.entry; }",
            "moved",
        ),
        ("r = .tryTake h ready; saved = r; _ = r; h", "moved"),
        ("f = .tryTake h; r = f ready; _ = f ready; h", "moved"),
        (
            "^ .tryTake h ready { Ok(v) => pass h; Err(_) => pass h; }",
            "moved",
        ),
        ("^ .tryTake h ready { Ok(_) => h; Err(_) => h; }", "cleanup"),
        (
            "^ .tryTake h ready { Ok(v) => v; Err(_) => { x = pass h; pass h }; }",
            "moved",
        ),
        ("_ = .tryTake h ready; h", "cleanup"),
        (
            r"r = .tryTake h ready; f = \ (_ : Bool) -> H = ^ r { Ok(v) => v; Err(_) => h; }; .handles.pass h",
            "moved",
        ),
        (
            r"f = { t = h; \ (x : Bool) -> .std.core.Result H (.machine.U32) = .tryTake t x }; ^ f ready { Ok(v) => v; Err(_) => h; }",
            "binding",
        ),
        (
            "^ .tryTake (pass h) ready { Ok(v) => v; Err(_) => h; }",
            "binding",
        ),
        (
            "r = { local = pass h; .tryTake local ready }; ^ r { Ok(v) => v; Err(_) => h; }",
            "binding",
        ),
    ] {
        let err = check(body).expect_err("unauthorized use");
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn a_producer_must_account_for_the_grant_on_both_paths() {
    for (old, new) in [
        ("Nat 0 (List.Nil", "Nat 1 (List.Nil"),
        (
            "Nat 0 (List.Nil Nat)",
            "Nat 0 (List.Cons Nat 0 (List.Nil Nat))",
        ),
        ("uses taken retry", "uses retry taken"),
        ("uses taken retry", "uses retry retry"),
        ("uses taken retry", "uses taken taken"),
        ("Result.Ok H Code h", "Result.Ok H Code (&{ number = 0; })"),
        (
            "Result.Err H Code 7",
            "{ lost = .handles.pass h; Result.Err H Code 7 }",
        ),
        (
            "Result.Err H Code 7",
            "{ _ = .handles.pass h; Result.Err H Code 7 }",
        ),
        (
            "Use.Move",
            "(.std.ownership.Use.Borrow (.std.ownership.Access.Shared) (.std.ownership.Extent.Whole))",
        ),
    ] {
        let bad = TRY.replace(old, new);
        let err = compiler(&bad)
            .check(CLIENT.as_bytes())
            .expect_err("invalid promise");
        assert_eq!(err.unit.as_deref(), Some("tryTake"), "{new}: {err}");
    }
}

#[test]
fn a_producer_can_bind_the_result_before_returning_it() {
    for body in [
        "{ out = ^ ready { True => Result.Ok H Code h; False => Result.Err H Code 7; }; saved = out; saved }",
        "{ out = ^ ready { False => Result.Err H Code 7; True => Result.Ok H Code h; }; out }",
        "Result.Err H Code 7",
        "Result.Ok H Code h",
    ] {
        let (header, _) = TRY.split_once("^ ready").unwrap();
        let (_, tail) = TRY.split_once("\n};\nuses =").unwrap();
        let alt = format!("{header}{body};\nuses ={tail}");
        compiler(&alt)
            .check(CLIENT.as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn a_function_can_return_the_grant_in_either_payload() {
    let both = TRY
        .replace("Result H Code", "Result H H")
        .replace("Ok H Code h", "Ok H H h")
        .replace("Err H Code 7", "Err H H h")
        .replace("uses taken retry", "uses taken taken");
    let client = CLIENT.replace("Err(_) => pass h", "Err(original) => pass original");
    compiler(&both).check(client.as_bytes()).unwrap();
    compiler(&both)
        .check(client.replace(".tryTake h", ".tryTake (pass h)").as_bytes())
        .unwrap();
    let err = compiler(&both).check(CLIENT.as_bytes()).unwrap_err();
    assert!(err.message.contains("cleanup"), "{err}");

    let reverse = TRY
        .replace("Result H Code", "Result Code H")
        .replace("Ok H Code h", "Ok Code H 7")
        .replace("Err H Code 7", "Err Code H h")
        .replace("uses taken retry", "uses retry taken");
    let client = CLIENT
        .replace("Ok(taken)", "Err(taken)")
        .replace("Err(_)", "Ok(_)");
    compiler(&reverse).check(client.as_bytes()).unwrap();
}

#[test]
fn an_optional_transfer_can_be_retried_and_forwarded() {
    let optional = TRY
        .replace("Result;", "Option;")
        .replace("Result H Code", "Option H")
        .replace("Result.Ok H Code h", "Option.Some H h")
        .replace("Result.Err H Code 7", "Option.None H");
    let client = CLIENT
        .replace("Ok(taken)", "Some(taken)")
        .replace("Err(_)", "None");
    let projected = client
        .replace(
            "result = .tryTake h",
            "p = &{ x = h; }; result = .tryTake p.x",
        )
        .replace("None => pass h", "None => pass p.x");
    compiler(&optional).check(projected.as_bytes()).unwrap();
    let retry = optional
        .replace("^ ready", "^ .tryTake h ready")
        .replace("True => Option.Some H h", "Some(v) => Option.Some H v")
        .replace("False => Option.None H", "None => .tryTake h ready");
    let mut c = compiler(&optional);
    c.add_unit("retry", retry.as_bytes()).unwrap();
    c.check(client.replace(".tryTake", ".retry").as_bytes())
        .unwrap();
    let moved = retry.replace(
        "None => .tryTake h ready",
        "None => { q = &{ left = h; }; .tryTake q.left ready }",
    );
    let err = compiler(&optional).check(moved.as_bytes()).unwrap_err();
    assert!(err.message.contains("changed binding"), "{err}");
    let stale = retry.replace(
        "None => .tryTake h ready",
        "None => { t = .handles.pass h; .tryTake t ready }",
    );
    let err = compiler(&optional).check(stale.as_bytes()).unwrap_err();
    assert!(err.message.contains("changed binding"), "{err}");
}

#[test]
fn a_saved_grant_and_a_capture_cannot_both_supply_the_same_owner() {
    for body in [
        r"r = .tryTake h ready; f = \ (_ : Bool) -> H = ^ r { Ok(v) => v; Err(_) => h; }; f ready",
        r"f = \ (x : Bool) -> .std.core.Result H (.machine.U32) = .tryTake h x; ^ f ready { Ok(v) => v; Err(_) => h; }",
        "r = ^ ready { True => .tryTake h ready; False => .tryTake h ready; }; ^ r { Ok(v) => v; Err(_) => h; }",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        r"r = .tryTake h ready; f = \ (_ : Bool) -> H = ^ r { Ok(v) => v; Err(_) => h; }; first = f ready; f ready",
        r"f = \ (x : Bool) -> .std.core.Result H (.machine.U32) = .tryTake h x; _ = .handles.tag h; h",
        "r = .tryTake h ready; t = &{ x = r; y = r; }; h",
        "r = .tryTake h ready; ^ r { Ok(v) => v; Err(_) => { _ = .handles.tag h; _ = r; h }; }",
    ] {
        let err = check(body).expect_err("duplicate move");
        assert!(err.message.contains("moved"), "{body}: {err}");
    }
}

#[test]
fn equal_payload_types_preserve_the_declared_owner_destination() {
    let generic = TRY
        .replace("H = .handles.H;", "")
        .replace("(h : H)", "(H : $ { 0 }) (h : H)")
        .replace("T = H ->", r"T = \ (H : $ { 0 }) -> H ->")
        .replace("uses = List.", "uses = List.Cons Use Use.Static (List.")
        .replace("Use.Copy (List.Nil Use));", "Use.Copy (List.Nil Use)));")
        .replace("0 T tryTake", "1 T tryTake")
        .replace("Nat 0 (List.Nil Nat)", "Nat 1 (List.Nil Nat)");
    let client = CLIENT
        .replace("&{ H; pass; } = .handles;", "H = .machine.U32;")
        .replace(".tryTake h", ".tryTake _ h")
        .replace("pass taken", "taken")
        .replace("pass h", "h");
    let c = compiler(&generic);
    c.check(client.as_bytes()).unwrap();
    for bad in [
        client.replace("Err(_) => h", "Err(n) => n"),
        client.replace("Ok(taken) => taken", "Ok(taken) => h"),
    ] {
        let err = c.check(bad.as_bytes()).unwrap_err();
        assert!(
            err.message.contains("ownership")
                || err.message.contains("moved")
                || err.message.contains("owners"),
            "{err}"
        );
    }
}

#[test]
fn a_result_can_be_forwarded_or_combined_with_a_known_outcome() {
    let entry = TRY.find("^ ready").unwrap();
    let end = TRY.find("\n};\nuses =").unwrap() + 2;
    for body in [
        ".tryTake h ready",
        "^ ready { True => .tryTake h ready; False => Result.Err H Code 9; }",
        "^ ready { True => Result.Ok H Code h; False => .tryTake h ready; }",
    ] {
        let mut producer = TRY.to_owned();
        producer.replace_range(entry..end, body);
        compiler(TRY)
            .check(producer.as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn returning_an_owner_in_a_record_cannot_also_keep_it() {
    let pack = include_str!("../../book/src/examples/pack-handles.sigmal");
    let bad = pack.replace(
        "keeps = List.Nil Nat",
        "keeps = List.Cons Nat 0 (List.Nil Nat)",
    );
    let err = compiler(TRY).check(bad.as_bytes()).unwrap_err();
    assert!(err.message.contains("keeps must name"), "{err}");
}

#[test]
fn branch_selected_functions_must_agree_on_the_owner_destination() {
    let normal = TRY.replace(".handles.H", ".machine.U32");
    let reverse = normal
        .replace("Ok H Code h", "Ok H Code 7")
        .replace("Err H Code 7", "Err H Code h")
        .replace("uses taken retry", "uses retry taken");
    let mut c = compiler(&normal);
    c.add_unit("reverse", reverse.as_bytes()).unwrap();
    let caller = CLIENT
        .replace("&{ H; pass; } = .handles;", "H = .machine.U32;")
        .replace("pass taken", "taken")
        .replace("pass h", "h");
    let good = caller.replace(
        "result = .tryTake h ready;",
        "f = ^ ready { True => .tryTake; False => .tryTake; }; result = f h ready;",
    );
    c.check(good.as_bytes()).unwrap();
    for bad in [
        good.replace("False => .tryTake", "False => .reverse"),
        caller.replace(
            ".tryTake h ready",
            "^ ready { True => .tryTake h ready; False => .reverse h ready; }",
        ),
        caller.replace(
            ".tryTake h ready",
            "(^ ready { True => .tryTake h; False => .reverse h; }) ready",
        ),
    ] {
        let err = c.check(bad.as_bytes()).expect_err("ambiguous transfer");
        assert!(err.message.contains("incompatible"), "{err}");
    }
}

#[test]
fn the_kept_binding_must_outlive_a_saved_match() {
    let (head, _) = CLIENT.split_once("    result =").unwrap();
    let (_, tail) = CLIENT.split_once("\n};\nuses =").unwrap();
    let mut c = compiler(TRY);
    c.add_unit(
        "access",
        include_bytes!("../../book/src/examples/exclusive-borrow.sigmal"),
    )
    .unwrap();
    for (body, reason) in [
        (
            r"r = { t = h; ^ ready { True => Result.Ok H W t; False => Result.Err H W 7; } };
            ^ r { Ok(v) => v; Err(_) => h; }",
            "binding",
        ),
        (
            r"r = ^ ready { True => Result.Ok H H h; False => Result.Err H H (.access.lend h); };
            ^ r { Ok(v) => v; Err(view) => { x = pass h; _ = .access.sample view 0; x }; }",
            "different owners",
        ),
        (
            r"loan = .access.lend h; r = .tryTake h ready;
            ^ r { Ok(v) => v; Err(_) => h; }",
            "live exclusive",
        ),
    ] {
        let source = format!(
            "Result = .std.core.Result; W = .machine.U32;\n{head}{body}\n}};\nuses ={tail}"
        );
        let err = c.check(source.as_bytes()).expect_err("invalid recovery");
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}
