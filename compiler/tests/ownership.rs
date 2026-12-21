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

const HEADER: &str = r"
&{ ... } = .std.ownership;
&{ H; pass; tag; } = .handles;
lend = \ (h : H) -> H = h;
_ (Contract 0 (H -> H) lend) = share H lend;
";

fn transfer(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let test = format!(
        r"{HEADER} {{
        run = \ (h : H) -> H = {{ {body} }};
        _ (Contract 0 (H -> H) run) = transfer H run;
        run
    }}"
    );
    client(HANDLES, &test)
}

#[test]
fn loans_end_at_call_return_or_when_the_last_view_leaves_scope() {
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
    for body in ["pass", "move pass", "n = h 0; h", "n = pass 7; h"] {
        assert!(check(body).is_err(), "{body}");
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
    for (name, ok) in [("transfer", true), ("share", false)] {
        let mut c = Compiler::new();
        c.add_unit("p", source.replace("transfer", name).as_bytes())
            .unwrap();
        c.add_interface("p", saved.as_slice()).unwrap();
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
