// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, Diagnostic};

const LOOKUP: &str = include_str!("../../book/src/examples/lookup-view.sigmal");
const OTHER: &str = include_str!("../../book/src/examples/saved-result.sigmal");

fn compiler(lookup: &str) -> Compiler {
    let mut c = Compiler::new();
    for (name, source) in [
        (
            "handles",
            include_str!("../../book/src/examples/handles.sigmal"),
        ),
        (
            "access",
            include_str!("../../book/src/examples/exclusive-borrow.sigmal"),
        ),
        ("lookup", lookup),
    ] {
        c.add_unit(name, source.as_bytes()).unwrap();
    }
    c
}

fn check(client: &str) -> Result<Checked, Diagnostic> {
    compiler(LOOKUP).check(client.as_bytes())
}

#[test]
fn the_saved_result_releases_only_the_other_outcomes_loan() {
    let mut c = compiler(LOOKUP);
    c.add_unit("other", OTHER.as_bytes()).unwrap();
    for (flag, expected) in [("True", 7), ("False", 42)] {
        let input =
            format!(".other (&{{ number = 42; }}) (&{{ number = 7; }}) (.std.core.Bool.{flag})");
        let ir = c
            .check(input.as_bytes())
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap();
        assert!(ir.contains(&format!("ret i32 {expected}")), "{ir}");
    }
    for call in [
        ".lookup a b found",
        "(.lookup a b) found",
        "{ r = .lookup a b found; r }",
    ] {
        let direct = OTHER.replace(
            "result = .lookup a b found;\n    saved = result;\n    ^ saved",
            &format!("^ ({call})"),
        );
        check(&direct).unwrap_or_else(|e| panic!("{call}: {e}"));
    }
    for (before, after) in [
        ("sample b (tag hit)", "sample a (tag hit)"),
        ("sample a (tag miss)", "sample b (tag miss)"),
        ("saved = result;", "saved = result; _ = sample a 0;"),
        ("saved = result;", "_ = sample b 0; saved = result;"),
        (
            "saved = result;",
            "saved = result; another = .lookup a b found;",
        ),
        (
            "saved = result;",
            "saved = result; another = .lookup b a found;",
        ),
        (".lookup a b found", ".lookup a a found"),
        (".lookup a b found", ".lookup b b found"),
    ] {
        let err = check(&OTHER.replace(before, after)).expect_err("live view");
        assert!(err.message.contains("shared"), "{after}: {err}");
    }
    let err = check(&OTHER.replace("saved = result;", "saved = result; again = result;"))
        .expect_err("moved");
    assert!(err.message.contains("moved"), "{err}");
}

#[test]
fn both_outcomes_are_checked_against_the_published_sources() {
    for (before, after) in [
        ("Ok H H entry", "Ok H H key"),
        ("Err H H key", "Err H H entry"),
        ("(retain 1)", "(retain 0)"),
        ("(retain 1)", "(retain 2)"),
        ("(retain 0)", "(retain 1)"),
        ("Until.Release", "Until.Completion"),
        ("access = Access.Shared", "access = Access.Exclusive"),
    ] {
        let err = compiler(&LOOKUP.replace(before, after))
            .check(b".lookup")
            .expect_err("wrong contract");
        assert_eq!(err.unit.as_deref(), Some("lookup"), "{after}: {err}");
    }
    let exclusive = LOOKUP
        .replace("Access.Shared", "Access.Exclusive")
        .replace("Ok H H entry", "Ok H H (.access.lend entry)")
        .replace("Err H H key", "Err H H (.access.lend key)");
    let c = compiler(&exclusive);
    c.check(OTHER.as_bytes()).unwrap();
    for (before, after) in [
        ("sample b (tag hit)", "tag a"),
        ("sample a (tag miss)", "tag b"),
    ] {
        let err = c
            .check(OTHER.replace(before, after).as_bytes())
            .expect_err("exclusive payload");
        assert!(err.message.contains("exclusive"), "{err}");
    }
    let leak = exclusive.replace(".access.lend key", ".access.lend entry");
    let err = compiler(&leak)
        .check(b".lookup")
        .expect_err("wrong failure source");
    assert!(err.message.contains("promised ownership"), "{err}");
    let fake = LOOKUP.replace("Bool; Result;", "Bool;").replace("H = .handles.H;", r"H = .handles.H;
        Result = \ (A : $ { 0 }) (E : $ { 0 }) -> $ { 0 } = #@{} { Ok(value : A); Err(error : E); };");
    let err = compiler(&fake)
        .check(b".lookup")
        .expect_err("unrelated enum");
    assert!(err.message.contains("standard Result"), "{err}");
}

#[test]
fn a_partial_call_keeps_sources_and_checks_which_outcome_will_use_them() {
    let direct = OTHER.replace(".lookup a b found", "{ f = .lookup a; f b found }");
    check(&direct).unwrap();
    let partial = OTHER.replace(
        "result = .lookup a b found;",
        "f = .lookup a; result = f b found;",
    );
    let err = check(&partial).expect_err("partial call still holds a");
    assert!(err.message.contains("shared"), "{err}");
    let mut c = compiler(LOOKUP);
    let reversed = LOOKUP
        .replace("Ok H H entry", "Ok H H key")
        .replace("Err H H key", "Err H H entry")
        .replace("(retain 0) (retain 1)", "(retain 1) (retain 0)");
    c.add_unit("reversed", reversed.as_bytes()).unwrap();
    let mixed = OTHER.replace(
        ".lookup a b found",
        "(^ found { True => .lookup; False => .reversed; }) a b found",
    );
    let err = c
        .check(mixed.as_bytes())
        .expect_err("different remaining obligations");
    assert!(err.message.contains("incompatible grants"), "{err}");
}

#[test]
fn a_union_in_one_arm_cannot_be_narrowed_by_the_tag() {
    let mut c = compiler(LOOKUP);
    c.add_unit(
        "choose",
        include_bytes!("../../book/src/examples/view-chooser.sigmal"),
    )
    .unwrap();
    let broad = OTHER.replace(".lookup a b found", ".lookup (.choose a b found) b found");
    let err = c.check(broad.as_bytes()).expect_err("hit might borrow b");
    assert!(err.message.contains("shared"), "{err}");
    let ok = broad.replace("sample b (tag hit)", "tag hit");
    c.check(ok.as_bytes()).unwrap();
}

#[test]
fn a_copied_outcome_releases_the_borrow_but_a_view_never_becomes_a_copy() {
    let changed = LOOKUP
        .replace("H = .handles.H;", "H = .handles.H; TCode = .machine.U32;")
        .replace(
            "lookup = ",
            "empty : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };\nlookup = ",
        );
    for (source, client) in [
        (
            changed
                .replace("H H key", "H TCode 7")
                .replace("H H entry", "H TCode entry")
                .replace("Result H H", "Result H TCode")
                .replace("(retain 1)", "empty"),
            OTHER.replace("sample a (tag miss)", "sample a miss"),
        ),
        (
            changed
                .replace("H H key", "TCode H key")
                .replace("H H entry", "TCode H 7")
                .replace("Result H H", "Result TCode H")
                .replace("(retain 0)", "empty"),
            OTHER.replace("sample b (tag hit)", "sample b hit"),
        ),
    ] {
        compiler(&source).check(client.as_bytes()).unwrap();
        let word = source.replace("H = .handles.H;", "H = .machine.U32;");
        compiler(&word).check(b".lookup").unwrap();
        let loan = word
            .replace("TCode 7", "TCode key")
            .replace("H 7", "H entry");
        let err = compiler(&loan)
            .check(b".lookup")
            .expect_err("unreported loan");
        assert!(err.message.contains("promised ownership"), "{err}");
    }
    check(
        r"&{ Contract; share; } = .std.ownership;
        T = .std.core.Result (.handles.H) (.handles.H);
        f = \ (r : T) -> T = r;
        _ (Contract 0 (T -> T) f) = share T f;
        f",
    )
    .unwrap();
}

#[test]
fn moving_a_result_into_an_aggregate_or_closure_keeps_both_sources_live() {
    for step in [
        "row = &{ item = result; n = sample a 0; }; saved = row.item;",
        "row = &{ item = result; }; _ = sample b 0; saved = row.item;",
        r"f = \ (_ : Bool) -> .std.core.Result H H = result; _ = sample b 0; saved = f found;",
        "saved = { outer = result; _ = sample a 0; outer };",
        "saved = ^ found { True => result; False => .lookup a b found; };",
    ] {
        let err = check(&OTHER.replace("saved = result;", step)).expect_err("live or moved result");
        assert!(
            err.message.contains("shared") || err.message.contains("different owners"),
            "{step}: {err}"
        );
    }
    for step in [
        "saved = { outer = result; outer };",
        "saved = ^ found { True => result; False => result; };",
        "_ = ^ result { Ok _ => 0; Err _ => 0; }; _ = sample a 0; saved = .lookup a b found;",
    ] {
        check(&OTHER.replace("saved = result;", step)).unwrap_or_else(|e| panic!("{step}: {e}"));
    }
}

#[test]
fn a_move_needs_every_other_holder_to_release_its_loan() {
    let keep = include_str!("../../book/src/examples/keep-handle.sigmal");
    let (start, _) = keep.split_once("v = .choose").unwrap();
    let (_, end) = keep.split_once("\n};").unwrap();
    let caller = format!(
        "{start}r = .lookup a b Bool.True;
        ^ r {{ Ok _ => pass a; Err miss => {{ moved = pass a; _ = tag miss; moved }}; }}\n}};{end}"
    );
    check(&caller).unwrap();
    for bad in [
        caller.replace("Ok _", "Ok hit"),
        caller.replace("r = .lookup", "other = .lookup a b Bool.True; r = .lookup"),
        caller.replace(".lookup a b", ".lookup a a"),
        caller.replace("^ r", "copy = pass a; ^ r"),
    ] {
        let err = check(&bad).expect_err("owner is still borrowed");
        assert!(err.message.contains("live shared"), "{err}");
    }
}

#[test]
fn rechecking_an_interface_uses_its_current_contract() {
    let package = compiler(LOOKUP)
        .check(LOOKUP.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let broader = LOOKUP.replace("(retain 0)", BOTH);
    let fresh = compiler(&broader)
        .check(broader.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    assert_ne!(package, fresh);
    for (source, interface, ok) in [(LOOKUP, &package, true), (broader.as_str(), &fresh, false)] {
        let mut c = compiler(source);
        c.add_interface("lookup", interface.as_slice()).unwrap();
        c.check(b".lookup").unwrap();
        let result = c.check(OTHER.as_bytes());
        if ok {
            result.unwrap();
        } else {
            let err = result.expect_err("additional source must remain borrowed");
            assert!(err.message.contains("shared"), "{err}");
        }
    }
}

// Either input can be the source of this particular outcome.
const BOTH: &str = "(&{
    retains = List.Cons Loan
        (&{ from = 0; access = Access.Shared; until = Until.Release; narrowed = Option.None Extent; })
        ((retain 1).retains);
    keeps = List.Nil Nat;
})";

#[test]
fn joins_combine_already_supplied_sources_by_outcome() {
    let mut c = compiler(LOOKUP);
    let either = LOOKUP.replace("(retain 1)", BOTH);
    c.add_unit("either", either.as_bytes()).unwrap();
    c.check(b".either").unwrap();
    for call in [
        "(^ found { True => .lookup a; False => .either a; }) b found",
        "^ found { True => .lookup a b found; False => .lookup b a found; }",
    ] {
        let client = OTHER.replace(".lookup a b found", call);
        let err = c.check(client.as_bytes()).expect_err("miss may borrow a");
        assert!(err.message.contains("shared"), "{call}: {err}");
        let ok = client
            .replace("sample a (tag miss)", "tag miss")
            .replace("sample b (tag hit)", "tag hit");
        c.check(ok.as_bytes()).unwrap();
    }
}

#[test]
fn scalar_results_allow_a_single_reachable_outcome_and_type_aliases() {
    check(
        r"&{ Contract; Use; Entries; Outcome; Loan; } = .std.ownership;
        &{ Result; List; Nat; } = .std.core;
        U32 = .machine.U32;
        R = \ (A : $ { 0 }) -> $ { 0 } = Result A U32;
        T = U32 -> R U32;
        ok = \ (n : U32) -> R U32 = Result.Ok U32 U32 n;
        empty : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
        _ (Contract 0 T ok) = Contract.Publish 0 T ok (List.Cons Use Use.Copy (List.Nil Use))
            empty empty Entries.NoCallbacks;
        ok",
    )
    .unwrap();
}

const FIND: &str = include_str!("../../book/src/examples/optional-view.sigmal");
const READ: &str = include_str!("../../book/src/examples/read-option.sigmal");

#[test]
fn only_some_holds_the_optional_loan() {
    let mut c = compiler(FIND);
    c.add_unit("read", READ.as_bytes()).unwrap();
    for (flag, n) in [("True", 42), ("False", 0)] {
        let input = format!(".read (&{{ number = 42; }}) (.std.core.Bool.{flag})");
        let ir = c
            .check(input.as_bytes())
            .unwrap()
            .llvm_ir("answer", 0)
            .unwrap();
        assert!(ir.contains(&format!("ret i32 {n}")), "{ir}");
    }
    let unique = FIND.replace("Access.Shared", "Access.Exclusive");
    for (source, reason) in [(FIND, "shared"), (unique.as_str(), "exclusive")] {
        let c = compiler(source);
        c.check(READ.as_bytes()).unwrap();
        let try_call = |call: &str| READ.replace(".lookup entry found", call);
        c.check(try_call("{ f = .lookup entry; f found }").as_bytes())
            .unwrap();
        for bad in [
            READ.replace("tag view", "sample entry 0"),
            READ.replace("saved = result;", "saved = result; _ = sample entry 0;"),
            READ.replace(
                "result = .lookup entry found;",
                "f = .lookup entry; result = f found;",
            ),
            try_call("^ found { True => .lookup entry found; False => .std.core.Option.None H; }")
                .replace("tag view", "sample entry 0"),
        ] {
            let err = c.check(bad.as_bytes()).expect_err("source still borrowed");
            assert!(err.message.contains(reason), "{err}");
        }
    }
    let c = compiler(&unique);
    let duplicate = READ.replace("saved = result;", "saved = result; again = result;");
    let err = c
        .check(duplicate.as_bytes())
        .expect_err("duplicated option");
    assert!(err.message.contains("moved"), "{err}");
    c.check(READ.replace("tag view", "sample view 0").as_bytes())
        .unwrap();
    let err = c
        .check(READ.replace("tag view", "tag entry").as_bytes())
        .expect_err("suspended");
    assert!(err.message.contains("exclusive"), "{err}");
}

#[test]
fn a_joined_lookup_keeps_every_source_on_some_and_neither_on_none() {
    let unique = FIND.replace("Access.Shared", "Access.Exclusive");
    let c = compiler(&unique);
    let client = OTHER
        .replace(
            "Err miss => sample a (tag miss)",
            "None => sample a (sample b 0)",
        )
        .replace("Ok hit => sample b (tag hit)", "Some hit => sample hit 0");
    let local = r"\ (_ : Bool) -> .std.core.Option H = .std.core.Option.Some H (.access.lend b)";
    for (yes, no) in [
        (".lookup a", ".lookup b"),
        (".lookup a", local),
        (local, ".lookup a"),
    ] {
        let call = format!("(^ found {{ True => {yes}; False => {no}; }}) found");
        let use_both = client.replace(".lookup a b found", &call);
        c.check(use_both.as_bytes()).unwrap();
        for read in ["tag a", "tag b"] {
            let bad = use_both.replace("sample hit 0", read);
            let err = c
                .check(bad.as_bytes())
                .expect_err("either input could be lent");
            assert!(err.message.contains("exclusive"), "{call}: {err}");
        }
    }
}

#[test]
fn option_contracts_check_the_brand_and_both_outcomes() {
    let alias = FIND
        .replace(
            "find = ",
            r"Maybe = \ (A : $ { 0 }) -> $ { 0 } = Option A; find = ",
        )
        .replace("Option H", "Maybe H");
    compiler(&alias).check(READ.as_bytes()).unwrap();
    let fake = FIND
        .replace(
            "find = ",
            r"Other = \ (A : $ { 0 }) -> $ { 0 } = #@{} { None; Some(x : A); };
        find = ",
        )
        .replace("Option H", "Other H")
        .replace("Option.Some H", "Other.Some H")
        .replace("Option.None H", "Other.None H");
    for (bad, reason) in [
        (FIND.replace("uses hit miss", "uses hit hit"), "Option.None"),
        (
            FIND.replace("uses hit miss", "uses miss miss"),
            "copyable scalar",
        ),
        (
            FIND.replace("access = Access.Shared", "access = Access.Exclusive"),
            "exceeds",
        ),
        (fake, "whole argument"),
    ] {
        let err = compiler(&bad)
            .check(b".lookup")
            .expect_err("invalid producer");
        assert!(err.message.contains(reason), "{err}");
    }
    let scalar = FIND
        .replace("H = .handles.H;", "H = .machine.U32;")
        .replace("Use read (List.Cons", "Use Use.Copy (List.Cons")
        .replace("uses hit miss", "uses miss miss");
    let c = compiler(&scalar);
    c.check(b".lookup 5 (.std.core.Bool.True)").unwrap();
    let hidden = scalar.replace("Use Use.Copy (List.Cons", "Use read (List.Cons");
    let err = compiler(&hidden)
        .check(b".lookup")
        .expect_err("unreported loan");
    assert!(err.message.contains("promised ownership"), "{err}");
}

#[test]
fn borrowing_an_entire_option_keeps_the_loan_on_none() {
    let share = r"&{ Contract; share; } = .std.ownership;
        T = .std.core.Option (.handles.H);
        f = \ (x : T) -> T = x;
        _ (Contract 0 (T -> T) f) = share T f;
        f";
    let body = r"&{ Contract; transfer; } = .std.ownership;
        T = .std.core.Option (.handles.H);
        g = \ (x : T) -> T = {
            _ = { v = .lookup x; ^ v { Some _ => 1; None => 0; } };
            x
        };
        _ (Contract 0 (T -> T) g) = transfer T g;
        g";
    let c = compiler(share);
    c.check(body.as_bytes()).unwrap();
    let bad = body.replace("None => 0;", "None => { _ = x; 0 };");
    let err = c
        .check(bad.as_bytes())
        .expect_err("whole argument still borrowed");
    assert!(err.message.contains("live shared"), "{err}");
    let nested = FIND.replace("H = .handles.H;", "H = .std.core.Option (.handles.H);");
    let client = body.replace("v = .lookup x; ^ v { Some _ => 1; None => 0; }",
        "r = .lookup x (.std.core.Bool.True); ^ r { Some v => ^ v { Some _ => 1; None => 0; }; None => 0; }");
    let c = compiler(&nested);
    c.check(client.as_bytes()).unwrap();
    let bad = client.replacen("None => 0;", "None => { _ = x; 0 };", 1);
    let err = c
        .check(bad.as_bytes())
        .expect_err("inner None still borrows x");
    assert!(err.message.contains("live shared"), "{err}");
}
