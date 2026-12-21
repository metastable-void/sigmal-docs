// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Diagnostic};

const HANDLES: &str = include_str!("../../book/src/examples/handles.sigmal");
const ACCESS: &str = include_str!("../../book/src/examples/exclusive-borrow.sigmal");
const CLIENT: &str = include_str!("../../book/src/examples/reborrow-handle.sigmal");

fn compiler(access: &str) -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("access", access.as_bytes()).unwrap();
    c
}

fn transfer(body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let (start, _) = CLIENT.split_once("mark = {").unwrap();
    let (_, end) = CLIENT.split_once("\n};").unwrap();
    compiler(ACCESS).check(format!("{start}{body}\n}};{end}").as_bytes())
}

#[test]
fn a_reborrow_expires_with_the_block() {
    let mut c = compiler(ACCESS);
    c.add_unit("forward", CLIENT.as_bytes()).unwrap();
    let checked = c
        .check(b".handles.tag (.forward (&{ number = 42; }))")
        .unwrap();
    assert!(checked.llvm_ir("answer", 0).unwrap().contains("ret i32 42"));
    for body in [
        "x = sample h 0; y = tag h; pass h",
        "x = tag (lend h); pass h",
        "x = { v = lend h; y = sample v 0; sample v y }; h",
        "x = { v = lend h; y = { w = lend v; tag w }; sample v y }; h",
        "x = { v = lend h; y = v.number; z = tag v; sample v y }; h",
        "x = { v = lend h; w = v; sample w 0 }; pass h",
        "x = { v = lend h; p = &{ link = v; }; sample p.link 0 }; h",
        "x = { v = lend h; f = sample v; y = f 0; f y }; h",
        r"x = { f = \ (n : .machine.U32) -> .machine.U32 = sample h n; y = f 0; f y }; h",
        "x = { f = sample h; g = f; g 0 }; h",
        "x = { p = &{ link = lend h; }; &{ link = v; } = p; sample v 0 }; h",
        r"x = { f = \ (_ : .machine.U32) -> H = lend h; y = tag (f 0); tag (f y) }; h",
        "x = { v = { q = lend h; q }; tag v }; h",
        "x = { _ (H) = lend h; y = sample _ 0; tag _ }; h",
        "x = { v = ^ 0 { Zero => lend h; S(_) => lend h; }; sample v 0 }; h",
        "x = { f = ^ 0 { Zero => sample h; S(_) => sample h; }; f 7 }; pass h",
    ] {
        transfer(body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
}

#[test]
fn the_exclusive_holder_is_the_only_path_to_the_handle() {
    for body in [
        "x = sample h (tag h); h",
        "v = lend h; pass h",
        "v = lend h; x = h.number; h",
        "x = { v = lend h; tag h }; h",
        "x = { v = lend h; y = lend h; tag y }; h",
        "x = { v = lend h; w = lend v; sample v 0 }; h",
        "x = { v = lend h; sample v (tag v) }; h",
        "x = { p = &{ link = lend h; }; sample p.link (tag p.link) }; h",
        "x = { v = lend h; sample v (sample v 0) }; h",
        "x = { f = sample h; f (f 0) }; h",
        "x = { p = &{ x = lend h; y = lend x; }; tag p.x }; h",
        "x = { p = &{ x = lend h; y = sample x; }; p.y 0 }; h",
        r"x = { f = \ (_ : .machine.U32) -> H = lend h; y = f 0; tag (f 0) }; h",
        "x = { v = lend h; f = sample v; tag v }; h",
        "x = { v = lend h; p = &{ link = v; }; tag h }; h",
        r"x = { f = \ (n : .machine.U32) -> .machine.U32 = sample h n; tag h }; h",
        "x = { _ (H) = lend h; tag h }; h",
        "x = { v = lend h; w = v; tag v }; h",
        "x = { p = &{ link = lend h; }; &{ link = v; link = w; } = p; tag v }; h",
        "x = { f = sample h; g = f; f 0 }; h",
    ] {
        let err = transfer(body).unwrap_err();
        assert!(
            err.message.contains("exclusive") || err.message.contains("moved"),
            "{body}: {err}"
        );
    }
}

#[test]
fn a_borrow_cannot_be_moved_out_as_an_owner_or_escape_its_owner() {
    for body in ["lend h", "pass (lend h)", "v = lend h; pass v"] {
        let err = transfer(body).unwrap_err();
        assert!(err.message.contains("ownership"), "{body}: {err}");
    }
    for result in ["lend m", "sample m", "&{ link = lend m; }"] {
        let body = format!("x = {{ m = h; {result} }}; h");
        let err = transfer(&body).unwrap_err();
        assert!(err.message.contains("escapes"), "{body}: {err}");
    }
}

const CHOOSE: &str = include_str!("../../book/src/examples/view-chooser.sigmal");
const PAIRS: &str = include_str!("../../book/src/examples/pack-handles.sigmal");
const FORWARD: &str = include_str!("../../book/src/examples/forward-pair.sigmal");

fn pair(choose: &str, body: &str) -> Result<sigmal::Checked, Diagnostic> {
    let mut c = compiler(ACCESS);
    c.add_unit("choose", choose.as_bytes()).unwrap();
    c.add_unit("pairs", PAIRS.as_bytes()).unwrap();
    c.check(
        FORWARD
            .replace(
                "p = pack a b;",
                &format!("flag = .std.core.Bool.True; _ = {{ {body} }}; p = pack a b;"),
            )
            .as_bytes(),
    )
}

#[test]
fn the_caller_protects_every_possible_source_of_an_exclusive_result() {
    let choose = CHOOSE.replace("Access.Shared", "Access.Exclusive");
    for body in [
        "v = .choose a b flag; .access.sample v 0",
        "pick = .choose a b; v = pick flag; .handles.tag v",
        "v = ^ 0 { Zero => .access.lend a; S(_) => .access.lend b; }; .access.sample v 0",
    ] {
        pair(&choose, body).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
    for body in [
        "v = .choose a b flag; .handles.tag a",
        "v = .choose a b flag; .handles.tag b",
        "pick = .choose a b; v = pick flag; pick flag",
        "v = ^ 0 { Zero => .access.lend a; S(_) => .access.lend b; }; .handles.tag b",
        ".choose a a flag",
        "v = .access.lend a; .choose v v flag",
        ".choose (.access.lend a) a flag",
        ".choose (.access.lend a) (.access.lend a) flag",
        "v = .access.lend a; .choose v { v } flag",
        "v = .access.lend a; g = .choose v; g v flag",
        ".choose { v = .access.lend a; v } a flag",
        "p = ^ 0 { Zero => &{ x = .access.lend a; y = .access.lend b; }; S(_) => &{ x = .access.lend b; y = .access.lend a; }; }; .handles.tag p.x",
        "p = &{ x = .access.lend a; }; .choose p.x p.x flag",
    ] {
        let err = pair(&choose, body).unwrap_err();
        assert!(err.message.contains("exclusive"), "{body}: {err}");
    }
}

#[test]
fn exclusive_access_can_be_downgraded_but_shared_access_cannot_be_upgraded() {
    let shared = ACCESS.replace("access = Access.Exclusive", "access = Access.Shared");
    let c = compiler(&shared);
    c.check(
        CLIENT
            .replace(
                "read = sample view;",
                r"read = \ (_ : .machine.U32) -> .machine.U32 = tag view;",
            )
            .as_bytes(),
    )
    .unwrap();
    let err = c.check(CLIENT.as_bytes()).unwrap_err();
    assert!(err.message.contains("exclusive"), "{err}");
    let invalid = ACCESS.replace("Use.Borrow Access.Exclusive", "Use.Borrow Access.Shared");
    let err = compiler(&invalid).check(b".access").unwrap_err();
    assert!(err.message.contains("exceeds"), "{err}");
    for body in [
        "v = .access.lend a; s = .choose v b flag; .access.sample v 0",
        "s = .choose a b flag; .access.lend s",
        "s = .choose a b flag; .access.sample a 0",
        "p = &{ x = .access.lend a; y = .choose x b flag; }; .handles.tag p.y",
        "p = &{ x = .choose a b flag; y = .access.lend a; }; .handles.tag p.x",
    ] {
        let err = pair(CHOOSE, body).unwrap_err();
        assert!(
            err.message.contains("shared") || err.message.contains("exclusive"),
            "{body}: {err}"
        );
    }
    pair(
        CHOOSE,
        "v = .access.lend a; r = { s = .choose v b flag; .handles.tag v }; .access.sample v r",
    )
    .unwrap();
}

#[test]
fn overlapping_arguments_conflict_in_either_order() {
    for uses in [
        "write (List.Cons Use read flag)",
        "read (List.Cons Use write flag)",
    ] {
        let choose = CHOOSE
            .replace(
                "flag =",
                "write = Use.Borrow Access.Exclusive Extent.Whole; flag =",
            )
            .replace("read (List.Cons Use read flag)", uses);
        pair(&choose, ".choose a b flag").unwrap();
        for body in [
            ".choose a a flag",
            "v = .access.lend a; .choose v v flag",
            "v = .access.lend a; .choose { v } v flag",
        ] {
            let err = pair(&choose, body).unwrap_err();
            assert!(
                err.message.contains("exclusive") || err.message.contains("shared"),
                "{body}: {err}"
            );
        }
    }
}

#[test]
fn a_wrapper_alias_keeps_the_same_exclusive_holder() {
    for body in [
        "^ (pack a b) { Wrap(r) => .access.lend r.left; }",
        "Wrap(r) = pack a b; .access.lend r.left",
    ] {
        let err = pair(CHOOSE, body).unwrap_err();
        assert!(
            err.message.contains("escapes its local owner"),
            "{body}: {err}"
        );
    }
    let start = "p = Pair.Wrap (&{ left = .access.lend a; right = .access.lend b; }); Wrap(r) = p;";
    for body in [
        "v = .access.lend r.left; .handles.tag p.right",
        "read = .access.sample p.left; read (.handles.tag r.right)",
        "n = { v = .access.lend p.left; .handles.tag v }; .access.sample r.left n",
    ] {
        pair(CHOOSE, &format!("{start} {body}")).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
    for body in [
        "v = .access.lend r.left; .handles.tag p.left",
        "v = .access.lend p.left; .handles.tag r.left",
        "read = .access.sample r.left; read (.handles.tag p.left)",
        ".access.sample p.left (.handles.tag r.left)",
    ] {
        let err = pair(CHOOSE, &format!("{start} {body}")).unwrap_err();
        assert!(err.message.contains("exclusive"), "{body}: {err}");
    }
}
