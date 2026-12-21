// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Checked, Compiler, Diagnostic, Export, Scalar::U8};

const WINDOWS: &str = include_str!("../../book/src/examples/borrow-bytes.sigmal");
const READ: &str = include_str!("../../book/src/examples/read-borrowed-byte.sigmal");

fn compiler(windows: &str) -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("windows", windows.as_bytes()).unwrap();
    c
}

fn reader(body: &str) -> String {
    let (head, _) = READ.split_once("    header =").unwrap();
    let (_, tail) = READ.split_once("\n};\nuses =").unwrap();
    format!("{head}{body}\n}};\nuses ={tail}")
}

fn check(body: &str) -> Result<Checked, Diagnostic> {
    compiler(WINDOWS).check(reader(body).as_bytes())
}

#[test]
fn lookup_reads_the_byte_at_its_original_index() {
    let mut c = compiler(WINDOWS);
    c.add_unit("read", READ.as_bytes()).unwrap();
    let entry = br#".machine.widen (.read (.std.core.bytes.toVec b"ab*defgh"))"#;
    let ir = c.check(entry).unwrap().llvm_ir("answer", 0).unwrap();
    assert!(ir.contains("ret i32 42"), "{ir}");
    for (old, new, reason) in [
        ("lend xs 0 2", "lend xs 0 3", "conflicts"),
        ("lend xs 2 6", "lend xs 2 7", "exceeds"),
        ("lend xs 2 6", "lend xs 3 5", "outside"),
        ("lookup U8 8 body", "lookup U8 8 header", "outside"),
        ("lend xs 2 6", "lend xs 2 0", "outside"),
        ("lend xs 0 2", "lend xs 9 0", "exceeds"),
    ] {
        let error = compiler(WINDOWS)
            .check(READ.replace(old, new).as_bytes())
            .unwrap_err();
        assert!(error.message.contains(reason), "{new}: {error}");
    }
}

#[test]
fn bounds_use_checked_naturals_and_half_open_intervals() {
    let c = compiler(WINDOWS);
    for (old, new) in [
        ("lend xs 0 2", "lend xs 8 0"),
        ("lend xs 0 2", "lend xs 5 0"),
        ("lend xs 2 6", "lend xs 2 1"),
        (
            "body = lend xs 2 6",
            "start = 0b10; body = lend xs start 6.0",
        ),
    ] {
        c.check(READ.replace(old, new).as_bytes())
            .unwrap_or_else(|e| panic!("{new}: {e}"));
    }
    for body in [
        "_ (Nat) = 2; _ (Fin 8) = Fin.First 7; v = lend xs 0 _; lookup U8 8 v _",
        "lookup U8 8 xs (Fin.First 7)",
        "lookup _ _ xs (Fin.First 7)",
        "_ (Nat) = 2; a = lend xs _ _; b = lend xs 4 1; 0",
        "lookup U8 8 (lend xs 0 2) (Fin.First 7)",
        "a = lend xs 0 8; _ = a; b = lend xs 0 8; 0",
        "a = lend xs 2 4; b = lend xs 0 2; c = lend xs 6 2; 0",
        "a = lend xs 0 8; b = a; _ = b; c = lend xs 3 1; 0",
        "{ a = lend xs 0 8; 0 }",
        "v = ^ 0 { Zero => lend xs 0 2; S(_) => lend xs 0 2; }; lookup U8 8 v (Fin.First 7)",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, reason) in [
        (
            "v = ^ 0 { Zero => lend xs 0 2; S(_) => lend xs 2 2; }; lookup U8 8 v (Fin.First 7)",
            "incompatible",
        ),
        (
            "v = lend xs 0 2; lookup U8 8 v { _ = v; Fin.First 7 }",
            "conflicts",
        ),
        (
            r"v = lend xs 0 2; f = \ (n : Nat) -> U8 = lookup U8 8 v (Fin.First 7); _ = v; 0",
            "live shared",
        ),
        (
            "_ (Nat) = 2; v = lend xs 0 2; { _ (Nat) = 1; b = lend xs _ 2; 0 }",
            "conflicts",
        ),
        (
            "_ (Fin 8) = Fin.First 7; v = lend xs 1 2; lookup U8 8 v _",
            "outside",
        ),
        (
            "_ (Nat) = 2; a = lend xs _ _; b = lend xs 3 1; 0",
            "conflicts",
        ),
        ("v = lend xs 4 1; lookup U8 8 xs (Fin.First 7)", "conflicts"),
        (
            "lookup U8 8 xs { v = lend xs 0 2; Fin.First 7 }",
            "live shared",
        ),
        (
            r"mk = \ (_ : Nat) -> Packet = lend xs 0 2; a = mk 0; b = mk 0; 0",
            "lambda result",
        ),
        (
            "v = lend xs 0 4; ^ 0 { Zero => { b = lend xs 1 2; 0 }; S(_) => 0; }",
            "conflicts",
        ),
        ("a = lend xs 2 4; b = lend xs 1 2; 0", "conflicts"),
        ("a = lend xs 2 4; b = lend xs 5 2; 0", "conflicts"),
        ("a = lend xs 2 4; b = lend xs 3 1; 0", "conflicts"),
        ("a = lend xs 0 8; b = a; c = lend xs 3 1; 0", "conflicts"),
        ("a = lend xs 0 8; b = a; _ = a; 0", "moved"),
        ("f = lend xs; _ = f 0 8; 0", "all arguments"),
        ("a = lend xs 0xffffffffffffffff 2; 0", "exceeds"),
        (
            "a = lend xs 8 340282366920938463463374607431768211456; 0",
            "exceeds",
        ),
        ("v = lend xs 0 1; a = lend v 0 2; 0", "within"),
        ("v = lend xs 1 7; ^ v { Cons(_, x, _) => x; }", "matching"),
    ] {
        let e = check(body).unwrap_err();
        assert!(e.message.contains(reason), "{body}: {e}");
    }
}

#[test]
fn a_contract_cannot_invent_bounds_or_increase_access() {
    for (old, new, reason) in [
        ("Bytes 1 2", "Bytes 0 2", "copied Nat"),
        ("Bytes 1 2", "Bytes 1 3", "copied Nat"),
        (
            "Use.Borrow Access.Exclusive",
            "Use.Borrow Access.Shared",
            "exceeds",
        ),
        ("Vec (.machine.U8)", "Vec (.machine.U32)", "Vec U8"),
        (
            "narrowed = Option.None Extent",
            "narrowed = Option.Some Extent Extent.Whole",
            "cannot retain the whole",
        ),
        (
            "-> Packet = xs;",
            "-> Packet = { _ = ^ xs { Cons(_, b, _) => b; }; xs };",
            "matching",
        ),
    ] {
        let bad = WINDOWS.replace(old, new);
        let err = Compiler::new().check(bad.as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn a_wrapper_must_forward_both_copied_parameters() {
    let wrapper = WINDOWS.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet = .windows.lend xs i n;",
    );
    compiler(WINDOWS).check(wrapper.as_bytes()).unwrap();
    let weaker = wrapper.replace("access = Access.Exclusive", "access = Access.Shared");
    compiler(WINDOWS).check(weaker.as_bytes()).unwrap();
    for arg in ["n i", "i i", "i 0", "0 n"] {
        let bad = wrapper.replace("xs i n;", &format!("xs {arg};"));
        let err = compiler(WINDOWS).check(bad.as_bytes()).unwrap_err();
        assert!(err.message.contains("same byte range"), "{arg}: {err}");
    }
    for bad in [
        wrapper.replace("Access.Exclusive", "Access.Shared"),
        wrapper.replace(
            ".windows.lend xs i n;",
            "{ v = .windows.lend xs i n; .windows.lend xs i n };",
        ),
    ] {
        compiler(WINDOWS).check(bad.as_bytes()).unwrap_err();
    }
}

#[test]
fn even_an_empty_loan_prevents_moving_the_vector() {
    let owner = WINDOWS.split_once("lend =").unwrap().0;
    for (body, valid) in [
        ("v = .windows.lend xs 8 0; xs", false),
        ("v = .windows.lend xs 8 0; _ = v; xs", true),
        ("v = .windows.lend xs 2 3; v", false),
        (
            "p = &{ bytes = xs; }; v = .windows.lend p.bytes 0 2; p.bytes",
            false,
        ),
        (
            "p = &{ bytes = xs; }; v = .windows.lend p.bytes 0 2; _ = v; p.bytes",
            true,
        ),
        ("v = .windows.lend xs 0 2; keep = &{ loan = v; }; xs", false),
        (
            "v = .windows.lend xs 0 2; b = { w = .windows.lend xs 2 6; w }; _ = b; _ = v; xs",
            true,
        ),
    ] {
        let src = format!(
            r"{owner}
            f = \ (xs : Packet) -> Packet = {{ {body} }};
            _ (Contract 0 (Packet -> Packet) f) = .std.ownership.transfer Packet f; f"
        );
        let result = compiler(WINDOWS).check(src.as_bytes());
        assert_eq!(result.is_ok(), valid, "{body}: {:?}", result.err());
    }
}

#[test]
fn shared_ranges_and_whole_views_keep_their_access_modes() {
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let mut c = compiler(WINDOWS);
    c.add_unit("shared", shared.as_bytes()).unwrap();
    let shared_header = READ.replace("header = lend", "header = .shared.lend");
    c.check(shared_header.as_bytes()).unwrap();
    let discarded = reader("s = .shared.lend xs 2 1; _ = s; body = lend xs 2 6; 0");
    let err = c.check(discarded.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
    let scoped = reader("_ = { s = .shared.lend xs 2 1; 0 }; body = lend xs 2 6; 0");
    c.check(scoped.as_bytes()).unwrap();
    let overlap = shared_header.replace("xs 0 2", "xs 0 3");
    let err = c.check(overlap.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
    c.check(
        overlap
            .replace("body = lend", "body = .shared.lend")
            .as_bytes(),
    )
    .unwrap();
    let read_only = READ.replace("Access.Exclusive", "Access.Shared");
    c.check(read_only.as_bytes()).unwrap_err();
    c.check(read_only.replace(".windows;", ".shared;").as_bytes())
        .unwrap();
}

#[test]
fn a_type_default_cannot_make_a_vector_of_handles_copyable() {
    let src = reader("_ = lookup _ _ xs (Fin.First 0); 0")
        .replace(
            "&{ Packet; lend; } = .windows;",
            "H = &@{} { value : Nat; }; Packet = .std.core.Vec H 1;",
        )
        .replace("read =", "_ ($ { 0 }) = U8; read =");
    let err = Compiler::new().check(src.as_bytes()).unwrap_err();
    assert!(err.message.contains("vector of scalars"), "{err}");
}

#[test]
fn a_range_cannot_supply_a_whole_vector_even_with_the_same_type() {
    let sample =
        reader("^ xs { Cons(_, b, _) => b; }").replace("Access.Exclusive", "Access.Shared");
    let mut c = compiler(WINDOWS);
    c.add_unit("first", sample.as_bytes()).unwrap();
    c.check(reader(".first xs").as_bytes()).unwrap();
    let err = c
        .check(reader("header = lend xs 0 2; body = lend xs 2 6; .first body").as_bytes())
        .unwrap_err();
    assert!(
        err.message.contains("expected a live shared borrow"),
        "{err}"
    );
}

#[test]
fn arguments_in_the_same_call_hold_their_loans_until_return() {
    let before = WINDOWS.split_once("lend =").unwrap().0;
    let (_, done) = WINDOWS.split_once("done : Outcome").unwrap();
    let (end, _) = done.split_once("_ (Contract").unwrap();
    let provider = format!(
        r"{before}
        f = \ (_ : Packet) (_ : Nat) (_ : Nat) (_ : Packet) (_ : Nat) (_ : Nat) -> Nat = 0;
        T = Packet -> Nat -> Nat -> Packet -> Nat -> Nat -> Nat;
        a = Use.Borrow Access.Exclusive (Extent.Bytes 1 2);
        b = Use.Borrow Access.Exclusive (Extent.Bytes 4 5);
        pair = \ (mode : Use) (tail : List Use) -> List Use =
            List.Cons Use mode (List.Cons Use Use.Copy (List.Cons Use Use.Copy tail));
        done : Outcome{end}
        _ (Contract 0 T f) = Contract.Publish 0 T f (pair a (pair b (List.Nil Use))) done done Entries.NoCallbacks;
        f"
    );
    for (args, expected) in [
        ("xs 0 4 xs 4 4", true),
        ("xs 0 4 xs 2 4", false),
        ("xs 0 8 xs 4 0", true),
        ("xs 4 0 xs 0 8", true),
        ("xs 0 0 xs 9 0", false),
    ] {
        let mut c = compiler(WINDOWS);
        c.add_unit("two", provider.as_bytes()).unwrap();
        let source = reader(&format!("_ = .two {args}; v = lend xs 0 8; 0"));
        let result = c.check(source.as_bytes());
        assert_eq!(result.is_ok(), expected, "{args}: {:?}", result.err());
    }
}

const KEEP: &str = include_str!("../../book/src/examples/keep-bytes.sigmal");
const MARKER: &str = include_str!("../../book/src/examples/read-marker.sigmal");

fn with_keep(source: &str) -> Compiler {
    let mut c = compiler(WINDOWS);
    c.add_unit("keep", source.as_bytes()).unwrap();
    c
}

#[test]
fn only_the_returned_byte_stays_borrowed() {
    let mut c = with_keep(KEEP);
    c.add_unit("read", MARKER.as_bytes()).unwrap();
    let entry = include_bytes!("../../book/src/examples/packet-byte.sigmal");
    let ir = Export::new("payload", 1)
        .with_scalars(&[U8], U8)
        .unwrap()
        .llvm_ir(&c.check(entry).unwrap())
        .unwrap();
    assert!(ir.contains("ret i8 %arg0"), "{ir}");
    for (old, new, reason) in [
        ("lend xs 0 2", "lend xs 0 3", "conflicts"),
        ("lend xs 3 5", "lend xs 2 6", "conflicts"),
        ("xs 0 4 2 1", "xs 0 4 1 1", "conflicts"),
        ("xs 0 4 2 1", "xs 0 4 2 0", "outside"),
        ("xs 0 4 2 1", "xs 0 4 2 3", "did not borrow"),
        ("xs 0 4 2 1", "xs 3 1 2 1", "did not borrow"),
    ] {
        let err = c.check(MARKER.replace(old, new).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn narrow_after_the_last_argument_and_check_empty_endpoints() {
    let c = with_keep(KEEP);
    for body in [
        "v = .keep xs 2 4 2 0; t = lend xs 0 8; 0",
        "v = .keep xs 2 4 6 0; t = lend xs 0 8; 0",
        "v = .keep xs 8 0 8 0; t = lend xs 0 8; 0",
        "v = .keep xs 2 4 2 4; t = lend xs 0 2; 0",
        "_ (Nat) = 2; v = .keep xs 0 4 _ _; t = lend xs 4 4; 0",
        "v = .keep xs 0 4 0 { t = lend xs 4 4; 1 }; 0",
    ] {
        c.check(reader(body).as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, reason) in [
        ("v = .keep xs 2 4 1 0; 0", "did not borrow"),
        ("v = .keep xs 2 4 7 0; 0", "did not borrow"),
        ("v = .keep xs 3 0 3 1; 0", "did not borrow"),
        ("v = .keep xs 0 9 2 1; 0", "exceeds"),
        (
            "v = .keep xs 0 4 0 340282366920938463463374607431768211456; 0",
            "exceeds",
        ),
        ("v = .keep xs 0 4 0 { t = lend xs 3 1; 1 }; 0", "conflicts"),
        ("t = lend xs 3 1; v = .keep xs 0 4 0 1; 0", "conflicts"),
        ("f = .keep xs 0 4; v = f 2 1; 0", "all arguments"),
        (
            "v = .keep xs 0 4 0 1; ^ v { Cons(_, b, _) => b; }",
            "matching",
        ),
    ] {
        let err = c.check(reader(body).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn narrowing_a_whole_borrow_checks_the_original_access() {
    let whole = KEEP.replace("(Extent.Bytes 1 2)", "Extent.Whole");
    let c = with_keep(&whole);
    c.check(MARKER.as_bytes()).unwrap();
    for (body, reason) in [
        ("t = lend xs 6 1; v = .keep xs 0 4 2 1; 0", "conflicts"),
        (
            "v = .keep xs 0 4 2 1; lookup U8 8 v (Fin.First 7)",
            "outside",
        ),
        ("lookup U8 8 (.keep xs 0 8 2 1) (Fin.First 7)", "outside"),
        (
            "v = .keep xs 0 4 2 1; r = &{ held = v; }; lookup U8 8 r.held (Fin.First 7)",
            "outside",
        ),
        ("v = .keep xs 0 4 2 1; t = lend v 0 2; 0", "within"),
        ("v = .keep xs 0 4 8 1; 0", "exceeds"),
        ("f = .keep xs; _ = f 0 8 2 1; 0", "all arguments"),
    ] {
        let err = c.check(reader(body).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
    let shifted = whole
        .replace("Access.Exclusive", "Access.Shared")
        .replace(
            "-> Packet = xs;",
            "-> .std.core.Vec (.machine.U8) 7 = ^ xs { Cons(_, _, r) => r; };",
        )
        .replace("Nat -> Packet;", "Nat -> .std.core.Vec (.machine.U8) 7;");
    let err = compiler(WINDOWS).check(shifted.as_bytes()).unwrap_err();
    assert!(err.message.contains("view of the whole argument"), "{err}");
    let all = whole.replace("(Extent.Bytes 3 4)", "Extent.Whole");
    let err = with_keep(&all).check(MARKER.as_bytes()).unwrap_err();
    assert!(err.message.contains("shared view"), "{err}");
}

#[test]
fn a_narrower_result_cannot_strengthen_or_invent_a_loan() {
    for (before, after, reason) in [
        ("Bytes 3 4", "Bytes 0 4", "copied Nat"),
        ("Bytes 3 4", "Bytes 3 5", "copied Nat"),
        ("from = 0", "from = 77", "exceeds"),
        ("Until.Release", "Until.Completion", "Release"),
        (
            "-> Packet = xs;",
            "-> Packet = .windows.lend xs 0 1;",
            "same byte range",
        ),
    ] {
        let provider = KEEP.replace(before, after);
        let err = compiler(WINDOWS).check(provider.as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{after}: {err}");
    }
    let wrong_type = KEEP
        .replace("(_ : Nat) -> Packet", "(_ : .machine.U32) -> Packet")
        .replace("Nat -> Packet;", ".machine.U32 -> Packet;");
    let err = compiler(WINDOWS).check(wrong_type.as_bytes()).unwrap_err();
    assert!(err.message.contains("copied Nat"), "{err}");
    let stronger = KEEP
        .replace("Access.Exclusive", "Access.Shared")
        .replace("access = Access.Shared", "access = Access.Exclusive");
    let err = compiler(WINDOWS).check(stronger.as_bytes()).unwrap_err();
    assert!(err.message.contains("exceeds"), "{err}");
    let exclusive = KEEP.replace("access = Access.Shared", "access = Access.Exclusive");
    let c = with_keep(&exclusive);
    c.check(reader("a = .keep xs 0 8 1 2; b = lend xs 3 5; _ = a; t = lend xs 0 3; 0").as_bytes())
        .unwrap();
    let err = c
        .check(reader("a = .keep xs 0 8 1 2; b = lend xs 2 1; 0").as_bytes())
        .unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
}

#[test]
fn a_wrapper_cannot_assume_which_bytes_a_caller_will_lend() {
    let wrapper = KEEP.replace(
        "(_ : Nat) (_ : Nat) (_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) (_ : Nat) (_ : Nat) -> Packet = .windows.lend xs i n;",
    );
    compiler(WINDOWS).check(wrapper.as_bytes()).unwrap();
    let guessed = wrapper.replace(".windows.lend xs i n", ".keep xs i n 2 1");
    let err = with_keep(KEEP).check(guessed.as_bytes()).unwrap_err();
    assert!(err.message.contains("symbolic byte range"), "{err}");
}

#[test]
fn matching_functions_must_agree_on_the_retained_positions() {
    let source = reader(
        r"pick = ^ 0 { Zero => .keep; S(_) => .other; }; a = pick xs 0 4 2 1; t = lend xs 0 2; 0",
    );
    for (narrowed, valid) in [
        ("(Extent.Bytes 3 4)", true),
        ("(Extent.Bytes 1 4)", false),
        ("(Extent.Bytes 3 3)", false),
        ("(Extent.Bytes 1 2)", false),
    ] {
        let mut c = with_keep(KEEP);
        let other = KEEP.replace("(Extent.Bytes 3 4)", narrowed);
        c.add_unit("other", other.as_bytes()).unwrap();
        let result = c.check(source.as_bytes());
        assert_eq!(result.is_ok(), valid, "{narrowed}: {:?}", result.err());
        if let Err(err) = result {
            assert!(err.message.contains("incompatible"), "{err}");
        }
    }
}

#[test]
fn neither_result_arm_can_hide_a_narrowed_loan() {
    let whole = KEEP
        .replace("(Extent.Bytes 1 2)", "Extent.Whole")
        .replace("Access.Exclusive", "Access.Shared");
    for (constructor, types, exits) in [
        ("Ok", "Packet Nat", "held done"),
        ("Err", "Nat Packet", "done held"),
    ] {
        let body =
            format!("-> .std.core.Result {types} = .std.core.Result.{constructor} {types} xs;");
        let src = whole
            .replace("-> Packet = xs;", &body)
            .replace(
                "Nat -> Packet;",
                &format!("Nat -> .std.core.Result {types};"),
            )
            .replace("held done", exits);
        let all = src.replace("(Extent.Bytes 3 4)", "Extent.Whole");
        compiler(WINDOWS).check(all.as_bytes()).unwrap();
        let missing = src.replace("from = 0", "from = 77");
        let err = compiler(WINDOWS).check(missing.as_bytes()).unwrap_err();
        assert!(err.message.contains("exceeds"), "{err}");
        let err = compiler(WINDOWS).check(src.as_bytes()).unwrap_err();
        assert!(
            err.message.contains("return one byte view directly"),
            "{constructor}: {err}"
        );
    }
}

#[test]
fn replay_uses_the_current_retained_extent_for_the_same_pure_function() {
    let saved = compiler(WINDOWS)
        .check(KEEP.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    let wider = KEEP.replace(
        "Option.Some Extent (Extent.Bytes 3 4)",
        "Option.None Extent",
    );
    for (source, valid) in [(KEEP, true), (wider.as_str(), false)] {
        let mut c = with_keep(source);
        c.add_interface("keep", saved.as_slice()).unwrap();
        c.check(b".keep").unwrap();
        let result = c.check(MARKER.as_bytes());
        if valid {
            result.unwrap();
        } else {
            let err = result.unwrap_err();
            assert!(err.message.contains("conflicts"), "{err}");
        }
    }
}
