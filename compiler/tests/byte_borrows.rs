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
        "v = ^ 0 { Zero => lend xs 0 2; S _ => lend xs 0 2; }; lookup U8 8 v (Fin.First 7)",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, reason) in [
        (
            "v = ^ 0 { Zero => lend xs 0 2; S _ => lend xs 2 2; }; lookup U8 8 v (Fin.First 7)",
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
            "v = lend xs 0 4; ^ 0 { Zero => { b = lend xs 1 2; 0 }; S _ => 0; }",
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
        ("v = lend xs 1 7; ^ v { Cons _ x _ => x; }", "matching"),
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
            "-> Packet = { _ = ^ xs { Cons _ b _ => b; }; xs };",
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
fn an_inline_symbolic_view_forwards_only_its_formal_range() {
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let wrapper = shared.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet = .windows.lend (.windows.lend xs i n) i n;",
    );
    compiler(&shared).check(wrapper.as_bytes()).unwrap();

    for args in ["n i", "i i", "i 0", "0 n", "0 1"] {
        let changed = wrapper.replace(
            "(.windows.lend xs i n) i n;",
            &format!("(.windows.lend xs i n) {args};"),
        );
        let error = compiler(&shared).check(changed.as_bytes()).unwrap_err();
        assert!(error.message.contains("same byte range"), "{args}: {error}");
    }

    let exclusive = WINDOWS.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet = .windows.lend (.windows.lend xs i n) i n;",
    );
    compiler(WINDOWS).check(exclusive.as_bytes()).unwrap();
    let local = WINDOWS.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet = {
            v = .windows.lend xs i n; .windows.lend { v } i n
        };",
    );
    compiler(WINDOWS).check(local.as_bytes()).unwrap();
    let changed = exclusive.replace("(.windows.lend xs i n) i n;", "(.windows.lend xs i n) n i;");
    let error = compiler(WINDOWS).check(changed.as_bytes()).err().unwrap();
    assert!(error.message.contains("same byte range"), "{error}");

    let live_child = WINDOWS.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet = {
            r = .windows.lend (.windows.lend xs i n) i n; xs
        };",
    );
    let error = compiler(&shared).check(live_child.as_bytes()).unwrap_err();
    assert!(error.message.contains("conflicts"), "{error}");

    let shared_parent = WINDOWS.replace(
        "(_ : Nat) (_ : Nat) -> Packet = xs;",
        "(i : Nat) (n : Nat) -> Packet =
            .exclusive.lend (.windows.lend xs i n) i n;",
    );
    let mut c = compiler(&shared);
    c.add_unit("exclusive", WINDOWS.as_bytes()).unwrap();
    let error = c.check(shared_parent.as_bytes()).err().unwrap();
    assert!(error.message.contains("cannot lend exclusively"), "{error}");
}

#[test]
fn an_inline_exclusive_byte_view_transfers_its_range() {
    let read = "lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    check(&format!("w = lend (lend xs 0 4) 2 1; {read}")).unwrap();
    check(&format!(
        "w = lend (lend xs 0 4) 2 1; x = lend xs 3 1; _ = x; {read}"
    ))
    .unwrap();
    check(&format!(
        "v = lend xs 0 4; w = lend (lend v 0 4) 2 1; {read}"
    ))
    .unwrap();
    check(&format!("w = lend {{ v = lend xs 0 4; v }} 2 1; {read}")).unwrap();
    check(&format!(
        "r = &{{ view = lend xs 0 4; }}; w = lend ({{ r }}).view 2 1; {read}"
    ))
    .unwrap();
    check(&format!(
        "w = lend (^ 0 {{ Zero => lend xs 0 4; S _ => lend xs 0 4; }}) 2 1; {read}"
    ))
    .unwrap();

    let error = check("w = lend (lend xs 0 4) 2 1; x = lend xs 2 1; 0").unwrap_err();
    assert!(error.message.contains("conflicts"), "{error}");
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let mut c = compiler(WINDOWS);
    c.add_unit("shared", shared.as_bytes()).unwrap();
    let error = c
        .check(reader("w = lend (.shared.lend xs 0 4) 2 1; 0").as_bytes())
        .err()
        .expect("an inline shared view cannot lend exclusively");
    assert!(error.message.contains("cannot lend exclusively"), "{error}");
    let error = check("v = lend xs 0 4; w = lend { v } 2 1; _ = v; 0")
        .err()
        .expect("an inline exclusive transfer must move its source holder");
    assert!(error.message.contains("moved"), "{error}");
    let error = check(
        "r = &{ view = lend xs 0 4; };
        w = lend ({ r }).view 2 1; _ = r; 0",
    )
    .err()
    .expect("a projected temporary must not copy its exclusive field");
    assert!(error.message.contains("moved"), "{error}");
    let error = check(
        "v = lend xs 0 4; c = lend v 2 1;
        w = lend { v } 2 1; _ = c; 0",
    )
    .err()
    .expect("a view with a live child cannot transfer again");
    assert!(error.message.contains("parent"), "{error}");
    let error = check("w = lend { xs } 0 4; 0")
        .err()
        .expect("an unnamed whole-vector grant needs an owner or holder");
    assert!(error.message.contains("named vector"), "{error}");
    let error = check(
        "v = lend xs 0 4; w = lend (^ 0 {
        Zero => v; S _ => v;
    }) 2 1; _ = v; 0",
    )
    .err()
    .expect("each match arm must move its source holder");
    assert!(error.message.contains("moved"), "{error}");
    let error = check("v = lend xs 0 4; w = lend (lend v 0 4) 2 1; _ = v; 0").unwrap_err();
    assert!(error.message.contains("parent"), "{error}");
    let error = check("w = lend ({ v = lend xs 0 4; lend v 0 4 }) 2 1; 0")
        .err()
        .expect("a child cannot outlive a local parent");
    assert!(error.message.contains("parent"), "{error}");
    let error = check(
        "w = lend (lend xs 0 4) {
        x = lend xs 2 1; _ = x; 2
    } 1; 0",
    )
    .err()
    .expect("a later selector cannot borrow the child's byte");
    assert!(error.message.contains("conflicts"), "{error}");
    let error = check(
        "w = lend (^ 0 {
        Zero => lend xs 0 4;
        S _ => lend xs 4 4;
    }) 2 1; 0",
    )
    .unwrap_err();
    assert!(error.message.contains("incompatible"), "{error}");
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
    let copied = "r = &{ a = .shared.lend xs 0 2; };
        _ = ^ 0 { Zero => { _ = r; 0 }; S _ => 0; };";
    c.check(reader(&format!("{copied} lookup U8 8 r.a (Fin.First 7)")).as_bytes())
        .unwrap();
    let err = c
        .check(reader(&format!("{copied} t = lend xs 0 1; 0")).as_bytes())
        .unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");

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
    let sample = reader("^ xs { Cons _ b _ => b; }").replace("Access.Exclusive", "Access.Shared");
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
        ("v = .keep xs 0 4 0 1; ^ v { Cons _ b _ => b; }", "matching"),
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
            "-> .std.core.Vec (.machine.U8) 7 = ^ xs { Cons _ _ r => r; };",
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
        r"pick = ^ 0 { Zero => .keep; S _ => .other; }; a = pick xs 0 4 2 1; t = lend xs 0 2; 0",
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

const INSPECT: &str = include_str!("../../book/src/examples/inspect-bytes.sigmal");
const INSPECTED: &str = include_str!("../../book/src/examples/read-inspected-byte.sigmal");

fn with_inspect(provider: &str) -> Compiler {
    let mut c = compiler(WINDOWS);
    c.add_unit("inspect", provider.as_bytes()).unwrap();
    c
}

#[test]
fn a_saved_result_holds_both_ranges_until_the_match_selects_one() {
    for (flag, answer) in [("True", 42), ("False", 97)] {
        let mut c = with_inspect(INSPECT);
        c.add_unit("read", INSPECTED.replace("True", flag).as_bytes())
            .unwrap();
        let entry = br#".machine.widen (.read (.std.core.bytes.toVec b"ab*defgh"))"#;
        let ir = c.check(entry).unwrap().llvm_ir("answer", 0).unwrap();
        assert!(ir.contains(&format!("ret i32 {answer}")), "{ir}");
    }
    let c = with_inspect(INSPECT);
    for (old, new, reason) in [
        ("gap = lend xs 1 1", "gap = lend xs 0 1", "conflicts"),
        ("gap = lend xs 1 1", "gap = lend xs 2 1", "conflicts"),
        ("gap =", "_ = result; gap =", "moved"),
        ("header = lend xs 0 1", "header = lend xs 2 1", "conflicts"),
        ("marker = lend xs 2 1", "marker = lend xs 0 1", "conflicts"),
        (
            "marker (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))",
            "marker (Fin.First 7)",
            "outside",
        ),
        (
            "header (Fin.First 7)",
            "header (Fin.Next 7 (Fin.First 6))",
            "outside",
        ),
        ("xs 0 4 2 1", "xs 0 4 4 1", "did not borrow"),
        ("xs 0 4 2 1", "xs 1 4 0 1", "did not borrow"),
    ] {
        let err = c.check(INSPECTED.replace(old, new).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn failure_has_its_own_checked_extent_even_on_a_successful_call() {
    let other = INSPECT.replace("(held 1)", "(held 2)");
    let err = with_inspect(&other)
        .check(INSPECTED.as_bytes())
        .unwrap_err();
    assert!(err.message.contains("did not borrow"), "{err}");
    let mut c = with_inspect(INSPECT);
    c.add_unit("other", other.as_bytes()).unwrap();
    let choice = INSPECTED.replace(
        "result = .inspect",
        "f = ^ 0 { Zero => .inspect; S _ => .other; }; result = f",
    );
    let err = c.check(choice.as_bytes()).unwrap_err();
    assert!(err.message.contains("incompatible"), "{err}");
}

#[test]
fn an_optional_byte_view_releases_the_full_input_on_none() {
    let provider = INSPECT
        .replace("Result Packet Packet", "Option Packet")
        .replace("Result.Ok Packet Packet xs", "Option.Some Packet xs")
        .replace("Result.Err Packet Packet xs", "Option.None Packet")
        .replace(
            "(held 3) (held 1)",
            "(held 3) (&{ retains = List.Nil Loan; keeps = List.Nil Nat; })",
        );
    let c = with_inspect(&provider);
    let body = "r = .inspect xs 0 4 2 1 (.std.core.Bool.False); a = lend xs 0 2;
        _ = ^ r { Some v => { t = lend xs 3 5; 0 }; None => { t = lend xs 2 6; 1 }; };
        v = lend xs 2 1; 0";
    c.check(reader(body).as_bytes()).unwrap();
    for bad in [body.replace("0 2;", "0 3;"), body.replace("3 5;", "2 6;")] {
        let err = c.check(reader(&bad).as_bytes()).unwrap_err();
        assert!(err.message.contains("conflicts"), "{err}");
    }
}

#[test]
fn a_saved_loan_survives_a_record_or_capture_and_ends_on_consumption() {
    let c = with_inspect(INSPECT);
    let call = "r = .inspect xs 0 4 2 1 (.std.core.Bool.True);";
    for (body, valid) in [
        ("s = { t = r; t }; a = lend xs 0 1; 0", false),
        ("p = &{ v = r; }; a = lend xs 2 1; 0", false),
        (
            "p = &{ v = r; }; s = p.v; t = lend xs 1 1; ^ s { Ok _ => 0; Err _ => 1; }",
            true,
        ),
        ("_ = { s = r; _ = s; 0 }; a = lend xs 0 8; 0", true),
        (
            r"f = \ (_ : Nat) -> .std.core.Result Packet Packet = r; a = lend xs 2 1; 0",
            false,
        ),
        (
            r"f = \ (_ : Nat) -> .std.core.Result Packet Packet = r; a = f 0; b = f 0; 0",
            false,
        ),
    ] {
        let src = reader(&format!("{call} {body}"));
        let result = c.check(src.as_bytes());
        assert_eq!(result.is_ok(), valid, "{body}: {:?}", result.err());
    }
}

#[test]
fn consuming_an_exclusive_result_on_one_path_invalidates_its_old_name() {
    let c = with_inspect(INSPECT);
    let call = ".inspect xs 0 4 2 1 (.std.core.Bool.True)";
    let consume = "^ r { Ok _ => 1; Err _ => 2; }";
    for (zero, next) in [(consume, "0"), ("0", consume)] {
        let prefix = format!("r = {call}; _ = ^ 0 {{ Zero => {zero}; S _ => {next}; }};");
        let released = reader(&format!("{prefix} a = lend xs 0 8; 0"));
        c.check(released.as_bytes()).unwrap();
        let stale = reader(&format!("{prefix} _ = r; 0"));
        let err = c.check(stale.as_bytes()).unwrap_err();
        assert!(err.message.contains("moved"), "{err}");
    }
    let escaped = reader(&format!(
        "r = {call}; s = ^ 0 {{
            Zero => ^ r {{ Ok m => .std.core.Option.Some Packet m; Err _ => .std.core.Option.None Packet; }};
            S _ => .std.core.Option.None Packet;
        }}; a = lend xs 2 1; 0"
    ));
    let err = c.check(escaped.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
}

#[test]
fn a_join_cannot_discard_a_shared_alternative_or_choose_a_new_window() {
    let whole = KEEP
        .replace("(Extent.Bytes 1 2)", "Extent.Whole")
        .replace("(Extent.Bytes 3 4)", "Extent.Whole")
        .replace("Access.Exclusive", "Access.Shared");
    let c = with_keep(&whole);
    let mixed = "r = ^ 0 {
        Zero => .std.core.Result.Ok Packet Packet (lend xs 2 1);
        S _ => .std.core.Result.Err Packet Packet (.keep xs 0 8 0 8);
    };";
    let consume = "^ r { Ok _ => 1; Err _ => 0; }";
    c.check(reader(&format!("{mixed} _ = {consume}; t = lend xs 0 8; 0")).as_bytes())
        .unwrap();
    let bad = reader(&format!(
        "{mixed} _ = ^ 0 {{ Zero => {consume}; S _ => 0; }}; t = lend xs 0 8; 0"
    ));
    let err = c.check(bad.as_bytes()).unwrap_err();
    assert!(err.message.contains("different owners"), "{err}");

    let different = reader(
        "r = .inspect xs 0 4 2 1 (.std.core.Bool.True);
        s = ^ 0 { Zero => r; S _ => .inspect xs 4 4 6 1 (.std.core.Bool.True); };
        t = lend xs 2 1; 0",
    );
    let err = with_inspect(INSPECT)
        .check(different.as_bytes())
        .unwrap_err();
    assert!(err.message.contains("incompatible"), "{err}");
}

#[test]
fn a_forwarded_byte_parameter_stays_suspended_while_either_arm_holds_it() {
    let full = INSPECT.replace(
        "Option.Some Extent (Extent.Bytes start 4)",
        "Option.None Extent",
    );
    let c = with_inspect(&full);
    let (head, _) = full.split_once("^ ok {").unwrap();
    let (_, tail) = full.split_once("\nT =").unwrap();
    let head = head.replace(
        "(_ : Nat) (_ : Nat) (_ : Nat) (_ : Nat)",
        "(i : Nat) (n : Nat) (j : Nat) (len : Nat)",
    );
    let call = ".inspect xs i n j len ok";
    let wrapper = format!("{head}{call};\nT ={tail}");
    c.check(wrapper.as_bytes()).unwrap();
    let bad = wrapper.replace(call, &format!("{{ r = {call}; _ = {call}; r }}"));
    let err = c.check(bad.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
    let mut client = with_inspect(&full);
    client.add_unit("wrapper", wrapper.as_bytes()).unwrap();
    let call = "r = .wrapper xs 2 2 4 0 (.std.core.Bool.True);";
    for (start, valid) in [(1, true), (2, false), (3, false), (4, true)] {
        let src = reader(&format!("{call} t = lend xs {start} 1; 0"));
        let result = client.check(src.as_bytes());
        assert_eq!(result.is_ok(), valid, "{start}: {:?}", result.err());
    }
}

#[test]
fn two_parameters_can_lend_disjoint_bytes_of_the_same_packet() {
    let provider = INSPECT
        .replace("(ok : Bool)", "(ok : Bool) (ys : Packet)")
        .replace("Err Packet Packet xs", "Err Packet Packet ys")
        .replace("Bool -> Result", "Bool -> Packet -> Result")
        .replace(
            "(List.Nil Use)",
            "(List.Cons Use (Use.Borrow Access.Exclusive (Extent.Bytes 3 4)) (List.Nil Use))",
        )
        .replace("from = 0", "from = start")
        .replace(
            "Option.Some Extent (Extent.Bytes start 4)",
            "Option.None Extent",
        )
        .replace("(held 3) (held 1)", "(held 0) (held 6)");
    let caller = INSPECTED.replace("xs 0 4 2 1 Bool.True", "xs 2 1 0 1 Bool.True xs");
    let c = with_inspect(&provider);
    c.check(caller.as_bytes()).unwrap();
    let overlap = caller.replace("xs 2 1 0 1", "xs 0 1 0 1");
    let err = c.check(overlap.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
    let wrong = provider.replace("Err Packet Packet ys", "Err Packet Packet xs");
    let err = compiler(WINDOWS).check(wrong.as_bytes()).unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");
}

#[test]
fn a_whole_error_view_keeps_its_access_until_the_tag_is_known() {
    let mixed = INSPECT
        .replace("(Extent.Bytes 1 2)", "Extent.Whole")
        .replace("Option.Some Extent (Extent.Bytes start 4)",
            "^ start { Zero => Option.None Extent; S _ => Option.Some Extent (Extent.Bytes start 4); }")
        .replace("(held 1)", "(held 0)");
    let c = with_inspect(&mixed);
    let err = c.check(INSPECTED.as_bytes()).unwrap_err();
    assert!(err.message.contains("conflicts"), "{err}");
    let body = "r = .inspect xs 0 4 2 1 (.std.core.Bool.True);
        ^ r { Ok m => { a = lend xs 0 2; 0 }; Err h => lookup U8 8 h (Fin.First 7); }";
    c.check(reader(body).as_bytes()).unwrap();
    let bad = body.replace(
        "Err h => lookup U8 8 h (Fin.First 7)",
        "Err h => { a = lend xs 1 1; 0 }",
    );
    c.check(reader(&bad).as_bytes()).unwrap_err();
}

#[test]
fn a_whole_borrow_can_return_a_smaller_view_on_either_outcome() {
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
        compiler(WINDOWS).check(src.as_bytes()).unwrap();
    }
}

const REBORROW: &str = include_str!("../../book/src/examples/reborrow-bytes.sigmal");

#[test]
fn a_parent_can_read_between_two_exclusive_children() {
    let mut c = compiler(WINDOWS);
    c.add_unit("read", REBORROW.as_bytes()).unwrap();
    let entry = include_bytes!("../../book/src/examples/packet-byte.sigmal");
    let ir = Export::new("payload", 1)
        .with_scalars(&[U8], U8)
        .unwrap()
        .llvm_ir(&c.check(entry).unwrap())
        .unwrap();
    assert!(ir.contains("ret i8 %arg0"), "{ir}");
    for (old, new, reason) in [
        ("lend body 1 1", "lend body 1 2", "conflicts"),
        ("lend body 3 5", "lend body 2 6", "conflicts"),
        ("lend body 3 5", "lend body 1 2", "conflicts"),
        ("lend body 1 1", "lend body 0 1", "within"),
        ("lookup U8 8 body", "lookup U8 8 tag", "outside"),
        ("lookup U8 8 body", "lookup U8 8 xs", "conflicts"),
    ] {
        let err = c.check(REBORROW.replace(old, new).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn a_reborrow_keeps_the_chain_live_and_the_same_coordinates() {
    for body in [
        "p = lend xs 1 7; c = lend p 2 6; v = lend c 2 1; lookup U8 8 v (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))",
        "p = lend xs 1 7; c = lend p 2 6; v = lend c 3 1; t = lend c 2 1; a = lend p 1 1; 0",
        "p = lend xs 0 8; v = lend p 0 8; _ = v; t = lend p 0 8; _ = t; _ = p; w = lend xs 0 8; 0",
        "p = lend xs 2 4; a = lend p 2 0; b = lend p 6 0; c = lend p 2 4; 0",
        "p = lend xs 2 4; c = { v = lend p 3 2; v }; d = c; _ = d; _ = p; 0",
        "p = lend xs 0 4; _ = { c = lend p 1 2; 1 }; c = lend p 1 2; 0",
        "p = lend xs 0 4; c = lend p 1 3; lookup U8 8 p (Fin.First 7)",
    ] {
        check(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "p = lend xs 2 4; c = lend p 2 5; 0",
        "p = lend xs 2 4; c = lend p 1 0; 0",
        "p = lend xs 2 4; c = lend p 7 0; 0",
        "p = lend xs 2 4; c = lend p 6 0; _ = p; 0",
        "p = lend xs 2 4; c = lend p 3 1; q = p; 0",
        "p = lend xs 2 4; c = lend p 3 1; t = lend xs 4 1; 0",
        "p = lend xs 2 4; c = lend p 3 1; t = lend p 2 2; 0",
        "p = lend xs 2 4; c = lend p 3 1; t = lend c 2 1; 0",
        "p = lend xs 2 4; c = lend p 2 3; v = lend c 3 1; _ = c; 0",
        "p = lend xs 2 4; c = lend p 2 3; v = lend c 3 1; t = lend p 3 1; 0",
        "p = lend xs 2 4; c = { v = lend p 3 2; v }; d = c; t = lend p 4 1; 0",
        "c = { p = lend xs 2 4; lend p 3 1 }; 0",
    ] {
        let err = check(body).unwrap_err();
        assert!(
            ["within", "conflict", "parent"]
                .iter()
                .any(|s| err.message.contains(s)),
            "{body}: {err}"
        );
    }
}

#[test]
fn a_shared_child_allows_reads_but_cannot_lend_exclusively() {
    let mut c = compiler(WINDOWS);
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    c.add_unit("shared", shared.as_bytes()).unwrap();
    for body in [
        "p = lend xs 0 4; v = .shared.lend p 0 2; w = .shared.lend v 0 1; lookup U8 8 p (Fin.First 7)",
        "p = lend xs 0 4; v = .shared.lend p 0 2; w = .shared.lend p 1 2; a = lend p 3 1; 0",
        "p = .shared.lend xs 0 4; c = .shared.lend p 0 4; lookup U8 8 c (Fin.First 7)",
    ] {
        c.check(reader(body).as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "p = .shared.lend xs 0 4; w = lend p 0 1; 0",
        "p = lend xs 0 4; v = .shared.lend p 1 2; w = lend v 1 1; 0",
        "p = lend xs 0 4; v = .shared.lend p 1 2; w = lend p 2 1; 0",
        "p = lend xs 0 4; v = .shared.lend p 0 0; _ = p; 0",
    ] {
        c.check(reader(body).as_bytes()).unwrap_err();
    }
}

#[test]
fn child_loans_survive_calls_moves_and_alternative_results() {
    let mut c = with_inspect(INSPECT);
    c.add_unit("keep", KEEP.as_bytes()).unwrap();
    for body in [
        r"p = lend xs 1 7; c = .keep p 2 4 3 1; t = lend p 4 1; 0",
        r"p = lend xs 0 8; r = .inspect p 0 4 2 1 (.std.core.Bool.True); t = lend p 1 1; ^ r { Ok m => { u = lend p 0 1; lookup U8 8 m (Fin.Next 7 (Fin.Next 6 (Fin.First 5))) }; Err h => lookup U8 8 h (Fin.First 7); }",
        r"p = lend xs 0 8; c = .inspect p 1 4 2 1 (.std.core.Bool.True); ^ c { Ok m => { child = lend m 2 1; lookup U8 8 child (Fin.Next 7 (Fin.Next 6 (Fin.First 5))) }; Err _ => 1; }",
        r"p = lend xs 0 8; r = &{ child = lend p 3 0; }; t = r.child; _ = t; _ = p; 0",
        r"p = lend xs 0 8; _ = { p = lend p 1 6; c = lend p 2 1; 0 }; t = lend p 1 6; 0",
        r"p = lend xs 0 8; lookup U8 8 p { v = lend p 1 1; Fin.First 7 }",
        r"p = lend xs 0 8; c = lend p 0 1; f = \ (_ : Nat) -> U8 = lookup U8 8 c (Fin.First 7); f 0",
        r"p = lend xs 0 8; f = \ (_ : Nat) -> U8 = { c = lend p 0 1; 0 }; _ = f 0; f 1",
        r"p = lend xs 0 8; c = lend p 0 2; f = \ (_ : Nat) -> U8 = { g = lend c 1 1; 0 }; f 1",
        r"p = lend xs 0 8; r = &{ child = lend p 2 2; }; q = r; v = q.child; _ = v; _ = p; 0",
        r"a = lend xs 0 1; b = lend xs 4 1; r = &{ f = a; }; _ = b; 0",
        r"p = lend xs 0 8; lookup U8 8 (&{ f = lend p 0 4; }).f (Fin.First 7)",
        r"p = lend xs 0 4; q = lend xs 4 4; r = &{ a = lend p 0 1; }; s = &{ b = lend q 4 1; }; _ = s.b; _ = q; _ = r.a; _ = p; 0",
    ] {
        c.check(reader(body).as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, reason) in [
        (
            r"p = lend xs 1 7; c = .keep p 2 4 3 1; t = lend p 3 1; 0",
            "conflicts",
        ),
        (
            r"p = lend xs 0 8; r = .inspect p 0 4 2 1 (.std.core.Bool.True); _ = p; 0",
            "parent",
        ),
        (
            r"r = { p = lend xs 0 8; .inspect p 0 4 2 1 (.std.core.Bool.True) }; 0",
            "outlives",
        ),
        (
            r"p = lend xs 0 8; r = &{ child = lend p 3 0; }; _ = p; 0",
            "parent",
        ),
        (
            r"p = lend xs 0 8; f = \ (_ : Nat) -> U8 = { c = lend p 0 1; 0 }; _ = p; 0",
            "suspended",
        ),
        (
            r"p = lend xs 0 8; f = \ (_ : Nat) -> U8 = { c = lend p 0 1; 0 }; t = lend p 0 1; 0",
            "suspended",
        ),
        (
            r"f = { p = lend xs 0 8; \ (_ : Nat) -> U8 = { c = lend p 0 1; 0 } }; f 1",
            "outlives",
        ),
        (
            r"r = { p = lend xs 0 8; &{ child = lend p 0 1; } }; 0",
            "outlives",
        ),
        (
            r"p = lend xs 0 8; r = ^ 0 { Zero => .std.core.Option.Some Packet (lend p 0 1); S _ => { _ = p; .std.core.Option.None Packet }; }; 0",
            "outlives",
        ),
        (
            r"p = lend xs 0 8; r = { p = lend p 1 6; lend p 2 1 }; 0",
            "outlives",
        ),
        (
            r"p = lend xs 0 8; lookup U8 8 p { v = lend p 0 1; Fin.First 7 }",
            "conflicts",
        ),
        (
            r"p = lend xs 0 8; f = \ (_ : Nat) -> U8 = { c = lend p 2 2; 0 }; r = &{ child = lend p 2 2; }; _ = f 1; _ = r.child; 0",
            "suspended",
        ),
        (
            r"p = lend xs 0 8; r = &{ child = lend p 2 2; }; q = r; w = lend p 2 2; _ = q.child; 0",
            "conflicts",
        ),
        (
            r"p = lend xs 0 8; r = .inspect p 0 4 2 1 (.std.core.Bool.True); e = ^ r { Ok m => .std.core.Option.Some Packet (lend m 2 1); Err _ => .std.core.Option.None Packet; }; 0",
            "outlives",
        ),
        (
            r"p = lend xs 0 8; r = &{ a = lend p 0 1; b = lend p 0 1; }; 0",
            "conflicts",
        ),
        (
            r"p = lend xs 0 8; g = lend p; c = g 3 0; _ = p; 0",
            "supply all arguments",
        ),
        (
            r"p = lend xs 0 4; q = lend xs 4 4; r = &{ a = lend p 0 1; }; s = &{ b = lend q 4 1; }; w = lend p 0 1; 0",
            "conflicts",
        ),
        (
            r"p = lend xs 0 4; q = lend xs 4 4; r = &{ a = lend p 0 1; }; s = &{ b = lend q 4 1; }; _ = q; 0",
            "parent",
        ),
        (
            r"p = lend xs 0 8; r = &{ a = lend p 0 1; b = lend p 2 1; }; t = r.a; w = lend p 2 1; 0",
            "conflicts",
        ),
        (
            r"p = lend xs 0 8; f = \ (_ : Nat) -> .std.core.Result Packet Packet = .inspect p 0 4 2 1 (.std.core.Bool.True); r = f 0; g = \ (_ : Nat) -> .std.core.Result Packet Packet = r; t = lend p 2 1; 0",
            "suspended",
        ),
        (
            r"a = lend xs 0 4; r = &{ f = a; }; c = lend xs 0 4; _ = r.f; 0",
            "conflicts",
        ),
        (
            r"a = lend xs 0 4; f = \ (_ : Nat) -> U8 = { _ = a; 0 }; _ = a; f 0",
            "moved",
        ),
        (
            r"p = lend xs 0 8; r = &{ child = lend p 0 1; }; lookup U8 8 (&{ g = p; }).g (Fin.First 7)",
            "parent",
        ),
        (r"p = lend xs 0 8; r = lend p 3 { _ = p; 0 }; 0", "parent"),
    ] {
        let err = c.check(reader(body).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn a_computed_receiver_keeps_the_captured_view_live() {
    for expr in ["p", "{ p }", "(^ 0 { Zero => p; S _ => p; })"] {
        let f = format!(r"\ (_ : Nat) -> U8 = lookup U8 8 {expr} (Fin.First 7)");
        check(&format!("p = lend xs 0 8; f = {f}; f 0")).unwrap();
        let escapes = format!("f = {{ p = lend xs 0 8; {f} }}; f 0");
        let err = check(&escapes).unwrap_err();
        assert!(err.message.contains("outlives"), "{expr}: {err}");
    }
}

#[test]
fn a_closure_can_lend_its_result_once_at_a_time() {
    let c = with_inspect(INSPECT);
    let valid = r"p = lend xs 0 8;
        f = \ (_ : Nat) -> .std.core.Result Packet Packet =
            .inspect p 0 4 2 1 (.std.core.Bool.True);
        r = f 0;
        ^ r {
            Ok m => { v = lend m 2 1; lookup U8 8 v (Fin.Next 7 (Fin.Next 6 (Fin.First 5))) };
            Err h => lookup U8 8 h (Fin.First 7);
        }";
    c.check(reader(valid).as_bytes()).unwrap();
    let again = valid.replace("r = f 0;", "s = f 1; _ = s; r = f 0;");
    c.check(reader(&again).as_bytes()).unwrap();
    for (old, new) in [
        ("^ r", "s = f 1; ^ r"),
        ("^ r", "q = &{ x = r; }; s = f 1; ^ q.x"),
        ("^ r", "_ = p; ^ r"),
        ("lend m", "lend p"),
        ("lookup U8 8 h", "lookup U8 8 p"),
    ] {
        let err = c
            .check(reader(&valid.replace(old, new)).as_bytes())
            .unwrap_err();
        assert!(
            err.message.contains("suspended") || err.message.contains("conflicts"),
            "{new}: {err}"
        );
    }
}

#[test]
fn moving_one_view_preserves_the_other_fields_range() {
    let source = include_str!("../../book/src/examples/record-byte-views.sigmal");
    let mut c = compiler(WINDOWS);
    c.add_unit("read", source.as_bytes()).unwrap();
    let entry = include_bytes!("../../book/src/examples/packet-byte.sigmal");
    let ir = Export::new("payload", 1)
        .with_scalars(&[U8], U8)
        .unwrap()
        .llvm_ir(&c.check(entry).unwrap())
        .unwrap();
    assert!(ir.contains("ret i8 %arg0"), "{ir}");
    for (old, new, reason) in [
        ("lend body 2 1", "lend body 2 2", "conflicts"),
        ("_ = tag;", "", "conflicts"),
        ("_ = tag;", "_ = parts.tag;", "moved"),
        ("_ = tag;", "again = parts;", "moved"),
        ("_ = tag;", "_ = body;", "parent"),
        ("lend body 3 5", "lend body 2 6", "conflicts"),
    ] {
        let result = c.check(source.replace(old, new).as_bytes());
        let err = result
            .err()
            .unwrap_or_else(|| panic!("accepted {old} -> {new}"));
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn concrete_fields_keep_their_bounds_across_record_operations() {
    let mut c = compiler(WINDOWS);
    let observe = INSPECT.replace("Access.Exclusive", "Access.Shared");
    c.add_unit("sharedInspect", observe.as_bytes()).unwrap();
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    c.add_unit("shared", shared.as_bytes()).unwrap();
    let pair = "r = &{ a = lend xs 0 2; b = lend xs 4 2; };";
    for body in [
        "t = lend xs 2 2; q = r; _ = q.b; u = lend xs 4 2; lookup U8 8 q.a (Fin.First 7)",
        "q = &{ inside = r; other = lend xs 6 2; }; _ = q.inside.b; t = lend xs 4 2; 0",
        "&{ a; b; } = r; _ = b; t = lend xs 4 2; lookup U8 8 a (Fin.First 7)",
        "_ = { _ = r.a; 0 }; t = lend xs 0 2; _ = r.b; u = lend xs 4 2; 0",
        "_ = ^ 0 { Zero => { _ = r.b; 0 }; S _ => { _ = r.b; 1 }; }; t = lend xs 4 2; 0",
        "v = .shared.lend xs 2 2; _ = r; t = lend xs 4 2; 0",
    ] {
        c.check(reader(&format!("{pair} {body}")).as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "_ = r.a; t = lend xs 4 1; 0",
        "_ = { _ = r.b; 0 }; t = lend xs 1 1; 0",
        "q = &{ inside = r; other = lend xs 6 2; }; _ = q.inside.b; t = lend xs 7 1; 0",
        "_ = ^ 0 { Zero => { _ = r.b; 0 }; S _ => { _ = r.b; 1 }; }; t = lend xs 0 1; 0",
        "&{ a; b; } = r; _ = b; t = lend xs 0 1; 0",
        "q = r; t = .shared.lend xs 4 1; 0",
    ] {
        let err = c
            .check(reader(&format!("{pair} {body}")).as_bytes())
            .err()
            .unwrap_or_else(|| panic!("accepted {body}"));
        assert!(err.message.contains("conflict"), "{body}: {err}");
    }
    for (body, valid) in [
        (
            "lookup U8 8 (&{ a = lend xs 0 2; b = lend xs 4 2; }).a (Fin.First 7)",
            true,
        ),
        (
            "p = lend xs 0 2; r = &{ s = .sharedInspect xs 2 4 3 1 (.std.core.Bool.True); c = .shared.lend p 0 1; }; 0",
            true,
        ),
        (
            "p = lend xs 0 2; r = &{ s = .sharedInspect xs 2 4 3 1 (.std.core.Bool.True); c = .shared.lend p 0 1; }; _ = p; 0",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; lookup U8 8 r.a { _ = r; Fin.First 7 }",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; lookup U8 8 r.a { _ = r.a; Fin.First 7 }",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; lookup U8 8 r.a { _ = r.b; Fin.First 7 }",
            true,
        ),
        ("r = &{ p = lend xs 0 4; v = lend p 0 0; }; 0", false),
        (
            "r = &{ p = lend xs 0 4; }; v = lend r.p 0 0; _ = r.p; 0",
            false,
        ),
        (
            "r = &{ a = .inspect xs 0 4 2 1 (.std.core.Bool.True); b = lend xs 1 1; }; 0",
            false,
        ),
        (
            "r : &@{} { a : Packet; b : Packet; } = &{ a = lend xs 0 2; b = lend xs 4 2; }; &{ a; b; } = r; _ = b; t = lend xs 4 2; lookup U8 8 a (Fin.First 7)",
            true,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; _ = ^ 0 { Zero => { _ = r.b; 0 }; S _ => { _ = r.a; 1 }; }; t = lend xs 0 4; 0",
            true,
        ),
        (
            "r = &{ a = .shared.lend xs 0 2; b = lend xs 2 2; }; t = lend xs 4 1; u = .shared.lend xs 0 2; 0",
            true,
        ),
        (
            "r = &{ a = .shared.lend xs 0 2; b = lend xs 2 2; }; _ = r.b; t = lend xs 1 1; 0",
            false,
        ),
        (
            "p = lend xs 0 8; r = &{ a = lend p 0 0; b = lend p 8 0; }; _ = r.a; _ = p; 0",
            false,
        ),
        (
            "p = lend xs 0 8; r = &{ a = lend p 0 0; b = lend p 8 0; }; _ = r.a; _ = r.b; _ = p; 0",
            true,
        ),
        (
            "r = ^ 0 { Zero => &{ a = lend xs 0 2; b = lend xs 2 2; }; S _ => &{ b = lend xs 2 2; a = lend xs 0 2; }; }; _ = r.a; t = lend xs 0 2; 0",
            true,
        ),
    ] {
        let result = c.check(reader(body).as_bytes());
        assert_eq!(result.is_ok(), valid, "{body}: {:?}", result.err());
    }
}

#[test]
fn nested_fields_and_returned_loans_survive_a_conditional_move() {
    for (body, valid) in [
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; v = ^ 0 { Zero => r.a; S _ => r.b; }; t = lend xs 0 2; 0",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; v = ^ 0 { Zero => r.a; S _ => lend r.a 0 2; }; t = lend xs 0 2; 0",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; v = ^ 0 { Zero => .std.core.Option.Some Packet r.a; S _ => .std.core.Option.None Packet; }; t = lend xs 0 2; 0",
            false,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; v = ^ 0 { Zero => .std.core.Option.Some Packet r.a; S _ => .std.core.Option.None Packet; }; _ = v; t = lend xs 0 2; 0",
            true,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; q = &{ inside = r; }; _ = ^ 0 { Zero => { _ = q.inside.a; 0 }; S _ => 0; }; t = lend xs 0 2; _ = q.inside.b; 0",
            true,
        ),
        (
            "r = &{ a = lend xs 0 2; b = lend xs 2 2; }; q = &{ inside = r; }; _ = ^ 0 { Zero => { _ = q.inside.a; 0 }; S _ => 0; }; t = lend xs 2 2; 0",
            false,
        ),
    ] {
        let result = check(body);
        assert_eq!(result.is_ok(), valid, "{body}: {:?}", result.err());
    }
}

#[test]
fn restoring_a_nested_owner_keeps_the_sibling_view_live() {
    let mut c = compiler(WINDOWS);
    c.add_unit(
        "handles",
        include_bytes!("../../book/src/examples/handles.sigmal"),
    )
    .unwrap();
    c.add_unit(
        "tryTake",
        include_bytes!("../../book/src/examples/try-take.sigmal"),
    )
    .unwrap();
    let src = reader(
        "q = &{ inner = &{ a = h; b = lend xs 0 1; }; };
         r = .tryTake q.inner.a (.std.core.Bool.False);
         ^ r { Ok v => v; Err _ => { _ = q.inner.b; w = lend xs 0 1; q.inner.a }; }",
    )
    .replace("U8 = .machine.U8;", "H = .handles.H;")
    .replace("(xs : Packet) -> U8", "(xs : Packet) (h : H) -> H")
    .replace("Packet -> U8", "Packet -> H -> H")
    .replace("(List.Nil Use)", "(List.Cons Use Use.Move (List.Nil Use))");
    c.check(src.as_bytes()).unwrap();
    for (release, reason) in [
        ("", "conflicts"),
        (
            "_ = ^ 0 { Zero => { _ = q; 0 }; S _ => 0; };",
            "requires cleanup",
        ),
    ] {
        let err = c
            .check(src.replace("_ = q.inner.b;", release).as_bytes())
            .unwrap_err();
        assert!(err.message.contains(reason), "{err}");
    }
}

#[test]
fn a_record_of_byte_views_can_end_or_move_into_a_result_in_one_arm() {
    let pair = "r = &{ a = lend xs 0 2; inside = &{ b = lend xs 2 2; }; };";
    for arms in [
        "Zero => { _ = r; 0 }; S _ => 0;",
        "Zero => 0; S _ => { _ = r; 0 };",
    ] {
        let prefix = format!("{pair} _ = ^ 0 {{ {arms} }};");
        check(&format!("{prefix} t = lend xs 0 4; 0")).unwrap();
        let err = check(&format!("{prefix} _ = r.a; 0")).expect_err("moved record");
        assert!(err.message.contains("moved"), "{err}");
    }
    let whole = "r = &{ a = xs; }; _ = ^ 0 { Zero => { _ = r; 0 }; S _ => 0; }; 0";
    let err = check(whole).expect_err("whole loan");
    assert!(err.message.contains("different owners"), "{err}");

    let row = "(&{ a : Packet; inside : &{ b : Packet; }; })";
    let some = format!(".std.core.Option.Some {row} r");
    let none = format!(".std.core.Option.None {row}");
    for (left, right) in [(&some, &none), (&none, &some)] {
        let prefix = format!("{pair} saved = ^ 0 {{ Zero => {left}; S _ => {right}; }};");
        let err = check(&format!("{prefix} t = lend xs 2 1; 0")).expect_err("pending loan");
        assert!(err.message.contains("exclusive"), "{err}");
        check(&format!(
            "{prefix} ^ saved {{ Some q => {{ _ = q.a; _ = q.inside.b; 0 }}; None => 0; }}"
        ))
        .unwrap();
    }
}

#[test]
fn joined_shared_byte_views_keep_both_parent_fields() {
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let prefix = "r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };";
    let read = "lookup U8 8 v (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    let c = compiler(&shared);
    c.check(reader(&format!("{prefix} {read}")).as_bytes())
        .unwrap();
    let saved = format!(
        "{prefix} saved = .std.core.Option.Some Packet v;
         ^ saved {{ Some x => lookup U8 8 x (Fin.Next 7 (Fin.Next 6 (Fin.First 5)));
                   None => 0; }}"
    );
    c.check(reader(&saved).as_bytes()).unwrap();
    let escaped = "saved = {
        r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };
        .std.core.Option.Some Packet v
    }; ^ saved {
        Some x => lookup U8 8 x (Fin.Next 7 (Fin.Next 6 (Fin.First 5)));
        None => 0;
    }";
    let error = c
        .check(reader(escaped).as_bytes())
        .err()
        .expect("an optional joined view cannot outlive its parent fields");
    assert!(error.message.contains("parent"), "{error}");
    let invalid = format!(
        "v = {{ r = &{{ a = lend xs 0 4; b = lend xs 2 4; }};
         ^ 0 {{ Zero => lend r.a 2 1; S _ => lend r.b 2 1; }} }}; {read}"
    );
    let error = c
        .check(reader(&invalid).as_bytes())
        .err()
        .expect("a joined view cannot outlive its parent fields");
    assert!(error.message.contains("parent"), "{error}");
    let closure = "f = {
        r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };
        \\ (_ : Nat) -> U8 = lookup U8 8 v (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))
    }; f 0";
    let error = c
        .check(reader(closure).as_bytes())
        .err()
        .expect("a closure cannot take a joined child past its parents");
    assert!(error.message.contains("parent"), "{error}");
}

#[test]
fn a_call_can_retain_a_smaller_range_from_each_possible_shared_view() {
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let mut c = compiler(&shared);
    c.add_unit(
        "keep",
        KEEP.replace("Access.Exclusive", "Access.Shared").as_bytes(),
    )
    .unwrap();
    let prefix = "r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };";
    let call = ".keep v 2 1 2 1";
    let read = "lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    c.check(reader(&format!("{prefix} w = {call}; {read}")).as_bytes())
        .unwrap();
    c.check(
        reader(&format!(
            "r = &{{ a = lend xs 0 4; b = lend xs 2 4; }};
             w = .keep (^ 0 {{ Zero => lend r.a 2 1; S _ => lend r.b 2 1; }}) 2 1 2 1;
             {read}"
        ))
        .as_bytes(),
    )
    .unwrap();
    c.check(reader(&format!("w = .keep (lend xs 0 4) 2 1 2 1; {read}")).as_bytes())
        .unwrap();
    c.check(reader(&format!("w = lend (lend xs 0 4) 2 1; {read}")).as_bytes())
        .unwrap();
    c.check(
        reader(&format!(
            "w = lend (^ 0 {{ Zero => lend xs 0 4; S _ => lend xs 2 4; }}) 2 1; {read}"
        ))
        .as_bytes(),
    )
    .unwrap();
    c.check(reader(&format!("{prefix} w = lend v 2 1; {read}")).as_bytes())
        .unwrap();
    let outside_parent = c
        .check(reader(&format!("{prefix} w = lend v 3 1; 0")).as_bytes())
        .unwrap_err();
    assert!(
        outside_parent.message.contains("within"),
        "{outside_parent}"
    );
    let unborrowed = c
        .check(reader(&format!("{prefix} w = .keep v 2 1 3 1; 0")).as_bytes())
        .unwrap_err();
    assert!(
        unborrowed.message.contains("did not borrow"),
        "{unborrowed}"
    );
    let outside = c
        .check(
            reader(&format!(
                "{prefix} w = {call}; lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.Next 5 (Fin.First 4))))"
            ))
            .as_bytes(),
        )
        .unwrap_err();
    assert!(outside.message.contains("outside"), "{outside}");
    let short = "r = &{ a = lend xs 0 4; b = lend xs 2 0; };
        v = ^ 0 { Zero => r.a; S _ => r.b; };
        w = .keep v 2 1 2 1; 0";
    let error = c.check(reader(short).as_bytes()).unwrap_err();
    assert!(error.message.contains("within"), "{error}");
    let escaped = "w = {
        r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };
        .keep v 2 1 2 1
    }; lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    let error = c.check(reader(escaped).as_bytes()).unwrap_err();
    assert!(error.message.contains("parent"), "{error}");
    let inline_escape = "w = .keep ({
        r = &{ a = lend xs 0 4; b = lend xs 2 4; };
        ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; }
    }) 2 1 2 1; lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    let error = c.check(reader(inline_escape).as_bytes()).unwrap_err();
    assert!(error.message.contains("parent"), "{error}");
    let short_inline = "w = .keep (^ 0 {
        Zero => lend xs 0 4;
        S _ => lend xs 2 0;
    }) 2 1 2 1; 0";
    let error = c.check(reader(short_inline).as_bytes()).unwrap_err();
    assert!(error.message.contains("within"), "{error}");
    let closure = "f = {
        v = ^ 0 { Zero => lend xs 0 4; S _ => lend xs 2 4; };
        w = lend v 2 1;
        \\ (_ : Nat) -> U8 = lookup U8 8 w (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))
    }; f 0";
    let error = c.check(reader(closure).as_bytes()).unwrap_err();
    assert!(error.message.contains("parent"), "{error}");

    c.add_unit("exclusive", WINDOWS.as_bytes()).unwrap();
    let inline_exclusive = "w = .exclusive.lend (^ 0 {
        Zero => lend xs 0 4;
        S _ => lend xs 2 4;
    }) 2 1; 0";
    let error = c.check(reader(inline_exclusive).as_bytes()).unwrap_err();
    assert!(error.message.contains("cannot lend exclusively"), "{error}");
    let mixed = "w = .keep (^ 0 {
        Zero => lend xs 0 4;
        S _ => .exclusive.lend xs 2 4;
    }) 2 1 2 1; 0";
    c.check(reader(mixed).as_bytes()).unwrap();
    let exclusive = c
        .check(reader(&format!("{prefix} w = .exclusive.lend v 2 1; 0")).as_bytes())
        .unwrap_err();
    assert!(
        exclusive.message.contains("cannot lend exclusively"),
        "{exclusive}"
    );
    let two_inputs = |body: &str| {
        reader(body)
            .replace("(xs : Packet) -> U8", "(xs : Packet) (ys : Packet) -> U8")
            .replace("Packet -> U8", "Packet -> Packet -> U8")
            .replace(
                "(List.Nil Use);\ndone",
                "(List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use));\ndone",
            )
    };
    let pair = "v = ^ 0 { Zero => lend xs 0 4; S _ => lend ys 2 4; };
        w = .keep v 2 1 2 1;";
    let inline_pair = "w = .keep (^ 0 { Zero => lend xs 0 4; S _ => lend ys 2 4; }) 2 1 2 1;";
    for source in ["xs", "ys"] {
        let error = c
            .check(
                two_inputs(&format!(
                    "{inline_pair} x = .exclusive.lend {source} 2 1; _ = x; {read}"
                ))
                .as_bytes(),
            )
            .unwrap_err();
        assert!(error.message.contains("conflicts"), "{source}: {error}");
    }
    c.check(two_inputs(&format!("{pair} x = .exclusive.lend xs 5 1; _ = x; {read}")).as_bytes())
        .unwrap();
    for source in ["xs", "ys"] {
        let error = c
            .check(
                two_inputs(&format!(
                    "{pair} x = .exclusive.lend {source} 2 1; _ = x; {read}"
                ))
                .as_bytes(),
            )
            .unwrap_err();
        assert!(error.message.contains("conflicts"), "{source}: {error}");
    }
}

#[test]
fn joined_byte_views_protect_each_source_and_window() {
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    let mut c = compiler(&shared);
    c.add_unit("exclusive", WINDOWS.as_bytes()).unwrap();
    let source = |body: &str| {
        reader(body)
            .replace("(xs : Packet) -> U8", "(xs : Packet) (ys : Packet) -> U8")
            .replace("Packet -> U8", "Packet -> Packet -> U8")
            .replace(
                "(List.Nil Use);\ndone",
                "(List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use));\ndone",
            )
    };
    let read = "lookup U8 8 s.v (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    let prefix = "s = &{ v = ^ 0 { Zero => lend xs 0 4; S _ => lend ys 2 4; }; };";
    let disjoint = format!("{prefix} x = .exclusive.lend xs 5 1; _ = x; {read}");
    c.check(source(&disjoint).as_bytes()).unwrap();
    let outside = format!("{prefix} lookup U8 8 s.v (Fin.Next 7 (Fin.First 6))");
    let error = c
        .check(source(&outside).as_bytes())
        .err()
        .expect("an index must fit every possible byte window");
    assert!(error.message.contains("outside"), "{error}");
    for input in ["xs 2 1", "ys 3 1"] {
        let overlapping = format!("{prefix} x = .exclusive.lend {input}; _ = x; {read}");
        let error = c
            .check(source(&overlapping).as_bytes())
            .err()
            .expect("a possible source must stay borrowed");
        assert!(error.message.contains("conflicts"), "{error}");
    }
    let parents = "r = &{ a = .exclusive.lend xs 0 4; b = .exclusive.lend ys 2 4; };
        v = ^ 0 { Zero => lend r.a 2 1; S _ => lend r.b 2 1; };";
    let through_parent = "lookup U8 8 v (Fin.Next 7 (Fin.Next 6 (Fin.First 5)))";
    let disjoint = format!("{parents} x = .exclusive.lend r.a 3 1; _ = x; {through_parent}");
    c.check(source(&disjoint).as_bytes()).unwrap();
    let overlapping = format!("{parents} x = .exclusive.lend r.a 2 1; _ = x; {through_parent}");
    let error = c
        .check(source(&overlapping).as_bytes())
        .err()
        .expect("the selected child keeps its exclusive parent suspended");
    assert!(error.message.contains("conflicts"), "{error}");
    for (start, valid) in [(3, true), (5, false)] {
        let body = format!(
            "s = &{{ v = ^ 0 {{ Zero => lend xs 1 1; S _ => lend xs 5 1; }}; }};
             x = .exclusive.lend xs {start} 1; _ = x; _ = s.v; 0"
        );
        let result = c.check(reader(&body).as_bytes());
        assert_eq!(result.is_ok(), valid, "{start}: {:?}", result.err());
    }
}

#[test]
fn a_field_released_in_one_arm_is_unavailable_after_the_join() {
    for arms in [
        "Zero => { _ = r.a; 0 }; S _ => 1;",
        "Zero => 1; S _ => { _ = r.a; 0 };",
    ] {
        let start = format!("r = &{{ a = lend xs 0 2; b = lend xs 2 2; }}; _ = ^ 0 {{ {arms} }};");
        check(&format!("{start} t = lend xs 0 2; _ = r.b; 0")).unwrap();
        for (use_after, reason) in [
            ("_ = r.a;", "moved"),
            ("_ = r;", "moved"),
            ("t = lend xs 2 1;", "conflicts"),
        ] {
            let err =
                check(&format!("{start} {use_after} 0")).expect_err("invalid use after match");
            assert!(err.message.contains(reason), "{use_after}: {err}");
        }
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
    let fresh = compiler(WINDOWS)
        .check(wider.as_bytes())
        .unwrap()
        .into_interface()
        .unwrap();
    assert_ne!(saved, fresh);
    for (source, interface, valid) in [(KEEP, &saved, true), (wider.as_str(), &fresh, false)] {
        let mut c = with_keep(source);
        c.add_interface("keep", interface.as_slice()).unwrap();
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

#[test]
fn a_field_can_lend_its_tail_and_still_read_the_marker() {
    let source = include_str!("../../book/src/examples/borrow-field.sigmal");
    let mut c = compiler(WINDOWS);
    c.add_unit("read", source.as_bytes()).unwrap();
    let entry = include_bytes!("../../book/src/examples/packet-byte.sigmal");
    let ir = Export::new("payload", 1)
        .with_scalars(&[U8], U8)
        .unwrap()
        .llvm_ir(&c.check(entry).unwrap())
        .unwrap();
    assert!(ir.contains("ret i8 %arg0"), "{ir}");
    for (old, new, reason) in [
        ("parts.body 3 5", "parts.body 2 6", "conflict"),
        ("parts.body 3 5", "parts.body 1 5", "within"),
        ("_ = parts.tag;", "_ = parts.body;", "parent"),
        ("_ = parts.tag;", "moved = parts;", "parent"),
        ("lookup U8 8 parts.body", "lookup U8 8 parts.tag", "moved"),
    ] {
        let err = c.check(source.replace(old, new).as_bytes()).unwrap_err();
        assert!(err.message.contains(reason), "{new}: {err}");
    }
}

#[test]
fn a_child_pins_its_field_through_aliases_and_moves() {
    let c = with_inspect(INSPECT);
    let base = "q : &{ r : &@{} { a : Packet; b : Packet; }; } =
            &{ r = &{ a = lend xs 0 4; b = lend xs 4 4; }; };
        Wrap r = q.r;";
    for body in [
        "v = lend r.a 0 1; _ = q.r.b; _ = v; _ = q.r.a; 0",
        "v = lend q.r.a 4 0; &{ b; } = r; _ = v; _ = r.a; 0",
        "v = { lend r.a 2 1 }; w = lend q.r.a 0 2; lookup U8 8 w (Fin.First 7)",
        "x = .inspect q.r.a 0 4 2 1 (.std.core.Bool.True); _ = r.b; ^ x { Ok m => { _ = m; _ = q.r.a; 0 }; Err _ => 0; }",
        "v = lend r.a 0 2; saved = &{ child = v; }; _ = saved.child; _ = q.r; 0",
        "lookup U8 8 q.r.a { v = lend r.a 1 2; Fin.First 7 }",
        "v = lend r.a 0 1; _ = ^ 0 { Zero => { _ = r.b; 0 }; S _ => 0; }; _ = v; _ = r.a; 0",
    ] {
        let source = reader(&format!("{base} {body}"));
        c.check(source.as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "v = lend r.a 4 0; _ = q.r.a; 0",
        "v = lend r.a 4 0; _ = q.r; 0",
        "v = lend q.r.a 4 0; _ = q; 0",
        "v = lend r.a 4 0; &{ a; } = q.r; 0",
        "v = lend q.r.a 0 1; t = lend r.a 0 1; 0",
        "v = lend r.a 0 4; lookup U8 8 q.r.a (Fin.First 7)",
        "v = lend r.a 4 { _ = q; 0 }; 0",
        "v = lend q.r.a 4 0; saved = &{ child = v; }; _ = r.a; 0",
        "v = lend r.a 4 0; _ = ^ 0 { Zero => { _ = q; 0 }; S _ => 0; }; 0",
        "v = .inspect r.a 0 4 2 1 (.std.core.Bool.True); _ = q; 0",
    ] {
        let source = reader(&format!("{base} {body}"));
        let err = c
            .check(source.as_bytes())
            .err()
            .unwrap_or_else(|| panic!("accepted {body}"));
        assert!(
            err.message.contains("parent") || err.message.contains("conflict"),
            "{body}: {err}"
        );
    }
    let different = reader(&format!(
        "{base} w = ^ 0 {{ Zero => lend r.a 0 1; S _ => lend r.b 4 1; }}; _ = w; 0"
    ));
    let err = c
        .check(different.as_bytes())
        .expect_err("different parent loans");
    assert!(err.message.contains("incompatible grants"), "{err}");
    for body in [
        "_ = ^ 0 { Zero => lend r.a 0 1; S _ => lend r.b 4 1; }; _ = q.r.a; t = lend xs 0 4; 0",
        "_ = { ^ 0 { Zero => lend r.a 0 1; S _ => lend r.b 4 1; } }; _ = q.r.b; t = lend xs 4 4; 0",
        "_ = ^ 0 { Zero => ^ 0 { Zero => lend r.a 0 1; S _ => lend r.b 4 1; }; S _ => lend r.a 0 1; }; _ = q.r.a; 0",
        "_ = { p = lend r.a 0 2; lend p 0 1 }; _ = q.r.a; 0",
        "_ = ^ 0 { Zero => q.r.a; S _ => lend r.a 0 1; }; _ = q.r.b; 0",
    ] {
        c.check(reader(&format!("{base} {body}")).as_bytes())
            .unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    c.check(
        reader("saved = .std.core.Option.Some Packet (lend xs 0 4); _ = ^ saved { Some m => lend m 0 1; None => lend xs 4 1; }; 0")
            .as_bytes(),
    )
    .unwrap();
    for (body, reason) in [
        (
            "_ = ^ 0 { Zero => lend r.a 0 1; S _ => { v = lend r.b 4 1; _ = q.r.b; v }; }; 0",
            "parent",
        ),
        (
            "v = lend r.a 0 1; _ = ^ 0 { Zero => q.r.a; S _ => q.r.b; }; _ = v; 0",
            "parent",
        ),
        (
            "_ = ^ 0 { Zero => q.r.a; S _ => q.r.b; }; _ = q.r.a; 0",
            "moved",
        ),
        (
            "_ = ^ 0 { Zero => q.r.a; S _ => lend r.a 0 1; }; _ = q.r.a; 0",
            "moved",
        ),
    ] {
        let err = c
            .check(reader(&format!("{base} {body}")).as_bytes())
            .expect_err("invalid parent use after a discarded match");
        assert!(err.message.contains(reason), "{body}: {err}");
    }
}

#[test]
fn copies_of_a_shared_view_have_distinct_paths() {
    let mut c = compiler(WINDOWS);
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    c.add_unit("shared", shared.as_bytes()).unwrap();
    let base = "v = .shared.lend xs 0 4; r = &{ x = &{ a = v; o = lend xs 4 4; }; b = v; };";
    let check = |body| c.check(reader(&format!("{base} {body}")).as_bytes());
    check("c = .shared.lend r.b 0 0; _ = r.x; 0").unwrap();
    check("c = .shared.lend r.b 0 0; d = .shared.lend r.x.a 0 0; 0").unwrap();
    for body in [
        "c = .shared.lend r.x.a 0 0; _ = r.x; 0",
        "c = .shared.lend r.b 0 0; _ = r; 0",
        "c = .shared.lend r.b 0 { _ = r; 0 }; 0",
    ] {
        let err = check(body).expect_err("moved the borrowed field");
        assert!(err.message.contains("parent"), "{body}: {err}");
    }
    let err = check("c = lend r.b 0 0; 0").expect_err("exclusive reborrow");
    assert!(err.message.contains("shared byte view"), "{err}");

    let all_shared = "q = &{ r = &{ a = .shared.lend xs 0 4; }; };
        v = .shared.lend q.r.a 0 1; _ = q;";
    c.check(reader(&format!("{all_shared} _ = v; _ = q.r.a; 0")).as_bytes())
        .unwrap();
    let err = c
        .check(reader(&format!("{all_shared} t = lend xs 0 1; 0")).as_bytes())
        .expect_err("shared parent still live");
    assert!(err.message.contains("conflicts"), "{err}");
}

#[test]
fn invoking_a_closure_keeps_the_borrowed_field_live_during_arguments() {
    let mut c = compiler(WINDOWS);
    let shared = WINDOWS.replace("Access.Exclusive", "Access.Shared");
    c.add_unit("shared", shared.as_bytes()).unwrap();
    let base = "r = &{ a = .shared.lend xs 0 4; b = lend ys 0 4; };";
    let read = r"\ (_ : Nat) -> U8 = lookup U8 8 r.a (Fin.First 7)";
    for call in [format!("f = {read}; f"), format!("({read})")] {
        let source = reader(&format!("{base} {call} {{ _ = r.b; 0 }}"))
            .replace("(xs : Packet) -> U8", "(xs : Packet) (ys : Packet) -> U8")
            .replace("Packet -> U8", "Packet -> Packet -> U8")
            .replace(
                "(List.Nil Use)",
                "(List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use))",
            );
        c.check(source.as_bytes()).unwrap();
        let err = c
            .check(source.replace("_ = r.b;", "_ = r;").as_bytes())
            .unwrap_err();
        assert!(err.message.contains("parent"), "{call}: {err}");
    }
}

#[test]
fn a_field_borrow_cannot_outlive_the_record() {
    for value in [
        "lend r.a 4 0",
        "&{ v = lend r.a 2 2; }",
        r"\ (_ : Nat) -> U8 = lookup U8 8 r.a (Fin.First 7)",
        r"\ (_ : Nat) -> U8 = lookup U8 8 { r.a } (Fin.First 7)",
        r"\ (_ : Nat) -> U8 = { v = lend r.a 2 1; 0 }",
    ] {
        let body = format!("f = {{ r = &{{ a = lend xs 0 4; }}; {value} }}; 0");
        let err = check(&body).expect_err("dangling field");
        assert!(err.message.contains("outlives"), "{value}: {err}");
    }
}
