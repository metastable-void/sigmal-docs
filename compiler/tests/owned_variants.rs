// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Diagnostic};

const HANDLES: &str = include_str!("../../book/src/examples/handles.sigmal");
const PAIRS: &str = include_str!("../../book/src/examples/pack-handles.sigmal");
const ROUTE: &str = include_str!("../../book/src/examples/route-handles.sigmal");

fn compiler() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("handles", HANDLES.as_bytes()).unwrap();
    c.add_unit("pairs", PAIRS.as_bytes()).unwrap();
    c
}

fn body(declarations: &str, expr: &str) -> Result<sigmal::Checked, Diagnostic> {
    let (start, _) = ROUTE.split_once("forward =").unwrap();
    let (header, _) = ROUTE.split_once("    route =").unwrap();
    let (_, end) = ROUTE.split_once("\n};\n\nuses").unwrap();
    let signature = header.strip_prefix(start).unwrap();
    compiler()
        .check(format!("{start}{declarations}\n{signature}{expr}\n}};\n\nuses{end}").as_bytes())
}

#[test]
fn the_tag_selects_the_transfer_for_each_position() {
    let mut c = compiler();
    c.add_unit("forward", ROUTE.as_bytes()).unwrap();
    for flag in ["True", "False"] {
        for (key, value) in [("left", 42), ("right", 7)] {
            let input = format!(
                "p = .forward (.std.core.Bool.{flag}) (&{{ number = 42; }}) (&{{ number = 7; }}); .handles.tag p.{key}"
            );
            let ir = c
                .check(input.as_bytes())
                .unwrap()
                .llvm_ir("answer", 0)
                .unwrap();
            assert!(
                ir.contains(&format!("ret i32 {value}")),
                "{flag} {key}: {ir}"
            );
        }
    }
    for (before, after, reason) in [
        (
            "Reversed(y, x) => pack x y",
            "Reversed(y, x) => pack y x",
            "incompatible grants",
        ),
        ("Route.Direct a b", "Route.Direct a a", "moved"),
        (
            "Route.Reversed b (pass a)",
            "Route.Direct b a",
            "incompatible grants",
        ),
        ("saved = route;", "saved = route; repeat = route;", "moved"),
        ("saved = route;", "saved = route; again = pass a;", "moved"),
        (
            "Direct(x, y) => pack x y",
            "Direct(x, y) => pack x x",
            "moved",
        ),
        (
            "Reversed(y, x) => pack x y",
            "Reversed(_, x) => pack x x",
            "cleanup",
        ),
        (
            "Direct(x, y) => pack x y",
            "Direct(x, y) => { t = saved; pack x y }",
            "moved",
        ),
    ] {
        let err = compiler()
            .check(ROUTE.replace(before, after).as_bytes())
            .unwrap_err();
        assert!(err.message.contains(reason), "{after}: {err}");
    }
}

#[test]
fn a_single_constructor_transfers_the_payload_once() {
    let defs = "Box = #@{} { Put(x : H); };";
    for expr in [
        "box = Box.Put (pass a); Put(h) = box; pack h b",
        r"make = \ (_ : Bool) -> Box = Box.Put a; Put(h) = make flip; pack h b",
        "Put(h) = Box.Put a; pack h b",
        "^ (Box.Put b) { Put(b) => pack a b; }",
        "p = &{ one = Box.Put a; two = b; }; Put(h) = p.one; pack h p.two",
        "_ (H) = a; Put(h) = Box.Put _; pack h b",
        r"v = Box.Put a; get = \ (_ : Bool) -> H = { Put(x) = v; x }; pack (get flip) b",
    ] {
        body(defs, expr).unwrap_or_else(|err| panic!("{expr}: {err}"));
    }
    for (expr, reason) in [
        ("v = Box.Put a; Put(x) = v; Put(y) = v; pack x y", "moved"),
        ("Put(_) = Box.Put a; pack a b", "cleanup"),
        (
            "v = Box.Put a; &{ left = b; right = &{ number = 7; }; }",
            "cleanup",
        ),
        (
            r"v = Box.Put a; get = \ (_ : Bool) -> H = { Put(x) = v; x }; pack (get flip) (get flip)",
            "moved",
        ),
        ("_ = Box.Put a; pack a b", "cleanup"),
        ("Put(h) = Box.Put a; pack a b", "moved"),
        (
            "p = &{ v = Box.Put a; }; Put(h) = p.v; Put(i) = p.v; pack h i",
            "moved",
        ),
    ] {
        let err = body(defs, expr).unwrap_err();
        assert!(err.message.contains(reason), "{expr}: {err}");
    }
}

#[test]
fn generic_constructors_keep_the_grants_of_nested_fields() {
    let defs = r"Box = \ (A : $ { 0 }) -> $ { 0 } = #@{} { Put(x : A); };";
    for expr in [
        "put = Box.Put H; Put(h) = put a; pack h b",
        "v = ^ flip { True => flip; False => Bool.True; }; pack a b",
        "v = ^ flip { True => Box.Put Bool flip; False => Box.Put Bool Bool.False; }; Put(tag) = v; pack a b",
        "Put(p) = Box.Put Pair (pack a b); pack p.left p.right",
        "Put(v) = Box.Put (Box H) (Box.Put H a); Put(h) = v; pack h b",
        "r = ^ flip { True => .std.core.Result.Ok H H a; False => .std.core.Result.Err H H a; }; ^ r { Ok(x) => pack x b; Err(y) => pack y b; }",
    ] {
        body(defs, expr).unwrap_or_else(|err| panic!("{expr}: {err}"));
    }
    body("Full = #@{} { One(pair : Pair); Two(first : H)(tag : Bool)(second : H); };",
        "v = ^ flip { True => Full.One (pack a b); False => Full.Two b flip a; }; ^ v { One(p) => p; Two(y, _, x) => pack x y; }").unwrap();
    body(
        "Row = &{ elem : H; }; None = .std.core.Option.None Row;",
        "^ None { None => pack a b; Some(_) => pack a b; }",
    )
    .unwrap();
    body(
        "key = .std.core.NatSym 7; E = #@{} { @{ key }(h : H); };",
        "@{ key }(x) = E.@{ key } a; pack x b",
    )
    .unwrap();
}

#[test]
fn equal_field_types_do_not_make_an_owner_and_a_copy_interchangeable() {
    let source = r"&{ Contract; transfer; } = .std.ownership;
        H = .machine.U32;
        Mark = #@{} { Stamp(v : H)(n : H); };
        run = \ (h : H) -> H = { Stamp(x, tag) = Mark.Stamp h 7; x };
        _ (Contract 0 (H -> H) run) = transfer H run;
        run";
    compiler().check(source.as_bytes()).unwrap();
    for bad in [
        source.replace("; x }", "; tag }"),
        source
            .replace("Stamp(x, tag)", "Stamp(_, tag)")
            .replace("; x }", "; tag }"),
    ] {
        let err = compiler().check(bad.as_bytes()).expect_err("lost owner");
        assert!(
            err.message.contains("cleanup") || err.message.contains("promised ownership"),
            "{err}"
        );
    }
}

#[test]
fn partial_payloads_and_loans_have_no_implicit_transfer() {
    let defs = r"&{ share; inspect; } = .std.ownership;
        lend = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) lend) = share H lend;
        Box = #@{} { Put(x : H); };
        mk = \ (x : H) -> Box = Box.Put x;
        peek = \ (v : Box) -> .machine.U32 = { Put(h) = v; .handles.tag h };
        _ (Contract 0 (Box -> .machine.U32) peek) = inspect Box (.machine.U32) peek;";
    for (expr, reason) in [
        (
            "Put(h) = mk a; Put(i) = mk b; pack h i",
            "no checked ownership contract",
        ),
        (
            "v = Box.Put a; n = peek v; Put(h) = v; pack h b",
            "expected a live shared borrow",
        ),
        (
            "partial = Route.Direct a; pack a b",
            "all stored constructor fields",
        ),
        ("Put(h) = Box.Put (lend a); pack h b", "expected ownership"),
        (
            "v = Route.Direct a b; ^ v { Direct(x, y) => pack x y; Reversed(y, x) => pack x y; }",
            "no tracked payload",
        ),
    ] {
        let err = body(defs, expr).expect_err("untracked payload");
        assert!(err.message.contains(reason), "{expr}: {err}");
    }
}

#[test]
fn a_stored_view_blocks_moves_and_cannot_outlive_its_source() {
    let defs = r"&{ share; } = .std.ownership;
        lend = \ (h : H) -> H = h;
        _ (Contract 0 (H -> H) lend) = share H lend;
        Box = #@{} { Put(x : H); };
        Both = #@{} { Pair(x : H)(y : H); };
        tag = .handles.tag;";
    for expr in [
        "_ = { v = Box.Put (lend a); Put(x) = v; tag x }; pack a b",
        "v = Box.Put (lend a); _ = { Put(x) = v; tag x }; pack a b",
        "v = Both.Pair (lend a) b; moved = { Pair(view, owned) = v; _ = tag view; owned }; pack a moved",
        "v = Box.Put (lend a); Put(_) = v; pack a b",
        "v = Box.Put (lend a); _ = { take = \\ (_ : Bool) -> H = { Put(x) = v; x }; tag (take flip) }; pack a b",
    ] {
        body(defs, expr).unwrap_or_else(|err| panic!("{expr}: {err}"));
    }
    for (expr, reason) in [
        ("v = Box.Put (lend a); pack a b", "live shared"),
        ("v = Box.Put (lend a); Put(x) = v; pack a b", "live shared"),
        ("v = { m = a; Box.Put (lend m) }; pack a b", "escapes"),
        ("v = Route.Direct (lend a) a; pack a b", "live shared"),
        (
            "v = Box.Put (lend a); row = &{ x = v; }; pack a b",
            "live shared",
        ),
        (
            r"v = Box.Put (lend a); take = \ (_ : Bool) -> Box = v; pack a b",
            "live shared",
        ),
        (
            r"get = \ (_ : Bool) -> Box = Box.Put (lend a); v = get flip; pack a b",
            "live shared",
        ),
    ] {
        let err = body(defs, expr).expect_err("view without its owner");
        assert!(err.message.contains(reason), "{expr}: {err}");
    }
}
