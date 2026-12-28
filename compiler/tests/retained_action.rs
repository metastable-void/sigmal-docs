// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, Diagnostic};

const HANDLES: &str = include_str!("../../book/src/examples/handles.sigmal");
const ACTION: &str = include_str!("../../book/src/examples/retained-action.sigmal");
const CLIENT: &str = include_str!("../../book/src/examples/use-retained-action.sigmal");

fn check(action: &str, client: &str) -> Result<sigmal::Checked, Diagnostic> {
    let mut compiler = Compiler::new();
    compiler.add_unit("handles", HANDLES.as_bytes())?;
    compiler.add_unit("action", action.as_bytes())?;
    compiler.check(client.as_bytes())
}

#[test]
fn a_record_action_keeps_its_exclusive_loan_until_release() {
    check(ACTION, CLIENT).unwrap();
    let shared = ACTION.replace("Access.Exclusive", "Access.Shared");
    assert_ne!(shared, ACTION);
    check(&shared, CLIENT).unwrap();
    for body in ["a = make h; pass h", "a = make h; b = a; pass h"] {
        let source = CLIENT.replace("seen = { a = make h; tag a.target };\n    pass h", body);
        assert_ne!(source, CLIENT);
        let err = check(ACTION, &source).unwrap_err();
        assert!(err.message.contains("exclusive"), "{body}: {err}");
    }
    let escaping = CLIENT.replace(
        "seen = { a = make h; tag a.target };\n    pass h",
        "view = { a = make h; a.target };\n    pass h",
    );
    assert_ne!(escaping, CLIENT);
    let err = check(ACTION, &escaping).unwrap_err();
    assert!(err.message.contains("live shared view"), "{err}");
}

#[test]
fn a_record_action_must_contain_only_the_promised_loan_and_copied_fields() {
    let fabricated = ACTION
        .replace(
            "Action = &@{} { target : H; value : U32; };",
            "Action = &@{} { target : H; other : H; };",
        )
        .replace(
            "&{ target = h; value = 7; }",
            "&{ target = h; other = &{ number = 9; }; }",
        );
    assert_ne!(fabricated, ACTION);
    let err = check(&fabricated, ".action").unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");

    let missing = ACTION
        .replace(
            "Action = &@{} { target : H; value : U32; };",
            "Action = &@{} { value : U32; };",
        )
        .replace("&{ target = h; value = 7; }", "&{ value = 7; }");
    assert_ne!(missing, ACTION);
    let err = check(&missing, ".action").unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");

    let scalar_result = ACTION
        .replace(
            "Action = &@{} { target : H; value : U32; };",
            "Action = U32;",
        )
        .replace("&{ target = h; value = 7; }", "7");
    assert_ne!(scalar_result, ACTION);
    let err = check(&scalar_result, ".action").unwrap_err();
    assert!(err.message.contains("record holding it"), "{err}");

    let wrong_source = ACTION
        .replace("(h : H) -> Action", "(h : H) (other : H) -> Action")
        .replace("target = h;", "target = other;")
        .replace("(H -> Action)", "(H -> H -> Action)")
        .replace(
            "(List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use))",
            "(List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) \
                (List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole) (List.Nil Use)))",
        );
    assert_ne!(wrong_source, ACTION);
    let err = check(&wrong_source, ".action").unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");

    let weaker_promise = ACTION.replace("access = Access.Exclusive", "access = Access.Shared");
    assert_ne!(weaker_promise, ACTION);
    let err = check(&weaker_promise, ".action").unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");

    let same_type = ACTION
        .replace(
            "(h : H) -> Action = &{ target = h; value = 7; }",
            "(h : Action) -> Action = &{ target = h.target; value = 9; }",
        )
        .replace("(H -> Action)", "(Action -> Action)")
        .replace("Access.Exclusive", "Access.Shared");
    assert_ne!(same_type, ACTION);
    let err = check(&same_type, ".action").unwrap_err();
    assert!(err.message.contains("promised ownership"), "{err}");
}

#[test]
fn a_record_result_cannot_narrow_a_loan_it_still_holds_whole() {
    let source = r"&{ Contract; Use; Access; Extent; Until; Outcome; Loan; Entries; } = .std.ownership;
&{ List; Nat; Option; Vec; } = .std.core;
&{ U8; U32; } = .machine;
Packet = &@{} { bytes : Vec U8 8; n : U32; };
held : Outcome = &{
    retains = List.Cons Loan
        &{ from = 0; access = Access.Exclusive; until = Until.Release;
           narrowed = Option.Some Extent (Extent.Bytes 1 2); }
        (List.Nil Loan);
    keeps = List.Nil Nat;
};
done : Outcome = &{ retains = List.Nil Loan; keeps = List.Nil Nat; };
mk = \ (v : Vec U8 8) (s : Nat) (c : Nat) -> Packet = &{ bytes = v; n = 7; };
T = Vec U8 8 -> Nat -> Nat -> Packet;
_ (Contract 0 T mk) = Contract.Publish 0 T mk
    (List.Cons Use (Use.Borrow Access.Exclusive Extent.Whole)
        (List.Cons Use Use.Copy (List.Cons Use Use.Copy (List.Nil Use))))
    held done Entries.NoCallbacks;
mk";
    let err = match Compiler::new().check(source.as_bytes()) {
        Ok(_) => panic!("a record must not narrow its live whole-vector loan"),
        Err(err) => err,
    };
    assert!(err.message.contains("record result cannot narrow"), "{err}");
}
