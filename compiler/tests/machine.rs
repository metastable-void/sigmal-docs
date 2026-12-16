// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind};

const DELTA: &str = include_str!("../../book/src/examples/store-delta.sigmal");
const SECOND: &str = include_str!("../../book/src/examples/read-second.sigmal");
const PROOF: &[u8] = include_bytes!("../../book/src/examples/machine-proof.sigmal");

fn model(delta: &str, second: &str) -> Compiler {
    let mut compiler = Compiler::new();
    compiler.add_unit("delta", delta.as_bytes()).unwrap();
    compiler.add_unit("second", second.as_bytes()).unwrap();
    compiler
}

#[test]
fn both_read_results_and_state_changes_matter() {
    model(DELTA, SECOND).check(PROOF).unwrap();
    for wrong in [
        DELTA.replace("ram.store 0", "ram.store 1"),
        DELTA.replace("(widen after)", "(widen before)"),
    ] {
        let error = model(&wrong, SECOND).check(PROOF).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(&PROOF[error.span], b"Eq.Refl Result (run 4 (initial old))");
    }
    for body in [
        "take done",
        r"take \ (v : U32) -> R = take \ (_ : U32) -> R = done v",
    ] {
        let wrong = SECOND.replace(r"take \ (_ : U32) -> R = take done", body);
        let error = model(DELTA, &wrong).check(PROOF).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert_eq!(&PROOF[error.span], b"Eq.Refl Seen (consume a b 0)");
    }
}
