// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use crate::Diagnostic;
use alloc::{string::String, vec, vec::Vec};

include!("../../../../book/src/examples/cbor-items.rs");
include!("../../../../book/src/examples/package-scope.rs");

pub(super) fn parse(bytes: &[u8]) -> crate::Result<Item> {
    let input = decode(bytes).map_err(|message| {
        if message == DEPTH_EXHAUSTED {
            Diagnostic::limit(message)
        } else {
            Diagnostic::new(0..0, message)
        }
    })?;
    let c = contents(&input).map_err(|e| Diagnostic::new(0..0, e))?;
    if c.imports
        .iter()
        .any(|x| !matches!(x, Bytes(digest) if digest.len()==32))
    {
        return Err(Diagnostic::new(0..0, "expected a 32-byte import digest"));
    }
    if c.profile != "first" || !c.imports.is_empty() {
        return Err(Diagnostic::unsupported(
            "replay requires a closed package with the first profile",
        ));
    }
    Ok(input)
}

pub(super) fn scoped(input: &Item) -> crate::Result<Contents<'_>> {
    validate(input, &[]).map_err(|e| Diagnostic::new(0..0, e))
}
