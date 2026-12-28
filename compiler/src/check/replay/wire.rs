// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{Kernel, Op, resolver};
use crate::{Diagnostic, ErrorKind, PackageProvider, ProviderError};
use alloc::{borrow::ToOwned, format, string::String, vec, vec::Vec};

include!("../../../../book/src/examples/cbor-items.rs");
include!("../../../../book/src/examples/package-scope.rs");
include!("../../../../book/src/examples/package-digest.rs");
include!("../../../../book/src/examples/package-link.rs");

pub(in crate::check) fn digest(bytes: &[u8]) -> [u8; 32] {
    sha256(bytes)
}

pub(super) fn serialize(package: &Item) -> Vec<u8> {
    let mut bytes = Vec::new();
    encode(package, &mut bytes);
    bytes
}

// DECISION(2026-12-28): Relocate claim terms by form. Why: a natural-symbol key can also be [1, n]. Rejected: walking every nested array (it would rewrite keys as definitions).
fn import_claim(claim: &mut Item) -> crate::Result<()> {
    fn entries<'a>(item: &'a mut Item, pending: &mut Vec<&'a mut Item>) -> crate::Result<()> {
        let Array(rows) = item else {
            return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
        };
        for row in rows {
            let Array(fields) = row else {
                return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
            };
            let [_, value] = fields.as_mut_slice() else {
                return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
            };
            pending.push(value);
        }
        Ok(())
    }
    fn terms<'a>(item: &'a mut Item, pending: &mut Vec<&'a mut Item>) -> crate::Result<()> {
        let Array(items) = item else {
            return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
        };
        pending.extend(items.iter_mut());
        Ok(())
    }

    let mut pending = vec![claim];
    while let Some(term) = pending.pop() {
        let Array(fields) = term else { continue };
        let tag = match fields.first() {
            Some(Uint(tag)) => Some(*tag),
            _ => None,
        };
        match tag {
            Some(19) => {} // Literal payloads are not terms.
            Some(tag @ (1 | 10 | 11 | 12)) => {
                fields[0] = Uint(match tag {
                    1 => 16,
                    10 => 14,
                    11 => 15,
                    _ => 17,
                });
                fields.insert(1, Uint(0));
                if tag == 12 {
                    let split = fields
                        .len()
                        .checked_sub(5)
                        .ok_or_else(|| Diagnostic::new(0..0, "invalid proof-library claim"))?;
                    let (_, tail) = fields.split_at_mut(split);
                    let [parameters, motive, branches, indices, scrutinee] = tail else {
                        return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
                    };
                    pending.push(scrutinee);
                    terms(indices, &mut pending)?;
                    entries(branches, &mut pending)?;
                    pending.push(motive);
                    terms(parameters, &mut pending)?;
                }
            }
            Some(7) => {
                let [_, rows] = fields.as_mut_slice() else {
                    return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
                };
                entries(rows, &mut pending)?;
            }
            Some(8) => {
                let [_, ty, rows] = fields.as_mut_slice() else {
                    return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
                };
                entries(rows, &mut pending)?;
                pending.push(ty);
            }
            Some(9) => {
                let [_, record, _] = fields.as_mut_slice() else {
                    return Err(Diagnostic::new(0..0, "invalid proof-library claim"));
                };
                pending.push(record);
            }
            Some(_) => pending.extend(fields.iter_mut().skip(1)),
            None => pending.extend(fields.iter_mut()),
        }
    }
    Ok(())
}

// The library's final judgment repeats the type of its last definition and
// refers directly to it. Replaying the reference checks that same judgment.
pub(super) fn reference(bytes: &[u8], kernel: &mut Kernel) -> crate::Result<Vec<u8>> {
    kernel.spend(bytes.len())?;
    let mut input = decode(bytes).map_err(LinkError::from)?;
    let c = validate(&input, &[]).map_err(LinkError::from)?;
    let expected = || Diagnostic::new(0..0, "expected an exported proof-library definition");
    let index = c.definitions.len().checked_sub(1).ok_or_else(expected)?;
    let export_slot = u64::try_from(index).map_err(|_| expected())?;
    let Array(def) = &c.definitions[index] else {
        return Err(expected());
    };
    if def.len() != 2
        || !matches!(list(c.evidence), Ok([Uint(1), Uint(slot)]) if *slot == export_slot)
        || serialize(&def[0]) != serialize(c.claim)
    {
        return Err(expected());
    }

    let Array(root) = &mut input else {
        return Err(expected());
    };
    let [_, _, _, imports, families, definitions, claim, evidence] = root.as_mut_slice() else {
        return Err(expected());
    };
    *imports = Array(vec![Bytes(sha256(bytes).to_vec())]);
    *families = Array(vec![]);
    *definitions = Array(vec![]);
    *evidence = Array(vec![Uint(16), Uint(0), Uint(export_slot)]);
    import_claim(claim)?;
    Ok(serialize(&input))
}

impl From<LinkError> for Diagnostic {
    fn from(error: LinkError) -> Self {
        let kind = match &error {
            LinkError::Invalid(message)
                if matches!(message.as_str(), DEPTH_EXHAUSTED | ARRAY_EXHAUSTED) =>
            {
                ErrorKind::Limit
            }
            LinkError::Invalid(_) => ErrorKind::Invalid,
            LinkError::Site(_) => ErrorKind::Unsupported,
            LinkError::Mismatch(_) => ErrorKind::ProviderFailed,
        };
        Diagnostic {
            kind,
            ..Diagnostic::new(0..0, String::from(error))
        }
    }
}

pub(super) fn parse(
    bytes: &[u8],
    provider: &mut PackageProvider<'_>,
    kernel: &mut Kernel,
    source_bytes: usize,
    remaining: &mut usize,
) -> crate::Result<Joined> {
    kernel.spend(bytes.len())?;
    let input = decode(bytes).map_err(LinkError::from)?;
    let c = contents(&input).map_err(LinkError::from)?;
    if c.profile != "first" {
        return Err(Diagnostic::unsupported("replay requires the first profile"));
    }
    if c.imports.is_empty() {
        return Ok(Joined {
            package: input,
            import_terms: Vec::new(),
        });
    }
    join(bytes, input, |hash| {
        let chunked = resolver::collect(
            remaining,
            source_bytes,
            false,
            |offer| provider(hash, offer),
            |status| {
                let (kind, reason) = match status {
                    ProviderError::Missing => (ErrorKind::InputMissing, "missing proof import"),
                    ProviderError::Failed => {
                        (ErrorKind::ProviderFailed, "cannot read proof import")
                    }
                };
                Diagnostic {
                    kind,
                    ..Diagnostic::new(0..0, format!("{reason} {}", digest_text(hash)))
                }
            },
        )?;
        kernel.spend(chunked.len())?;
        Ok(chunked)
    })
}

#[test]
fn open_keys_need_a_scoped_binder_and_version_seven() {
    let key = Array(vec![Uint(4), Uint(0)]);
    let scope = Scope {
        families: &[],
        visible: 0,
        definitions: 0,
        locals: 1,
        first_version: 7,
    };
    assert!(scoped_key(&key, scope, true).is_ok());
    assert!(scoped_key(&key, Scope { locals: 0, ..scope }, true).is_err());
    assert!(
        scoped_key(
            &key,
            Scope {
                first_version: 6,
                ..scope
            },
            true
        )
        .is_err()
    );
    assert!(scoped_key(&key, scope, false).is_err());
}
