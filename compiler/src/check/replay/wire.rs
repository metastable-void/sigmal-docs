// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{Kernel, resolver};
use crate::{Diagnostic, ErrorKind, PackageProvider, ProviderError};
use alloc::{borrow::ToOwned, format, string::String, vec, vec::Vec};

include!("../../../../book/src/examples/cbor-items.rs");
include!("../../../../book/src/examples/package-scope.rs");
include!("../../../../book/src/examples/package-digest.rs");
include!("../../../../book/src/examples/package-link.rs");

pub(super) fn serialize(package: &Item) -> Vec<u8> {
    let mut bytes = Vec::new();
    encode(package, &mut bytes);
    bytes
}

impl From<LinkError> for Diagnostic {
    fn from(error: LinkError) -> Self {
        let kind = match &error {
            LinkError::Invalid(message) if message == DEPTH_EXHAUSTED => ErrorKind::Limit,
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
    provider: Option<&mut PackageProvider<'_>>,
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
    let provider = provider.ok_or_else(|| {
        Diagnostic::unsupported("unit evidence must be a closed package without imports")
    })?;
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
