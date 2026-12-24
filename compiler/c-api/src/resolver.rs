// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{Bytes, bytes, c_void, read};
use sigmal::{Lookup, ProviderError, ProviderResult};

pub(super) type Offer = unsafe extern "C" fn(*mut c_void, Bytes) -> i32;
type Provider = unsafe extern "C" fn(*mut c_void, i32, Bytes, Bytes, Offer, *mut c_void) -> i32;

#[repr(C)]
pub struct Resolver {
    pub entry_id: Bytes,
    pub lookup: Option<Provider>,
    pub ctx: *mut c_void,
}

type Source<'a> = (Option<&'a str>, Provider, *mut c_void);

// The descriptor and its entry ID remain readable through the request.
pub(super) unsafe fn source<'a>(ptr: *const Resolver) -> Result<Source<'a>, super::Failure> {
    if ptr.is_null() || !ptr.is_aligned() {
        return Err(super::invalid("invalid resolver request"));
    }
    let r = unsafe { &*ptr };
    let entry = unsafe { super::text(r.entry_id)? };
    let lookup = r
        .lookup
        .ok_or_else(|| super::invalid("missing resolver callback"))?;
    Ok(((!entry.is_empty()).then_some(entry), lookup, r.ctx))
}

struct Sink<'a> {
    append: &'a mut dyn FnMut(&[u8]) -> ProviderResult,
    invalid: bool,
}

unsafe extern "C" fn offer(ctx: *mut c_void, chunk: Bytes) -> i32 {
    // The callback contract grants exclusive access for this invocation.
    let sink = unsafe { &mut *ctx.cast::<Sink<'_>>() };
    if !sink.invalid
        && let Ok(data) = unsafe { read(chunk) }
        && (sink.append)(data).is_ok()
    {
        return 0;
    }
    sink.invalid = true;
    4
}

pub(super) unsafe fn fetch(
    lookup: Provider,
    ctx: *mut c_void,
    query: Lookup<'_>,
    append: &mut dyn FnMut(&[u8]) -> ProviderResult,
) -> Result<(), ProviderError> {
    let digits;
    let (kind, key, site) = match query {
        Lookup::Text(s) => (0, s.as_bytes(), &[][..]),
        Lookup::Nat(n) => {
            digits = n.to_le_bytes();
            let len = (u128::BITS - n.leading_zeros()).div_ceil(8) as usize;
            (1, &digits[..len], &[][..])
        }
        Lookup::WideNat(digits) => (1, digits, &[][..]),
        Lookup::Bytes(b) => (2, b, &[][..]),
        Lookup::Local { producer, site } => (3, producer.unwrap_or("").as_bytes(), site),
        Lookup::Read(id) => (4, id.as_bytes(), &[][..]),
    };
    supply(append, |offer, sink| unsafe {
        lookup(ctx, kind, bytes(key), bytes(site), offer, sink)
    })
}

pub(super) fn supply(
    append: &mut dyn FnMut(&[u8]) -> ProviderResult,
    send: impl FnOnce(Offer, *mut c_void) -> i32,
) -> ProviderResult {
    let mut sink = Sink {
        append,
        invalid: false,
    };
    let status = send(offer, (&raw mut sink).cast());
    match (status, sink.invalid) {
        (0, false) => Ok(()),
        (3, false) => Err(ProviderError::Missing),
        _ => Err(ProviderError::Failed),
    }
}
