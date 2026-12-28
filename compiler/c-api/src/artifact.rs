// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{
    Binding, Bindings, Bytes, Failure, Receiver, Request, Resolver, bytes, diag, execute, invalid,
    read, respond, run,
};
use alloc::{alloc::alloc, boxed::Box};
use core::{alloc::Layout, ffi::c_void, ptr};
use sigmal::Artifact;

type Accept = unsafe extern "C" fn(*mut c_void, Bytes) -> i32;

#[repr(C)]
pub struct Delivery {
    out: *mut *mut Artifact,
    accept: Option<Accept>,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
}

// A failed request drops this box. Publishing it after success cannot allocate.
fn reserve() -> Result<Box<Artifact>, Failure> {
    let handle = unsafe { alloc(Layout::new::<Artifact>()).cast::<Artifact>() };
    if handle.is_null() {
        return Err(invalid("cannot allocate artifact handle"));
    }
    // The global allocator and layout match Box<Artifact> exactly.
    unsafe {
        handle.write(Artifact::default());
        Ok(Box::from_raw(handle))
    }
}

// DECISION(2026-12-28): Publish the program tag after delivery. Why: a declined callback leaves the result slot unchanged. Rejected: publishing first (failure would expose an outcome).
/// Evaluate a checked pure byte-list function from caller-owned source and input.
///
/// # Safety
/// Follow sigmal.h. The result slot is writable and disjoint from the output
/// slot, inputs, resolver, and callbacks. Callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_eval_program_into(
    source: Bytes,
    resolver: *const Resolver,
    input: Bytes,
    is_err: *mut i32,
    delivery: Delivery,
) -> i32 {
    let Delivery {
        out,
        accept,
        diagnostic,
        ctx,
    } = delivery;
    if !out.is_null() && out.is_aligned() {
        unsafe { out.write(ptr::null_mut()) };
    }
    let Some(report) = diagnostic else { return 5 };
    let job = || {
        if is_err.is_null() || !is_err.is_aligned() {
            return Err(invalid("invalid program result slot"));
        }
        if !out.is_aligned() {
            return Err(invalid("misaligned artifact output slot"));
        }
        let owned = match (out.is_null(), accept) {
            (false, None) => true,
            (true, Some(_)) => false,
            _ => return Err(invalid("select exactly one artifact destination")),
        };
        let source = unsafe { read(source) }.map_err(invalid)?;
        let input = unsafe { read(input) }.map_err(invalid)?;
        let compiler = sigmal::Compiler::new();
        let checked = if resolver.is_null() {
            compiler.check(source)
        } else {
            let (entry, lookup, ctx) = unsafe { super::resolver::source(resolver)? };
            compiler.check_with(source, entry, |query, offer| unsafe {
                super::resolver::fetch(lookup, ctx, query, offer)
            })
        }
        .map_err(diag)?;
        let (error, payload) = match checked.eval_program(input).map_err(diag)? {
            Ok(payload) => (false, payload),
            Err(payload) => (true, payload),
        };
        let output = Artifact::from(payload);
        if owned {
            let mut handle = reserve()?;
            *handle = output;
            unsafe { out.write(Box::into_raw(handle)) };
        } else if let Some(accept) = accept {
            output.deliver(|data| {
                if unsafe { accept(ctx, bytes(data)) } == 0 {
                    Ok(())
                } else {
                    Err(invalid("artifact delivery declined"))
                }
            })?;
        }
        unsafe { is_err.write(i32::from(error)) };
        Ok(())
    };
    unsafe { respond(report, ctx, job) }
}

/// Build with either borrowed or owned artifact delivery.
///
/// # Safety
/// See sigmal.h. The output slot must be fresh, aligned and exclusively
/// writable through return. All callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_into(
    request: *const Request,
    resolver: *const Resolver,
    bindings: *const Binding,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = (count != 0).then_some((Bindings::Operations(bindings), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Resolve checked values by their logical unit IDs.
///
/// # Safety
/// Follow [sigmal_build_into]. Keep the table, IDs and packages readable
/// and unchanged through return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_with_evidence_into(
    request: *const Request,
    resolver: *const Resolver,
    evidence: *const super::Evidence,
    count: usize,
    delivery: Delivery,
) -> i32 {
    unsafe {
        sigmal_build_with_packages_into(
            request,
            resolver,
            evidence,
            count,
            None,
            ptr::null_mut(),
            delivery,
        )
    }
}

/// Supply digest-pinned imports for the evidence of source dependencies.
///
/// # Safety
/// Follow [sigmal_build_with_evidence_into]. The reader and context must
/// remain valid until return. Follow the offer rules in sigmal.h.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_with_packages_into(
    request: *const Request,
    resolver: *const Resolver,
    evidence: *const super::Evidence,
    count: usize,
    read_package: Option<super::ReadPackage>,
    provider_ctx: *mut c_void,
    delivery: Delivery,
) -> i32 {
    unsafe {
        sigmal_build_with_interfaces_into(
            request,
            resolver,
            evidence,
            count,
            ptr::null(),
            0,
            read_package,
            provider_ctx,
            delivery,
        )
    }
}

/// Check selected producers against their saved interfaces.
///
/// # Safety
/// Follow [sigmal_build_with_packages_into] for both input tables.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_with_interfaces_into(
    request: *const Request,
    resolver: *const Resolver,
    evidence: *const super::Evidence,
    count: usize,
    interfaces: *const super::Evidence,
    interface_count: usize,
    read_package: Option<super::ReadPackage>,
    provider_ctx: *mut c_void,
    delivery: Delivery,
) -> i32 {
    let inputs = super::EvidenceInputs {
        entries: evidence,
        count,
        interfaces,
        interface_count,
        reader: read_package,
        ctx: provider_ctx,
    };
    unsafe { build_into(request, resolver, None, None, Some(inputs), delivery) }
}

/// Select scalar, byte-fold and buffered Nat functions from a checked record, or relink named exports.
///
/// # Safety
/// Follow the requirements of [`sigmal_build_into`]. The field table, names
/// and signature bytes must remain readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_exports_into(
    request: *const Request,
    resolver: *const Resolver,
    fields: *const super::FieldExport,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Exports(fields), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Bind each selected field to its own operation record.
///
/// # Safety
/// As for [sigmal_build_exports_into]. Each nested operation table and
/// its names and signatures must remain readable through return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_bound_exports_into(
    request: *const Request,
    resolver: *const Resolver,
    fields: *const super::BoundFieldExport,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::BoundExports(fields), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Bind a continuation-based entry with explicit scalar signatures.
///
/// # Safety
/// Follow the requirements of [`sigmal_build_into`]. The binding table, keys
/// and signature bytes must remain readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_typed_into(
    request: *const Request,
    resolver: *const Resolver,
    signature: Bytes,
    bindings: *const super::TypedBinding,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Typed(signature, bindings), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a pure entry with explicit scalar argument and result types.
///
/// # Safety
/// Follow the requirements of [`sigmal_build_into`]. The signature bytes
/// must remain readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_scalars_into(
    request: *const Request,
    resolver: *const Resolver,
    signature: Bytes,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Scalars(signature.ptr), signature.len));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a pure entry with flat C records on x86-64 System V or wasm32.
///
/// # Safety
/// Follow the requirements of [`sigmal_build_into`]. Keep the type table,
/// nested field tables, and field keys readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_c_records_into(
    request: *const Request,
    resolver: *const Resolver,
    types: *const super::CType,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::CRecords(types), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a checked variant fold with caller-owned node and scratch buffers.
///
/// # Safety
/// Follow [`sigmal_build_into`]. Keep the constructor table and every key and
/// field byte range readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_variants_into(
    request: *const Request,
    resolver: *const Resolver,
    cases: *const super::VariantCase,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Variants(cases, Some(0)), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a checked variant fold to a described machine scalar result.
///
/// # Safety
/// Follow [`sigmal_build_variants_into`]. The result tag must name a scalar
/// other than Unit, and the generated entry writes through that C type.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_variant_scalars_into(
    request: *const Request,
    resolver: *const Resolver,
    cases: *const super::VariantCase,
    count: usize,
    result: u8,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Variants(cases, Some(result)), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a checked variant producer using the same constructor table.
///
/// # Safety
/// Follow [`sigmal_build_variants_into`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_variant_results_into(
    request: *const Request,
    resolver: *const Resolver,
    cases: *const super::VariantCase,
    count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((Bindings::Variants(cases, None), count));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

/// Build a checked variant producer with independent input and output tags.
///
/// # Safety
/// Follow [`sigmal_build_variant_results_into`] for both case tables.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_variant_maps_into(
    request: *const Request,
    resolver: *const Resolver,
    input_cases: *const super::VariantCase,
    input_count: usize,
    output_cases: *const super::VariantCase,
    output_count: usize,
    delivery: Delivery,
) -> i32 {
    let table = Some((
        Bindings::VariantMap(input_cases, output_cases, output_count),
        input_count,
    ));
    unsafe { build_into(request, resolver, table, None, None, delivery) }
}

type ReadObject =
    unsafe extern "C" fn(*mut c_void, Bytes, super::resolver::Offer, *mut c_void) -> i32;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct LinkOptions {
    pub read_object: Option<ReadObject>,
    pub ctx: *mut c_void,
    pub provider_bytes: usize,
    pub output_bytes: usize,
    bindings: *const Binding,
    binding_count: usize,
    signature: Bytes,
}

/// Link a fresh entry, a byte fold or saved objects with per-request limits.
///
/// # Safety
/// Follow sigmal.h. Objects from buffers and callbacks must come from trusted
/// toolchains. Providers must return normally and obey the chunk lifetimes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_link_into(
    request: *const Request,
    resolver: *const Resolver,
    options: LinkOptions,
    delivery: Delivery,
) -> i32 {
    let table = if options.signature.len != 0 {
        Some((
            Bindings::Scalars(options.signature.ptr),
            options.signature.len,
        ))
    } else {
        (options.binding_count != 0).then_some((
            Bindings::Operations(options.bindings),
            options.binding_count,
        ))
    };
    unsafe { build_into(request, resolver, table, Some(options), None, delivery) }
}

unsafe fn build_into(
    request: *const Request,
    resolver: *const Resolver,
    table: Option<(Bindings, usize)>,
    options: Option<LinkOptions>,
    evidence: Option<super::EvidenceInputs>,
    delivery: Delivery,
) -> i32 {
    let Delivery {
        out,
        accept,
        diagnostic,
        ctx,
    } = delivery;
    if !out.is_null() && out.is_aligned() {
        unsafe { out.write(ptr::null_mut()) };
    }
    let Some(report) = diagnostic else { return 5 };
    let job = |request: Request| {
        if !out.is_aligned() {
            return Err(invalid("misaligned artifact output slot"));
        }
        if let Some(opts) = options {
            if !matches!(request.operation, 3 | 4 | 7) {
                return Err(invalid("expected a link operation"));
            }
            if opts.binding_count != 0 && opts.signature.len != 0 {
                return Err(invalid("choose operations or a scalar signature"));
            }
        }
        let owner = match (request.operation, out.is_null(), accept) {
            (0, true, None) => None,
            (0, _, _) => return Err(invalid("a check takes no output destination")),
            (_, false, None) => Some(reserve()?),
            (_, true, Some(_)) => None,
            _ => return Err(invalid("select exactly one artifact destination")),
        };
        let inputs = (!resolver.is_null()).then_some(resolver);
        let output = unsafe { run(request, table, inputs, options, evidence)? };
        if let Some(mut handle) = owner {
            *handle = output;
            unsafe { out.write(Box::into_raw(handle)) };
        } else if let Some(accept) = accept {
            output.deliver(|data| {
                if unsafe { accept(ctx, bytes(data)) } == 0 {
                    Ok(())
                } else {
                    Err(invalid("artifact delivery declined"))
                }
            })?;
        }
        Ok(())
    };
    unsafe { execute(request, report, ctx, job) }
}

/// Lend the entire result until release.
///
/// # Safety
/// Pass null or a live handle from this library. The writable length must be
/// aligned and disjoint from the handle and the artifact.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_artifact_view(
    artifact: *const Artifact,
    length: *mut usize,
) -> *const u8 {
    let view = bytes(unsafe { artifact.as_ref() }.map_or(&[], Artifact::as_bytes));
    unsafe { length.write(view.len) };
    view.ptr
}

/// # Safety
/// Pass null or a live handle exactly once, after all readers finish.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_artifact_release(artifact: *mut Artifact) {
    if !artifact.is_null() {
        unsafe { drop(Box::from_raw(artifact)) };
    }
}
