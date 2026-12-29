// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::{
    Binding, Bindings, Bytes, Failure, Receiver, Request, Resolver, bytes, diag, execute, invalid,
    read, respond, run, table,
};
use alloc::{alloc::alloc, boxed::Box};
use core::{alloc::Layout, ffi::c_void, ptr};
use sigmal::{Artifact, Checked, RetainedSession};

type Accept = unsafe extern "C" fn(*mut c_void, Bytes) -> i32;

#[repr(C)]
pub struct Delivery {
    out: *mut *mut Artifact,
    accept: Option<Accept>,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
}

// A failed request drops this box. Publishing it after success cannot allocate.
fn reserve<T>(value: T, message: &'static str) -> Result<Box<T>, Failure> {
    let handle = unsafe { alloc(Layout::new::<T>()).cast::<T>() };
    if handle.is_null() {
        return Err(invalid(message));
    }
    // The global allocator and layout match Box<T> exactly.
    unsafe {
        handle.write(value);
        Ok(Box::from_raw(handle))
    }
}

fn check_program(source: &[u8], resolver: *const Resolver) -> Result<Checked, Failure> {
    let compiler = sigmal::Compiler::new();
    if resolver.is_null() {
        compiler.check(source).map_err(diag)
    } else {
        let (entry, lookup, ctx) = unsafe { super::resolver::source(resolver)? };
        compiler
            .check_with(source, entry, |query, offer| unsafe {
                super::resolver::fetch(lookup, ctx, query, offer)
            })
            .map_err(diag)
    }
}

fn destination(
    is_err: *mut i32,
    out: *mut *mut Artifact,
    accept: Option<Accept>,
) -> Result<bool, Failure> {
    if is_err.is_null() || !is_err.is_aligned() {
        return Err(invalid("invalid program result slot"));
    }
    if !out.is_aligned() {
        return Err(invalid("misaligned artifact output slot"));
    }
    match (out.is_null(), accept) {
        (false, None) => Ok(true),
        (true, Some(_)) => Ok(false),
        _ => Err(invalid("select exactly one artifact destination")),
    }
}

fn eval_checked(
    checked: &Checked,
    input: &[u8],
    words: &[u32],
) -> Result<(bool, Artifact), Failure> {
    let (error, payload) = match checked
        .eval_program_with_words(input, words)
        .map_err(diag)?
    {
        Ok(payload) => (false, payload),
        Err(payload) => (true, payload),
    };
    Ok((error, Artifact::from(payload)))
}

// DECISION(2026-12-28): Publish the program tag after delivery. Why: a declined callback leaves the result slot unchanged. Rejected: publishing first (failure would expose an outcome).
fn publish_eval(
    (error, output): (bool, Artifact),
    is_err: *mut i32,
    out: *mut *mut Artifact,
    accept: Option<Accept>,
    ctx: *mut c_void,
    owned: bool,
) -> Result<(), Failure> {
    if owned {
        let handle = reserve(output, "cannot allocate artifact handle")?;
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
}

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
    unsafe {
        sigmal_eval_program_words_into(source, resolver, input, ptr::null(), 0, is_err, delivery)
    }
}

/// Evaluate a checked pure byte-list function with trailing U32 arguments.
///
/// # Safety
/// Follow sigmal.h. The word range must be readable through return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_eval_program_words_into(
    source: Bytes,
    resolver: *const Resolver,
    input: Bytes,
    words: *const u32,
    word_count: usize,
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
        let owned = destination(is_err, out, accept)?;
        let source = unsafe { read(source) }.map_err(invalid)?;
        let input = unsafe { read(input) }.map_err(invalid)?;
        let words = unsafe { table(words, word_count) }?;
        let checked = check_program(source, resolver)?;
        let result = eval_checked(&checked, input, words)?;
        publish_eval(result, is_err, out, accept, ctx, owned)
    };
    unsafe { respond(report, ctx, job) }
}

/// Check a pure byte-list function once for later evaluations.
///
/// # Safety
/// Follow sigmal.h. The output slot must be writable and disjoint from the
/// source and resolver. Callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_program_open(
    source: Bytes,
    resolver: *const Resolver,
    out: *mut *mut Checked,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe { sigmal_program_open_words(source, resolver, 0, out, diagnostic, ctx) }
}

/// Check a byte-list function with trailing U32 parameters once for later evaluation.
///
/// # Safety
/// Follow sigmal.h. The output slot must be writable and disjoint from source and resolver.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_program_open_words(
    source: Bytes,
    resolver: *const Resolver,
    word_count: usize,
    out: *mut *mut Checked,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    if !out.is_null() && out.is_aligned() {
        unsafe { out.write(ptr::null_mut()) };
    }
    let Some(report) = diagnostic else { return 5 };
    let job = || {
        if out.is_null() || !out.is_aligned() {
            return Err(invalid("invalid program handle slot"));
        }
        let source = unsafe { read(source) }.map_err(invalid)?;
        let checked = check_program(source, resolver)?;
        checked
            .validate_pure_program_with_words(word_count)
            .map_err(diag)?;
        let handle = reserve(checked, "cannot allocate program handle")?;
        unsafe { out.write(Box::into_raw(handle)) };
        Ok(())
    };
    unsafe { respond(report, ctx, job) }
}

/// Evaluate a program opened by sigmal_program_open.
///
/// # Safety
/// Follow sigmal.h. The handle must remain live and on its opening thread
/// through return. Callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_program_eval_into(
    program: *const Checked,
    input: Bytes,
    is_err: *mut i32,
    delivery: Delivery,
) -> i32 {
    unsafe { sigmal_program_eval_words_into(program, input, ptr::null(), 0, is_err, delivery) }
}

/// Evaluate a checked program with trailing U32 arguments.
///
/// # Safety
/// Follow sigmal.h. The handle and word range must remain live through return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_program_eval_words_into(
    program: *const Checked,
    input: Bytes,
    words: *const u32,
    word_count: usize,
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
        let owned = destination(is_err, out, accept)?;
        let input = unsafe { read(input) }.map_err(invalid)?;
        let words = unsafe { table(words, word_count) }?;
        if program.is_null() || !program.is_aligned() {
            return Err(invalid("invalid program handle"));
        }
        let result = eval_checked(unsafe { &*program }, input, words)?;
        publish_eval(result, is_err, out, accept, ctx, owned)
    };
    unsafe { respond(report, ctx, job) }
}

/// # Safety
/// Pass null or a live handle exactly once on the thread that opened it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_program_release(program: *mut Checked) {
    if !program.is_null() {
        unsafe { drop(Box::from_raw(program)) };
    }
}

/// Check a retained pure session once, then keep its state in an owned handle.
///
/// # Safety
/// Follow sigmal.h. The output slot must be writable and disjoint from the
/// source and resolver. Callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_session_open(
    source: Bytes,
    resolver: *const Resolver,
    out: *mut *mut RetainedSession,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    if !out.is_null() && out.is_aligned() {
        unsafe { out.write(ptr::null_mut()) };
    }
    let Some(report) = diagnostic else { return 5 };
    let job = || {
        if out.is_null() || !out.is_aligned() {
            return Err(invalid("invalid session handle slot"));
        }
        let source = unsafe { read(source) }.map_err(invalid)?;
        let checked = check_program(source, resolver)?;
        let session = RetainedSession::new(&checked).map_err(diag)?;
        let handle = reserve(session, "cannot allocate session handle")?;
        unsafe { out.write(Box::into_raw(handle)) };
        Ok(())
    };
    unsafe { respond(report, ctx, job) }
}

/// Evaluate one retained step and return its owned output artifact.
///
/// # Safety
/// Follow sigmal.h. The handle must stay live on its opening thread and must
/// not be entered again or released by a callback through return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_session_step(
    session: *mut RetainedSession,
    input: Bytes,
    is_err: *mut i32,
    out: *mut *mut Artifact,
    diagnostic: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    if !out.is_null() && out.is_aligned() {
        unsafe { out.write(ptr::null_mut()) };
    }
    let Some(report) = diagnostic else { return 5 };
    let job = || {
        destination(is_err, out, None)?;
        if session.is_null() || !session.is_aligned() {
            return Err(invalid("invalid session handle"));
        }
        let input = unsafe { read(input) }.map_err(invalid)?;
        // DECISION(2026-12-29): Reserve the output handle before stepping. Why: failed allocation must leave the retained state unchanged. Rejected: allocate afterward (would lose an undelivered result).
        let mut handle = reserve(Artifact::default(), "cannot allocate artifact handle")?;
        let (error, payload) = match unsafe { &mut *session }.step(input).map_err(diag)? {
            Ok(bytes) => (false, bytes),
            Err(bytes) => (true, bytes),
        };
        *handle = Artifact::from(payload);
        unsafe {
            out.write(Box::into_raw(handle));
            is_err.write(i32::from(error));
        }
        Ok(())
    };
    unsafe { respond(report, ctx, job) }
}

/// # Safety
/// Pass null or a live handle exactly once on the thread that opened it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_session_release(session: *mut RetainedSession) {
    if !session.is_null() {
        unsafe { drop(Box::from_raw(session)) };
    }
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
        raw_stores: ptr::null(),
        raw_count: 0,
        reader: read_package,
        ctx: provider_ctx,
        resolver_bytes: 0,
        source_bytes: 0,
        read_source: None,
        source_ctx: ptr::null_mut(),
    };
    unsafe { build_into(request, resolver, None, None, Some(inputs), delivery) }
}

/// Build with in-memory evidence and range-readable raw units.
///
/// # Safety
/// Follow sigmal.h. Every raw or source callback and its context must remain
/// valid and pinned until this call returns. Callbacks must return normally.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_with_inputs_into(
    request: *const Request,
    resolver: *const Resolver,
    inputs: super::EvidenceInputs,
    delivery: Delivery,
) -> i32 {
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
            (_, false, None) => Some(reserve(
                Artifact::default(),
                "cannot allocate artifact handle",
            )?),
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
