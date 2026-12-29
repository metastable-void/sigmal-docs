// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
#![cfg_attr(any(target_os = "none", target_os = "uefi"), no_std)]

extern crate alloc;
mod artifact;
#[cfg(any(target_os = "none", target_os = "uefi"))]
mod freestanding;
mod resolver;
use resolver::Resolver;

use alloc::{borrow::Cow, string::String, vec::Vec};
use core::{ffi::c_void, mem, num::NonZeroUsize, slice, str};
use sigmal::{Artifact, CAbiType, Operation, Scalar, VariantField};
#[cfg(not(any(target_os = "none", target_os = "uefi")))]
use std::panic::{AssertUnwindSafe, catch_unwind};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Bytes {
    ptr: *const u8,
    len: usize,
}
#[repr(C)]
pub struct Unit {
    name: Bytes,
    source: Bytes,
}
#[repr(C)]
pub struct Evidence {
    unit_id: Bytes,
    package: Bytes,
    kind: u32,
}
type ReadRaw = unsafe extern "C" fn(*mut c_void, u64, *mut u8, usize, *mut usize) -> i32;
// DECISION(2026-12-29): Key one source reader by logical ID for entries and imports. Why: both use the same pinned forward-read contract. Rejected: separate entry and import callbacks (duplicate contract).
type ReadSource = unsafe extern "C" fn(*mut c_void, Bytes, u64, *mut u8, usize, *mut usize) -> i32;

fn read_count(
    status: i32,
    written: usize,
    capacity: usize,
) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
    if status != 0 || written > capacity {
        return Err(sigmal::ProviderError::Failed);
    }
    Ok(NonZeroUsize::new(written))
}

struct PinnedInput {
    id: Bytes,
    read: ReadSource,
    ctx: *mut c_void,
}

impl sigmal::PinnedSource for PinnedInput {
    fn read_at(
        &mut self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
        if output.is_empty() {
            return Err(sigmal::ProviderError::Failed);
        }
        let mut written = usize::MAX;
        let status = unsafe {
            (self.read)(
                self.ctx,
                self.id,
                offset,
                output.as_mut_ptr(),
                output.len(),
                &raw mut written,
            )
        };
        read_count(status, written, output.len())
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RawInput {
    unit_id: Bytes,
    length: u64,
    read_at: Option<ReadRaw>,
    ctx: *mut c_void,
}

struct BorrowedRaw {
    length: u64,
    read_at: ReadRaw,
    ctx: *mut c_void,
}

// SAFETY: this private adapter stays inside the synchronous build; callers keep its context live and synchronize shared contexts.
unsafe impl Send for BorrowedRaw {}
// SAFETY: reads in one build are sequential; callers synchronize contexts shared by concurrent builds.
unsafe impl Sync for BorrowedRaw {}

impl sigmal::RawStore for BorrowedRaw {
    fn len(&self) -> u64 {
        self.length
    }

    fn read_at(
        &self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, sigmal::ProviderError> {
        if output.is_empty() {
            return Err(sigmal::ProviderError::Failed);
        }
        let mut written = usize::MAX;
        let status = unsafe {
            (self.read_at)(
                self.ctx,
                offset,
                output.as_mut_ptr(),
                output.len(),
                &raw mut written,
            )
        };
        read_count(status, written, output.len())
    }
}
#[repr(C)]
pub struct Object {
    key: Bytes,
    contents: *const Bytes,
}

#[repr(C)]
pub struct WordImport {
    name: Bytes,
    arity: usize,
}

#[repr(C)]
pub struct Binding {
    name: Bytes,
    kind: i32,
    arity: usize,
}

#[repr(C)]
pub struct FieldExport {
    name: Bytes,
    signature: Bytes,
}

#[repr(C)]
pub struct TypedBinding {
    name: Bytes,
    kind: i32,
    signature: Bytes,
    types: *const CType,
    type_count: usize,
}

#[repr(C)]
pub struct BoundFieldExport {
    field: FieldExport,
    bindings: *const TypedBinding,
    binding_count: usize,
}

#[repr(C)]
pub struct CField {
    key: Bytes,
    scalar: u8,
}

#[repr(C)]
pub struct CType {
    kind: i32,
    scalar: u8,
    fields: *const CField,
    field_count: usize,
}

#[repr(C)]
pub struct VariantCase {
    key: Bytes,
    fields: Bytes,
}

enum CValue<'a> {
    Scalar(Scalar),
    Record(Vec<(&'a str, Scalar)>),
}

enum Bindings {
    BoundExports(*const BoundFieldExport),
    Typed(Bytes, *const TypedBinding),
    Exports(*const FieldExport),
    Words(*const WordImport),
    Operations(*const Binding),
    Scalars(*const u8),
    CRecords(*const CType),
    Variants(*const VariantCase, Option<u8>),
    VariantMap(*const VariantCase, *const VariantCase, usize),
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Request {
    source: Bytes,
    units: *const Unit,
    unit_count: usize,
    operation: i32,
    export_name: Bytes,
    arity: usize,
    target: i32,
    import_u32: Bytes,
    objects: *const Object,
    object_count: usize,
    check_nodes: usize,
    check_steps: usize,
}

type Receiver = unsafe extern "C" fn(*mut c_void, i32, Bytes, Bytes, Bytes, usize, usize);
fn bytes(s: &[u8]) -> Bytes {
    Bytes {
        ptr: if s.is_empty() {
            core::ptr::null()
        } else {
            s.as_ptr()
        },
        len: s.len(),
    }
}
unsafe fn read<'a>(b: Bytes) -> Result<&'a [u8], &'static str> {
    if b.len == 0 {
        return Ok(&[]);
    }
    if b.ptr.is_null() || b.len > isize::MAX as usize {
        return Err("invalid byte range");
    }
    Ok(unsafe { slice::from_raw_parts(b.ptr, b.len) })
}
type Failure = (i32, Cow<'static, str>, Option<String>, usize, usize);

unsafe fn table<'a, T>(ptr: *const T, count: usize) -> Result<&'a [T], Failure> {
    if count == 0 {
        return Ok(&[]);
    }
    if ptr.is_null() || !ptr.is_aligned() || count > isize::MAX as usize / mem::size_of::<T>() {
        return Err(invalid("invalid table"));
    }
    Ok(unsafe { slice::from_raw_parts(ptr, count) })
}

fn invalid(s: &'static str) -> Failure {
    (5, Cow::Borrowed(s), None, 0, 0)
}

fn invalid_unit(s: &'static str, id: &str) -> Failure {
    (5, Cow::Borrowed(s), Some(id.into()), 0, 0)
}

unsafe fn text<'a>(value: Bytes) -> Result<&'a str, Failure> {
    str::from_utf8(unsafe { read(value) }.map_err(invalid)?)
        .map_err(|_| invalid("invalid UTF-8 name"))
}

unsafe fn parse_variant_cases<'a>(
    ptr: *const VariantCase,
    count: usize,
) -> Result<Vec<(&'a str, Vec<VariantField>)>, Failure> {
    if count == 0 || count > 64 {
        return Err(invalid("variant export needs 1 to 64 constructors"));
    }
    let mut cases = Vec::new();
    for case in unsafe { table(ptr, count)? } {
        let key = unsafe { text(case.key)? };
        if cases
            .iter()
            .any(|(prior, _): &(&str, Vec<VariantField>)| *prior == key)
        {
            return Err(invalid("duplicate variant constructor key"));
        }
        let tags = unsafe { read(case.fields) }.map_err(invalid)?;
        if tags.len() > 64 {
            return Err(invalid("variant constructor has more than 64 fields"));
        }
        let mut fields = Vec::new();
        for &tag in tags {
            fields.push(match tag {
                13 => VariantField::Child,
                11 => return Err(invalid("Unit is not a variant field")),
                _ => VariantField::Scalar(scalar(tag)?),
            });
        }
        cases.push((key, fields));
    }
    Ok(cases)
}

fn diag(d: sigmal::Diagnostic) -> Failure {
    (
        match d.kind {
            sigmal::ErrorKind::Invalid | sigmal::ErrorKind::DependencyCycle => 1,
            sigmal::ErrorKind::Limit => 2,
            sigmal::ErrorKind::InputMissing => 3,
            sigmal::ErrorKind::ProviderFailed => 4,
            sigmal::ErrorKind::Unsupported | sigmal::ErrorKind::Backend => 5,
        },
        d.message.into(),
        d.unit,
        d.span.start,
        d.span.end,
    )
}

fn scalar(tag: u8) -> Result<Scalar, Failure> {
    match tag {
        0 => Ok(Scalar::U32),
        1 => Ok(Scalar::U64),
        2 => Ok(Scalar::Float32),
        3 => Ok(Scalar::Float64),
        4 => Ok(Scalar::U8),
        5 => Ok(Scalar::U16),
        6 => Ok(Scalar::I8),
        7 => Ok(Scalar::I16),
        8 => Ok(Scalar::I32),
        9 => Ok(Scalar::I64),
        10 => Ok(Scalar::Bool),
        11 => Ok(Scalar::Unit),
        _ => Err(invalid("unknown scalar type")),
    }
}

unsafe fn c_types<'a>(types: *const CType, count: usize) -> Result<Vec<CValue<'a>>, Failure> {
    let mut values = Vec::new();
    for ty in unsafe { table(types, count)? } {
        match ty.kind {
            1 if ty.fields.is_null() && ty.field_count == 0 => {
                values.push(CValue::Scalar(scalar(ty.scalar)?));
            }
            2 if ty.scalar == 0 && (1..=64).contains(&ty.field_count) => {
                let mut fields = Vec::new();
                for field in unsafe { table(ty.fields, ty.field_count)? } {
                    fields.push((unsafe { text(field.key)? }, scalar(field.scalar)?));
                }
                values.push(CValue::Record(fields));
            }
            _ => return Err(invalid("invalid C ABI type descriptor")),
        }
    }
    Ok(values)
}

fn c_abi_type<'a>(ty: &'a CValue<'a>) -> CAbiType<'a> {
    match ty {
        CValue::Scalar(scalar) => CAbiType::Scalar(*scalar),
        CValue::Record(fields) => CAbiType::Record(fields),
    }
}

unsafe fn binding_types<'a>(fields: &[TypedBinding]) -> Result<Vec<Vec<CValue<'a>>>, Failure> {
    fields
        .iter()
        .map(|field| match field.kind {
            8 if field.signature.len == 0 && (1..=65).contains(&field.type_count) => unsafe {
                c_types(field.types, field.type_count)
            },
            8 => Err(invalid("invalid C record call signature")),
            _ if field.types.is_null() && field.type_count == 0 => Ok(Vec::new()),
            _ => Err(invalid("C ABI types require a record call binding")),
        })
        .collect()
}

unsafe fn signature_tags<'a>(signature: Bytes) -> Result<&'a [u8], Failure> {
    if !(1..=65).contains(&signature.len) {
        return Err(invalid(
            "expected at most 64 scalar parameters and one result",
        ));
    }
    unsafe { read(signature) }.map_err(invalid)
}

fn signature_types(tags: &[u8]) -> Result<(Vec<Scalar>, Scalar), Failure> {
    let (result, args) = tags
        .split_last()
        .ok_or_else(|| invalid("missing scalar result"))?;
    let params = args
        .iter()
        .copied()
        .map(scalar)
        .collect::<Result<Vec<_>, _>>()?;
    Ok((params, scalar(*result)?))
}

fn scalar_binding<'a>(name: &'a str, tags: &[u8]) -> Result<sigmal::BoundExport<'a>, Failure> {
    let (params, result) = signature_types(tags)?;
    sigmal::Export::new(name, params.len())
        .with_scalars(&params, result)
        .map_err(diag)
}

unsafe fn bind_operations<'a>(
    mut bound: sigmal::BoundExport<'a>,
    fields: &'a [TypedBinding],
    types: &'a [Vec<CValue<'a>>],
) -> Result<sigmal::BoundExport<'a>, Failure> {
    for (field, types) in fields.iter().zip(types) {
        let name = unsafe { text(field.name)? };
        bound = match field.kind {
            5 | 6 => {
                let (params, result) =
                    signature_types(unsafe { signature_tags(field.signature)? })?;
                if field.kind == 5 {
                    bound.with_call(name, &params, result)
                } else {
                    bound.with_callback(name, &params, result)
                }
            }
            7 if field.signature.len == 0 => bound.with_operation(name, Operation::Repeat),
            8 => {
                let (CValue::Record(result), parameters) = types
                    .split_last()
                    .ok_or_else(|| invalid("missing C record call result"))?
                else {
                    return Err(invalid("C record call result must be a record"));
                };
                let parameters: Vec<_> = parameters.iter().map(c_abi_type).collect();
                bound.with_record_call(name, &parameters, result)
            }
            2..=4 | 9..=10 if field.signature.len == 0 => {
                let op = match field.kind {
                    2 => Operation::LoadU8,
                    3 => Operation::StoreU8,
                    9 => Operation::ReadRegisterU32,
                    10 => Operation::WriteRegisterU32,
                    _ => Operation::FoldU8,
                };
                bound.with_operation(name, op)
            }
            _ => return Err(invalid("invalid typed operation or signature")),
        }
        .map_err(diag)?;
    }
    Ok(bound)
}

unsafe fn record_field<'a>(
    field: &'a FieldExport,
    bindings: &'a [TypedBinding],
    types: &'a [Vec<CValue<'a>>],
) -> Result<sigmal::FieldExport<'a>, Failure> {
    const BYTES: u8 = 12;
    const NAT: u8 = 14;
    const U32: u8 = 0;
    let name = unsafe { text(field.name)? };
    let tags = unsafe { signature_tags(field.signature)? };
    if let [BYTES, rest @ ..] = tags {
        if !bindings.is_empty() {
            return Err(invalid("a byte fold cannot take operation bindings"));
        }
        if !(1..=63).contains(&rest.len()) || rest.iter().any(|&tag| tag != U32) {
            return Err(invalid("expected Bytes, up to 62 words and a U32 result"));
        }
        Ok(sigmal::FieldExport::ByteFold {
            name,
            words: rest.len() - 1,
        })
    } else if tags.iter().all(|&tag| tag == NAT) {
        if !bindings.is_empty() {
            return Err(invalid("a buffered Nat cannot take operation bindings"));
        }
        if !matches!(tags.len(), 2 | 3) {
            return Err(invalid(
                "expected one or two Nat arguments and a Nat result",
            ));
        }
        Ok(sigmal::FieldExport::Nat {
            name,
            arity: tags.len() - 1,
        })
    } else {
        let entry = scalar_binding(name, tags)?;
        Ok(sigmal::FieldExport::Scalar(unsafe {
            bind_operations(entry, bindings, types)?
        }))
    }
}

unsafe fn with_units(
    mut compiler: sigmal::Compiler,
    units: *const Unit,
    unit_count: usize,
) -> Result<sigmal::Compiler, Failure> {
    for unit in unsafe { table(units, unit_count)? } {
        let name = unsafe { text(unit.name)? };
        compiler
            .add_unit(name, unsafe { read(unit.source) }.map_err(invalid)?)
            .map_err(|d| match d.kind {
                sigmal::ErrorKind::Invalid => (5, d.message.into(), d.unit, 0, 0),
                _ => diag(d),
            })?;
    }
    Ok(compiler)
}

/// Check a closed proof against an independent source type.
///
/// # Safety
/// All borrowed ranges, unit entries and the receiver must satisfy sigmal.h.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_replay(
    package: Bytes,
    expected: Bytes,
    units: *const Unit,
    count: usize,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe {
        sigmal_replay_with(
            package,
            expected,
            units,
            count,
            None,
            core::ptr::null_mut(),
            receiver,
            ctx,
        )
    }
}

/// Build a checked reference to a proof library's exported definition.
///
/// # Safety
/// Follow sigmal_replay's input and receiver contract.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_proof_reference(
    library: Bytes,
    expected: Bytes,
    units: *const Unit,
    count: usize,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let Some(receiver) = receiver else { return 5 };
    unsafe {
        respond(receiver, ctx, || {
            let library = read(library).map_err(invalid)?;
            let expected = read(expected).map_err(invalid)?;
            let claim = with_units(sigmal::Compiler::new(), units, count)?
                .check(expected)
                .map_err(diag)?;
            let output = claim.into_proof_reference(library).map_err(diag)?;
            receiver(ctx, 0, bytes(&output), bytes(&[]), bytes(&[]), 0, 0);
            Ok(())
        })
    }
}

type ReadPackage = unsafe extern "C" fn(*mut c_void, Bytes, resolver::Offer, *mut c_void) -> i32;

#[repr(C)]
#[derive(Default)]
struct EvidenceInputs {
    entries: *const Evidence,
    count: usize,
    interfaces: *const Evidence,
    interface_count: usize,
    raw_stores: *const RawInput,
    raw_count: usize,
    reader: Option<ReadPackage>,
    ctx: *mut c_void,
    resolver_bytes: usize,
    source_bytes: usize,
    read_source: Option<ReadSource>,
    source_ctx: *mut c_void,
}

// The caller keeps the callback and its context live for this request.
#[expect(
    clippy::type_complexity,
    reason = "matches the compiler's package provider callback"
)]
unsafe fn package_reader(
    reader: Option<ReadPackage>,
    ctx: *mut c_void,
) -> impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult) -> sigmal::ProviderResult
{
    move |digest, append| {
        let read = reader.ok_or(sigmal::ProviderError::Missing)?;
        resolver::supply(append, |offer, sink| unsafe {
            read(ctx, bytes(digest), offer, sink)
        })
    }
}

/// Replay the requested proof with a provider for pinned imports.
///
/// # Safety
/// Follow sigmal_replay's input and receiver contract. The provider and
/// its context must remain valid and follow the offer rules in sigmal.h.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_replay_with(
    package: Bytes,
    expected: Bytes,
    units: *const Unit,
    count: usize,
    read_package: Option<ReadPackage>,
    provider_ctx: *mut c_void,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe {
        replay(
            package,
            expected,
            ClaimInputs::Table(units, count),
            read_package,
            provider_ctx,
            receiver,
            ctx,
        )
    }
}

/// Resolve the requested type on demand before checking the proof.
///
/// # Safety
/// Follow the resolver, package reader and receiver contracts in sigmal.h.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_replay_resolved(
    package: Bytes,
    expected: Bytes,
    resolver: *const Resolver,
    read_package: Option<ReadPackage>,
    provider_ctx: *mut c_void,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe {
        replay(
            package,
            expected,
            ClaimInputs::Resolver(resolver),
            read_package,
            provider_ctx,
            receiver,
            ctx,
        )
    }
}

enum ClaimInputs {
    Table(*const Unit, usize),
    Resolver(*const Resolver),
}

unsafe fn replay(
    package: Bytes,
    expected: Bytes,
    inputs: ClaimInputs,
    read_package: Option<ReadPackage>,
    provider_ctx: *mut c_void,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let Some(receiver) = receiver else { return 5 };
    unsafe {
        respond(receiver, ctx, || {
            let package = read(package).map_err(invalid)?;
            let expected = read(expected).map_err(invalid)?;
            let imports = package_reader(read_package, provider_ctx);
            match inputs {
                ClaimInputs::Table(units, count) => {
                    with_units(sigmal::Compiler::new(), units, count)?
                        .replay_with(package, expected, imports)
                }
                ClaimInputs::Resolver(ptr) => {
                    let (entry, lookup, source_ctx) = resolver::source(ptr)?;
                    sigmal::Compiler::new().replay_resolved(
                        package,
                        expected,
                        entry,
                        |query, offer| resolver::fetch(lookup, source_ctx, query, offer),
                        imports,
                    )
                }
            }
            .map_err(diag)?;
            receiver(ctx, 0, bytes(&[]), bytes(&[]), bytes(&[]), 0, 0);
            Ok(())
        })
    }
}

unsafe fn run(
    request: Request,
    bindings: Option<(Bindings, usize)>,
    resolver: Option<*const Resolver>,
    options: Option<artifact::LinkOptions>,
    evidence: Option<EvidenceInputs>,
) -> Result<Artifact, Failure> {
    let Request {
        source,
        units,
        unit_count,
        operation,
        export_name,
        arity,
        target,
        import_u32,
        objects,
        object_count,
        check_nodes,
        check_steps,
    } = request;
    const BYTES_IR: i32 = 5;
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    const BYTES_OBJECT: i32 = 6;
    const BYTES_LINK: i32 = 7;
    const PROVE: i32 = 8;
    const PROVE_LIBRARY: i32 = 9;
    const INTERFACE: i32 = 10;
    // DECISION(2026-12-25): Export closed Nat as bytes through the C artifact path. Why: C callers can read values beyond machine-word width without a runtime Nat ABI. Rejected: scalar export (width-bounded).
    const NAT_BYTES: i32 = 11;
    const NAT_IR: i32 = 12;
    const NAT_OBJECT: i32 = 13;
    const LIST_IR: i32 = 14;
    const LIST_OBJECT: i32 = 15;
    const PROGRAM_IR: i32 = 16;
    const PROGRAM_OBJECT: i32 = 17;
    const NAT_PROGRAM_IR: i32 = 18;
    const NAT_PROGRAM_OBJECT: i32 = 19;
    const RETAINED_PROGRAM_IR: i32 = 20;
    const RETAINED_PROGRAM_OBJECT: i32 = 21;
    const INT_PROGRAM_IR: i32 = 22;
    const INT_PROGRAM_OBJECT: i32 = 23;
    let nat_export = matches!(operation, NAT_IR | NAT_OBJECT);
    let list_export = matches!(operation, LIST_IR | LIST_OBJECT);
    let program_export = matches!(operation, PROGRAM_IR | PROGRAM_OBJECT);
    let nat_program_export = matches!(operation, NAT_PROGRAM_IR | NAT_PROGRAM_OBJECT);
    let int_program_export = matches!(operation, INT_PROGRAM_IR | INT_PROGRAM_OBJECT);
    let retained_program_export =
        matches!(operation, RETAINED_PROGRAM_IR | RETAINED_PROGRAM_OBJECT);
    let variant_export = matches!(
        &bindings,
        Some((Bindings::Variants(..) | Bindings::VariantMap(..), _))
    );
    let scalar_variant = matches!(&bindings, Some((Bindings::Variants(_, Some(_)), _)));
    let checking = matches!(operation, 0 | PROVE | PROVE_LIBRARY | INTERFACE | NAT_BYTES);
    let target_required = matches!(operation, 2..=BYTES_LINK)
        || nat_export
        || list_export
        || program_export
        || nat_program_export
        || int_program_export
        || retained_program_export;
    let executable = matches!(target, 2 | 7 | 9) && matches!(operation, 3 | 4 | BYTES_LINK);
    let startup = match (operation, target) {
        (3, 3) => Some(sigmal::Startup::Linux),
        (3, 4) => Some(sigmal::Startup::QemuPvh),
        (3, 5) if cfg!(feature = "llvm-uefi") => Some(sigmal::Startup::Uefi),
        (3, 5) => return Err(invalid("UEFI backend unavailable")),
        _ => None,
    };
    if !matches!(operation, 0..=INT_PROGRAM_OBJECT)
        || (target_required && !matches!(target, 0 | 1 | 6 | 8) && !executable && startup.is_none())
        || (nat_export && !matches!(target, 0 | 1 | 6 | 8))
        || (list_export && !matches!(target, 0 | 1 | 6 | 8))
        || (program_export && !matches!(target, 0 | 1 | 6 | 8))
        || (nat_program_export && !matches!(target, 0 | 1 | 6 | 8))
        || (int_program_export && !matches!(target, 0 | 1 | 6 | 8))
        || (retained_program_export && !matches!(target, 0 | 1 | 6 | 8))
    {
        return Err(invalid("invalid operation or target"));
    }
    if startup.is_some() && object_count != 0 {
        return Err(invalid("built-in startup takes no additional objects"));
    }
    if executable && object_count == 0 {
        return Err(invalid("an executable needs an explicit startup object"));
    }
    if let Some((ref kind, count)) = bindings {
        let fields = matches!(kind, Bindings::Exports(_));
        let bound_fields = matches!(kind, Bindings::BoundExports(_));
        if count == 0
            || import_u32.len != 0
            || !(matches!(operation, 1..=3) || (fields && operation == 4))
        {
            return Err(invalid("invalid request for a binding table"));
        }
        if (fields || bound_fields)
            && (export_name.len != 0
                || arity != 0
                || (fields && operation != 4 && !executable && object_count != 0))
        {
            return Err(invalid(
                "record exports take their names and signatures only from the field table",
            ));
        }
    }
    if operation == 4
        && (import_u32.len != 0
            || arity != 0
            || unit_count != 0
            || source.len != 0
            || evidence.is_some())
    {
        return Err(invalid(
            "linking saved objects takes no source, import or arity",
        ));
    }
    if matches!(operation, BYTES_IR..=BYTES_LINK)
        && (import_u32.len != 0 || (!executable && object_count != 0))
    {
        return Err(invalid("byte folds take no import or additional objects"));
    }
    if list_export && (import_u32.len != 0 || object_count != 0 || bindings.is_some()) {
        return Err(invalid(
            "byte-list exports take no imports, objects or bindings",
        ));
    }
    if program_export && (import_u32.len != 0 || object_count != 0 || bindings.is_some()) {
        return Err(invalid(
            "pure program exports take no imports, objects or bindings",
        ));
    }
    if nat_program_export && (import_u32.len != 0 || object_count != 0 || bindings.is_some()) {
        return Err(invalid("Nat programs take no imports, objects or bindings"));
    }
    if int_program_export && (import_u32.len != 0 || object_count != 0 || bindings.is_some()) {
        return Err(invalid("Int programs take no imports, objects or bindings"));
    }
    if retained_program_export && (import_u32.len != 0 || object_count != 0 || bindings.is_some()) {
        return Err(invalid(
            "retained programs take no imports, objects or bindings",
        ));
    }
    if variant_export
        && (arity > 1
            || (arity == 1 && !scalar_variant)
            || import_u32.len != 0
            || object_count != 0
            || !matches!(operation, 1 | 2)
            || !matches!(target, 0 | 1 | 6 | 8))
    {
        return Err(invalid(
            "variant exports need IR or object, a C ABI target, at most one U32 scalar argument, and no imports or objects",
        ));
    }
    if !matches!(operation, 3 | 4) && !executable && object_count != 0 {
        return Err(invalid("objects require a link request"));
    }
    if checking && import_u32.len != 0 {
        return Err(invalid("checking takes no import binding"));
    }
    let ir_target = matches!(target, 0 | 1 | 6 | 8);
    let c_abi_target = matches!(target, 0 | 1);
    let record_call_target = c_abi_target || (target == 2 && executable);
    let target = match target {
        0 => sigmal::Target::Wasm32,
        6 | 7 => sigmal::Target::WindowsX86_64,
        8 | 9 => sigmal::Target::AArch64,
        _ => sigmal::Target::X86_64,
    };
    let binding_types = match &bindings {
        Some((Bindings::Typed(_, ptr), count)) => {
            alloc::vec![unsafe { binding_types(table(*ptr, *count)?)? }]
        }
        Some((Bindings::BoundExports(ptr), count)) => {
            let mut values = Vec::new();
            for field in unsafe { table(*ptr, *count)? } {
                values.push(unsafe { binding_types(table(field.bindings, field.binding_count)?)? });
            }
            values
        }
        _ => Vec::new(),
    };
    if !record_call_target
        && binding_types
            .iter()
            .flatten()
            .any(|types| !types.is_empty())
    {
        return Err(invalid("C record calls require wasm32 or x86-64 C ABI"));
    }
    if target_required
        && !matches!(
            operation,
            BYTES_IR
                | NAT_IR
                | LIST_IR
                | PROGRAM_IR
                | NAT_PROGRAM_IR
                | RETAINED_PROGRAM_IR
                | INT_PROGRAM_IR
        )
    {
        // Another Rust dependency can enable a backend on sigmal without
        // requesting that backend on the C interface.
        match target {
            sigmal::Target::Wasm32 if !cfg!(feature = "llvm-wasm") => {
                return Err(invalid("wasm32 backend unavailable"));
            }
            sigmal::Target::X86_64 if !cfg!(feature = "llvm-x86") => {
                return Err(invalid("x86_64 backend unavailable"));
            }
            sigmal::Target::WindowsX86_64 if !cfg!(feature = "llvm-coff") => {
                return Err(invalid("Windows x86_64 backend unavailable"));
            }
            sigmal::Target::AArch64 if !cfg!(feature = "llvm-aarch64") => {
                return Err(invalid("AArch64 backend unavailable"));
            }
            _ => {}
        }
    }
    let provider = match resolver {
        None => None,
        Some(ptr) => {
            if unit_count != 0 || operation == 4 {
                return Err(invalid("invalid resolver request"));
            }
            Some(unsafe { resolver::source(ptr)? })
        }
    };
    let mut record = None;
    let mut c_signature = None;
    let mut variant_cases = None;
    let mut variant_output_cases = None;
    let mut variant_result = false;
    let mut variant_scalar = Scalar::U32;
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    let mut saved_exports = Vec::new();
    let mut binding = sigmal::Export::new("", arity);
    let entry = if !checking {
        binding.name = unsafe { text(export_name)? };
        if import_u32.len != 0 {
            binding.import_u32 = Some(unsafe { text(import_u32)? });
        }
        if nat_program_export {
            binding.validate_nat_program().map_err(diag)?;
        } else if int_program_export {
            binding.validate_int_program().map_err(diag)?;
        } else if retained_program_export {
            binding.validate_retained_program().map_err(diag)?;
        } else if nat_export {
            binding.validate_nat().map_err(diag)?;
        } else if list_export {
            binding.validate_list().map_err(diag)?;
        } else if program_export {
            binding.validate_program().map_err(diag)?;
        } else if operation >= BYTES_IR {
            binding.validate_byte_fold().map_err(diag)?;
        }
        match bindings {
            None => Some(binding.with_operations(&[]).map_err(diag)?),
            Some((Bindings::Exports(ptr), n)) => {
                let fields = unsafe { table(ptr, n)? };
                if operation == 4 {
                    #[cfg(any(
                        feature = "llvm-wasm",
                        feature = "llvm-x86",
                        feature = "llvm-aarch64"
                    ))]
                    for field in fields {
                        if field.signature.len != 0 {
                            return Err(invalid("linking saved objects takes names only"));
                        }
                        saved_exports.push(unsafe { text(field.name)? });
                    }
                } else {
                    let mut exports = Vec::new();
                    for field in fields {
                        exports.push(unsafe { record_field(field, &[], &[])? });
                    }
                    record = Some(sigmal::RecordExports::from_fields(exports).map_err(diag)?);
                }
                None
            }
            Some((Bindings::BoundExports(ptr), n)) => {
                let mut exports = Vec::new();
                for (field, types) in unsafe { table(ptr, n)? }.iter().zip(&binding_types) {
                    let ops = unsafe { table(field.bindings, field.binding_count)? };
                    exports.push(unsafe { record_field(&field.field, ops, types)? });
                }
                record = Some(sigmal::RecordExports::from_fields(exports).map_err(diag)?);
                None
            }
            Some((Bindings::Typed(signature, ptr), n)) => {
                if arity > 64 || signature.len != arity + 1 {
                    return Err(invalid(
                        "expected one scalar type per argument and a result",
                    ));
                }
                let bound = scalar_binding(binding.name, unsafe { signature_tags(signature)? })?;
                Some(unsafe { bind_operations(bound, table(ptr, n)?, &binding_types[0])? })
            }
            Some((Bindings::Scalars(ptr), n)) => {
                if arity > 64 || n != arity + 1 {
                    return Err(invalid(
                        "expected one scalar type per argument and a result",
                    ));
                }
                Some(scalar_binding(binding.name, unsafe {
                    signature_tags(Bytes { ptr, len: n })?
                })?)
            }
            Some((Bindings::CRecords(ptr), n)) => {
                if !c_abi_target || !matches!(operation, 1 | 2) {
                    return Err(invalid(
                        "C record exports require wasm32 or x86-64 C ABI IR or object",
                    ));
                }
                if arity > 64 || n != arity + 1 {
                    return Err(invalid("expected one C ABI type per argument and a result"));
                }
                c_signature = Some(unsafe { c_types(ptr, n)? });
                None
            }
            Some((Bindings::Variants(ptr, result_tag), n)) => {
                binding.validate().map_err(diag)?;
                variant_cases = Some(unsafe { parse_variant_cases(ptr, n)? });
                variant_result = result_tag.is_none();
                if let Some(tag) = result_tag {
                    variant_scalar = scalar(tag)?;
                    if variant_scalar == Scalar::Unit {
                        return Err(invalid("variant scalar result cannot be Unit"));
                    }
                }
                None
            }
            Some((Bindings::VariantMap(input, output, output_count), n)) => {
                binding.validate().map_err(diag)?;
                variant_cases = Some(unsafe { parse_variant_cases(input, n)? });
                variant_output_cases = Some(unsafe { parse_variant_cases(output, output_count)? });
                None
            }
            Some((Bindings::Words(ptr), n)) => {
                let mut operations = Vec::new();
                for entry in unsafe { table(ptr, n)? } {
                    operations.push((
                        unsafe { text(entry.name)? },
                        Operation::CallU32(entry.arity),
                    ));
                }
                Some(binding.with_operations(&operations).map_err(diag)?)
            }
            Some((Bindings::Operations(ptr), n)) => {
                let mut operations = Vec::new();
                for entry in unsafe { table(ptr, n)? } {
                    let op = match (entry.kind, entry.arity) {
                        (0, n) => Operation::CallU32(n),
                        (1, n) => Operation::CallbackU32(n),
                        (2, 0) => Operation::LoadU8,
                        (3, 0) => Operation::StoreU8,
                        (4, 0) => Operation::FoldU8,
                        (9, 0) => Operation::ReadRegisterU32,
                        (10, 0) => Operation::WriteRegisterU32,
                        (7, 0) => Operation::Repeat,
                        _ => return Err(invalid("invalid operation kind or arity")),
                    };
                    operations.push((unsafe { text(entry.name)? }, op));
                }
                Some(binding.with_operations(&operations).map_err(diag)?)
            }
        }
    } else {
        None
    };
    let c_entry = if let Some(ref types) = c_signature {
        let values: Vec<_> = types.iter().map(c_abi_type).collect();
        Some(
            binding
                .with_c_abi(&values[..arity], values[arity])
                .map_err(diag)?,
        )
    } else {
        None
    };

    if record
        .as_ref()
        .is_some_and(sigmal::RecordExports::needs_target)
        && operation == 1
        && !ir_target
    {
        return Err(invalid("byte fold or buffered Nat IR requires a target"));
    }
    if record
        .as_ref()
        .is_some_and(sigmal::RecordExports::has_byte_folds)
        && target == sigmal::Target::Wasm32
        && object_count != 0
    {
        return Err(invalid(
            "a Wasm byte fold requires one self-contained object",
        ));
    }
    if let Some(adapter) = startup {
        adapter
            .validate(
                entry
                    .as_ref()
                    .ok_or_else(|| invalid("built-in startup requires a single function"))?,
            )
            .map_err(diag)?;
    }

    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    let mut inputs = Vec::new();
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    let mut provide = options.and_then(|opts| {
        let read_object = opts.read_object?;
        Some(
            move |key: &str, append: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
                resolver::supply(append, |offer, sink| unsafe {
                    read_object(opts.ctx, bytes(key.as_bytes()), offer, sink)
                })
            },
        )
    });
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    let link = match options {
        None => sigmal::LinkOptions::default(),
        Some(opts) => sigmal::LinkOptions {
            provider: provide
                .as_mut()
                .map(|p| p as &mut sigmal::ObjectProvider<'_>),
            provider_bytes: opts.provider_bytes,
            output_bytes: opts.output_bytes,
        },
    };
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if matches!(operation, 3 | 4) || executable {
        for object in unsafe { table(objects, object_count)? } {
            let key = unsafe { text(object.key)? };
            let bytes = if object.contents.is_null() {
                None
            } else if !object.contents.is_aligned() {
                return Err(invalid("unaligned object buffer descriptor"));
            } else {
                Some(unsafe { read(*object.contents) }.map_err(invalid)?)
            };
            inputs.push(sigmal::LinkInput { key, bytes });
        }
        if operation == 4 {
            if saved_exports.is_empty() {
                saved_exports.push(binding.name);
            }
            return if executable {
                match target {
                    sigmal::Target::WindowsX86_64 => unsafe {
                        link.link_windows_executable_objects(&saved_exports, &inputs)
                    },
                    sigmal::Target::AArch64 => unsafe {
                        link.link_aarch64_executable_objects(&saved_exports, &inputs)
                    },
                    _ => unsafe { link.link_executable_objects(&saved_exports, &inputs) },
                }
            } else {
                unsafe { link.link_object_exports(target, &saved_exports, &inputs) }
            }
            .map_err(diag);
        }
    }
    #[cfg(not(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64")))]
    let _ = (objects, options);

    let source = unsafe { read(source) }.map_err(invalid)?;
    let evidence = evidence.unwrap_or_default();
    if evidence.read_source.is_some() && (!source.is_empty() || unit_count != 0) {
        return Err(invalid(
            "streamed source takes no source slice or unit table",
        ));
    }
    let mut compiler = sigmal::Compiler::new();
    if check_nodes != 0 {
        compiler.limits.nodes = check_nodes;
    }
    if check_steps != 0 {
        compiler.limits.steps = check_steps;
    }
    if evidence.resolver_bytes != 0 {
        compiler.limits.resolver_bytes = evidence.resolver_bytes;
    }
    if evidence.source_bytes != 0 {
        compiler.limits.source_bytes = evidence.source_bytes;
    }
    compiler = unsafe { with_units(compiler, units, unit_count)? };
    for entry in unsafe { table(evidence.entries, evidence.count)? } {
        let id = unsafe { text(entry.unit_id)? };
        let data = unsafe { read(entry.package) }.map_err(invalid)?;
        match entry.kind {
            0 => compiler.add_evidence(id, data).map_err(diag)?,
            1 => compiler.add_portable_package(id, data).map_err(diag)?,
            2 => compiler.add_raw_unit(id, data).map_err(diag)?,
            _ => return Err(invalid("unknown evidence kind")),
        }
    }
    for entry in unsafe { table(evidence.raw_stores, evidence.raw_count)? } {
        let id = unsafe { text(entry.unit_id)? };
        let read_at = entry
            .read_at
            .ok_or_else(|| invalid("missing raw store callback"))?;
        compiler
            .add_raw_store(
                id,
                BorrowedRaw {
                    length: entry.length,
                    read_at,
                    ctx: entry.ctx,
                },
            )
            .map_err(diag)?;
    }
    for entry in unsafe { table(evidence.interfaces, evidence.interface_count)? } {
        if entry.kind != 0 {
            return Err(invalid("invalid interface kind"));
        }
        let id = unsafe { text(entry.unit_id)? };
        let data = unsafe { read(entry.package) }.map_err(invalid)?;
        compiler.add_interface(id, data).map_err(diag)?;
    }
    if evidence.read_source.is_some() && provider.is_none() {
        if let Some(entry) =
            unsafe { table(evidence.interfaces, evidence.interface_count)? }.first()
        {
            return Err(invalid_unit(
                "unit interface requires producer source",
                unsafe { text(entry.unit_id)? },
            ));
        }
        for entry in unsafe { table(evidence.entries, evidence.count)? } {
            let id = unsafe { text(entry.unit_id)? };
            if !matches!(entry.kind, 1 | 2) {
                return Err(invalid_unit("unit evidence requires a claim source", id));
            }
            if matches!(id, "std" | "machine") {
                return Err(invalid_unit(
                    "built-in root cannot select this unit in table mode",
                    id,
                ));
            }
        }
        for entry in unsafe { table(evidence.raw_stores, evidence.raw_count)? } {
            let id = unsafe { text(entry.unit_id)? };
            if matches!(id, "std" | "machine") {
                return Err(invalid_unit(
                    "built-in root cannot select this unit in table mode",
                    id,
                ));
            }
        }
    }
    let imports = unsafe { package_reader(evidence.reader, evidence.ctx) };
    let checked = if let Some(read_source) = evidence.read_source {
        let entry = provider.and_then(|(entry, _, _)| entry);
        let mut pinned = PinnedInput {
            id: bytes(entry.unwrap_or("").as_bytes()),
            read: read_source,
            ctx: evidence.source_ctx,
        };
        compiler.check_pinned(
            &mut pinned,
            entry,
            |query, offer| match provider {
                Some((_, lookup, ctx)) => unsafe { resolver::fetch(lookup, ctx, query, offer) },
                None => Err(sigmal::ProviderError::Missing),
            },
            |id, offset, output| {
                let mut selected = PinnedInput {
                    id: bytes(id.as_bytes()),
                    read: read_source,
                    ctx: evidence.source_ctx,
                };
                sigmal::PinnedSource::read_at(&mut selected, offset, output)
            },
            imports,
        )
    } else {
        match provider {
            None => compiler.check_with_packages(source, imports),
            Some((entry, lookup, ctx)) => compiler.check_resolved(
                source,
                entry,
                |query, offer| unsafe { resolver::fetch(lookup, ctx, query, offer) },
                imports,
            ),
        }
    }
    .map_err(diag)?;
    if matches!(operation, PROVE | PROVE_LIBRARY | INTERFACE) {
        let output = match operation {
            INTERFACE => checked.into_interface(),
            PROVE_LIBRARY => checked.into_proof_library(),
            _ => checked.into_proof_package(),
        };
        return output.map(Artifact::from).map_err(diag);
    }
    if operation == NAT_BYTES {
        return checked.nat_le_bytes().map(Artifact::from).ok_or((
            1,
            Cow::Borrowed("expected a closed Nat result"),
            None,
            0,
            0,
        ));
    }
    if operation == NAT_IR {
        return binding
            .nat_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == NAT_PROGRAM_IR {
        return binding
            .nat_program_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == INT_PROGRAM_IR {
        return binding
            .int_program_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == LIST_IR {
        return binding
            .list_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == PROGRAM_IR {
        return binding
            .program_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == RETAINED_PROGRAM_IR {
        return binding
            .retained_program_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if let Some(cases) = variant_cases {
        let cases: Vec<_> = cases
            .iter()
            .map(|(key, fields)| (*key, fields.as_slice()))
            .collect();
        let output_cases: Option<Vec<_>> = variant_output_cases.as_ref().map(|output| {
            output
                .iter()
                .map(|(key, fields)| (*key, fields.as_slice()))
                .collect()
        });
        return match operation {
            1 => (if let Some(output) = output_cases.as_ref() {
                binding.variant_map_ir(&checked, &cases, output, target)
            } else if variant_result {
                binding.variant_result_ir(&checked, &cases, target)
            } else {
                binding.variant_scalar_ir(&checked, &cases, variant_scalar, target)
            })
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag),
            #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
            2 => (if let Some(output) = output_cases.as_ref() {
                binding.variant_map_object(&checked, &cases, output, target)
            } else if variant_result {
                binding.variant_result_object(&checked, &cases, target)
            } else {
                binding.variant_scalar_object(&checked, &cases, variant_scalar, target)
            })
            .map(Artifact::from)
            .map_err(diag),
            _ => Err(invalid("variant object backend unavailable")),
        };
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == NAT_OBJECT {
        return binding
            .nat_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == NAT_PROGRAM_OBJECT {
        return binding
            .nat_program_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == INT_PROGRAM_OBJECT {
        return binding
            .int_program_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == LIST_OBJECT {
        return binding
            .list_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == PROGRAM_OBJECT {
        return binding
            .program_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if operation == RETAINED_PROGRAM_OBJECT {
        return binding
            .retained_program_object(&checked, target)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if let Some(startup) = startup {
        return link
            .link_program(
                startup,
                entry.as_ref().ok_or_else(|| invalid("missing entry"))?,
                &checked,
            )
            .map_err(diag);
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    if executable {
        use sigmal::ExecutableExports;
        let exports = if let Some(ref record) = record {
            ExecutableExports::Record(record)
        } else if operation == BYTES_LINK {
            ExecutableExports::ByteFold(binding)
        } else {
            ExecutableExports::Function(entry.as_ref().ok_or_else(|| invalid("missing entry"))?)
        };
        return match target {
            sigmal::Target::WindowsX86_64 => unsafe {
                link.link_windows_executable(exports, &checked, &inputs)
            },
            sigmal::Target::AArch64 => unsafe {
                link.link_aarch64_executable(exports, &checked, &inputs)
            },
            _ => unsafe { link.link_executable(exports, &checked, &inputs) },
        }
        .map_err(diag);
    }
    if let Some(record) = record {
        return match operation {
            1 => record
                .llvm_ir_for(&checked, target)
                .map(String::into_bytes)
                .map(Artifact::from)
                .map_err(diag),
            #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
            2 => record
                .object(&checked, target)
                .map(Artifact::from)
                .map_err(diag),
            #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
            3 => unsafe { link.link_record_with(&record, &checked, target, &inputs) }.map_err(diag),
            _ => Err(invalid("invalid record export request")),
        };
    }
    if let Some(entry) = c_entry {
        return match operation {
            1 => entry
                .llvm_ir_for(&checked, target)
                .map(String::into_bytes)
                .map(Artifact::from)
                .map_err(diag),
            #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
            2 => entry
                .object_for(&checked, target)
                .map(Artifact::from)
                .map_err(diag),
            _ => Err(invalid("invalid C record export request")),
        };
    }
    let Some(entry) = entry else {
        return Ok(Artifact::default());
    };
    if operation == BYTES_IR {
        return binding
            .byte_fold_ir(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    if operation == 1 {
        return entry
            .llvm_ir_for(&checked, target)
            .map(String::into_bytes)
            .map(Artifact::from)
            .map_err(diag);
    }
    #[cfg(not(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64")))]
    {
        Err(invalid("backend unavailable"))
    }
    #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86", feature = "llvm-aarch64"))]
    {
        if operation == BYTES_OBJECT {
            binding
                .byte_fold_object(&checked, target)
                .map(Artifact::from)
                .map_err(diag)
        } else if operation == BYTES_LINK {
            link.link_byte_fold(binding, &checked, target).map_err(diag)
        } else if operation == 2 {
            entry
                .object(&checked, target)
                .map(Artifact::from)
                .map_err(diag)
        } else {
            unsafe { link.link(&entry, &checked, target, &inputs) }.map_err(diag)
        }
    }
}
/// Runs one synchronous request.
///
/// # Safety
/// All ranges and the unit table must meet the requirements in sigmal.h.
/// The callback and context must remain valid until this function returns.
/// The callback must return normally and must not retain borrowed ranges.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_compile(
    source: Bytes,
    units: *const Unit,
    count: usize,
    operation: i32,
    export: Bytes,
    arity: usize,
    target: i32,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let request = Request {
        source,
        units,
        unit_count: count,
        operation: if operation == 4 { -1 } else { operation },
        export_name: export,
        arity,
        target,
        import_u32: bytes(&[]),
        objects: core::ptr::null(),
        object_count: 0,
        check_nodes: 0,
        check_steps: 0,
    };
    unsafe { sigmal_build(&request, receiver, ctx) }
}

/// Build with an explicit import and ordered object inputs.
///
/// # Safety
/// Follow the lifetime and pointer contracts in sigmal.h. Only supply trusted
/// toolchain inputs. The receiver must return normally and retain no borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build(
    request: *const Request,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe { build(request, None, None, receiver, ctx) }
}

/// Build a continuation-based entry with a complete table of word operations.
///
/// # Safety
/// The requirements of [`sigmal_build`] apply. The aligned imports and
/// their name buffers must remain readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_calls(
    request: *const Request,
    imports: *const WordImport,
    count: usize,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe {
        build(
            request,
            Some((Bindings::Words(imports), count)),
            None,
            receiver,
            ctx,
        )
    }
}

/// Bind linked calls, caller-supplied callbacks and byte accesses.
///
/// # Safety
/// The requirements of [`sigmal_build`] apply. The aligned bindings and
/// their name buffers must remain readable and unchanged until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_operations(
    request: *const Request,
    bindings: *const Binding,
    count: usize,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    unsafe {
        build(
            request,
            Some((Bindings::Operations(bindings), count)),
            None,
            receiver,
            ctx,
        )
    }
}

/// Build from a pinned resolver with an optional operation table.
///
/// # Safety
/// Follow the contracts of [`sigmal_build_operations`] and sigmal.h. Keep
/// the resolver valid through the build. Its callbacks must be synchronous.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sigmal_build_resolved(
    request: *const Request,
    resolver: *const Resolver,
    bindings: *const Binding,
    count: usize,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let table = (count != 0).then_some((Bindings::Operations(bindings), count));
    unsafe { build(request, table, Some(resolver), receiver, ctx) }
}

unsafe fn build(
    request: *const Request,
    bindings: Option<(Bindings, usize)>,
    resolver: Option<*const Resolver>,
    receiver: Option<Receiver>,
    ctx: *mut c_void,
) -> i32 {
    let Some(receiver) = receiver else { return 5 };
    unsafe {
        execute(request, receiver, ctx, |request| {
            let output = run(request, bindings, resolver, None, None)?;
            receiver(
                ctx,
                0,
                bytes(output.as_bytes()),
                bytes(&[]),
                bytes(&[]),
                0,
                0,
            );
            Ok(())
        })
    }
}

// Both delivery interfaces use the same request validation and failure path.
unsafe fn execute(
    request: *const Request,
    receiver: Receiver,
    ctx: *mut c_void,
    build: impl FnOnce(Request) -> Result<(), Failure>,
) -> i32 {
    let request = || {
        if request.is_null() || !request.is_aligned() {
            return Err(invalid("invalid build request"));
        }
        build(unsafe { *request })
    };
    unsafe { respond(receiver, ctx, request) }
}

unsafe fn respond(
    receiver: Receiver,
    ctx: *mut c_void,
    request: impl FnOnce() -> Result<(), Failure>,
) -> i32 {
    #[cfg(any(target_os = "none", target_os = "uefi"))]
    let result = request();
    #[cfg(not(any(target_os = "none", target_os = "uefi")))]
    let result = catch_unwind(AssertUnwindSafe(request))
        .unwrap_or_else(|_| Err((5, "compiler panic".into(), None, 0, 0)));
    match result {
        Ok(()) => 0,
        Err((status, message, unit, start, end)) => {
            unsafe {
                receiver(
                    ctx,
                    status,
                    bytes(&[]),
                    bytes(message.as_bytes()),
                    bytes(unit.as_deref().unwrap_or("").as_bytes()),
                    start,
                    end,
                )
            };
            status
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe extern "C" fn read_high_offset(
        ctx: *mut c_void,
        id: Bytes,
        offset: u64,
        out: *mut u8,
        capacity: usize,
        written: *mut usize,
    ) -> i32 {
        if unsafe { read(id) }.ok() != Some(b"source".as_slice()) || capacity != 1 {
            return 4;
        }
        unsafe {
            ctx.cast::<u64>().write(offset);
            out.write(42);
            written.write(1);
        }
        0
    }

    #[test]
    fn pinned_source_keeps_the_full_u64_offset_at_the_c_boundary() {
        let mut observed = 0u64;
        let mut source = PinnedInput {
            id: bytes(b"source"),
            read: read_high_offset,
            ctx: (&raw mut observed).cast(),
        };
        let mut output = [0];
        assert_eq!(
            sigmal::PinnedSource::read_at(&mut source, (1u64 << 32) + 7, &mut output)
                .unwrap()
                .unwrap()
                .get(),
            1
        );
        assert_eq!(output, [42]);
        assert_eq!(observed, (1u64 << 32) + 7);
    }
}
