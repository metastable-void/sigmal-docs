// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

use crate::{
    Artifact, BoundExport, Checked, Diagnostic, ErrorKind, Export, ProviderError, ProviderResult,
    RecordExports, Startup, Target, backend_error, emit, validate_exports,
};
use alloc::{borrow::Cow, string::String, vec::Vec};
use core::{ffi::c_void, slice};

/// An ordered link input. The first must be a relocatable object. Later inputs
/// may also be indexed, self-contained target archives. `Some` supplies the
/// complete bytes, even if empty.
/// `None` asks the [`LinkOptions`] provider or reports a missing input.
#[derive(Clone, Copy, Debug)]
pub struct LinkInput<'a> {
    pub key: &'a str,
    pub bytes: Option<&'a [u8]>,
}

#[repr(C)]
struct ObjectBuffer {
    data: *const u8,
    size: usize,
}

type Receive = unsafe extern "C" fn(*mut c_void, *const u8, usize) -> bool;
type Allocate = unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut u8;

unsafe extern "C" {
    fn sigmal_emit_object(
        target: u32,
        optimize_program: u32,
        ir: *const u8,
        length: usize,
        context: *mut c_void,
        receive: Receive,
    ) -> bool;

    #[cfg(feature = "llvm-uefi")]
    fn sigmal_link_uefi(
        ir: *const u8,
        length: usize,
        context: *mut c_void,
        receive: Receive,
        allocate: Allocate,
    ) -> bool;

    fn sigmal_link_objects(
        target: u32,
        executable: bool,
        objects: *const ObjectBuffer,
        count: usize,
        exports: *const ObjectBuffer,
        export_count: usize,
        failed: *mut usize,
        context: *mut c_void,
        receive: Receive,
        allocate: Allocate,
    ) -> bool;
}

pub(crate) fn object(ir: &str, target: Target) -> Result<Vec<u8>, String> {
    emit_object(ir, target, false)
}

pub(crate) fn program_object(ir: &str, target: Target) -> Result<Vec<u8>, String> {
    emit_object(ir, target, true)
}

fn emit_object(ir: &str, target: Target, optimize_program: bool) -> Result<Vec<u8>, String> {
    let output = run_backend(usize::MAX, |context| {
        // Both input and receiver live until the synchronous call returns.
        unsafe {
            sigmal_emit_object(
                target as u32,
                u32::from(optimize_program),
                ir.as_ptr(),
                ir.len(),
                context,
                receive,
            )
        }
    })?;
    if output.reply.is_empty() {
        return Err("backend returned no object".into());
    }
    Ok(output.reply)
}

/// Link the entry object and its dependencies from a single snapshot.
/// The first input must define the exported function.
///
/// # Safety
/// Use inputs from trusted toolchains only. LLVM and LLD parse object and
/// archive formats in process. Their format checks do not make arbitrary bytes safe.
pub unsafe fn link_objects(
    target: Target,
    export: &str,
    inputs: &[LinkInput<'_>],
) -> crate::Result<Vec<u8>> {
    unsafe { Artifact::link_objects(target, export, inputs) }.map(Artifact::into_vec)
}

impl Artifact {
    /// Link saved objects and keep the buffer LLD wrote.
    ///
    /// # Safety
    /// All objects must come from trusted toolchains, as for [`link_objects`].
    pub unsafe fn link_objects(
        target: Target,
        export: &str,
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Self> {
        unsafe { LinkOptions::default().link_objects(target, export, inputs) }
    }
}

/// Supply one trusted link input in order, in as many chunks as needed.
/// Return success only after the last byte. A chunk can be reused on return
/// from `offer`. All reads must use the same snapshot as the rest of the build.
pub type ObjectProvider<'a> =
    dyn FnMut(&str, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult + 'a;

/// Limits apply to one link. Both default to `usize::MAX`. Neither bounds
/// working memory or the size of an intermediate object produced by LLVM.
pub struct LinkOptions<'a> {
    /// Called once per unresolved input in plan order, outside the driver lock.
    pub provider: Option<&'a mut ObjectProvider<'a>>,
    /// Total payload bytes accepted from the provider across all objects.
    pub provider_bytes: usize,
    /// Maximum final image size, excluding any leading alignment padding.
    pub output_bytes: usize,
}

impl Default for LinkOptions<'_> {
    fn default() -> Self {
        Self {
            provider: None,
            provider_bytes: usize::MAX,
            output_bytes: usize::MAX,
        }
    }
}

/// A checked Sigmal unit can expose ordinary scalar entry signatures
/// to an executable's startup object.
pub enum ExecutableExports<'a> {
    Function(&'a BoundExport<'a>),
    Record(&'a RecordExports<'a>),
    ByteFold(Export<'a>),
}

#[derive(PartialEq)]
enum LinkMode {
    Library,
    Executable,
}

impl LinkOptions<'_> {
    /// Link saved objects. The first defines the named export.
    ///
    /// # Safety
    /// All objects, including those from the provider, must come from trusted
    /// toolchains. LLVM and LLD parse their contents in process.
    pub unsafe fn link_objects(
        self,
        target: Target,
        export: &str,
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.link_object_exports(target, &[export], inputs) }
    }

    /// Relink saved objects with a nonempty list of distinct entry points.
    /// The first object must define every requested function.
    ///
    /// # Safety
    /// All inputs must come from trusted toolchains as for [`Self::link_objects`].
    pub unsafe fn link_object_exports(
        self,
        target: Target,
        exports: &[&str],
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.finish(target, exports, inputs, LinkMode::Library) }
    }

    /// Link a checked `run` export with a built-in x86-64 startup adapter.
    /// ELF uses a separate startup object. EFI emits the adapter with the entry.
    /// The object provider is never called. The output byte limit applies.
    pub fn link_program(
        self,
        startup: Startup,
        entry: &BoundExport<'_>,
        unit: &Checked,
    ) -> crate::Result<Artifact> {
        Target::X86_64.require_backend()?;
        startup.validate(entry)?;
        #[cfg(feature = "llvm-x86")]
        {
            let bytes: &[u8] = match startup {
                #[cfg(feature = "llvm-uefi")]
                Startup::Uefi => {
                    let mut ir = entry.llvm_ir(unit)?;
                    ir.push_str(if entry.imports.is_empty() {
                        include_str!("../native/uefi.ll")
                    } else {
                        include_str!("../native/uefi-console.ll")
                    });
                    // The driver sees only the checked function and the fixed adapter.
                    return collect(self.output_bytes, |context| unsafe {
                        sigmal_link_uefi(ir.as_ptr(), ir.len(), context, receive, allocate)
                    })
                    .map_err(backend_error);
                }
                #[cfg(not(feature = "llvm-uefi"))]
                Startup::Uefi => unreachable!("validate rejected UEFI"),
                Startup::Linux => include_bytes!(concat!(env!("OUT_DIR"), "/linux.o")),
                Startup::QemuPvh => include_bytes!(concat!(env!("OUT_DIR"), "/qemu-pvh.o")),
            };
            let input = LinkInput {
                key: "startup.o",
                bytes: Some(bytes),
            };
            // The only external object comes from our build. The ABI check
            // above covers both the entry and the optional byte writer.
            unsafe { self.link_executable(ExecutableExports::Function(entry), unit, &[input]) }
        }
        #[cfg(not(feature = "llvm-x86"))]
        {
            let _ = unit;
            unreachable!("require_backend rejected x86-64")
        }
    }

    /// Link a checked pure byte-list program with the built-in Linux stream adapter.
    /// The adapter bounds input and output to 64 KiB and uses 64 MiB of scratch.
    pub fn link_pure_program(
        self,
        entry: &crate::Export<'_>,
        unit: &Checked,
    ) -> crate::Result<Artifact> {
        self.link_pure_stream(entry, unit, None)
    }

    /// Link a checked frame or retained-state program with the built-in Linux session adapter.
    pub fn link_pure_session(
        self,
        entry: &crate::Export<'_>,
        unit: &Checked,
    ) -> crate::Result<Artifact> {
        self.link_pure_stream(entry, unit, Some(emit::session_kind(unit)?))
    }

    fn link_pure_stream(
        self,
        entry: &crate::Export<'_>,
        unit: &Checked,
        session: Option<emit::SessionKind>,
    ) -> crate::Result<Artifact> {
        Target::X86_64.require_backend()?;
        entry.validate_program()?;
        if entry.arity != 0 {
            return Err(Diagnostic::unsupported(
                "built-in Linux pure-program startup takes no U32 arguments",
            ));
        }
        if entry.name != "run" {
            return Err(Diagnostic::unsupported(
                "built-in Linux pure-program startup requires run",
            ));
        }
        #[cfg(feature = "llvm-x86")]
        {
            let object = match session {
                Some(emit::SessionKind::Retained) => {
                    entry.retained_program_object(unit, Target::X86_64)?
                }
                _ => entry.program_object(unit, Target::X86_64)?,
            };
            let startup = match session {
                Some(emit::SessionKind::Retained) => {
                    include_bytes!(concat!(env!("OUT_DIR"), "/linux-retained-session.o")).as_slice()
                }
                Some(emit::SessionKind::Replay) => {
                    include_bytes!(concat!(env!("OUT_DIR"), "/linux-session.o")).as_slice()
                }
                None => include_bytes!(concat!(env!("OUT_DIR"), "/linux-program.o")).as_slice(),
            };
            let inputs = [
                LinkInput {
                    key: "sigmal.o",
                    bytes: Some(&object),
                },
                LinkInput {
                    key: "startup.o",
                    bytes: Some(startup),
                },
            ];
            unsafe { self.finish(Target::X86_64, &[entry.name], &inputs, LinkMode::Executable) }
        }
        #[cfg(not(feature = "llvm-x86"))]
        {
            let _ = (entry, unit, session);
            unreachable!("require_backend rejected x86-64")
        }
    }

    /// Link a static x86-64 ELF executable. The first input defines the
    /// listed functions. The inputs must also define a strong `_start`
    /// in executable code. No runtime or startup object is added.
    ///
    /// # Safety
    /// Supply only trusted objects, as for [Self::link_objects]. The caller
    /// must ensure the entry adapter uses the correct ABI and memory layout.
    pub unsafe fn link_executable_objects(
        self,
        exports: &[&str],
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.finish(Target::X86_64, exports, inputs, LinkMode::Executable) }
    }

    /// Link a static AArch64 ELF image with a caller-supplied `_start`.
    /// LLD supplies its default load layout. The caller supplies machine or OS services.
    ///
    /// # Safety
    /// Supply only trusted objects and an entry suitable for the intended loader.
    pub unsafe fn link_aarch64_executable_objects(
        self,
        exports: &[&str],
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.finish(Target::AArch64, exports, inputs, LinkMode::Executable) }
    }

    /// Link a Windows console executable. A trusted input defines
    /// `sigmal_entry`, which must terminate the process without returning.
    /// Import libraries may be supplied as indexed COFF archives.
    ///
    /// # Safety
    /// Supply only trusted inputs and a process entry that obeys the Windows ABI.
    pub unsafe fn link_windows_executable_objects(
        self,
        functions: &[&str],
        inputs: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe {
            self.finish(
                Target::WindowsX86_64,
                functions,
                inputs,
                LinkMode::Executable,
            )
        }
    }

    /// Emit the Sigmal object first, then link an x86-64 executable with
    /// the supplied startup code and dependencies, in the given order.
    ///
    /// # Safety
    /// The requirements of [Self::link_executable_objects] apply.
    pub unsafe fn link_executable(
        self,
        exports: ExecutableExports<'_>,
        unit: &Checked,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.link_executable_for(Target::X86_64, exports, unit, dependencies) }
    }

    /// Emit the Sigmal object, then link an AArch64 image with the supplied entry.
    ///
    /// # Safety
    /// The requirements of [Self::link_aarch64_executable_objects] apply.
    pub unsafe fn link_aarch64_executable(
        self,
        exports: ExecutableExports<'_>,
        unit: &Checked,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.link_executable_for(Target::AArch64, exports, unit, dependencies) }
    }

    /// Emit checked functions, then link them with an explicit Windows entry
    /// object and any needed import libraries.
    ///
    /// # Safety
    /// The requirements of [Self::link_windows_executable_objects] apply.
    pub unsafe fn link_windows_executable(
        self,
        functions: ExecutableExports<'_>,
        unit: &Checked,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        unsafe { self.link_executable_for(Target::WindowsX86_64, functions, unit, dependencies) }
    }

    unsafe fn link_executable_for(
        self,
        t: Target,
        exports: ExecutableExports<'_>,
        unit: &Checked,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        let (object, names) = match exports {
            ExecutableExports::Function(f) => (f.object(unit, t)?, alloc::vec![f.export.name]),
            ExecutableExports::Record(r) => (
                r.object(unit, t)?,
                r.entries.iter().map(|f| f.name()).collect(),
            ),
            ExecutableExports::ByteFold(f) => (f.byte_fold_object(unit, t)?, alloc::vec![f.name]),
        };
        let mut inputs = Vec::with_capacity(1 + dependencies.len());
        inputs.push(LinkInput {
            key: "sigmal.o",
            bytes: Some(&object),
        });
        inputs.extend_from_slice(dependencies);
        unsafe { self.finish(t, &names, &inputs, LinkMode::Executable) }
    }

    /// Emit and link a selection of record fields in memory.
    pub fn link_record(
        self,
        exports: &RecordExports<'_>,
        unit: &Checked,
        target: Target,
    ) -> crate::Result<Artifact> {
        // The only object is generated here from a checked unit.
        unsafe { self.link_record_with(exports, unit, target, &[]) }
    }

    /// Link the selected fields against the same ordered dependencies.
    ///
    /// # Safety
    /// The trust requirement of [Self::link_objects] applies to every input.
    pub unsafe fn link_record_with(
        self,
        exports: &RecordExports<'_>,
        unit: &Checked,
        target: Target,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        if target == Target::Wasm32 && !dependencies.is_empty() && exports.has_byte_folds() {
            return Err(Diagnostic::unsupported(
                "a Wasm byte fold requires one self-contained object",
            ));
        }
        let obj = exports.object(unit, target)?;
        let names: Vec<_> = exports.entries.iter().map(|entry| entry.name()).collect();
        unsafe { self.link_generated(target, &names, &obj, dependencies) }
    }

    /// Emit the entry before requesting its dependencies in order.
    ///
    /// # Safety
    /// The trust requirement of [`Self::link_objects`] applies to every input.
    pub unsafe fn link(
        self,
        entry: &BoundExport<'_>,
        unit: &Checked,
        target: Target,
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        let obj = entry.object(unit, target)?;
        unsafe { self.link_generated(target, &[entry.export.name], &obj, dependencies) }
    }

    unsafe fn link_generated(
        self,
        target: Target,
        names: &[&str],
        object: &[u8],
        dependencies: &[LinkInput<'_>],
    ) -> crate::Result<Artifact> {
        let mut inputs = Vec::with_capacity(1 + dependencies.len());
        inputs.push(LinkInput {
            key: "sigmal.o",
            bytes: Some(object),
        });
        inputs.extend_from_slice(dependencies);
        unsafe { self.link_object_exports(target, names, &inputs) }
    }

    /// Link a self-contained byte fold. Only the output limit applies.
    pub fn link_byte_fold(
        self,
        entry: Export<'_>,
        unit: &Checked,
        target: Target,
    ) -> crate::Result<Artifact> {
        let obj = entry.byte_fold_object(unit, target)?;
        let input = LinkInput {
            key: "sigmal.o",
            bytes: Some(&obj),
        };
        // The fold has no external objects.
        unsafe { self.link_objects(target, entry.name, &[input]) }
    }

    fn load(&mut self, key: &str) -> crate::Result<Vec<u8>> {
        let error = |kind, message| Diagnostic {
            kind,
            unit: Some(key.into()),
            ..Diagnostic::new(0..0, message)
        };
        let missing = || error(ErrorKind::InputMissing, "required object is missing");
        let provider = self.provider.as_mut().ok_or_else(missing)?;
        let mut bytes = Vec::new();
        let mut offered = false;
        let mut refused = None;
        let status = provider(key, &mut |chunk| {
            offered = true;
            if refused.is_some() {
                return Err(ProviderError::Failed);
            }
            if chunk.len() > self.provider_bytes {
                refused = Some("object provider byte limit exceeded");
            } else if bytes.try_reserve(chunk.len()).is_err() {
                refused = Some("cannot allocate object input");
            } else {
                bytes.extend_from_slice(chunk);
                self.provider_bytes -= chunk.len();
                return Ok(());
            }
            Err(ProviderError::Failed)
        });
        if let Some(reason) = refused {
            return Err(error(ErrorKind::Backend, reason));
        }
        match status {
            Ok(()) => Ok(bytes),
            Err(ProviderError::Missing) if !offered => Err(missing()),
            Err(_) => Err(error(ErrorKind::ProviderFailed, "object read failed")),
        }
    }

    unsafe fn finish(
        mut self,
        target: Target,
        exports: &[&str],
        inputs: &[LinkInput<'_>],
        mode: LinkMode,
    ) -> crate::Result<Artifact> {
        target.require_backend()?;
        validate_exports(exports.iter().copied())?;
        let symbols: Vec<_> = exports
            .iter()
            .map(|name| ObjectBuffer {
                data: name.as_ptr(),
                size: name.len(),
            })
            .collect();
        if inputs.is_empty() {
            return Err(Diagnostic::unsupported("missing entry object in link plan"));
        }
        // Finish reads before taking the native driver lock. The borrowed and
        // collected buffers stay live while LLVM validates them and LLD links.
        let data = inputs
            .iter()
            .map(|input| match input.bytes {
                Some(bytes) => Ok(Cow::Borrowed(bytes)),
                None => self.load(input.key).map(Cow::Owned),
            })
            .collect::<crate::Result<Vec<_>>>()?;
        let objects: Vec<_> = data
            .iter()
            .map(|bytes| ObjectBuffer {
                data: bytes.as_ptr(),
                size: bytes.len(),
            })
            .collect();
        let mut failed = inputs.len();
        // All names and buffers live until this synchronous call returns.
        collect(self.output_bytes, |context| unsafe {
            sigmal_link_objects(
                target as u32,
                mode == LinkMode::Executable,
                objects.as_ptr(),
                objects.len(),
                symbols.as_ptr(),
                symbols.len(),
                &mut failed,
                context,
                receive,
                allocate,
            )
        })
        .map_err(|message| Diagnostic {
            unit: inputs.get(failed).map(|input| input.key.into()),
            ..backend_error(message)
        })
    }
}

#[derive(Default)]
struct Output {
    image: Artifact,
    reply: Vec<u8>,
    reply_failed: bool,
    output_bytes: usize,
    oversized: bool,
}

fn run_backend(
    output_bytes: usize,
    run: impl FnOnce(*mut c_void) -> bool,
) -> Result<Output, String> {
    let mut output = Output {
        output_bytes,
        ..Output::default()
    };
    let success = run((&raw mut output).cast());
    if output.oversized {
        return Err("linked image exceeds output byte limit".into());
    }
    if output.reply_failed {
        return Err("cannot allocate backend reply".into());
    }
    if success {
        return Ok(output);
    }
    drop(output.image);
    if output.reply.is_empty() {
        Err("backend returned no diagnostic".into())
    } else {
        Err(String::from_utf8_lossy(&output.reply).into_owned())
    }
}

fn collect(output_bytes: usize, run: impl FnOnce(*mut c_void) -> bool) -> Result<Artifact, String> {
    let output = run_backend(output_bytes, run)?;
    if output.image.as_bytes().is_empty() || !output.reply.is_empty() {
        return Err("backend returned no complete link image".into());
    }
    Ok(output.image)
}

// A byte vector may start at an odd address. Lend LLD an aligned range
// inside it and retain the original base for the allocator.
unsafe extern "C" fn allocate(context: *mut c_void, size: usize, align: usize) -> *mut u8 {
    let output = unsafe { &mut *context.cast::<Output>() };
    if size > output.output_bytes {
        output.oversized = true;
        return core::ptr::null_mut();
    }
    let image = &mut output.image;
    if !image.storage.is_empty() || size == 0 || !align.is_power_of_two() {
        return core::ptr::null_mut();
    }
    let Some(capacity) = size.checked_add(align - 1) else {
        return core::ptr::null_mut();
    };
    if image.storage.try_reserve_exact(capacity).is_err() {
        return core::ptr::null_mut();
    }
    image.start = image.storage.as_ptr().addr().wrapping_neg() & (align - 1);
    // Zero padding as well as section contents before exposing the buffer.
    image.storage.resize(image.start + size, 0);
    unsafe { image.storage.as_mut_ptr().add(image.start) }
}

unsafe extern "C" fn receive(context: *mut c_void, data: *const u8, size: usize) -> bool {
    // LLVM lends its object until return. Keep any diagnostic separate
    // from an image LLD may already have started writing.
    let output = context.cast::<Output>();
    let bytes = unsafe { &mut (*output).reply };
    bytes.clear();
    if size == 0 {
        return false;
    }
    if bytes.try_reserve_exact(size).is_err() {
        unsafe { (*output).reply_failed = true };
        return false;
    }
    bytes.extend_from_slice(unsafe { slice::from_raw_parts(data, size) });
    true
}

// A successful link must leave the allocation lent to LLD in the returned
// artifact. A callback that copies a finished image would fail this test.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compiler;

    unsafe extern "C" fn no_buffer(_: *mut c_void, _: usize, _: usize) -> *mut u8 {
        core::ptr::null_mut()
    }

    unsafe extern "C" fn no_copy(_: *mut c_void, _: *const u8, _: usize) -> bool {
        false
    }

    #[cfg(feature = "llvm-wasm")]
    #[test]
    fn program_optimizer_rejects_unchecked_wasm_data() {
        let ir = "@s = internal global [2 x i32] zeroinitializer
define i32 @run(i32 %x) {
  %p = getelementptr i8, ptr @s, i32 4
  %a = load i32, ptr @s
  %b = load i32, ptr %p
  store i32 %x, ptr %p
  store i32 %b, ptr @s
  ret i32 %a
}
";
        assert!(object(ir, Target::Wasm32).is_ok());
        assert_eq!(
            program_object(ir, Target::Wasm32).unwrap_err(),
            "program optimization introduced unchecked data"
        );
    }

    #[test]
    fn an_incomplete_link_cannot_publish_its_image() {
        let wrong_kind = collect(usize::MAX, |ctx| unsafe { receive(ctx, b"x".as_ptr(), 1) });
        assert_eq!(
            wrong_kind.unwrap_err(),
            "backend returned no complete link image"
        );
        let error = collect(usize::MAX, |ctx| unsafe {
            for (n, align) in [(0, 1), (1, 0), (1, 3), (usize::MAX, 2)] {
                assert!(allocate(ctx, n, align).is_null());
            }
            let p = allocate(ctx, 16, 64);
            assert!(!p.is_null());
            assert_eq!(p.addr() % 64, 0);
            assert_eq!(slice::from_raw_parts(p, 16), [0; 16]);
            p.write(42);
            assert!(allocate(ctx, 16, 64).is_null());
            assert!(receive(ctx, b"failed".as_ptr(), 6));
            assert_eq!(p.read(), 42);
            false
        })
        .unwrap_err();
        assert_eq!(error, "failed");
    }

    #[test]
    fn link_in_place_after_refusing_the_first_output_buffer() {
        let unit = Compiler::new().check(b"x : .machine.U32 = 42; x").unwrap();
        for target in [Target::Wasm32, Target::X86_64] {
            if target.require_backend().is_err() {
                continue;
            }
            let object = unit.object("answer", 0, target).unwrap();
            let input = ObjectBuffer {
                data: object.as_ptr(),
                size: object.len(),
            };
            let link = |context, receive, allocate| {
                let mut failed = 1;
                unsafe {
                    sigmal_link_objects(
                        target as u32,
                        false,
                        &input,
                        1,
                        &ObjectBuffer {
                            data: b"answer".as_ptr(),
                            size: 6,
                        },
                        1,
                        &mut failed,
                        context,
                        receive,
                        allocate,
                    )
                }
            };
            let error = collect(usize::MAX, |ctx| {
                link(ctx, receive as Receive, no_buffer as Allocate)
            })
            .unwrap_err();
            assert!(error.contains("cannot allocate link output"), "{error}");

            let mut address = core::ptr::null();
            let artifact = collect(usize::MAX, |ctx| {
                let ok = link(ctx, no_copy, allocate);
                address = unsafe { &*ctx.cast::<Output>() }.image.as_bytes().as_ptr();
                ok
            })
            .unwrap();
            assert_eq!(artifact.as_bytes().as_ptr(), address);
            assert_eq!(artifact.as_bytes(), unit.link("answer", 0, target).unwrap());
        }
    }
}
