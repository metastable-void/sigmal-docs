// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

#include <lld/Common/Driver.h>
#include <lld/Common/ErrorHandler.h>
#include <lld/Common/Filesystem.h>
#include <llvm/ADT/ArrayRef.h>
#include <llvm/ADT/DenseSet.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/ADT/StringMap.h>
#include <llvm/ADT/StringSet.h>
#include <llvm/ADT/Twine.h>
#include <llvm/Analysis/TargetLibraryInfo.h>
#include <llvm/AsmParser/Parser.h>
#include <llvm/BinaryFormat/COFF.h>
#include <llvm/BinaryFormat/ELF.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Object/Archive.h>
#include <llvm/Object/ELF.h>
#include <llvm/Object/COFF.h>
#include <llvm/Object/COFFImportFile.h>
#include <llvm/Object/ELFObjectFile.h>
#include <llvm/Object/ObjectFile.h>
#include <llvm/Object/Wasm.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/FileOutputBuffer.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/Casting.h>
#include <llvm/Support/CommandLine.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/TargetParser/Triple.h>

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <system_error>
#include <type_traits>
#include <utility>

LLD_HAS_DRIVER(wasm)
LLD_HAS_DRIVER(elf)
#ifdef SIGMAL_COFF
LLD_HAS_DRIVER(coff)
#endif

// LLD normally asks LLVM to register every compiled-in target.
// Only its private calls for unsupported targets are redirected here.
extern "C" void sigmal_lld_skip_target() {}

namespace {
// Serialize calls through this adapter because LLD uses a process-wide
// context and can install an LLVM fatal error handler.
std::mutex backendMutex;
}

using Receive = bool (*)(void *, const char *, size_t);
using Allocate = uint8_t *(*)(void *, size_t, size_t);

struct Destination {
  void *context;
  Receive receive;

  bool ok(llvm::StringRef bytes) const {
    return receive(context, bytes.data(), bytes.size());
  }

  bool error(llvm::StringRef message) const {
    receive(context, message.data(), message.size());
    return false;
  }
};

static bool emitObject(const char *triple, llvm::StringRef ir, Destination dest,
                       llvm::SmallVectorImpl<char> &object,
                       bool optimizeProgram = false) {
  static bool initialized = false;
  if (!initialized) {
#ifdef SIGMAL_WEBASSEMBLY
    LLVMInitializeWebAssemblyTargetInfo();
    LLVMInitializeWebAssemblyTarget();
    LLVMInitializeWebAssemblyTargetMC();
    LLVMInitializeWebAssemblyAsmPrinter();
#endif
#ifdef SIGMAL_X86
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    LLVMInitializeX86AsmPrinter();
#endif
#ifdef SIGMAL_AARCH64
    LLVMInitializeAArch64TargetInfo();
    LLVMInitializeAArch64Target();
    LLVMInitializeAArch64TargetMC();
    LLVMInitializeAArch64AsmPrinter();
#endif
    initialized = true;
  }
  // DECISION(2026-12-27): Reset LLVM codegen options for each object. Why: Wasm changes the process-global jump-table threshold and otherwise changes a later x86 object. Rejected: client call-order restrictions (they break reproducibility).
  llvm::cl::ResetAllOptionOccurrences();
  if (llvm::Triple(triple).isWasm()) {
    // DECISION(2026-12-29): Bound Wasm jump tables. Why: a large sparse term switch can silently lose branches in LLVM's Wasm lowering. Rejected: disabling all jump tables (small dispatches still benefit from them).
    auto &options = llvm::cl::getRegisteredOptions();
    auto limit = options.find("max-jump-table-size");
    if (limit == options.end())
      return dest.error("LLVM lacks a Wasm jump-table size limit");
    static_cast<llvm::cl::opt<unsigned> *>(limit->second)->setValue(4096);
  }

  llvm::LLVMContext llvmContext;
  llvm::SMDiagnostic parseError;
  std::string diagnostic;
  llvm::raw_string_ostream errors(diagnostic);
  // The assembly parser requires a trailing NUL beyond the input range.
  auto source = llvm::MemoryBuffer::getMemBufferCopy(ir);
  auto module = llvm::parseAssembly(source->getMemBufferRef(), parseError, llvmContext);
  if (!module) {
    parseError.print("sigmal", errors);
    return dest.error(diagnostic);
  }
  if (llvm::verifyModule(*module, &errors))
    return dest.error(diagnostic);

  auto *target = llvm::TargetRegistry::lookupTarget(triple, diagnostic);
  if (!target)
    return dest.error(diagnostic);
  // DECISION(2026-12-26): Emit static Wasm objects. Why: these links make bare modules, and PIC makes private data refer to __memory_base. Rejected: allowing that symbol in tests (it would keep an unneeded linker contract).
  auto relocation = llvm::Triple(triple).isWasm() ? llvm::Reloc::Static
                                                   : llvm::Reloc::PIC_;
  // DECISION(2026-12-29): Keep generic AArch64 output compatible with reserved x18 and Cortex-A53. Why: one object can serve hosted and bare callers. Rejected: host-specific register defaults (the output target is independent of the compiler host).
  const auto features = llvm::Triple(triple).getArch() == llvm::Triple::aarch64
                            ? "+strict-align,+reserve-x18,+fix-cortex-a53-835769" : "";
  std::unique_ptr<llvm::TargetMachine> machine(
      target->createTargetMachine(triple, "generic", features, {}, relocation));
  if (!machine)
    return dest.error("LLVM could not create a target machine");
  module->setTargetTriple(triple);
  module->setDataLayout(machine->createDataLayout());

  if (optimizeProgram) {
    // DECISION(2026-12-29): Optimize pure VM IR before code generation. Why: a composed scanner/parser otherwise makes one large unoptimized dispatch function slow to compile. Rejected: unoptimized machine code (it makes the scanner much slower).
    const bool wasm = llvm::Triple(triple).isWasm();
    llvm::StringSet<> checkedData;
    if (wasm) {
      for (const auto &global : module->globals())
        checkedData.insert(global.getName());
      for (auto &function : *module)
        if (!function.isDeclaration())
          function.addFnAttr("no-jump-tables", "true");
    }
    llvm::PipelineTuningOptions tuning;
    tuning.LoopInterleaving = false;
    tuning.LoopVectorization = false;
    tuning.SLPVectorization = false;
    llvm::PassBuilder builder(machine.get(), tuning);
    llvm::LoopAnalysisManager loops;
    llvm::FunctionAnalysisManager functions;
    llvm::CGSCCAnalysisManager cgscc;
    llvm::ModuleAnalysisManager modules;
    llvm::TargetLibraryInfoImpl libraries{llvm::Triple(triple)};
    libraries.disableAllFunctions();
    functions.registerPass([&] { return llvm::TargetLibraryAnalysis(libraries); });
    builder.registerModuleAnalyses(modules);
    builder.registerCGSCCAnalyses(cgscc);
    builder.registerFunctionAnalyses(functions);
    builder.registerLoopAnalyses(loops);
    builder.crossRegisterProxies(loops, functions, cgscc, modules);
    builder.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O1)
        .run(*module, modules);
    if (llvm::verifyModule(*module, &errors))
      return dest.error(diagnostic);
    // DECISION(2026-12-29): Reject optimizer-created Wasm data. Why: caller buffers can overlap new linear-memory data without a runtime guard. Rejected: trusting new data tables (they could be corrupted).
    if (wasm) {
      for (const auto &global : module->globals())
        if (!checkedData.contains(global.getName()))
          return dest.error("program optimization introduced unchecked data");
      for (auto &function : *module)
        if (!function.isDeclaration())
          function.removeFnAttr("no-jump-tables");
    }
  }

  llvm::raw_svector_ostream output(object);
  llvm::legacy::PassManager passes;
  if (machine->addPassesToEmitFile(passes, output, nullptr, llvm::CodeGenFileType::ObjectFile))
    return dest.error("LLVM could not emit an object for this target");
  passes.run(*module);
  if (object.empty())
    return dest.error("LLVM returned no object");
  return true;
}

extern "C" bool sigmal_emit_object(unsigned target, unsigned optimizeProgram,
                                   const char *ir, size_t length,
                                   void *context, Receive receive) noexcept {
  std::lock_guard<std::mutex> guard(backendMutex);
  Destination dest{context, receive};
  if (target > 3)
    return dest.error("unknown object target");
  const char *triple = target == 0 ? "wasm32-unknown-unknown"
                       : target == 1 ? "x86_64-unknown-linux-musl"
                       : target == 2 ? "x86_64-pc-windows-msvc"
                                     : "aarch64-none-elf";
  llvm::SmallVector<char, 0> object;
  return emitObject(triple, {ir, length}, dest, object,
                    optimizeProgram != 0) &&
         dest.ok({object.data(), object.size()});
}

struct ObjectBuffer {
  const char *data;
  size_t size;
};

namespace {
struct LinkRequest {
  llvm::StringMap<llvm::StringRef> inputs;
  llvm::StringMap<size_t> inputIds;
  void *context;
  Allocate allocate;
  bool requested = false;
  llvm::StringRef committed;

  LinkRequest(void *context, Allocate allocate) : context(context), allocate(allocate) {}
};

struct Scratch {
  void *bytes = nullptr;
  ~Scratch() { std::free(bytes); }
};

static uint8_t *scratchAllocate(void *context, size_t size, size_t align) {
  auto &scratch = *static_cast<Scratch *>(context);
  if (scratch.bytes || !size || align > alignof(std::max_align_t))
    return nullptr;
  scratch.bytes = std::calloc(1, size);
  return static_cast<uint8_t *>(scratch.bytes);
}

LinkRequest *active = nullptr;
constexpr llvm::StringLiteral inputName = "sigmal.o";
constexpr llvm::StringLiteral outputName = "sigmal-output";

class Output : public llvm::FileOutputBuffer {
  LinkRequest &request;
  uint8_t *bytes;
  size_t size;

public:
  Output(LinkRequest &request, uint8_t *bytes, size_t size)
      : FileOutputBuffer(outputName), request(request), bytes(bytes), size(size) {}

  uint8_t *getBufferStart() const override { return bytes; }
  uint8_t *getBufferEnd() const override { return bytes + size; }
  size_t getBufferSize() const override { return size; }

  llvm::Error commit() override {
    request.committed = llvm::StringRef(reinterpret_cast<const char *>(bytes), size);
    return llvm::Error::success();
  }
};
} // namespace

// build.rs redirects these calls in the private LLD archives.
extern "C" char *sigmal_lld_getenv(const char *) noexcept { return nullptr; }

extern "C" llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>>
sigmal_lld_read(const llvm::Twine &name, bool, bool, bool, std::optional<llvm::Align> alignment) {
  if (!active)
    return std::make_error_code(std::errc::no_such_file_or_directory);
  auto input = active->inputs.find(name.str());
  if (input == active->inputs.end())
    return std::make_error_code(std::errc::no_such_file_or_directory);
  auto bytes = input->second;
  auto buffer = llvm::WritableMemoryBuffer::getNewUninitMemBuffer(
      bytes.size(), input->getKey(), alignment);
  if (!buffer)
    return std::make_error_code(std::errc::not_enough_memory);
  std::memcpy(buffer->getBufferStart(), bytes.data(), bytes.size());
  return std::unique_ptr<llvm::MemoryBuffer>(std::move(buffer));
}

extern "C" llvm::Expected<std::unique_ptr<llvm::FileOutputBuffer>>
sigmal_lld_output(llvm::StringRef name, size_t size, unsigned) {
  if (!active || active->requested || name != outputName || size == 0)
    return llvm::createStringError(std::errc::invalid_argument, "unexpected output request");
  active->requested = true;
  // The callback owns a zeroed allocation for the entire link. LLD only borrows it.
  auto *bytes = active->allocate(active->context, size, alignof(std::max_align_t));
  if (!bytes)
    return llvm::createStringError(std::errc::not_enough_memory, "cannot allocate link output");
  if (reinterpret_cast<uintptr_t>(bytes) % alignof(std::max_align_t) != 0)
    return llvm::createStringError(std::errc::invalid_argument, "misaligned link output");
  return std::unique_ptr<llvm::FileOutputBuffer>(new Output(*active, bytes, size));
}

extern "C" std::error_code sigmal_lld_probe_input(const llvm::Twine &, llvm::sys::fs::AccessMode) {
  return std::make_error_code(std::errc::no_such_file_or_directory);
}

extern "C" std::error_code sigmal_lld_probe_output(llvm::StringRef name) {
  if (active && (name.empty() || name == outputName))
    return {};
  return std::make_error_code(std::errc::invalid_argument);
}

extern "C" void sigmal_lld_remove(llvm::StringRef name) {
  if (active && name == outputName)
    active->committed = llvm::StringRef();
}

static_assert(std::is_convertible_v<decltype(&sigmal_lld_getenv), decltype(&std::getenv)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_read), decltype(&llvm::MemoryBuffer::getFile)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_output), decltype(&llvm::FileOutputBuffer::create)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_probe_input), decltype(&llvm::sys::fs::access)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_probe_output), decltype(&lld::tryCreateFile)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_remove), decltype(&lld::unlinkAsync)>);

// LLVM emits a branch relocation for these calls, even if the undefined
// symbol has no ELF type. Record the input bindings before LLD makes
// hidden definitions local or supplies a boundary address such as 'end'.
struct CallTarget {
  bool required = false;
  bool defined = false;
  bool allCode = true;
};
using Calls = llvm::StringMap<CallTarget>;

static llvm::Error collectCalls(const llvm::object::ObjectFile &obj, Calls &calls,
                                bool executable) {
  using Symbol = llvm::object::SymbolRef;
  for (const auto &symbol : obj.symbols()) {
    auto flags = symbol.getFlags();
    if (!flags)
      return flags.takeError();
    if (!(*flags & Symbol::SF_Global) || (*flags & Symbol::SF_Undefined))
      continue;
    auto name = symbol.getName();
    if (!name)
      return name.takeError();
    auto type = symbol.getType();
    if (!type)
      return type.takeError();
    auto section = symbol.getSection();
    if (!section)
      return section.takeError();
    // Assembly can omit .type. Every candidate, including a weak one,
    // must supply executable code so the check need not repeat resolution.
    auto &target = calls[*name];
    if (executable && *name == "_start") {
      if (target.defined || (*flags & Symbol::SF_Weak) || *section == obj.section_end())
        return llvm::createStringError("expected one strong _start definition");
      llvm::object::ELFSectionRef code(**section);
      auto offset = symbol.getValue();
      if (!offset)
        return offset.takeError();
      constexpr auto mask = llvm::ELF::SHF_ALLOC | llvm::ELF::SHF_EXECINSTR;
      if ((code.getFlags() & mask) != mask || code.getType() != llvm::ELF::SHT_PROGBITS ||
          *offset >= code.getSize())
        return llvm::createStringError("_start must point inside executable code");
    }
    target.defined = true;
    if ((*type != Symbol::ST_Function && *type != Symbol::ST_Unknown) ||
        *section == obj.section_end() || !(*section)->isText())
      target.allCode = false;
  }
  for (const auto &section : obj.sections()) {
    for (const auto &rel : section.relocations()) {
      const auto arch = obj.getArch();
      if ((arch == llvm::Triple::x86_64 && rel.getType() != llvm::ELF::R_X86_64_PLT32) ||
          (arch == llvm::Triple::aarch64 && rel.getType() != llvm::ELF::R_AARCH64_CALL26 &&
           rel.getType() != llvm::ELF::R_AARCH64_JUMP26))
        continue;
      auto ref = rel.getSymbol();
      if (ref == obj.symbol_end())
        continue;
      auto flags = ref->getFlags();
      if (!flags)
        return flags.takeError();
      constexpr unsigned mask = Symbol::SF_Undefined | Symbol::SF_Hidden | Symbol::SF_Weak;
      if ((*flags & mask) != (Symbol::SF_Undefined | Symbol::SF_Hidden))
        continue;
      auto name = ref->getName();
      if (!name)
        return name.takeError();
      calls[*name].required = true;
    }
  }
  return llvm::Error::success();
}

struct WasmExports {
  bool callbacks = false;
  bool byteFold = false;
};

static llvm::Error validateCoffArchive(llvm::StringRef bytes, llvm::StringRef name) {
  auto archive = llvm::object::Archive::create(llvm::MemoryBufferRef(bytes, name));
  if (!archive)
    return archive.takeError();
  if ((*archive)->isThin() ||
      ((*archive)->kind() != llvm::object::Archive::K_COFF &&
       (*archive)->kind() != llvm::object::Archive::K_GNU) ||
      !(*archive)->hasSymbolTable())
    return llvm::createStringError("expected an indexed, self-contained COFF object archive");
  llvm::Error error = llvm::Error::success();
  for (const auto &member : (*archive)->children(error)) {
    auto file = member.getAsBinary();
    if (!file)
      return file.takeError();
    if (auto *object = llvm::dyn_cast<llvm::object::COFFObjectFile>(file->get())) {
      if (object->getArch() == llvm::Triple::x86_64 && object->isRelocatableObject())
        continue;
    } else if (auto *import = llvm::dyn_cast<llvm::object::COFFImportFile>(file->get())) {
      if (import->getMachine() == llvm::COFF::IMAGE_FILE_MACHINE_AMD64)
        continue;
    }
    return llvm::createStringError("COFF archive contains a non-x86-64 member");
  }
  return error;
}

static bool matchesObject(const llvm::object::ObjectFile &obj, unsigned target) {
  return obj.isRelocatableObject() &&
         (target == 0 ? obj.isWasm() && obj.getArch() == llvm::Triple::wasm32
          : target == 1 ? obj.isELF() && obj.getArch() == llvm::Triple::x86_64 &&
                            obj.isLittleEndian() && obj.getBytesInAddress() == 8
          : target == 2 ? obj.isCOFF() && obj.getArch() == llvm::Triple::x86_64
                        : obj.isELF() && obj.getArch() == llvm::Triple::aarch64 &&
                              obj.isLittleEndian() && obj.getBytesInAddress() == 8);
}

static llvm::Error validateObject(llvm::StringRef bytes, llvm::StringRef name,
                                  unsigned target, bool executable, llvm::ArrayRef<ObjectBuffer> entries,
                                  Calls &calls, WasmExports &requirements) {
  if (target == 2 && entries.empty() && bytes.starts_with("!<arch>\n"))
    return validateCoffArchive(bytes, name);
  auto input = llvm::MemoryBuffer::getMemBufferCopy(bytes, name);
  auto file = llvm::object::ObjectFile::createObjectFile(input->getMemBufferRef());
  if (!file)
    return file.takeError();
  const auto &obj = **file;
  if (!matchesObject(obj, target))
    return llvm::createStringError("expected a relocatable object for the link target");
  if (target == 1 || target == 3) {
    if (auto error = collectCalls(obj, calls, executable))
      return error;
  }
  if (entries.empty())
    return llvm::Error::success();
  llvm::StringMap<bool> found;
  for (const auto &entry : entries)
    found.try_emplace(llvm::StringRef(entry.data, entry.size), false);
  llvm::StringSet<> marked;
  // Only a selected entry can request a host-visible table or exchange buffer.
  if (target == 0) {
    for (const auto &section : obj.sections()) {
      auto kind = section.getName();
      if (!kind)
        return kind.takeError();
      if (*kind != "sigmal.callbacks" && *kind != "sigmal.byte_fold")
        continue;
      auto key = section.getContents();
      if (!key)
        return key.takeError();
      bool &selected = *kind == "sigmal.callbacks" ? requirements.callbacks : requirements.byteFold;
      llvm::SmallVector<llvm::StringRef, 4> names;
      key->split(names, ',');
      for (auto n : names) {
        if (n.empty() || !marked.insert(n).second)
          return llvm::createStringError("invalid Wasm callback or byte fold list");
        selected |= found.contains(n);
      }
    }
  }
  for (const auto &candidate : obj.symbols()) {
    auto symbol = candidate.getName();
    if (!symbol)
      return symbol.takeError();
    auto selected = found.find(*symbol);
    if (selected == found.end() && !marked.contains(*symbol))
      continue;
    auto flags = candidate.getFlags();
    if (!flags)
      return flags.takeError();
    auto type = candidate.getType();
    if (!type)
      return type.takeError();
    using Symbol = llvm::object::SymbolRef;
    const auto required = target == 1 || target == 3 ? Symbol::SF_Exported : Symbol::SF_Global;
    if (*type == Symbol::ST_Function && (*flags & required) &&
        !(*flags & Symbol::SF_Undefined)) {
      marked.erase(*symbol);
      if (selected != found.end())
        selected->second = true;
    }
  }
  if (!marked.empty())
    return llvm::createStringError("Wasm callback or byte fold marker names an undefined function");
  // The upper half of the page belongs to the caller. Only the stack may
  // need storage in the linked module.
  if (requirements.byteFold && !llvm::cast<llvm::object::WasmObjectFile>(obj).dataSegments().empty())
    return llvm::createStringError("a Wasm byte fold cannot share memory with static data");
  for (const auto &entry : entries) {
    llvm::StringRef name(entry.data, entry.size);
    if (!found.lookup(name))
      return llvm::createStringError(llvm::Twine("object does not define an export named ") + name);
  }
  return llvm::Error::success();
}

using ArchiveMembers = llvm::StringMap<llvm::StringRef>;

static llvm::Error validateArchive(llvm::StringRef bytes, llvm::StringRef name,
                                   unsigned target, ArchiveMembers &members) {
  if (!bytes.starts_with("!<arch>\n"))
    return llvm::createStringError("expected a self-contained GNU object archive");
  auto archive = llvm::object::Archive::create(llvm::MemoryBufferRef(bytes, name));
  if (!archive)
    return archive.takeError();
  if ((*archive)->isThin() || (*archive)->kind() != llvm::object::Archive::K_GNU ||
      !(*archive)->hasSymbolTable())
    return llvm::createStringError("expected an indexed, self-contained GNU object archive");
  llvm::DenseSet<uint64_t> offsets;
  llvm::Error error = llvm::Error::success();
  for (const auto &member : (*archive)->children(error)) {
    offsets.insert(member.getChildOffset());
    auto file = member.getAsBinary();
    if (!file)
      return file.takeError();
    auto *object = llvm::dyn_cast<llvm::object::ObjectFile>(file->get());
    if (!object || !matchesObject(*object, target))
      return llvm::createStringError("archive contains a non-relocatable or wrong-target member");
    if (target == 1 || target == 3) {
      auto memberName = member.getName();
      if (!memberName)
        return memberName.takeError();
      if (memberName->contains('\n') || memberName->contains('\r'))
        return llvm::createStringError("archive member name contains a line break");
      auto memberBytes = member.getBuffer();
      if (!memberBytes)
        return memberBytes.takeError();
      // shortcut: empty marks repeated names; LLD's text trace has no member offset.
      auto tracedName = (llvm::Twine(name) + "(" + *memberName + ")").str();
      auto [entry, inserted] = members.try_emplace(tracedName, *memberBytes);
      if (!inserted)
        entry->second = {};
    }
  }
  if (error)
    return error;
  if (offsets.empty())
    return llvm::createStringError("archive has no object members");
  // DECISION(2026-12-24): Check every indexed member against the validated walk. Why: Wasm LLD can follow an index offset into bytes the walk never visited.
  for (const auto &symbol : (*archive)->symbols()) {
    auto member = symbol.getMember();
    if (!member)
      return member.takeError();
    if (!offsets.contains(member->getChildOffset()))
      return llvm::createStringError("archive index names an unvalidated member");
  }
  return llvm::Error::success();
}

static llvm::Error collectSelectedCalls(llvm::StringRef trace,
                                        const ArchiveMembers &members,
                                        const llvm::StringSet<> &direct,
                                        Calls &calls, bool executable) {
  llvm::StringSet<> seen;
  while (!trace.empty()) {
    auto [line, rest] = trace.split('\n');
    trace = rest;
    if (line.empty() || !seen.insert(line).second)
      return llvm::createStringError("invalid archive selection trace");
    if (direct.contains(line))
      continue;
    auto member = members.find(line);
    if (member == members.end())
      return llvm::createStringError("archive selection trace names an unknown input");
    if (member->second.empty())
      return llvm::createStringError("selected archive member has a repeated name");
    auto file = llvm::object::ObjectFile::createObjectFile(
        llvm::MemoryBufferRef(member->second, line));
    if (!file)
      return file.takeError();
    if (auto failure = collectCalls(**file, calls, executable))
      return failure;
  }
  for (const auto &name : direct)
    if (!seen.contains(name.getKey()))
      return llvm::createStringError("archive selection trace omitted an input");
  return llvm::Error::success();
}

// Input sections can supply an interpreter even with --no-dynamic-linker.
// Check the load contract on LLD's final buffer before handing it back.
static llvm::Error validateExecutable(llvm::StringRef bytes, unsigned target) {
  auto file = llvm::object::ELF64LEFile::create(bytes);
  if (!file)
    return file.takeError();
  const auto &header = file->getHeader();
  const auto machine = target == 1 ? llvm::ELF::EM_X86_64 : llvm::ELF::EM_AARCH64;
  if (header.e_type != llvm::ELF::ET_EXEC || header.e_machine != machine)
    return llvm::createStringError("expected an executable for the selected ELF target");
  if (target == 3 && header.e_entry % 4 != 0)
    return llvm::createStringError("AArch64 entry is not instruction-aligned");
  auto segments = file->program_headers();
  if (!segments)
    return segments.takeError();
  bool hasEntry = false;
  for (const auto &segment : *segments) {
    if (segment.p_type == llvm::ELF::PT_INTERP || segment.p_type == llvm::ELF::PT_DYNAMIC)
      return llvm::createStringError("static executable cannot use an interpreter or dynamic segment");
    if (segment.p_type == llvm::ELF::PT_LOAD && (segment.p_flags & llvm::ELF::PF_X) &&
        header.e_entry >= segment.p_vaddr && header.e_entry - segment.p_vaddr < segment.p_filesz)
      hasEntry = true;
  }
  if (!hasEntry)
    return llvm::createStringError("_start is outside the executable load segments");
  return llvm::Error::success();
}

#ifdef SIGMAL_COFF
static llvm::Error validatePe(llvm::StringRef bytes, bool executable) {
  auto file = llvm::object::ObjectFile::createObjectFile(
      llvm::MemoryBufferRef(bytes, outputName));
  if (!file)
    return file.takeError();
  const auto *coff = llvm::dyn_cast<llvm::object::COFFObjectFile>(file->get());
  if (!coff || !coff->getPE32PlusHeader() ||
      coff->getCOFFHeader()->Machine != llvm::COFF::IMAGE_FILE_MACHINE_AMD64)
    return llvm::createStringError("expected an x86-64 PE32+ image");
  const bool dll = coff->getCOFFHeader()->Characteristics & llvm::COFF::IMAGE_FILE_DLL;
  const auto entry = coff->getPE32PlusHeader()->AddressOfEntryPoint;
  if (executable) {
    if (dll || !entry ||
        coff->getPE32PlusHeader()->Subsystem != llvm::COFF::IMAGE_SUBSYSTEM_WINDOWS_CUI)
      return llvm::createStringError("expected a Windows console executable");
    const uint64_t entryAddress = coff->getPE32PlusHeader()->ImageBase + entry;
    for (const auto &section : coff->sections()) {
      if (section.isText() && entryAddress >= section.getAddress() &&
          entryAddress - section.getAddress() < section.getSize())
        return llvm::Error::success();
    }
    return llvm::createStringError("sigmal_entry is outside executable code");
  }
  if (!dll || entry != 0)
    return llvm::createStringError("expected a code-only x86-64 PE32+ DLL");
  return llvm::Error::success();
}
#endif

static bool runLink(LinkRequest &request, Destination dest, llvm::ArrayRef<const char *> args,
                    lld::DriverDef driver, std::string *trace = nullptr) {
  if (!driver.d)
    return dest.error("linker driver unavailable");
  std::string diagnostic;
  std::string output;
  llvm::raw_string_ostream out(output);
  llvm::raw_string_ostream errors(diagnostic);
  active = &request;
  auto result = lld::lldMain(args, out, errors, {driver});
  active = nullptr;
  if (trace)
    *trace = std::move(output);
  if (!result.canRunAgain)
    lld::exitLld(result.retCode ? result.retCode : 1);
  if (result.retCode != 0)
    return dest.error(diagnostic.empty() ? "LLD link failed" : diagnostic);
  if (request.committed.empty())
    return dest.error("LLD returned no output");
  return true;
}

#ifdef SIGMAL_COFF
// The COFF driver uses file identity to suppress duplicate inputs.
extern "C" std::error_code sigmal_lld_file_id(llvm::Twine name, llvm::sys::fs::UniqueID &id) {
  auto number = active ? active->inputIds.lookup(name.str()) : 0;
  if (!number)
    return std::make_error_code(std::errc::no_such_file_or_directory);
  id = llvm::sys::fs::UniqueID(0, number);
  return {};
}
static_assert(std::is_same_v<decltype(&sigmal_lld_file_id), decltype(&llvm::sys::fs::getUniqueID)>);
#endif

#ifdef SIGMAL_UEFI
extern "C" bool sigmal_link_uefi(const char *ir, size_t length, void *context,
                                 Receive receive, Allocate allocate) noexcept {
  std::lock_guard<std::mutex> guard(backendMutex);
  Destination dest{context, receive};
  llvm::SmallVector<char, 0> object;
  if (!emitObject("x86_64-pc-windows-msvc", {ir, length}, dest, object))
    return false;
  LinkRequest request(context, allocate);
  request.inputs.try_emplace(inputName, object.data(), object.size());
  request.inputIds.try_emplace(inputName, 1);
  // /lldmingw disables discovery of the host executable and installed SDKs.
  // Neither LINK nor _LINK_ may add options to this fixed invocation.
  const char *args[] = {"lld-link", "/lldmingw", "/lldignoreenv", "/threads:1",
                        "/machine:x64", "/subsystem:efi_application", "/entry:efi_main",
                        "/nodefaultlib", "/noimplib", "/manifest:no", "/timestamp:0",
                        "/out:sigmal-output", inputName.data()};
  return runLink(request, dest, args, {lld::WinLink, lld::coff::link});
}
#endif

extern "C" bool sigmal_link_objects(unsigned target, bool executable,
                                    const ObjectBuffer *objects, size_t count,
                                    const ObjectBuffer *symbols, size_t symbolCount, size_t *failed,
                                    void *context, Receive receive, Allocate allocate) noexcept {
  std::lock_guard<std::mutex> guard(backendMutex);
  Destination dest{context, receive};
  if (target > 3)
    return dest.error("unknown link target");
  LinkRequest request(context, allocate);
  Calls calls;
  bool hasArchive = false;
  ArchiveMembers members;
  llvm::StringSet<> direct;
  if (executable && (target == 1 || target == 3))
    calls["_start"].required = true;
  WasmExports requirements;
  llvm::ArrayRef<ObjectBuffer> exports(symbols, symbolCount);
  llvm::SmallVector<const char *, 16> args;
  if (target == 2) {
    // DECISION(2026-12-24): Use LLD's SDK-free search mode with explicit MSVC-compatible linking flags. Why: /lldmingw skips host discovery but enables MinGW defaults.
    args.append({"lld-link", "/lldmingw", "/lldignoreenv", "/threads:1",
                 "/auto-import:no", "/runtime-pseudo-reloc:no", "/stdcall-fixup:no",
                 "/lld-allow-duplicate-weak:no", "/machine:x64", "/nodefaultlib",
                 "/noimplib", "/manifest:no",
                 "/timestamp:0", "/out:sigmal-output"});
    if (executable)
      args.append({"/subsystem:console", "/entry:sigmal_entry"});
    else
      args.append({"/dll", "/noentry"});
  } else {
    args.append({target == 0 ? "wasm-ld" : "ld.lld", "--threads=1", "-o",
                 outputName.data()});
  }
  // Only generated names reach the driver. Provider keys cannot become options
  // or paths. StringMap keeps the keys alive through the synchronous call.
  for (size_t i = 0; i < count; ++i) {
    auto name = i == 0 ? inputName.str() : "sigmal-" + std::to_string(i) + ".o";
    llvm::StringRef bytes(objects[i].data, objects[i].size);
    auto entry = i == 0 ? exports : llvm::ArrayRef<ObjectBuffer>();
    const bool archive = i != 0 && target != 2 &&
                         (bytes.starts_with("!<arch>\n") || bytes.starts_with("!<thin>\n"));
    hasArchive |= archive;
    auto error = archive ? validateArchive(bytes, name, target, members)
                         : validateObject(bytes, name, target, executable, entry, calls, requirements);
    if (error) {
      *failed = i;
      return dest.error(llvm::toString(std::move(error)));
    }
    if (!archive)
      direct.insert(name);
    auto input = request.inputs.try_emplace(name, bytes);
    request.inputIds.try_emplace(name, i + 1);
    args.push_back(input.first->getKeyData());
  }
  llvm::SmallVector<char, 0> runtimeObject;
  if (target == 2) {
    // FAILED(2026-12-24): Defining _fltused in each COFF object -> duplicate symbols in multi-object links. Now: link one weak definition per DLL.
    if (!emitObject("x86_64-pc-windows-msvc", "@_fltused = weak_odr global i32 0\n",
                    dest, runtimeObject))
      return false;
    auto input = request.inputs.try_emplace("sigmal-runtime.o", runtimeObject.data(),
                                             runtimeObject.size());
    request.inputIds.try_emplace("sigmal-runtime.o", count + 1);
    args.push_back(input.first->getKeyData());
  }
  llvm::SmallVector<std::string, 1> exportArgs;
  if (target == 0) {
    args.append({"--no-entry", "--fatal-warnings"});
    // Finish growing the vector before borrowing any string storage.
    for (const auto &entry : exports)
      exportArgs.push_back((llvm::Twine("--export=") + llvm::StringRef(entry.data, entry.size)).str());
    for (const auto &arg : exportArgs)
      args.push_back(arg.c_str());
    if (requirements.callbacks)
      args.append({"--export-table", "--growable-table"});
    if (requirements.byteFold && count != 1)
      return dest.error("a Wasm byte fold requires one self-contained object");
    if (requirements.byteFold)
      args.append({"--export-memory", "--stack-first", "-z", "stack-size=16384", "--initial-memory=65536",
                   "--max-memory=65536"});
  } else if (target == 2 && !executable) {
    for (const auto &entry : exports)
      exportArgs.push_back((llvm::Twine("/export:") + llvm::StringRef(entry.data, entry.size)).str());
    for (const auto &arg : exportArgs)
      args.push_back(arg.c_str());
  } else if (executable && (target == 1 || target == 3)) {
    args.append({"-static", "--entry=_start", "--no-dynamic-linker", "--no-undefined",
                 "--no-dependent-libraries", "--fatal-warnings", "-z", "noexecstack"});
  } else {
    args.append({"-shared", "--no-undefined", "--no-dependent-libraries"});
  }
  // The linker also fixes the Cortex-A53 843419 sequence in supplied objects.
  if (target == 3)
    args.push_back("--fix-cortex-a53-843419");
  lld::DriverDef driver{};
#ifdef SIGMAL_WEBASSEMBLY
  if (target == 0)
    driver = {lld::Wasm, lld::wasm::link};
#endif
#ifdef SIGMAL_X86
  if (target == 1)
    driver = {lld::Gnu, lld::elf::link};
#endif
#ifdef SIGMAL_AARCH64
  if (target == 3)
    driver = {lld::Gnu, lld::elf::link};
#endif
#ifdef SIGMAL_COFF
  if (target == 2)
    driver = {lld::WinLink, lld::coff::link};
#endif
  if ((target == 1 || target == 3) && hasArchive) {
    // DECISION(2026-12-24): Trace selected ELF members in a private link. Why: unused members cannot satisfy or fail call checks. Rejected: final-image relocation checks (they lose original symbol bindings).
    Scratch scratch;
    LinkRequest probe(&scratch, scratchAllocate);
    for (const auto &input : request.inputs)
      probe.inputs.try_emplace(input.getKey(), input.getValue());
    auto probeArgs = args;
    probeArgs.push_back("-t");
    std::string trace;
    if (!runLink(probe, dest, probeArgs, driver, &trace))
      return false;
    if (auto error = collectSelectedCalls(trace, members, direct, calls, executable))
      return dest.error(llvm::toString(std::move(error)));
  }
  for (const auto &call : calls) {
    const auto &target = call.second;
    if (target.required && (!target.defined || !target.allCode))
      return dest.error((llvm::Twine("expected a function definition for ") + call.first()).str());
  }
  if (!runLink(request, dest, args, driver))
    return false;
  if (executable && (target == 1 || target == 3)) {
    if (auto error = validateExecutable(request.committed, target))
      return dest.error(llvm::toString(std::move(error)));
  }
#ifdef SIGMAL_COFF
  if (target == 2) {
    if (auto error = validatePe(request.committed, executable))
      return dest.error(llvm::toString(std::move(error)));
  }
#endif
  return true;
}
