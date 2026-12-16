// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0

#include <lld/Common/Driver.h>
#include <lld/Common/ErrorHandler.h>
#include <lld/Common/Filesystem.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/ADT/Twine.h>
#include <llvm/AsmParser/Parser.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Verifier.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Object/ObjectFile.h>
#include <llvm/Support/FileOutputBuffer.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/SourceMgr.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Target/TargetMachine.h>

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
#include <vector>

LLD_HAS_DRIVER(wasm)
LLD_HAS_DRIVER(elf)

namespace {
// Serialize calls through this adapter because LLD uses a process-wide
// context and can install an LLVM fatal error handler.
std::mutex backendMutex;
}

using Receive = void (*)(void *, const char *, size_t);

struct Destination {
  void *context;
  Receive receive;

  bool ok(llvm::StringRef bytes) const {
    receive(context, bytes.data(), bytes.size());
    return true;
  }

  bool error(llvm::StringRef message) const {
    receive(context, message.data(), message.size());
    return false;
  }
};

extern "C" bool sigmal_emit_object(bool wasm, const char *ir, size_t length,
                                   void *context, Receive receive) noexcept {
  std::lock_guard<std::mutex> guard(backendMutex);
  static bool initialized = false;
  if (!initialized) {
    LLVMInitializeWebAssemblyTargetInfo();
    LLVMInitializeWebAssemblyTarget();
    LLVMInitializeWebAssemblyTargetMC();
    LLVMInitializeWebAssemblyAsmPrinter();
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    LLVMInitializeX86AsmPrinter();
    initialized = true;
  }

  Destination dest{context, receive};
  llvm::LLVMContext llvmContext;
  llvm::SMDiagnostic parseError;
  std::string diagnostic;
  llvm::raw_string_ostream errors(diagnostic);
  // The assembly parser requires a trailing NUL beyond the input range.
  auto source = llvm::MemoryBuffer::getMemBufferCopy({ir, length});
  auto module = llvm::parseAssembly(source->getMemBufferRef(), parseError, llvmContext);
  if (!module) {
    parseError.print("sigmal", errors);
    return dest.error(diagnostic);
  }
  if (llvm::verifyModule(*module, &errors))
    return dest.error(diagnostic);

  auto triple = wasm ? "wasm32-unknown-unknown" : "x86_64-unknown-linux-musl";
  auto *target = llvm::TargetRegistry::lookupTarget(triple, diagnostic);
  if (!target)
    return dest.error(diagnostic);
  std::unique_ptr<llvm::TargetMachine> machine(
      target->createTargetMachine(triple, "generic", "", {}, llvm::Reloc::PIC_));
  if (!machine)
    return dest.error("LLVM could not create a target machine");
  module->setTargetTriple(triple);
  module->setDataLayout(machine->createDataLayout());

  llvm::SmallVector<char, 0> object;
  llvm::raw_svector_ostream output(object);
  llvm::legacy::PassManager passes;
  if (machine->addPassesToEmitFile(passes, output, nullptr, llvm::CodeGenFileType::ObjectFile))
    return dest.error("LLVM could not emit an object for this target");
  passes.run(*module);
  if (object.empty())
    return dest.error("LLVM returned no object");
  return dest.ok(output.str());
}

namespace {
struct LinkRequest {
  llvm::StringRef object;
  std::vector<uint8_t> result;
};

LinkRequest *active = nullptr;
constexpr llvm::StringLiteral inputName = "sigmal.o";
constexpr llvm::StringLiteral outputName = "sigmal-output";

class Output : public llvm::FileOutputBuffer {
  LinkRequest &request;
  mutable std::vector<uint8_t> bytes;

public:
  Output(LinkRequest &request, size_t size)
      : FileOutputBuffer(outputName), request(request), bytes(size) {}

  uint8_t *getBufferStart() const override { return bytes.data(); }
  uint8_t *getBufferEnd() const override { return bytes.data() + bytes.size(); }
  size_t getBufferSize() const override { return bytes.size(); }

  llvm::Error commit() override {
    request.result = std::move(bytes);
    return llvm::Error::success();
  }
};
} // namespace

// build.rs redirects these calls in the private LLD archives.
extern "C" char *sigmal_lld_getenv(const char *) noexcept { return nullptr; }

extern "C" llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>>
sigmal_lld_read(const llvm::Twine &name, bool, bool, bool, std::optional<llvm::Align> alignment) {
  if (!active || name.str() != inputName)
    return std::make_error_code(std::errc::no_such_file_or_directory);

  auto buffer = llvm::WritableMemoryBuffer::getNewUninitMemBuffer(
      active->object.size(), inputName, alignment);
  if (!buffer)
    return std::make_error_code(std::errc::not_enough_memory);
  std::memcpy(buffer->getBufferStart(), active->object.data(), active->object.size());
  return std::unique_ptr<llvm::MemoryBuffer>(std::move(buffer));
}

extern "C" llvm::Expected<std::unique_ptr<llvm::FileOutputBuffer>>
sigmal_lld_output(llvm::StringRef name, size_t size, unsigned) {
  if (!active || name != outputName || size == 0)
    return llvm::createStringError(std::errc::invalid_argument, "unexpected output request");
  return std::unique_ptr<llvm::FileOutputBuffer>(new Output(*active, size));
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
    active->result.clear();
}

static_assert(std::is_convertible_v<decltype(&sigmal_lld_getenv), decltype(&std::getenv)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_read), decltype(&llvm::MemoryBuffer::getFile)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_output), decltype(&llvm::FileOutputBuffer::create)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_probe_input), decltype(&llvm::sys::fs::access)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_probe_output), decltype(&lld::tryCreateFile)>);
static_assert(std::is_same_v<decltype(&sigmal_lld_remove), decltype(&lld::unlinkAsync)>);

extern "C" bool sigmal_link_object(bool wasm, const char *object, size_t length,
                                   const char *symbol, size_t symbolLength,
                                   void *context, Receive receive) noexcept {
  std::lock_guard<std::mutex> guard(backendMutex);
  Destination dest{context, receive};
  LinkRequest request{{object, length}, {}};
  auto input = llvm::MemoryBuffer::getMemBufferCopy(request.object, inputName);
  auto file = llvm::object::ObjectFile::createObjectFile(input->getMemBufferRef());
  if (!file)
    return dest.error(llvm::toString(file.takeError()));
  const auto &inputObject = **file;
  auto arch = wasm ? llvm::Triple::wasm32 : llvm::Triple::x86_64;
  if (!inputObject.isRelocatableObject() || inputObject.getArch() != arch ||
      (wasm ? !inputObject.isWasm() : !inputObject.isELF()))
    return dest.error("object does not match the link target");

  llvm::StringRef exportName(symbol, symbolLength);
  llvm::SmallVector<const char *, 9> args{
      wasm ? "wasm-ld" : "ld.lld", "--threads=1", "-o", outputName.data(), inputName.data()};
  std::string entry;
  if (wasm) {
    entry = (llvm::Twine("--export=") + exportName).str();
    args.append({"--no-entry", "--fatal-warnings", entry.c_str()});
  } else {
    bool found = false;
    for (const auto &candidate : inputObject.symbols()) {
      auto name = candidate.getName();
      if (!name)
        return dest.error(llvm::toString(name.takeError()));
      if (*name != exportName)
        continue;
      auto flags = candidate.getFlags();
      if (!flags)
        return dest.error(llvm::toString(flags.takeError()));
      using Symbol = llvm::object::SymbolRef;
      if ((*flags & (Symbol::SF_Exported | Symbol::SF_Undefined)) == Symbol::SF_Exported) {
        found = true;
        break;
      }
    }
    if (!found)
      return dest.error(
          (llvm::Twine("object does not define an export named ") + exportName).str());
    args.append({"-shared", "--no-undefined"});
  }
  const lld::DriverDef driver = wasm ? lld::DriverDef{lld::Wasm, lld::wasm::link}
                                     : lld::DriverDef{lld::Gnu, lld::elf::link};
  std::string diagnostic;
  llvm::raw_null_ostream out;
  llvm::raw_string_ostream errors(diagnostic);
  active = &request;
  auto result = lld::lldMain(args, out, errors, {driver});
  active = nullptr;
  if (!result.canRunAgain)
    lld::exitLld(result.retCode ? result.retCode : 1);
  if (result.retCode != 0)
    return dest.error(diagnostic.empty() ? "LLD link failed" : diagnostic);
  if (request.result.empty())
    return dest.error("LLD returned no output");
  return dest.ok({reinterpret_cast<const char *>(request.result.data()), request.result.size()});
}
