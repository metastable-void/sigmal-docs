# Operating systems

On a hosted target, an OS-specific library exposes the services available to a Sigmal program. For example, such a library can supply a capability for reading from a handle opened by the operating system. Code that takes the capability as an argument can use it through its explicit interface.

The CPU and memory target alone cannot determine which services exist. A program using the same processor might run under an OS, under firmware, or directly on the machine. A freestanding program that needs a console might use a board-specific device handler. An EFI application can use the services its firmware supplies.

A filesystem is one possible OS service. Neither a running program nor the compiler's development environment requires one. The choice of how to find [compile units](compile-units.md) is independent of the services available to the resulting program.

An OS library can return a handle owned by a safe scope. When that scope exits normally with the handle still in its care, the program's explicit effect handler executes its close. An interface that borrows a caller-owned handle leaves responsibility for closing it with the caller. A handler closing several owned handles documents their order, and the resource API specifies how it reports a close failure alongside the body result. [Scope-exit cleanup](ownership.md#scope-exit-cleanup)

## Sigmal-native OS libraries

The goal is to write hosted libraries in Sigmal against the platform’s supported application ABI. On Linux, a target adapter can issue system calls directly. The public library can expose an operation as a typed request with an owned result or an explicit error, independently of libc’s names, signatures, and `errno` convention. Only the selected handler performs the OS operation. A program can also choose a libc-backed implementation or supply its own handler. [Linux system call conventions](https://man7.org/linux/man-pages/man2/syscall.2.html) · [Typed effects](effects.md)

An OS-specific interface can expose facilities beyond portable Unix services. A Linux library might offer Netlink queries and notifications, or operations on eBPF maps. Its contract identifies which facilities and permissions a request needs and how it reports an unavailable or denied operation. These are optional library capabilities. [Linux Netlink](https://docs.kernel.org/userspace-api/netlink/intro.html) · [Linux eBPF userspace API](https://docs.kernel.org/userspace-api/ebpf/index.html)

Choose the adapter per platform. On macOS it can call documented functions in `libSystem` or an Apple framework. On Windows it can call documented Win32 entry points in system DLLs. A Sigmal interface can use the same types and ownership rules with either backend. Go illustrates the distinction on Darwin, where it switched to `libSystem` for system calls to preserve compatibility with later OS releases. [Go’s Darwin port](https://go.dev/doc/go1.12#darwin) · [Windows example in Winsock](https://learn.microsoft.com/en-us/windows/win32/api/ws2tcpip/nf-ws2tcpip-getaddrinfow)

The target profile can supply the declarations and linker inputs for those calls. A Linux host can build a Windows DLL that uses `KERNEL32.dll` or a macOS dynamic library that uses `libSystem` without installing the vendor’s development tools. [Cross-linking Windows and macOS](compilation.md#cross-linking-windows-and-macos-without-a-vendor-sdk)

The current porting priority covers compiler hosts and Sigmal output targets on x86-64 and AArch64 Linux, x86-64 and AArch64 macOS, and x86-64 Windows. FreeBSD hosts and outputs are a secondary tier, beginning with x86-64. A compiler host may use its ordinary Rust build toolchain. Compiling and linking Sigmal output for macOS or Windows must not depend on an Apple SDK or Visual Studio: the target profile supplies the ABI declarations and explicit link inputs it needs. Each hosted library still needs an implementation and tests for the OS services it promises; sharing a CPU target does not supply those services.

### What it costs to support a target

For each hosted target, Sigmal takes responsibility for the work a libc would otherwise do for the operations the profile promises. A port must implement or bind each operation, translate native errors into its published results, and test those results on the supported OS versions. For example, a portable byte reader needs to distinguish a delivered byte, end of input, and an error on every target. A Linux system-call handler and a Windows handler can satisfy that contract through different platform interfaces. [Reader contract](#a-reader-shared-between-two-environments)

Code that does not depend on the OS can be shared. A DNS message decoder can process bytes on every target. The transport and the choice of configuration come from the selected providers. A freestanding profile can use the decoder with bytes supplied by its caller. Providing this Sigmal library and offering a drop-in C runtime are separate commitments. A profile that offers the latter also owes its C callers the advertised symbols, ABI, and observable behavior. A program that links ordinary C objects can instead link the libc those objects require. [Mixed-language linkage](#linking-a-direct-os-adapter-with-libc)

### Choosing how to resolve hostnames

A program supplies its hostname lookup service like any other capability. It can delegate a lookup to the platform, provide a table in memory, or use a Sigmal DNS client with caller-supplied configuration and transport. A Unix configuration provider can read `/etc/resolv.conf` when the caller or its deployment profile explicitly selects that provider and grants file access. Another provider can parse the same bytes from memory. A failed file read is reported according to the selected policy. Falling back to another file, to the network, or to the host resolver requires that choice too. Compile-unit imports use their own resolver. [Unix resolver configuration](https://man7.org/linux/man-pages/man5/resolv.conf.5.html) · [Compile-unit resolution](compile-units.md#resolver)

The same choice applies on macOS and Windows. Selecting the macOS system service can preserve per-domain VPN resolution. Selecting Winsock’s `GetAddrInfoW` lets Windows resolve the name. A caller that wants its own DNS policy on either platform can supply its own server settings and transport. A list of DNS servers alone cannot reproduce all host naming policies. [Apple split DNS](https://developer.apple.com/documentation/networkextension/nednssettings/matchdomains) · [Microsoft hostname lookup](https://learn.microsoft.com/en-us/windows/win32/api/ws2tcpip/nf-ws2tcpip-getaddrinfow)

### Running the same lookup with different providers

This client asks for `printer.example.`. Its argument supplies the lookup policy. To use DNS, the caller can build a provider with `configured`. The settings source takes a continuation, so it can supply a server from memory or request a file read before continuing. `onError` handles settings failures. The `query` binding describes a DNS request to the selected server. The executor performs each request. [Source fixture](../examples/hostname-lookup.sigmal)

```sigmal
{{#include ../examples/hostname-lookup.sigmal}}
```

Here `.hostnameInputs` supplies `Text`, `Plan`, `Result`, `Server`, `Issue`, and `query : Server -> Text -> Plan`. A completed plan returns `Result (Option Address) Issue`. A table hit yields `Ok (Some address)` and a table miss yields `Ok None`. The fixture uses one address per name to keep the policy visible.

| Selected provider and input | Requests the handler sees, in order | Result |
| --- | --- | --- |
| Table containing `printer.example.` at `192.0.2.17` | None | The table address |
| Same table, absent name | None | Successful lookup with no address |
| Unix settings file, permission denied, caller chose to report errors | Read `/etc/resolv.conf` | Permission error |
| Same denial, caller chose system lookup on a denied settings read | Read the file, then look up the name with the system service | System provider’s reply |
| Settings file gives server *s* | Read the file, then query *s* for the name | Transport’s reply |
| Settings in memory give server *s* | Query *s* for the name | Transport’s reply |

A fallback on a denied **settings read** applies only there. Invalid settings still report an error in this policy. Once settings have selected a server, an empty DNS answer or a transport permission error goes straight back to the client. The [checked provider model](../examples/HostnameProviders.agda) establishes the complete trace and result for arbitrary transport and system replies. Changing the table to call the system service on a miss breaks its proof, even if the service also returns no address.

The model starts at the provider boundary. The file provider supplies decoded settings or a read or parse error. A system lookup appears as one request, and its implementation may consult the sources covered by the selected platform policy.

### Optional host services

Select each userspace integration for the service it provides. A GNU/Linux program can combine Sigmal’s direct kernel adapter with any of the following providers. Linking a C object into the program does not select any of them for Sigmal.

| Provider | What the caller selects |
| --- | --- |
| Name Service Switch (NSS) | Host policy for a named database, such as `hosts`, `passwd`, or `group`. A hostname lookup through glibc can consult the configured sources in order. Selecting a DNS client that reads `resolv.conf` is a different policy. [NSS databases and lookup order](https://www.man7.org/linux/man-pages/man5/nsswitch.conf.5.html) |
| PAM | A transaction for a named service through the host’s configured authentication or account-management stack. Looking up a user record alone supplies no authentication decision. [Linux-PAM application interface](https://www.man7.org/linux/man-pages/man3/pam.3.html) |
| D-Bus | A messaging connection to a selected bus or peer. The connection and the destination service have separate availability and access conditions. [D-Bus specification](https://dbus.freedesktop.org/doc/dbus-specification.html) |
| systemd | An operation on a particular systemd service, such as querying a unit through the service manager. A provider using the manager’s D-Bus interface declares that dependency. Other D-Bus clients need only their own destination. [systemd manager API](https://www.freedesktop.org/software/systemd/man/latest/org.freedesktop.systemd1.html) |

Apply the same boundary on Windows and macOS according to the host’s actual services. On Windows, an application can select SSPI for an authentication exchange and the Service Control Manager for service management independently. On macOS it can select Open Directory to look up a user, XPC to communicate with a service, or a `launchd` integration for a managed job. Each provider keeps the outcomes its native service can distinguish. [Windows SSPI](https://learn.microsoft.com/en-us/windows/win32/secauthn/sspi) · [Windows Service Control Manager](https://learn.microsoft.com/en-us/windows/win32/services/service-control-manager) · [Open Directory](https://developer.apple.com/documentation/opendirectory) · [XPC](https://developer.apple.com/documentation/xpc) · [Apple launch daemons and agents](https://developer.apple.com/library/archive/documentation/MacOSX/Conceptual/BPSystemStartup/Chapters/CreatingLaunchdJobs.html)

For example, a reachable bus can have no systemd manager at the selected destination. A query must report the unavailable service while leaving unrelated bus connections usable under their own contracts. Likewise, selecting the system hostname service authorizes its documented lookup policy, including the sources it consults internally. Selecting only the in-memory table keeps that lookup within the table.

### Linking a direct OS adapter with libc

A library object can export an ordinary function with the target C ABI and issue a kernel request in its body. The final program can link that object alongside objects that call libc. The application supplies process startup once. The Sigmal object exports the names selected by its FFI contract. If an interface exchanges handles or allocated memory, it identifies who closes the handle or which allocator releases the memory. A handler that changes process-wide state, such as a signal disposition, must coordinate that change with its host. [Foreign ABI contracts](ffi.md#abi-contract)

The [mixed-link fixture](../examples/mixed-linux-pid.txt) makes both calls in one x86-64 Linux process. A small adapter returns the result of the Linux `getpid` system call. A C caller compares it with libc’s `getpid()`. Build in a scratch directory on x86-64 Linux.

```sh
split-file mixed-linux-pid.txt mixed
cd mixed
llvm-mc -triple=x86_64-unknown-linux-gnu -filetype=obj pid.s -o pid.o
cc -std=c99 -c caller.c -o caller.o
cc caller.o pid.o -o mixed-pid
./mixed-pid
```

The executable exits with status zero when the two process IDs agree. The adapter object defines only `sigmal_example_process_id` and has no undefined symbols. Omitting it leaves that name unresolved in the C caller. The [standalone executable](#a-static-x86-64-linux-executable) below supplies a different entry contract. [Linux x86-64 system call table](https://github.com/torvalds/linux/blob/master/arch/x86/entry/syscalls/syscall_64.tbl)

## A static x86-64 Linux executable

A Linux process starts with an argument count on the stack. A pure function can use that count without depending on Linux. This [compile unit](../examples/process-status.sigmal) returns 42 when called with one and 43 for any other count.

```sigmal
{{#include ../examples/process-status.sigmal}}
```

For a standalone Linux executable, the build supplies an entry adapter. On entry the x86-64 System V LP64 ABI gives the process a 16-byte-aligned stack with the count in its first eight bytes. The adapter reads that word, calls the selected function, and passes its result to the Linux exit service. The fixture starts only one thread, so the raw `exit` system call terminates the process. Returning from an ordinary foreign call and terminating a process have different calling contracts. [AMD64 process initialization](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex) · [Linux x86-64 syscall table](https://github.com/torvalds/linux/blob/master/arch/x86/entry/syscalls/syscall_64.tbl) · [Linux system call convention](https://man7.org/linux/man-pages/man2/syscall.2.html)

After [building the CLI with LLVM](running-compiler.md#choosing-an-output-target), compile the [entry adapter](../examples/process-entry.s) and supply it to the embedded linker. Run these commands from the repository root on x86-64 Linux. The count includes the name of the program.

```sh
cc -c book/src/examples/process-entry.s -o entry.o
target/release/sigmalc x86_64-exe status_for_count 'U64->U32' --object entry=entry.o \
    < book/src/examples/process-status.sigmal > probe
chmod +x probe
status=0
./probe || status=$?
test "$status" -eq 42
status=0
./probe x || status=$?
test "$status" -eq 43
```

The same entry adapter also works with a [handwritten LLVM function](../examples/process-status.ll). In a directory containing both files, the following commands build the comparison executable.

```sh
llvm-mc -triple=x86_64-unknown-linux-musl -filetype=obj process-entry.s -o entry.o
llc -O=2 -filetype=obj process-status.ll -o status.o
ld.lld -static -e _start -o probe entry.o status.o
```

On x86-64 Linux, invoking `./probe` from a shell gave status 42. Invoking `./probe x` gave 43. The linked ELF image had no interpreter or shared-library dependency. Tracing the second invocation showed only the launch and the exit system call. Omitting `status.o` failed to link at the unresolved function. The [compiler test](running-compiler.md#linking-a-static-executable) checks both exit statuses with the Sigmal implementation. The entry adapter makes no use of the filesystem, environment strings, or a C runtime.

## Counting newline bytes with a Linux handler

The [line counter](../examples/linux-line-count.sigmal) describes one read and one bounded scan. Its `again` field asks the execution handler to run another step. The source itself terminates when checked; the handler can repeat the step for as long as input arrives. The count is the number of newline bytes, so a final line without `\n` does not increase it.

The [Linux x86-64 adapter](../examples/linux-line-count-entry.S) owns a 4 KiB buffer and passes its address as the callback state. It uses raw `read`, `write` and `exit` system calls, with no libc or OS SDK. `readChunk` retries an interrupted read, returns zero at EOF, and maps other errors to `U32_MAX`. Before scanning, the Sigmal step rejects every count above 4096. The adapter grants the scan access to the first `n` initialized bytes and does not change them until the scan ends. The ordinary foreign ABI does not prove this memory grant; the handler supplies it.

The step accumulates a `U64` count. It reserves `U64_MAX` as an error result, so a successful run counts at most `U64_MAX - 1` newlines. A read error or count overflow exits with status 1 and prints no count. A failed `write` system call exits with status 1; default `SIGPIPE` handling can terminate the process first when the reader closes a pipe. A short write can leave a prefix on stdout. The adapter retries interrupted and short writes.

After [building the compiler with LLVM](running-compiler.md#building-the-embedded-backends), run this example on x86-64 Linux:

```sh
cc -c book/src/examples/linux-line-count-entry.S -o line-entry.o
target/release/sigmalc x86_64-exe countLines 'U64->U64' \
    --callback 'readChunk=->U32' --fold-u8 scan --repeat again \
    --object entry=line-entry.o \
    < book/src/examples/linux-line-count.sigmal > count-lines
chmod +x count-lines
printf 'a\nb\n' | ./count-lines
```

The command prints `2`. An empty input prints `0`. The [compiler gate](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/executable.sh) also checks a newline after 5,000 bytes, a multi-digit result across several reads, a failed read or write, an oversized callback reply, and overflow. It verifies that the executable has no dynamic dependency or executable stack. Omitting `--repeat again` fails the explicit operation-record check.

## An x86-64 Windows console executable

A Windows build can select a console subsystem and supply its own process entry point. In this example the loader resolves imports from two DLLs before the entry adapter runs. The adapter calls `probe.dll!read_pid` and `KERNEL32.dll!GetCurrentProcessId`. Both calls return a 32-bit process ID. A pure comparison selects 42 if they agree in all 32 bits and 37 otherwise. The adapter passes that status to `ExitProcess`. In Sigmal the Windows handler performs the calls and exits. Comparing the two words requires no OS capability. [Windows load-time linking](https://learn.microsoft.com/en-us/windows/win32/dlls/load-time-dynamic-linking) · [GetCurrentProcessId](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-getcurrentprocessid) · [ExitProcess](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-exitprocess)

The [fixture](../examples/hosted-target-inputs.txt) implements the adapter and comparison in C. It takes no process-entry arguments and always exits explicitly. Clang supplies the x64 call sequence, including the caller’s stack space for register arguments. This entry uses no CRT startup, command-line parser or console handle. Foreign objects that depend on runtime initialization need an entry adapter and link inputs that provide it. [Windows entry-point selection](https://learn.microsoft.com/en-us/cpp/build/reference/entry-entry-point-symbol?view=msvc-170) · [Windows x64 calling convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170)

Start in the fixture directory after the [Windows DLL link](compilation.md#cross-linking-windows-and-macos-without-a-vendor-sdk). The executable link was also tested in a directory containing only `entry.obj` and the two import libraries. Those three inputs suffice for the link. The loader needs the DLL implementation when the executable runs.

```sh
clang --target=x86_64-pc-windows-msvc -std=c11 -O2 -ffreestanding -funwind-tables \
  -c windows-entry.c -o entry.obj
lld-link /machine:x64 /subsystem:console /entry:sigmal_entry /nodefaultlib \
  /out:check-pid.exe entry.obj probe.lib kernel32.lib
llvm-readobj --file-headers --sections --coff-imports --unwind check-pid.exe
```

The resulting PE32+ image has the x64 machine type, the Windows console subsystem, and an entry address in its code section. Its import table names `probe.dll!read_pid` and the two `KERNEL32.dll` functions `GetCurrentProcessId` and `ExitProcess`. Omitting `probe.lib` leaves `read_pid` unresolved at link time. A build provider can supply each import library as bytes under a logical key. [Compiler build inputs](compiler-library.md#a-compile-request-in-a-kernel)

To run the three cases, put a copy of the same executable in each of three clean directories. Place the corresponding DLL beside it where specified. On Windows, run `./check-pid.exe` in PowerShell and inspect `$LASTEXITCODE` for the two cases that reach the entry point. The missing-DLL case assumes the loader has no other provider for that name. [Windows DLL search order](https://learn.microsoft.com/en-us/windows/win32/dlls/dynamic-link-library-search-order)

| DLL available at launch | Result |
| --- | --- |
| Original `probe.dll` | The exported and direct calls agree. The process exits with 42. |
| `probe.dll` rebuilt with `wrong-pid.ll` in place of `windows.ll` | The export flips bit 31. The low 31 bits still agree, and the process exits with 37. |
| No `probe.dll` | Loading fails at the required DLL before the adapter can report a status. |

All three cases ran under Wine 10 on Linux. The first two returned 42 and 37. Wine identified the missing DLL and reported loader status `C0000135` in the third case. Running the same artifacts on native Windows remains an open target check.

## An arm64 macOS executable

A C caller can link against the `read_pid` export on macOS. The [fixture](../examples/hosted-target-inputs.txt) declares the two functions it calls. Its `main` compares the ID returned by `read_pid()` with the one returned by `getpid()` and returns 42 if they agree or 37 if they differ.

Start in the fixture directory after [building the macOS library](compilation.md#cross-linking-windows-and-macos-without-a-vendor-sdk). Clang compiles the caller without headers. LLD links the caller object, the library, and the text stub for `libSystem`. The two version arguments set the minimum macOS version and the SDK version recorded in the executable. The link takes both numbers from the target profile.

```sh
clang --target=arm64-apple-macosx13.0.0 -std=c11 -O2 -nostdinc \
  -c macos-caller.c -o macos-caller.o
ld64.lld -arch arm64 -platform_version macos 13.0 13.0 -fixup_chains -Z \
  -fatal_warnings -rpath @executable_path -o check-pid macos-caller.o libprobe.dylib system.tbd
llvm-objdump --macho --private-headers --chained-fixups check-pid
```

LLVM and LLD 20.1.8 on Linux produced an arm64 executable with an `LC_MAIN` entry, the dynamic loader `/usr/lib/dyld`, and two imports. The fixups bind `_getpid` to `libSystem` and `_read_pid` to `libprobe`. The latter library has the install name `@rpath/libprobe.dylib`. The executable’s run path, `@executable_path`, lets the loader look beside the executable for that library. [Apple’s run-path dependent libraries](https://developer.apple.com/library/archive/documentation/DeveloperTools/Conceptual/DynamicLibraries/100-Articles/RunpathDependentLibraries.html)

Omitting `libprobe.dylib` leaves `_read_pid` unresolved. Omitting `system.tbd` leaves `_getpid` unresolved. Compiling the same caller for `arm64-apple-ios16.0-simulator` makes LLD reject its platform even though the CPU matches. Native execution remains open. To exercise the runtime path on arm64 macOS 13 or later, put `libprobe.dylib` beside `check-pid` and run `./check-pid`. The expected exit status is 42.

## An x86-64 UEFI application loaded from memory

On this target the linker produces a PE32+ image with the EFI application subsystem. The firmware calls its entry point using the x64 `EFIAPI` convention. The first argument is the application’s image handle, the second is a pointer to its EFI system table, and the result is an `EFI_STATUS`. A Sigmal entry adapter can accept this ABI and lend the program just the fields and services it uses. [UEFI image entry points](https://uefi.org/specs/UEFI/2.10/04_EFI_System_Table.html) · [Rust’s UEFI target](https://doc.rust-lang.org/rustc/platform-support/unknown-uefi.html)

For a small test, the child requires a valid image handle and read access to the 64-bit signature at the start of the firmware-supplied system table. When the signature equals `0x5453595320494249`, return `EFI_ABORTED` deliberately. The unusual result lets the parent distinguish execution of this entry point from a loader that merely accepted the image. The signature comparison is pure. The entry adapter performs the memory read under its grant. The child opens no files, acquires no handles, and returns normally with the chosen status.

Give a parent application the child’s complete linked bytes. While boot services are available, it calls `LoadImage` with its own image handle, the buffer, and its byte length. On a platform that permits this image, a successful load gives the parent a child image handle. The parent calls `StartImage` and expects `EFI_ABORTED` back. Loading 512 zero bytes instead must fail before the child can run. An executor must respect the firmware’s image policy even when all bytes come from memory. [UEFI image services](https://uefi.org/specs/UEFI/2.10/07_Services_Boot_Services.html)

The [Sigmal version](running-compiler.md#building-an-x86-64-uefi-application) separates the header read from the [pure status function](../examples/firmware-status.sigmal). The [compiler kernel](running-compiler.md#loading-the-guests-output-in-firmware) can build this application in memory. The parent below can load either version.

The [child fixture](../examples/firmware-entry.ll) spells out the two arguments, the one header read, and the returned status in LLVM IR. To produce the image with the LLVM tools, run these commands in the fixture directory.

```sh
llc -filetype=obj firmware-entry.ll -o child.obj
lld-link /subsystem:efi_application /entry:efi_main /nodefaultlib /machine:x64 /out:child.efi child.obj
```

A Rust parent ran this image under OVMF on an emulated x86-64 machine. The firmware booted the parent from a volume. The parent then loaded the embedded child with a null device path, observed its status, and detected the invalid buffer. This checks the same entry and loading contract as the optional Sigmal backend. The first compiler’s required artifact tests cover [bare Wasm and ELF](compiler-library.md#acceptance-test).

### Replaying the parent and child in QEMU

The [Rust parent](../examples/firmware-parent.rs) embeds `child.efi` at build time and calls the image services through the [r-efi 5.3.0 bindings](https://github.com/r-efi/r-efi/tree/v5.3.0). In a fresh directory, place the parent, the linked child, and the unpacked `r-efi-5.3.0` crate. With the Rust target `x86_64-unknown-uefi` installed, build the parent as the boot application.

```sh
mkdir -p boot/EFI/BOOT
rustc --edition=2018 --target x86_64-unknown-uefi --crate-name r_efi \
  --crate-type rlib r-efi-5.3.0/src/lib.rs -o libr_efi.rlib
rustc --edition=2024 --target x86_64-unknown-uefi -C opt-level=s -C panic=abort \
  --extern r_efi=libr_efi.rlib firmware-parent.rs -o boot/EFI/BOOT/BOOTX64.EFI
```

Set `OVMF_CODE` and `OVMF_VARS` to a matching x86-64 firmware image and variable-store template whose policy permits the fixture. Give the guest a private copy of the variable store and the scratch boot directory. The parent reports through QEMU’s `isa-debug-exit` device at port `0xf4`.

```sh
cp "$OVMF_VARS" vars.fd
status=0
qemu-system-x86_64 -machine q35,accel=tcg -m 128M \
  -display none -serial none -monitor none -nic none -no-reboot \
  -drive "if=pflash,format=raw,readonly=on,file=$OVMF_CODE" \
  -drive if=pflash,format=raw,file=vars.fd -drive format=raw,file=fat:rw:boot \
  -device isa-debug-exit,iobase=0xf4,iosize=4 || status=$?
test "$status" -eq 85
```

The success report is 42, which the device exposes as process status 85. The parent checks the return from `StartImage` and requires a format or unsupported-image error for the 512 zero bytes. As a control, change the child’s observed return from `EFI_ABORTED` to `EFI_SUCCESS`, relink it, and rebuild the parent so it embeds the changed bytes. The parent then reports 12, giving process status 25. Both images loaded, but only the original passed the call test.

### Borrowing the firmware console

The [console application](running-compiler.md#writing-to-the-firmware-console) requests one character at a time. Its `outputChar` callback borrows the [system table](https://uefi.org/specs/UEFI/2.11/04_EFI_System_Table.html) while boot services are active. The adapter checks that `Hdr.HeaderSize` covers `ConOut`, reads that protocol pointer and calls [`OutputString`](https://uefi.org/specs/UEFI/2.11/12_Protocols_Console_Support.html#efi-simple-text-output-protocol-outputstring) with the protocol as its first argument. The second argument points to a two-element `CHAR16` array containing the requested character and a zero terminator. The array lives until the call returns. No handle changes ownership.

| Request or condition | Reply |
| --- | --- |
| Zero, a surrogate, or a value above U+FFFF | `EFI_INVALID_PARAMETER` without a firmware call |
| Short table, null `ConOut` or null `OutputString` | `EFI_UNSUPPORTED` without a firmware call |
| Any other request | The complete 64-bit firmware status, including any warning |

This binding accepts a single nonzero Unicode scalar in the Basic Multilingual Plane. The firmware must grant a readable table header, valid storage for all fields it advertises and a callable protocol when present. The adapter holds no global console pointer. A [kernel that takes over from firmware](running-compiler.md#booting-the-compiler-through-uefi) needs another output device after `ExitBootServices`.

The [host test](https://github.com/metastable-void/sigmal-docs/blob/main/compiler/tests/uefi-console.c) calls the entry adapter with a test console. It injects a warning or device error at each position, checks each character and terminator, and checks that the application returns the first nonzero reply. The [firmware test](running-compiler.md#loading-the-guests-output-in-firmware) checks the table and protocol offsets against the Rust UEFI bindings, then runs the linked application under OVMF.

### When a failed load supplies an image handle

UEFI’s `LoadImage` has two policy-related failures with different ownership consequences. With `EFI_ACCESS_DENIED` the firmware declines to load the image and returns a null handle. With `EFI_SECURITY_VIOLATION` it creates a loaded-image handle, but the current policy forbids starting that image. The parent can unload the unstarted image through boot services. A raw binding must interpret each status together with the outputs that its contract defines. [UEFI 2.10 image services, §§7.4.1–7.4.3](https://uefi.org/specs/UEFI/2.10/07_Services_Boot_Services.html#image-services)

For a safe adapter, suppose `Ready` carries the grant to request startup and `RestrictedImage` carries only the grant needed for cleanup. The adapter can return `Result Ready LoadIssue`, where this fragment illustrates the two policy errors. A complete adapter must also handle the other documented statuses.

```sigmal
LoadIssue = #{
    Denied : LoadIssue;
    NeedsUnload : RestrictedImage -> LoadIssue;
};
```

Returning `Err` with a `NeedsUnload` payload moves the cleanup obligation to the caller. The same underlying handle value can appear in firmware’s image database. Looking it up there supplies no authority to turn the restricted grant into `Ready`. Even with a `Ready`, firmware checks the request to start the image and can refuse it. A different adapter can promise a status-only error and perform cleanup itself. To check that adapter, supply a handler recording its calls and exercise these two outcomes independently.

| Firmware outcome | Expected handler trace and result |
| --- | --- |
| Access denied | Return the denial. There is no image to unload. |
| Security violation with handle `h`, then successful cleanup | Call `UnloadImage(h)` once, then return the policy error. No call to `StartImage` occurs. |

The trace assumes that unloading succeeds. If cleanup reports an error, the adapter must follow its published policy for the original status, the cleanup outcome, and any live grant. An error tag alone is insufficient evidence that ownership ended. [Scope-exit cleanup](ownership.md#scope-exit-cleanup) · [Reporting both outcomes](ownership.md#cleanup-order-and-failure)

## A reader shared between two environments

A byte consumer can take a reader, a handle, and the sequencing operations for `M`. For this interface the reader offers `next : Handle -> M (Result (Option U8) ReadError)`. The handle is borrowed for each pending read. The caller retains ownership and keeps it valid until that read completes or cancellation is confirmed. Executing a request attempts to obtain one byte. Its completed result has the following meanings.

| Result | Consumer-visible outcome |
| --- | --- |
| `Ok (Some byte)` | One byte was delivered. Pass it to the pure consumer. |
| `Ok None` | The stream reached end of input. No byte is available from this read. |
| `Err e` | Report the read failure. It must not become an end-of-input value. |

A hosted adapter can borrow a handle supplied by the OS. A freestanding model can use an explicit finite queue and cursor. Given the same bytes 17 and 42 followed by end of input, both adapters must deliver `Some 17`, `Some 42`, and `None` in that order on three successful reads. A read that is still waiting has returned none of these results. The pure byte consumer needs neither a handle nor a filesystem once it has been passed a byte.

The build or caller must supply the adapter's dependencies explicitly. Selecting a hosted reader for a bare target that cannot provide its required service fails that selection. Selecting the queue adapter for the same target requires only the state supplied by its caller.

### Polling a reader with no bytes available

The [Rust fixture](../examples/pending-reader.rs) compares a nonblocking Unix stream with a queue in memory. The queue takes its unread bytes and the number of live writers as explicit state. Both readers answer the same sequence of requests. The host creates an unnamed pair of connected sockets, clones the writer handle, and gives the adapter the only reader. The fixture runs on one thread, sends in one direction, and requests exactly one byte per attempt. [Unnamed socket pairs and cloned handles](https://doc.rust-lang.org/std/os/unix/net/struct.UnixStream.html#method.pair) · [Receive outcomes](https://man7.org/linux/man-pages/man2/recv.2.html)

| State when the executor attempts a read | Outcome |
| --- | --- |
| The queue is empty and both writer handles are open | The request stays pending and retains its borrow of the reader. |
| One writer handle closes while the other is still open | The same request stays pending on its next attempt. |
| The last writer sends the bytes 17, 0, and 42, then closes | The pending request completes with `Ok (Some 17)`. The next two requests give `Ok (Some 0)` and `Ok (Some 42)`. |
| Both writers have closed and all three bytes have been read | The next request completes with `Ok None`. |

Here the executor chooses when to try again. A `WouldBlock` return leaves no OS read or wakeup registration in flight. At that point this adapter can cancel the request and release the borrow immediately. The fixture cancels one empty read, sends 99, and receives 99 on a fresh request before running the table. An executor that submits work to a device must establish that the device has stopped using the buffer before it releases the corresponding loan. [Pending work and cancellation](region-borrows.md#when-a-pending-operation-releases-a-borrow)

The fixture also injects `PermissionDenied` and `Interrupted` in separate runs. This adapter reports either as an error for that request. In each run the caller explicitly retries on the same handle and receives 42. In the socket test, keeping the final writer handle open after sending the three bytes changes the last outcome to pending. [Rust read contract](https://doc.rust-lang.org/std/io/trait.Read.html#method.read)

On a Unix host, run the fixture from a scratch directory containing its source.

```sh
rustc --edition=2024 pending-reader.rs -o check-reader
./check-reader
```

### Reading into spare buffer capacity

This adapter makes one attempt to append bytes to a caller-owned buffer. It limits the offer to the smaller of the caller’s request and the spare capacity. With a zero-byte offer it returns `no_offer` without calling the reader. On a positive offer to a nonblocking POSIX pipe, a positive return from `read` gives the number of bytes transferred. An empty pipe with a live writer reports `EAGAIN`. An empty pipe with all writers closed gives end of input. Both return control to the caller with the buffer length intact. [POSIX read contract](https://man7.org/linux/man-pages/man3/read.3p.html) · [Buffer grant](buffers.md#appending-bytes-supplied-by-a-reader)

Start with the byte 7 in a buffer of capacity five. The fixture first reads from the empty pipe with the writer open. It then queues a single zero byte and offers three slots. The read returns one and the initialized bytes are now `[7, 0]`. Queue 42, close the writer and try again. The next read appends 42. A further positive offer reports end of input with `[7, 0, 42]` still available. The caller can inspect the prefix after each completed call.

The same buffer adapter also runs against a device model with its own input cursor. Give it one spare slot. It writes 17 into the slot, advances its cursor, and returns an error without a count. On the next request it writes 18 but claims two bytes. Two would fit in the allocation, yet the offer was one. The adapter rejects the count. Its initialized length is still one after both calls. A third request writes 19 and reports one. The caller receives `[7, 19]`. This control assumes that even the faulty reporter writes within the granted space. A length check cannot contain an out-of-range foreign write.

Run the [C fixture](../examples/append-read.c) in a scratch directory on a POSIX host. The pipe calls exercise the OS binding. The device model uses only its supplied state. Both readers return before the grant is released.

```sh
cc -std=c99 -O2 -Wall -Wextra -pedantic append-read.c -o check-append
./check-append
```
