# Machine and memory

At the lowest execution layer, a program works with memory supplied by its environment. The machine layer describes the CPU or execution engine and the memory it can address. This layer is meaningful on a freestanding target with no operating system.

The next layer gives that memory structure. For example, it can reserve regions for different uses or build an allocator over a region. Code that needs allocation can receive that allocator as an explicit value. The lowest layer assumes neither a heap nor a global allocator. The exact way memory becomes available to Sigmal code at entry is open.

## Machine operations

The target determines which operations it supports. On a bare WebAssembly target, a memory operation can address linear memory. On a machine with a memory-mapped device, target-specific code can access device registers. An operation on a device is observable and belongs to the execution interface. Compile-time normalization cannot perform it.

An [operating system](operating-systems.md) may supply mappings or enforce access permissions on a hosted target. A machine address alone does not grant a program access to an OS service.

## Allocation and representation

The pure core gives values immutable semantics. A backend needs representations for records and inductive values that support projection and pattern matching. An allocator can manage storage explicitly, and a library can provide a default allocator or reference-counted values. Freestanding execution requires no tracing garbage collector or mandatory managed runtime.

Dependent field types constrain which values can inhabit a record. They do not prescribe adjacent bytes, field offsets, or whether a type or proof needs a runtime representation. Address width, alignment, and externally visible layout belong to the [target ABI](ffi.md).

Ownership, borrowing, aliasing rules, and deterministic destruction are [open design questions](open-questions.md).
