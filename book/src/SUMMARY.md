# Summary

[Introduction](index.md)
[Sigmal の設計概要（日本語）](qiita-overview.ja.md)

# The language

- [Language overview](design/index.md)
- [Compile units and imports](design/compile-units.md)
  - [Checking values across compile units](design/checked-interfaces.md)
- [Surface syntax](design/core/syntax.md)
  - [Source tokens, comments, and formatting](design/core/source-tokens.md)
  - [Source literals](design/core/source-literals.md)
    - [Rounding decimal literals](design/core/decimal-rounding.md)
  - [Function expressions and application](design/core/function-expressions.md)
  - [Lexical defaults](design/core/lexical-defaults.md)
  - [Constructors and match expressions](design/core/matches.md)
- [Pure core](design/core/index.md)
  - [Type system](design/core/type-system.md)
  - [Symbols and static keys](design/core/symbols.md)
  - [Universes](design/core/universes.md)
  - [Numbers and arithmetic](design/core/numbers.md)
    - [A software square root](design/core/software-square-root.md)
    - [Magnitude of a complex number](design/core/complex-magnitude.md)
  - [Kernel terms for functions and local definitions](design/core/kernel.md)
  - [Termination of the finite function fragment](design/core/finite-normalization.md)
  - [Checking closed literals](design/core/kernel-literals.md)
  - [Kernel rules for records](design/core/kernel-records.md)
    - [Termination with dependent records](design/core/record-normalization.md)
  - [Constructors and recursors](design/core/kernel-inductives.md)
    - [Eliminating indexed families](design/core/indexed-elimination.md)
  - [Recursion with a decrease proof](design/core/well-founded-recursion.md)
- [Typeclasses](design/typeclasses.md)
- [Collections](design/collections.md)
  - [Buffers and slices](design/buffers.md)

# Systems programming

- [Machine and memory](design/machine-and-memory.md)
- [Ownership and cleanup](design/ownership.md)
  - [Owned fields and closure capture](design/owned-fields.md)
  - [Borrowed regions and deferred operations](design/region-borrows.md)
- [Effects and handlers](design/effects.md)
- [Errors and abort](design/errors.md)
- [Operating systems](design/operating-systems.md)
- [Foreign function interface](design/ffi.md)
  - [C struct and array layouts](design/ffi-layout.md)
  - [A two-byte format and its proof](design/option-wire.md)
- [Compilation and artifacts](design/compilation.md)
  - [Erasing arguments after specialization](design/argument-erasure.md)
  - [Testing arithmetic and memory operations through LLVM](design/llvm-lowering.md)
- [Running the compiler](design/running-compiler.md)
- [Embedding the reference compiler](design/compiler-library.md)
  - [Testing the embedded backends](design/embedded-backend-tests.md)

---

[Design decisions and open questions](design/open-questions.md)

[Specification gaps for implementers](design/implementation-gaps.md)
