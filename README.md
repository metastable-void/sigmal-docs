# Sigmal

Sigmal is a total formal language and a compiled systems programming language for hosted and freestanding environments. Its lowest layer is designed to express the same machine behavior as C or Rust on a given target. Every well-typed Sigmal expression, including one that describes a hardware operation, is pure and terminates.

The core supports dependent types, inductive families, and proofs as values. It has no Y combinator. A program can run an infinite loop only through an explicit effect system. Sigmal targets bare WebAssembly and uses LLVM to emit machine object files.

Read the [specification by topic](design/index.md).
