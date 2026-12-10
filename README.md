# Sigmal

Sigmal is a total formal language and a compiled systems programming language for hosted and freestanding environments. The design brings C’s machine-level control and Rust-style ownership into the same language as Haskell-style functional programming. Dependent types let programmers state and prove properties of those functions in the tradition of Lean and Coq.

Every well-typed Sigmal expression is pure and terminates, including in a driver. A driver can describe a hardware operation as a value. The target performs the operation when it executes that description.

The core supports dependent types, inductive families, and proofs as values. It has no Y combinator. A program can run an infinite loop only through an explicit effect system. Sigmal targets bare WebAssembly and uses LLVM to emit machine object files.

Read the [specification by topic](design/index.md).
