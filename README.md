# Sigmal

Sigmal is a total formal language and a compiled systems programming language for hosted and freestanding environments. Our ambition is to be more Haskell than Haskell about purity, more Coq than Coq about proof, and lower-level than Rust.

That goal reaches all the way into a driver. Even an expression describing a device read is pure and terminates. The target performs the read when it executes the description. A proof about how the driver decodes a byte refers to the same function that runs on the machine. At the lowest layer, programmers have C-level control over memory and CPU operations. Rust-style ownership is built on top of that layer.

The core supports dependent types, inductive families, and proofs as values. It has no Y combinator. A program can run an infinite loop only through an explicit effect system. Sigmal targets bare WebAssembly and uses LLVM to emit machine object files.

Read the [specification by topic](design/index.md).
