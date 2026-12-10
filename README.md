# Sigmal

Sigmal is a total formal language and a compiled systems programming language for hosted and freestanding environments. Our ambition is to be more Haskell than Haskell about purity, more Coq than Coq about proof, and lower-level than Rust.

Consider a driver that reads a byte from a device and decodes it. Building the description of the read is pure and always terminates. The device is read when the target executes that description. A programmer can prove a property of the decoder for every input byte, then call that same decoder in the driver. The proof checker needs no device. At the machine layer, the driver can address memory and issue CPU operations directly. The caller must uphold each operation’s safety conditions. Rust-style ownership is one way a higher layer can meet those conditions.

The core supports dependent types, inductive families, and proofs as values. It has no Y combinator. A program can run an infinite loop only through an explicit effect system. Sigmal uses LLVM to emit native object files and to compile for bare WebAssembly.

Read the [specification by topic](design/index.md).
