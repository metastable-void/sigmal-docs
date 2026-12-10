# Sigmal

<img src="sigmal-logo.png" alt="Sigmal logo" width="112" height="112">

Sigmal is a total formal language for systems programming. Evaluating a well-typed Sigmal term terminates. An explicit effect system can describe a computation such as an HTTP server that accepts connections indefinitely. A compile unit can evaluate to a function, a type, a proof, or any other value. The pure core defines how to check and evaluate that value. The target and its execution environment determine how compiled code interacts with memory, an operating system, or foreign code.

Sigmal’s ambition is to be more Haskell than Haskell about purity, more Coq than Coq about proof, and lower-level than Rust.

The [language overview](design/index.md) introduces the four layers. For a first example of Sigmal code, see [compile units and imports](design/compile-units.md).

The specification and its fixtures are dedicated to the public domain under `CC0-1.0`. The planned Rust reference implementation will use `Apache-2.0 OR MPL-2.0`, at the user’s choice. [CC0 dedication](https://spdx.org/licenses/CC0-1.0.html) · [Apache License 2.0](https://spdx.org/licenses/Apache-2.0.html) · [Mozilla Public License 2.0](https://spdx.org/licenses/MPL-2.0.html)
