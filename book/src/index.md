# Sigmal

<img src="sigmal-logo.png" alt="Sigmal logo" width="112" height="112">

Sigmal is a total formal language for systems programming. Evaluating a well-typed Sigmal term terminates. An explicit effect system can describe a computation such as an HTTP server that accepts connections indefinitely. A compile unit can evaluate to a function, a type, a proof, or any other value. The pure core defines how to check and evaluate that value. The target and its execution environment determine how compiled code interacts with memory, an operating system, or foreign code.

Sigmal’s ambition is to be more Haskell than Haskell about purity, more Coq than Coq about proof, and lower-level than Rust.

The [language overview](design/index.md) introduces the four layers and explains the [design rationale](design/index.md#design-rationale). For a first example of Sigmal code, see [compile units and imports](design/compile-units.md).

## Licensing

The specification and its fixtures are dedicated to the public domain under `CC0-1.0`. The planned Rust reference implementation will use `Apache-2.0 OR MPL-2.0`, at the user’s choice. [CC0 dedication](https://spdx.org/licenses/CC0-1.0.html) · [Apache License 2.0](https://spdx.org/licenses/Apache-2.0.html) · [Mozilla Public License 2.0](https://spdx.org/licenses/MPL-2.0.html)

We want open source projects that prefer permissive terms to be able to reuse the compiler. The Free Software Foundation recommends Apache 2.0 for substantial programs whose authors choose a permissive license, citing its patent termination provision. The FSF also identifies a conflict between Apache 2.0 and GPLv2. [FSF guidance on Apache 2.0](https://www.gnu.org/licenses/license-list.html#apache2)

Sigmal offers MPL 2.0 so that projects using `GPL-2.0-only` can reuse the compiler code. The implementation will use standard MPL 2.0 with secondary licensing available. Exhibit B is the optional notice that would disable it. When a distributor combines covered compiler files with GPLv2 code in a larger work, section 3.3 permits distribution of those files under GPLv2 as well as MPL 2.0. [MPL 2.0, section 3.3](https://www.mozilla.org/en-US/MPL/2.0/#distribution-of-a-larger-work) · [Mozilla’s guide to combining MPL and GPL code](https://www.mozilla.org/en-US/MPL/2.0/combining-mpl-and-gpl/)
