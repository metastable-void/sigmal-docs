# Open design questions

| Topic | Questions |
| --- | --- |
| [Core types](core/type-system.md) | What surface support should universe polymorphism have? How should tools present universe errors? Which symbol constructors and representation guarantees should be standardized across units? |
| [Surface syntax](core/syntax.md) | Would sequencing or pattern notation justify another spelling? Each shorthand needs an expansion to the existing form. |
| [Typeclasses](typeclasses.md) | Which standard dictionaries should carry law proofs? How should specialization work across separately compiled code? |
| [Errors and abort](errors.md) | Should error propagation have surface syntax such as `?`? Should any target support unwinding, and what cleanup would it guarantee? |
| [Effects](effects.md) | Should a library track effects in types? How should it combine capability passing and Free programs, and when can a compiler eliminate intermediate constructors? |
| [Machine and memory](machine-and-memory.md) | How does each target represent and pass the explicit memory input at entry? How should the ownership layer express and check lifetimes, including borrows captured by deferred computations? How should it establish that borrowed ranges are disjoint? What rules govern reference counting and destruction? |
| [Foreign interfaces](ffi.md) | How should code declare external symbols? Which layouts are stable, how is compatibility checked at link time, and how long do ABI guarantees last? |
| [Compilation](compilation.md) | Which path emits bare WebAssembly? What inputs must a build record to reproduce artifacts across environments? Can elaboration, normalization, or lowering be mechanically verified? |

Using Sigmal as a proof assistant is a possible direction. Whether to allow user-declared axioms is open. The scope of proof tooling and any proof-carrying artifact format are also open.
