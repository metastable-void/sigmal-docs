# Sigmal specification

Sigmal combines a pure, total formal language with ahead-of-time compilation for hosted and freestanding environments. Choose a topic according to the question you need to answer.

## Language

| Topic | What it defines |
| --- | --- |
| [Pure core](core/index.md) | Evaluation, totality, and explicit evidence |
| [Type system](core/type-system.md) | Universes, dependent functions, structural records, and inductive families |
| [Surface syntax](core/syntax.md) | Bindings, abstraction, application, matching, projection, and comments |
| [Compile units and imports](compile-units.md) | The value of a unit and how a resolver makes other values available |
| [Typeclasses](typeclasses.md) | Explicit implementations of Functor, Applicative, and Monad |
| [Errors and abort](errors.md) | Recoverable errors, explicit propagation, and target abort capabilities |
| [Effects and handlers](effects.md) | Operation descriptions, continuations, and the capabilities used to interpret them |

## Systems programming

| Topic | What it defines |
| --- | --- |
| [Machine and memory](machine-and-memory.md) | Unsafe machine operations, explicit memory inputs, and upper-layer ownership |
| [Operating systems](operating-systems.md) | Services available through OS-specific libraries |
| [Foreign function interface](ffi.md) | Calls and data exchanged across an ABI boundary |
| [Compilation and artifacts](compilation.md) | Machine object emission through LLVM, bare WebAssembly, and linking |

[Open design questions](open-questions.md) records decisions still to be made.
