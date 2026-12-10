# Operating systems

On a hosted target, an OS-specific library exposes the services available to a Sigmal program. For example, such a library can supply a capability for reading from a handle opened by the operating system. Code that takes the capability as an argument can use it through its explicit interface.

The CPU and memory target alone cannot determine which services exist. A program using the same processor might run under an OS, under firmware, or directly on the machine. A freestanding program that needs a console might use a board-specific device handler. An EFI application can use the services its firmware supplies.

A filesystem is one possible OS service. Neither a running program nor the compiler's development environment requires one. The choice of how to find [compile units](compile-units.md) is independent of the services available to the resulting program.

An OS library may use the [foreign function interface](ffi.md) to call existing library code. Other libraries can use that same interface on targets without an OS.

An OS library can return a handle owned by a safe scope. When that scope exits normally with the handle still in its care, the program's explicit effect handler executes its close. An interface that borrows a caller-owned handle leaves responsibility for closing it with the caller. A handler closing several owned handles documents their order, and the resource API specifies how it reports a close failure alongside the body result. [Scope-exit cleanup](ownership.md#scope-exit-cleanup)

## A reader shared between two environments

A byte consumer can take a reader, a handle, and the sequencing operations for `M`. For this interface the reader offers `next : Handle -> M (Result (Option U8) ReadError)`. The handle is borrowed for each pending read. The caller retains ownership and keeps it valid until that read completes or cancellation is confirmed. Executing a request attempts to obtain one byte. Its completed result has the following meanings.

| Result | Consumer-visible outcome |
| --- | --- |
| `Ok (Some byte)` | One byte was delivered. Pass it to the pure consumer. |
| `Ok None` | The stream reached end of input. No byte is available from this read. |
| `Err e` | Report the read failure. It must not become an end-of-input value. |

A hosted adapter can borrow a handle supplied by the OS. A freestanding model can use an explicit finite queue and cursor. Given the same bytes 17 and 42 followed by end of input, both adapters must deliver `Some 17`, `Some 42`, and `None` in that order on three successful reads. A read that is still waiting has returned none of these results. The pure byte consumer needs neither a handle nor a filesystem once it has been passed a byte.

The build or caller must supply the adapter's dependencies explicitly. Selecting a hosted reader for a bare target that cannot provide its required service fails that selection. Selecting the queue adapter for the same target requires only the state supplied by its caller.
