# Operating systems

On a hosted target, an OS-specific library exposes the services available to a Sigmal program. For example, such a library can supply a capability for reading from a handle opened by the operating system. Code that takes the capability as an argument can use it through its explicit interface.

The CPU and memory target alone cannot determine which services exist. A program using the same processor might run under an OS, under firmware, or directly on the machine. A freestanding program that needs a console might use a board-specific device handler. An EFI application can use the services its firmware supplies.

A filesystem is one possible OS service. Neither a running program nor the compiler's development environment requires one. The choice of how to find [compile units](compile-units.md) is independent of the services available to the resulting program.

An OS library may use the [foreign function interface](ffi.md) to call existing library code. Other libraries can use that same interface on targets without an OS.
