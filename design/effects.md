# Effects and handlers

A pure core term can describe an operation. A handler determines what happens when the description is interpreted. The core supplies neither an ambient world nor a built-in console. Libraries may use capability records, explicit state threading, or an inductive description of requests. The Free construction below is one library design.

## Requests and continuations

An operation signature indexes requests by the type of answer they expect. A console signature, for example, can distinguish a write that returns the unit value from a read that returns a byte.

```sigmal
ConsoleOp =
  \ (X : $ { 0 }) -> $ { 0 }
  = #{
      PutByte : U8 -> ConsoleOp Unit;
      GetByte : ConsoleOp U8;
    };
```

For a signature `Op : $ { 0 } -> $ { 0 }` and a continuation result type `R`, one operation frame has the following dependent record type.

```sigmal
&{
  X  : $ { 0 };
  op : Op X;
  k  : X -> R;
}
```

In a frame `f`, the request `f.op` has type `Op f.X` and its continuation accepts an argument of type `f.X`. The constructor indices determine which answer the continuation receives when the operation completes. For `GetByte` it receives a byte, and for `PutByte` it receives the unit value.

## The Free construction

A program is either a finished result or a request whose continuation describes the rest of the program. This example fixes the answer types of operations and the final result type `A` in `$ { 0 }`.

```sigmal
Free =
  \ (Op : $ { 0 } -> $ { 0 }) (A : $ { 0 }) -> $ { 1 }
  = #{
      Pure : A -> Free Op A;
      Step : &{
        X  : $ { 0 };
        op : Op X;
        k  : X -> Free Op A;
      } -> Free Op A;
    };
```

The frame stores a type `X : $ { 0 }`. That field places the frame, and this definition of `Free Op A`, in `$ { 1 }`. The level matters when choosing a dictionary. The [Monad example](typeclasses.md) expects a constructor from `$ { 0 }` to `$ { 0 }`. A sequencing dictionary for this particular encoding must use its actual input and output universes.

The `pure` operation constructs a finished result. To bind a program to a function `g`, apply `g` to the value in a `Pure` node. At a `Step`, keep the answer type and request, and replace the continuation with one that binds `f.k x` to `g`. Constructing this description performs no I/O.

## Interpretation

A handler translates a request for an answer of type `X` into a computation of type `M X`. The caller chooses `M` and supplies its sequencing operations. For `Op` and `M` of type `$ { 0 } -> $ { 0 }`, the handler is an ordinary record.

```sigmal
&{
  handle : \ (X : $ { 0 }) -> Op X -> M X;
}
```

Fix a handler `h` and a [dictionary](typeclasses.md) `m : Monad M`. The interpreter `interpret` maps `Free Op A` to `M A`. For `Pure x` it returns `m.pure A x`. In the `Step f` branch, the [recursor](core/type-system.md#structural-recursion-and-induction) supplies `resume : f.X -> M A`. For each answer `x`, `resume x` gives the result of `interpret (f.k x)`. The branch passes that function to the sequencing operation.

```sigmal
m.bind f.X A (h.handle f.X f.op) resume
```

For `GetByte`, an answer of `65` selects the child `f.k 65`. The checker can validate the recursive step before the device supplies a byte. A handler that can compute answers directly in the pure core is the special case `M X = X`. A stateful model can instead make `M X` a pure function of explicit model state.

For a machine operation, the target implementation defines how to execute the resulting computation. Constructing or normalizing a description performs no device access. A request or continuation that captures a borrowed region carries that borrow through each use. If it captures a mutable borrow, the safe layer transfers the [action handle](machine-and-memory.md#moving-and-running-a-borrowed-action) by move. A handler can run that action again after the previous run finishes. Handlers and continuations written in Sigmal obey the same [termination requirement](core/index.md) as other functions. A target may wait indefinitely for one device request to complete. The [machine and memory example](machine-and-memory.md) shows how a program sequences two reads of the same address.

## Unbounded repetition

A Sigmal program can run an infinite loop only through an explicit effect system that supports unbounded repetition. For example, an HTTP server can supply a listener and a connection-handling function to a server effect. Constructing this description terminates. At execution time, the target accepts a connection, runs the computation described by the function for that connection, and returns to the accept operation. It can do this indefinitely, even when each individual request completes.

For one connection, the server can use a network capability to obtain request bytes and pass them to a pure parser of type `Bytes -> Result Request ParseError`. The parser needs only the bytes. The server inspects its result and chooses the next effect, such as writing a response or closing the connection.

The repetition belongs to the execution semantics of the server effect. The connection-handling function still has to terminate when it constructs its computation.
