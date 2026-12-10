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

Given such a frame `f`, interpreting `f.op` produces an answer of type `f.X`. That is exactly the argument type of `f.k`. A handler for `ConsoleOp` must produce a byte in the read branch and a unit value in the write branch. This follows from the constructor indices.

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

A handler for the signature above supplies an operation of the following type.

```sigmal
&{
  handle : \ (X : $ { 0 }) -> Op X -> X;
}
```

To run a finished program, return its result. To run a step with frame `f` and handler `h`, obtain `h.handle f.X f.op`, pass that answer to `f.k`, and continue with the resulting program.

A pure handler can compute a simulated answer. A target handler can implement the same request using an explicitly supplied serial device, an OS library, or a foreign call. An actual read may wait for input. The totality guarantee for evaluating the pure description does not impose a deadline on the device.
