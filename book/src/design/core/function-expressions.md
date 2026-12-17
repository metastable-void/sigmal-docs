# Function expressions and application

## Projection and application

At the start of an operand, a dot followed by a key starts from the resolver root. After an operand, consume its following dot projections before looking for another argument. Whitespace and comments on either side of a dot do not change this rule. Parentheses start a new expression and can make a resolver-rooted value the argument of an application.

| Input | Parse |
| --- | --- |
| `f.x`, `f .x`, `f . x` | Project `x` from `f`. |
| `f (.x)` | Apply `f` to field `x` of the resolver root. |
| `f x.y`, `f x .y` | Apply `f` to the projection of `y` from `x`. |
| `(f x).y` | Project `y` from the result of applying `f` to `x`. |
| `.a.b c` | Select `a` then `b` from the root and apply the result to `c`. |

A projected key can change how many arguments a call receives. When the next two tokens in key position are bare `@` and `{`, the braces enclose the expression that computes the key. A space or comment between those tokens preserves the grouping. With `Nat`, `Sym`, and `TextSym` in scope, this unit returns `computed = 7` and `literal = 9`.

```sigmal
k = TextSym "size";
r = &{ size = 7; `@` = 9; };
first = \ (n : Nat) (_ : Sym) -> Nat = n;
&{
    computed = (first r.@ { k }) k;
    literal = first (r.@) { k };
}
```

In `first r.@ { k }`, the only argument is `r.size`, so the call still expects a symbol. In `first (r.@) { k }`, the closing parenthesis ends the projection of the field named `@`. The block `{ k }` supplies the second argument. Quoting the key gives the same two-argument call, `` first r.`@` { k } ``. The parser can group all three calls before it knows the type of `first`. [Match headers](matches.md#where-a-match-header-ends)

Application associates to the left and binds more tightly than the nondependent function arrow. The arrow associates to the right. Thus `F A -> B -> C` means `(F A) -> (B -> C)`. A trailing dot without a key is a syntax error.

### Passing an empty block to an operator

A function named `&` can take the [unit value](kernel-inductives.md#unit) as its argument. The parentheses in `& ({})` keep the opening brace separate from the operator.

```sigmal
&{ Nat; Unit; } = .std.core.prelude;
& = \ (_ : Unit) -> Nat = 7;
r = &{ & = &; };
&{ empty = & {}; direct = & ({}); projected = r.& {}; }
```

The `empty` field holds an [empty record](syntax.md#empty-record-notation). At the start of an operand, `& {}` groups exactly like `&{}`. The other two fields both hold `7`. In `r.& {}` the dot makes `&` the field key. The empty block supplies the argument to the projected function.

After a dot, bare `@` followed by `{` still starts a computed key. The spelling `r.@ {}` lacks the required key expression. To pass an empty block to a field named `@`, write `r.@ ({})`.

The [proof reader](../../examples/read-identity.rs) handles only some brace forms. For example, it accepts `#{}` as a family definition’s body and diagnoses an unsupported `#{}` in an argument. A local function named `#` still takes an empty block in `# ({})`.

## A lambda as an argument

A backslash can start the last unparenthesized argument of an application. Read its parameter list, result annotation, and optional body. The body extends to the expression’s enclosing delimiter. In `map \ (x : A) -> B = g x`, the call to `g` supplies the body of the function passed to `map`. To give `map` another argument, write `map (\ (x : A) -> B = g x) xs`. To project from the result of the application, close the application first, as in `(f \ (x : A) -> R = g x).field`.

The result annotation gives the body its expected type. For example, in `use \ (A : $ { 0 }) -> Factory A = &{ F = Indexed A; make = Indexed.Mark A; }`, the checker uses `Factory A` to check the literal while `A` is still in scope. [Checking a returned record](kernel-records.md#checking-a-returned-record)

Without a body, the argument denotes a function type. Thus `F \ (x : A) -> B x` passes the dependent product to `F`. The enclosing delimiter still applies. In `v : F \ (x : A) -> B x = rhs;`, the binding’s `=` ends the whole type annotation and `rhs` initializes `v`. A grouped expression can contain a function value with its own body, as in `v : F (\ (x : A) -> B = g x) = rhs;`. Each form must then typecheck at its use. [Definition annotations](syntax.md#parsing-a-block-or-compile-unit) · [Match header delimiters](matches.md#where-a-match-header-ends)

Consider the following unit with the standard types and literal carriers in scope. [Source fixture](../../examples/lambda-arguments.sigmal)

```sigmal
{{#include ../../examples/lambda-arguments.sigmal}}
```

The field `bare` is 11. Both `x` and `11` are arguments of `second`. The field `grouped` is 9, the argument that follows the parenthesized lambda. Removing those parentheses puts `x 9` in the lambda body, which fails because `x : Nat`. The field `projected` is 7. Its projection selects from the box returned by `atSeven`.

The field `scoped` is 13. In the result annotation of `readOuter`, `AsNat` receives the function type `\ (y : Nat) -> Nat`. The following `=` starts the body of `readOuter`. There the inner parameter is out of scope, so `y` refers to the earlier binding of 13. Removing that binding leaves the body with an unbound name.

### Checking a call with an inline function

This [compile unit](../../examples/lambda-proof.sigmal) passes the identity function to `atZero`. The last two lines require the result to be zero.

```sigmal
{{#include ../../examples/lambda-proof.sigmal}}
```

Run `./read-identity --check-zero < lambda-proof.sigmal` with the [proof reader](kernel.md#checking-the-identity-proof-in-rust). The call reduces first to `(\ (x : Unary) -> Unary = x) Unary.Zero`, then to `Unary.Zero`. Parentheses around the argument to `atZero` or around the function that defines `atZero` give the same resolved term. Changing the argument’s body to `Unary.Next x` leaves the call well typed, but the proof fails.

Now replace the binding of `n` with these two bindings.

```sigmal
AsUnary = \ (_ : $ { 0 }) -> $ { 0 } = Unary;
n : AsUnary \ (y : Unary) -> Unary = Unary.Zero;
```

Here `AsUnary` receives the type `Unary -> Unary`. The final `=` introduces the initializer of `n`. The [replay script](../../examples/check-identity-source.sh) checks both versions of the proof in Rust and Agda.

### Checking the grouping grammar

The [Yacc fixture](../../examples/expression-spines.y) takes classified tokens. An application consumes successive projected operands from the left. Only the first operand can start with a root dot. A backslash after those operands begins the final argument. Its body and the right side of an arrow extend to the enclosing delimiter. In a match header, that can be the colon before the motive or the brace before the arms. A nested match first consumes its own header and arms. In a result or definition annotation, the next available `=` at that depth belongs to the enclosing function or definition. Parentheses start a fresh expression.

Generate the parser in a scratch directory containing the fixture. Each command-line argument supplies one classified token. Use `n:` for a name and `a:` for a literal or an already recognized atom. Pass punctuation as separate arguments to test its grammatical role. The fixture parses compile-unit and block bodies with ordinary definitions, wildcard and selective record bindings, irrefutable constructor bindings, default registrations, discards, function parameters, records, inductives, universes, local symbol sites, injected keys, and matches. For a wildcard binding, pass `...` as one token. `n:...` supplies a quoted or already classified name. Pass `&@` or `#@` as a single token to exercise the nominal type form. Use `n:&@` or `n:#@` for a quoted name. A [decrease-proof clause](well-founded-recursion.md#surface-shorthand) begins with `^` after the last binder. Its certificate uses the ordinary expression grammar inside the parentheses. The function then requires both a result annotation and a body.

At the start of a block or compile-unit item, a record selector list or a constructor’s parenthesized binder list followed by `=` introduces a [destructuring binding](syntax.md#destructuring-bindings). The parser looks past the balanced group to distinguish `K(x) = r;` from the application `K(x)`. The fixture indexes the closing braces and parentheses in its classified input so each lookahead can jump directly to the next token. A quoted key containing `}` occupies one name token. The position matters. In `v : K(x) = r;`, `K(x)` belongs to the type annotation. `_ (T) = v;` retains its lexical-default meaning.

```sh
yacc -v expression-spines.y
cc -std=c99 y.tab.c -o expression-spines
./expression-spines n:map '\' '(' n:x ':' n:A ')' '->' n:B '=' n:g n:x
```

In the example the last three reductions are `apply`, `attach body`, and `apply`. They construct `g x`, complete the lambda, and apply `map` to it. Yacc reports no unresolved conflicts. At the start of an operand the grammar gives the brace form priority over treating its sigil as an ordinary name.

Pass `_` for the raw underscore and `n:_` for the quoted name. The first command below registers a default and passes a hole to `f`. The second calls `f` with two arguments. The projection belongs to the second argument.

```sh
./expression-spines _ '(' n:Nat ')' '=' a:3 ';' n:f _
./expression-spines n:f _ '(' n:r ')' '.' n:k
```

In a constructor field list the same two tokens produce different binders. This trace prints `unnamed field`, `bind field _`, and `unnamed field` in order. The arm result refers to the middle field. [Binding constructor fields](matches.md#binding-constructor-fields)

```sh
./expression-spines '^' n:v '{' n:Cons '(' _ ',' n:_ ',' _ ')' '=>' n:_ ';' '}'
```

To check a projected symbol at the end of a match header, pass each brace as its own token. The trace selects `field &`, reads the arm, then completes the match. Passing `n:&` in place of the raw `&` would test an already classified name and bypass the choice this example exercises. [Where a match header ends](matches.md#where-a-match-header-ends)

```sh
./expression-spines '^' n:r '.' '&' '{' n:C '=>' a:7 ';' '}'
```

The same key position accepts a raw caret. The first command selects `field ^`, reads `pattern ^`, and completes one match. The second binds the constructor at the start of a block or compile-unit item. As a standalone expression, `^ (n)` needs match arms.

```sh
./expression-spines '^' n:r '.' '^' '{' '^' '(' n:n ')' '=>' n:n ';' '}'
./expression-spines '^' '(' n:n ')' '=' n:r '.' '^' ';' n:n
```

The next input puts a lambda inside the match header of an annotated definition. The trace completes the lambda and applies `test` before reading the arm. Its last four lines are `match 1`, `binding annotation`, `atom 7`, and `define v`.

```sh
./expression-spines n:v ':' '^' n:test '\' '(' n:x ':' n:A ')' '->' n:B '=' \
    n:g n:x '{' n:C '=>' n:Nat ';' '}' '=' a:7 ';'
```

For an anonymous nominal record, these two inputs give the same trace. Each produces one `local symbol site`, reads the field type, and completes one nominal record. The elaborator assigns the site's identity from the [normalized declaration](symbols.md#identity-of-a-local-symbol).

```sh
./expression-spines '&@' '{' '}' '{' n:v ':' n:Nat ';' '}'
./expression-spines '&@' '@' '{' '}' '{' n:v ':' n:Nat ';' '}'
```

A bare `n:Tag` in the identity position produces `identity key Tag`. An injected `'@' '{' n:Tag '}'` reads the expression `Tag` and supplies its symbol value. The nominal record body accepts field types. Putting `v = 7` in that body is a syntax error. An inductive body uses the same constructor declarations after `#@ Id` as after `#`.

To check the decrease clause, parse `\ (x : A) ^ (down = c x) -> B = g x`. Its trace reads the application `c x` before reporting `decrease binder down after 1 parameters`. Removing `= g x` leaves an incomplete function. In `^ test \ (x : A) ^ (down = c x) -> B = g x { C => r; }`, the first caret starts the match, the second introduces the clause, and the brace after `g x` opens the arms.

## Scope of a nondependent arrow

Both sides of `A -> B` use the lexical scope at the arrow. Expand it to a dependent product with an unused parameter and retain every binding that `B` already refers to. In a representation using de Bruijn indices, weaken `B` by one binder when placing it in the codomain. Applying the resulting function to any argument then recovers `B` as its result type.

In the source fixture, `Constant Nat` is the type of a function taking a small type and returning a natural number. Consequently `seven Bool` returns 7. While checking the definition of `Constant`, the product’s codomain refers to the outer `A`. Accidentally capturing the newly bound type would give `\ (T : $ { 0 }) -> T`. Both products are well formed in `$ { 1 }`, but the latter would require `seven Bool` to produce a Boolean. The [finite-kernel fixture](../../examples/FunctionBinders.agda) checks the two products and rejects the captured type for a function that returns an outer value. It also proves that substituting for an enclosing variable commutes with the arrow expansion.

## Checking an annotation that computes a type

A match can supply a parameter or result type. This function accepts a natural number and returns it.

```sigmal
&{ Bool; Nat; } = .std.core.prelude;
take = \ (x : (^ Bool.True { True => Nat; False => Bool; })) -> Nat = x;
take 7
```

Both `Nat` and `Bool` inhabit `$ { 0 }`. Once the match checks at that universe, the checker can use `Bool.True` to reduce the parameter type to `Nat`. Changing the second arm to `False => Bool.False;` invalidates the annotation. The constructor `Bool.False` has type `Bool`, so the arms no longer agree. Reducing the match first would hide this error.

The [kernel](kernel.md#checking-raw-input) checks the domain in the enclosing scope and the result annotation in the scope extended by the parameter. For example, in `\ (b : Bool) (x : Pick b) -> Pick b = x`, the [definition of `Pick`](type-system.md#checking-a-match-result) lets the checker establish `Pick b : $ { 0 }` with `b` still unknown. Both occurrences of `Pick b` refer to the same parameter.

## Expanding a function with several binders

In `\ (x : A) (y : B) -> C = e`, resolve `B` with `x` in scope and resolve `C` and `e` with both binders in scope. The outer lambda returns a function of type `(Pi y B C)`. The inner lambda uses those same resolved annotations for its parameter and result. An occurrence of `y` in `C` refers to the parameter of the product in one use and the corresponding parameter of the lambda in the other. Each [local symbol introduction](symbols.md#identity-of-a-local-symbol) in an annotation keeps its origin across both uses.

The [compiler example](../running-compiler.md#checking-two-spellings-of-the-same-function) uses `Eq.Refl` to check that a two-parameter lambda and two explicitly nested lambdas give the same function. With separate lambdas the checker must also check the inner function against the outer result annotation.

For instance, suppose `P : A -> $ { 0 }` and `make : \ (z : A) -> P z`. The term `\ (x : A) (y : A) -> P y = make y` checks. If the outer product accidentally refers to `x` in its result while the inner lambda still returns `P y`, the check fails for an opaque `P`. Both variables have type `A`.

This unit uses two nominal record types and returns `7 : Nat`.

```sigmal
copy = \ (A : $ { 0 }) (x : &@{} { value : A; }) -> &@{} { value : A; } =
    &{ value = x.value; };
(copy Nat &{ value = 7; }).value
```

The argument literal checks at the input type. The body constructs a record at the output type. Returning `x` directly would fail because the two written `&@{}` occurrences introduce distinct identities. For the same reason, `copy Nat (copy Nat &{ value = 7; })` fails. Conversely, creating fresh identities when copying the annotations into the outer product would reject the valid definition itself.

For any number of binders, start with the resolved result annotation and body. Work outward one binder at a time. Given the remaining type `T` and term `t`, a binder `(x : A)` produces the type `(Pi x A T)` and term `(lam x A T t)`. The finite-kernel proof checks that this expansion preserves typing for every well-formed sequence of annotations. Substituting for an enclosing variable before or after expansion gives the same core term, including under the new binders. The proof’s nominal example models the resolved input and output types with distinct opaque type families. [Checked expansion](../../examples/FunctionBinders.agda) · [Kernel notation](kernel.md)
