{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyConstructors where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param; param✓; atLevel)
open import FunctionBinders using (Header; bind; result; signature; bodyContext; bodyType; subHeader)
open import FunctionChecking using (yes; no; incomplete; module ReplayEvidence; module Check; module Conversion)
open import FunctionNormalization using
  (termEq; natEq; bounded; NormalAt; complete; exhausted; module WithBudget)
open import ConstructorScope using (smaller)
open import ConstructorExport using (arity; constructorType)
open import ReplayBudget using (limited)

minimum : Nat → Nat → Nat
minimum zero _ = zero
minimum (suc _) zero = zero
minimum (suc n) (suc m) = suc (minimum n m)

-- The term is in normal form. Peel applications to the rigid self binder.
-- Every argument must also be free of self.
spine : Nat → Nat → Term → List Term → Maybe (List Term)
spine self zero (var i) args with natEq self i
... | yes _ = just args
... | no _ = nothing
spine self (suc n) (App f a) args with smaller self a
... | nothing = nothing
... | just _ = spine self n f (a ∷ args)
spine _ _ _ _ = nothing

-- spine has checked the arity. Compare arguments from left to right; the
-- preceding arguments agree whenever a dependent position is reached.
agreement : Nat → Nat → List Term → Nat
agreement (suc n) locals (a ∷ rest) with termEq a (var (locals + n))
... | yes _ = suc (agreement n locals rest)
... | no _ = 0
agreement _ _ _ = 0

atSelf : Nat → Nat → Term → Maybe Nat
atSelf width locals t with spine (locals + width) width t []
... | just args = just (agreement width locals args)
... | nothing = nothing

-- A product in a field is a function stored as one field. Only its
-- codomain may contain a recursive child, under the function argument.
fieldPrefix : Nat → Nat → Term → Maybe Nat
fieldPrefix width locals (Pi A B) with smaller (locals + width) A
... | just _ = fieldPrefix width (suc locals) B
... | nothing = nothing
fieldPrefix width locals t with smaller (locals + width) t
... | just _ = just width
... | nothing = atSelf width locals t

both : Maybe Nat → Maybe Nat → Maybe Nat
both (just i) (just j) = just (minimum i j)
both _ _ = nothing

-- Preserve the constructor's original field count when exposing products.
occurrences : Nat → Nat → Nat → Term → Maybe Nat
occurrences width locals zero t = atSelf width locals t
occurrences width locals (suc n) (Pi A B) =
  both (fieldPrefix width locals A) (occurrences width (suc locals) n B)
occurrences _ _ (suc _) _ = nothing

data Result (A : Set) : Set where
  ready : A → Result A
  invalid unavailable unfinished : Result A

fromMaybe : ∀ {A} → Maybe A → Result A
fromMaybe (just a) = ready a
fromMaybe nothing = invalid

infixl 1 _>>=_
_>>=_ : ∀ {A B} → Result A → (A → Result B) → Result B
ready x >>= f = f x
invalid >>= _ = invalid
unavailable >>= _ = unavailable
unfinished >>= _ = unfinished

open ReplayEvidence.Interface using (contextOK; resultTerm)

-- In the full header scope, the constructor product lives in the family's
-- result universe exactly when all its stored field types fit there.
one : Nat → Nat → Context → Nat → Header → Result Nat
one fuel level ctx width ctor with WithBudget.replay fuel ctx (U level) (signature ctor)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes proof with bounded fuel (contextOK proof) (resultTerm proof)
...   | exhausted _ = unfinished
...   | complete nf = fromMaybe (occurrences width 0 (arity ctor) (NormalAt.value nf))

split : Nat → Nat → Context → Nat → List Header → Result Nat
split _ _ _ width [] = ready width
split fuel level ctx width (ctor ∷ rest) =
  one fuel level ctx width ctor >>= λ i →
  split fuel level ctx width rest >>= λ j →
  ready (minimum i j)

-- Each exported type is formed in the same context with just the family
-- added. Constructor values never enter the other constructors' scope.
exports : Nat → Context → Header → Nat → List Header → Result (List Term)
exports _ _ _ _ [] = ready []
exports fuel ctx h n (ctor ∷ rest) with constructorType n h ctor
... | nothing = unavailable
... | just t with Check.validateContext (limited fuel) (param ctx t)
...   | no _ = invalid
...   | incomplete _ = unfinished
...   | yes _ = exports fuel ctx h n rest >>= λ ts → ready (t ∷ ts)

-- The caller already has the keys and field telescopes in matching order.
record Callables : Set where
  pattern
  constructor family
  field
    parameters : Nat
    constructors : List Term

-- Checking the telescope and its last annotation supplies evidence that the
-- annotation is a type. Expose that type itself as a universe before binding self.
resultLevel : Nat → Context → Header → Result Nat
resultLevel fuel Γ h with Check.validateContext (limited fuel) (param (bodyContext Γ h) (bodyType h))
... | no _ = invalid
... | incomplete _ = unfinished
... | yes (param✓ g t) with Conversion.asSort (limited fuel) g (atLevel _ t)
...   | yes (level , _) = ready level
...   | no _ = invalid
...   | incomplete _ = unfinished

derive : Nat → Context → Header → List Header → Result Callables
derive fuel outerCtx h ctors =
  resultLevel fuel outerCtx h >>= λ level →
  split fuel level source (arity h) ctors >>= λ n →
  exports fuel withSelf h n ctors >>= λ ts → ready (family n ts)
  where
    withSelf = param outerCtx (signature h)
    source = bodyContext withSelf (subHeader (λ i → var (suc i)) h)

module Signal where
  open import FunctionNormalization using (Outcome; outcome; accepted)

  -- N : U 0, z : N; each constructor is written under code, Signal, z, N.
  inputs = param (param nil (U 0)) (var 0)
  h = bind (var 1) (result (U 0))
  implicitAck = result (App (var 1) (var 0))
  reset = result (App (var 1) (var 2))
  storedAck = bind (var 3) (result (App (var 2) (var 0)))

  -- Both versions export this callable for Ack. Only the first has a parameter.
  ackType = Pi (var 2) (App (var 1) (var 0))
  resetType = App (var 0) (var 1)
  original = derive 0 inputs h (implicitAck ∷ [])
  repaired = derive 0 inputs h (storedAck ∷ reset ∷ [])

  original-role : original ≡ ready (family 1 (ackType ∷ []))
  original-role = refl

  added-constructor : derive 0 inputs h (implicitAck ∷ reset ∷ []) ≡ unavailable
  added-constructor = refl

  other-order : derive 0 inputs h (reset ∷ implicitAck ∷ []) ≡ unavailable
  other-order = refl

  repaired-roles : repaired ≡ ready (family 0 (ackType ∷ resetType ∷ []))
  repaired-roles = refl

  callAck : Result Callables → Maybe Outcome
  callAck (ready (family _ (ack ∷ _))) = just (outcome (WithBudget.replay 0 client expected call))
    where
      client = param (param (param inputs (signature h)) ack) (var 3)
      expected = App (var 2) (var 0)
      call = App (var 1) (var 0)
  callAck _ = nothing

  before : callAck original ≡ just accepted
  before = refl

  after : callAck repaired ≡ just accepted
  after = refl

  open ConstructorScope.Qualification using (qualify)
  qualified : Result Callables → Maybe Term
  qualified (ready (family n (_ ∷ _))) = qualify n (var 1) (var 0 ∷ [])
  qualified _ = nothing

  old-receiver : qualified original ≡ just (App (var 1) (var 0))
  old-receiver = refl

  indexed-receiver : qualified repaired ≡ nothing
  indexed-receiver = refl

  -- A transparent let returns code unchanged. Keep its original syntax
  -- in the export, but use kernel conversion to infer the parameter.
  alias = result (App (var 1) (Let (var 3) (var 0) (var 0)))
  aliasType = Pi (var 2) (App (var 1) (Let (var 3) (var 0) (var 0)))
  need-reduction : derive 0 inputs h (alias ∷ []) ≡ unfinished
  need-reduction = refl

  through-alias : derive 1 inputs h (alias ∷ []) ≡ ready (family 1 (aliasType ∷ []))
  through-alias = refl

  foreign-result : derive 0 inputs h (result (var 3) ∷ []) ≡ invalid
  foreign-result = refl

  -- The constructor result forwards code, yet its field N → Signal z
  -- has a recursive child at z. Omitting this occurrence would accept it.
  callback = bind (Pi (var 3) (App (var 2) (var 3))) (result (App (var 2) (var 1)))
  inside-field : derive 0 inputs h (callback ∷ []) ≡ unavailable
  inside-field = refl

  -- A callback taking Signal code would place self in a negative position.
  negative = bind (Pi (App (var 1) (var 0)) (var 4)) (result (App (var 2) (var 1)))
  negative-field : derive 0 inputs h (negative ∷ []) ≡ invalid
  negative-field = refl

module Dependent where
  open ConstructorExport.Transfer using (surroundings; header; fields; callable)
  inferred : derive 0 surroundings header (fields 5 (var 1) ∷ []) ≡
             ready (family 2 (signature callable ∷ []))
  inferred = refl

module ResultSort where
  open import FunctionTyping using (local)

  -- Under A : Small, the result refers to the outer Small. Before binding
  -- the stored value, the slots are A, the family, and Small.
  small = local nil (U 1) (U 0)
  h = bind (var 0) (result (var 1))
  keep = bind (var 0) (result (App (var 2) (var 1)))
  callable = Pi (var 1) (Pi (var 0) (App (var 2) (var 1)))

  transparent : derive 4 small h (keep ∷ []) ≡ ready (family 1 (callable ∷ []))
  transparent = refl

  empty-pending : derive 0 small h [] ≡ unfinished
  empty-pending = refl

  empty-checked : derive 1 small h [] ≡ ready (family 1 [])
  empty-checked = refl

  opaque-result : derive 4 (param nil (U 1)) h [] ≡ invalid
  opaque-result = refl

  function-result : derive 4 (local nil (U 1) (Pi (U 0) (var 0))) (result (var 0)) [] ≡ invalid
  function-result = refl

  -- Reducing the result first would hide the ill-typed initializer.
  discarded : derive 4 nil (result (Let (U 0) (U 0) (U 0))) [] ≡ invalid
  discarded = refl

  -- The argument to this constant function is checked under the header binder.
  fromArgument : Nat → Header
  fromArgument i = bind (U 0) (result (App (Lam (U 0) (U 1) (U 0)) (var i)))

  bound-argument : derive 1 nil (fromArgument 0) [] ≡ ready (family 1 [])
  bound-argument = refl

  out-of-scope-argument : derive 4 nil (fromArgument 1) [] ≡ invalid
  out-of-scope-argument = refl

  typeField = bind (U 0) (result (App (var 2) (var 1)))
  storesType = Pi (var 1) (Pi (U 0) (App (var 2) (var 1)))

  field-too-large : derive 4 small h (typeField ∷ []) ≡ invalid
  field-too-large = refl

  field-fits : derive 4 (local nil (U 2) (U 1)) h (typeField ∷ []) ≡
               ready (family 1 (storesType ∷ []))
  field-fits = refl
