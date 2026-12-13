{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyConstructors where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (U; Both; Empty) renaming (both to pair)
open import FunctionTyping using (Context; nil; param; param✓; atLevel)
open import FunctionBinders using (Header; bind; result; signature; bodyContext; bodyType; subHeader)
open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence; module Check; module Conversion)
open import FunctionNormalization using
  (termEq; natEq; bounded; NormalAt; complete; exhausted; module WithBudget)
open import ConstructorScope using (Preimage; remove; under-skip; skip; suc-injective; varIndex;
                                   firstField; laterFields; nodeFields)
import PositiveFields as P
open import ConstructorExport using (arity; constructorType)
open import ReplayBudget using (limited)

minimum : Nat → Nat → Nat
minimum zero _ = zero
minimum (suc _) zero = zero
minimum (suc n) (suc m) = suc (minimum n m)

-- Constructors and induction hypotheses use the same recovered arguments.
data Spine (self : Nat) : Nat → Term → Set where
  head : Spine self 0 (var self)
  more : ∀ {n f a} → Spine self n f → Preimage self a → Spine self (suc n) (App f a)

spine : ∀ self n t → Decide (Spine self n t)
spine self zero (var i) with natEq self i
... | yes refl = yes head
... | no bad = no λ { head → bad refl }
spine _ zero (node _ _) = no λ ()
spine self (suc n) (App f a) with remove self a
... | no bad = no λ { (more _ p) → bad p }
... | yes p with spine self n f
...   | yes s = yes (more s p)
...   | no bad = no λ { (more s _) → bad s }
spine _ (suc _) (var _) = no λ ()
spine _ (suc _) (node (constant _) _) = no λ ()
spine _ (suc _) (node (universe _) _) = no λ ()
spine _ (suc _) (node pi _) = no λ ()
spine _ (suc _) (node lam _) = no λ ()
spine _ (suc _) (node def _) = no λ ()

arguments : ∀ {i n t} → Spine i n t → List Term → List Term
arguments head xs = xs
arguments (more {a = a} s _) xs = arguments s (a ∷ xs)

-- spine has checked the arity. Compare arguments from left to right; the
-- preceding arguments agree whenever a dependent position is reached.
agreement : Nat → Nat → List Term → Nat
agreement (suc n) locals (a ∷ rest) with termEq a (var (locals + n))
... | yes _ = suc (agreement n locals rest)
... | no _ = 0
agreement _ _ _ = 0

-- The domain and every argument of self must be free of recursive occurrences.
data Child (i width : Nat) : Header → Set where
  direct : ∀ {F} → Spine i width F → Child i width (result F)
  under : ∀ {A h} → Preimage i A → Child (suc i) width h → Child i width (bind A h)

data Admitted (i width : Nat) : Term → Set where
  ordinary : ∀ {F} → Preimage i F → Admitted i width F
  recursive : ∀ {h} → Child i width h → Admitted i width (signature h)

-- A recursive field cannot also be classified as ordinary.
miss : ∀ i j → skip i j ≡ i → Empty
miss zero j ()
miss (suc i) zero ()
miss (suc i) (suc j) eq = miss i j (suc-injective eq)

needs-head : ∀ {i w F} → Spine i w F → Preimage i F → Empty
needs-head {i} head p with varIndex {k = i} p
... | j , eq = miss i j eq
needs-head {i} (more s _) p = needs-head s (firstField {k = i} (nodeFields {k = i} p))

needs-self : ∀ {i w h} → Child i w h → Preimage i (signature h) → Empty
needs-self (direct s) p = needs-head s p
needs-self {i} (under _ c) p =
  needs-self c (firstField {k = i} (laterFields {k = i} (nodeFields {k = i} p)))

parts : ∀ {i w F A B} → Admitted i w F → F ≡ Pi A B →
        Both (Preimage i A) (Admitted (suc i) w B)
parts {i} (ordinary (Pi a b , refl)) refl =
  pair (a , refl) (ordinary (b , sym (under-skip inner i b)))
parts (recursive (direct head)) ()
parts (recursive (direct (more _ _))) ()
parts (recursive (under p c)) refl = pair p (recursive c)

other : ∀ i w F → (∀ A B → F ≡ Pi A B → Empty) → Decide (Admitted i w F)
other i w F notPi with remove i F | spine i w F
... | yes p | _ = yes (ordinary p)
... | no _ | yes s = yes (recursive (direct s))
... | no bad | no missing = no (refute refl)
  where
    refute : ∀ {G} → F ≡ G → Admitted i w G → Empty
    refute refl (ordinary p) = bad p
    refute refl (recursive (direct s)) = missing s
    refute e (recursive (under _ _)) = notPi _ _ e

combine : ∀ {i w A B} → Preimage i A → Admitted (suc i) w B → Admitted i w (Pi A B)
combine p (recursive c) = recursive (under p c)
combine {i} (a , refl) (ordinary (b , refl)) = ordinary (Pi a b , refl)

classify : ∀ i w F → Decide (Admitted i w F)
classify i w (Pi A B) with P.checkBoth (remove i A) (classify (suc i) w B)
... | no bad = no λ x → bad (parts x refl)
... | yes (pair p b) = yes (combine p b)
classify i w F@(var _) = other i w F λ _ _ ()
classify i w F@(node (universe _) _) = other i w F λ _ _ ()
classify i w F@(node (constant _) _) = other i w F λ _ _ ()
classify i w F@(node lam _) = other i w F λ _ _ ()
classify i w F@(node app _) = other i w F λ _ _ ()
classify i w F@(node def _) = other i w F λ _ _ ()

prefix : ∀ {i w h} → Nat → Nat → Child i w h → Nat
prefix p l (direct s) = agreement p l (arguments s [])
prefix p l (under _ c) = prefix p (suc l) c

both : Maybe Nat → Maybe Nat → Maybe Nat
both (just i) (just j) = just (minimum i j)
both _ _ = nothing

-- A self application takes the whole header. Only the header variables in
-- scope here can be forwarded as uniform parameters.
module Occurrences (width visible : Nat) where
  atSelf : Nat → Term → Maybe Nat
  atSelf locals t with spine (locals + visible) width t
  ... | yes s = just (agreement visible locals (arguments s []))
  ... | no _ = nothing

  fieldPrefix : Nat → Term → Maybe Nat
  fieldPrefix locals t with classify (locals + visible) width t
  ... | no _ = nothing
  ... | yes (ordinary _) = just visible
  ... | yes (recursive c) = just (prefix visible locals c)

  -- A product inside a field stays one function-valued field.
  inspect : Nat → Nat → Term → Maybe Nat
  inspect locals zero t = atSelf locals t
  inspect locals (suc n) (Pi A B) =
    both (fieldPrefix locals A) (inspect (suc locals) n B)
  inspect _ (suc _) _ = nothing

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

-- Keep the result tied to its input when a later check needs the same layout.
withReady : ∀ {A B : Set} (r : Result A) → ((x : A) → r ≡ ready x → Result B) → Result B
withReady (ready x) f = f x refl
withReady invalid _ = invalid
withReady unavailable _ = unavailable
withReady unfinished _ = unfinished

open ReplayEvidence.Interface using (contextOK; resultTerm)

-- Check the stored field types against the result universe before scanning
-- the normalized constructor signature for occurrences of self.
one : Nat → Nat → Context → Nat → Nat → Header → Result Nat
one fuel level ctx width visible ctor with WithBudget.replay fuel ctx (U level) (signature ctor)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes proof with bounded fuel (contextOK proof) (resultTerm proof)
...   | exhausted _ = unfinished
...   | complete nf = fromMaybe (Occurrences.inspect width visible 0 (arity ctor) (NormalAt.value nf))

split : Nat → Nat → Context → Nat → Nat → List Header → Result Nat
split _ _ _ _ visible [] = ready visible
split fuel level ctx width visible (ctor ∷ rest) =
  one fuel level ctx width visible ctor >>= λ i →
  split fuel level ctx width visible rest >>= λ j →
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
  split fuel level source (arity h) (arity h) ctors >>= λ n →
  exports fuel withSelf h n ctors >>= λ ts → ready (family n ts)
  where
    withSelf = param outerCtx (signature h)
    source = bodyContext withSelf (subHeader (λ i → var (suc i)) h)

mapList : ∀ {A B : Set} → (A → B) → List A → List B
mapList f [] = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

-- Insert self once, then retain the declared number of parameter binders.
-- Constructor signatures and the remaining indices both live under these binders.
data Prefix : Nat → Set where
  suffix : Header → Prefix 0
  retain : ∀ {p} → Term → Prefix p → Prefix (suc p)

divide : ∀ p → Header → Result (Prefix p)
divide zero h = ready (suffix h)
divide (suc _) (result _) = invalid
divide (suc p) (bind A h) = divide p h >>= λ q → ready (retain A q)

scope : ∀ {p} → Prefix p → Context → Context
scope (suffix _) Γ = Γ
scope (retain A q) Γ = scope q (param Γ A)

indices : ∀ {p} → Prefix p → Header
indices (suffix h) = h
indices (retain _ q) = indices q

abstractParameters : ∀ {p} → Prefix p → Term → Term
abstractParameters (suffix _) t = t
abstractParameters (retain A q) t = Pi A (abstractParameters q t)

openCore : ∀ fuel Γ h p → List Header → Result (Prefix p)
openCore fuel Γ h p ctors = resultLevel fuel Γ h >>= λ level →
  divide p (subHeader (λ i → var (suc i)) h) >>= λ q →
  split fuel level (scope q (param Γ (signature h))) (arity h) p ctors >>= require q
  where
    require : Prefix p → Nat → Result (Prefix p)
    require q n with natEq n p
    ... | yes _ = ready q
    ... | no _ = invalid

callables : ∀ {p} → Prefix p → List Header → Callables
callables {p} q ctors = family p (mapList (λ c → abstractParameters q (signature c)) ctors)

replayCore : Nat → Context → Header → Nat → List Header → Result Callables
replayCore fuel Γ h p ctors = openCore fuel Γ h p ctors >>= λ q → ready (callables q ctors)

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

module RecordedParameters where
  open Signal using (inputs)
  -- Outer declarations are N : U 0, z : N. The header binds tag : N,
  -- then i : N. At the start of a core constructor only tag, self, z, N are in scope.
  h = bind (var 1) (bind (var 2) (result (U 0)))
  at : Nat → Nat → Nat → Term
  at d p i = App (App (var d) (var p)) (var i)

  -- Within the callback: x, tag, self, z, N. The stored callback returns
  -- a child at x. The constructor result uses z as its index.
  stepField : Nat → Term
  stepField p = Pi (var 3) (at 2 p 0)
  step : Nat → Header
  step p = bind (stepField p) (result (at 2 1 3))
  stepType = Pi (var 2) (Pi (Pi (var 3) (at 2 1 0)) (at 2 1 3))
  run : Header → Result Callables
  run c = replayCore 0 inputs h 1 (c ∷ [])

  callback-child : run (step 1) ≡ ready (family 1 (stepType ∷ []))
  callback-child = refl

  -- D x x is well typed but changes the uniform tag to the callback argument.
  open import FunctionNormalization using (outcome; accepted)
  tagScope = param (param inputs (signature h)) (var 2)
  wrong-tag-still-types : outcome (WithBudget.replay 0 tagScope (U 0) (signature (step 0))) ≡ accepted
  wrong-tag-still-types = refl

  callback-changes-tag : run (step 0) ≡ invalid
  callback-changes-tag = refl

  changed-at-result : run (result (at 1 2 0)) ≡ invalid
  changed-at-result = refl

  -- The old source scope contained i as well. Slot 4 cannot name N here.
  stale-reference : run (bind (var 4) (result (at 2 1 3))) ≡ invalid
  stale-reference = refl

  beyond-header : replayCore 0 inputs h 3 [] ≡ invalid
  beyond-header = refl

  -- Remove both indices of Transfer. The field types depend on the earlier
  -- parameters and on one another, and adapt is a function-valued field.
  open ConstructorExport.Transfer using (surroundings; header; callable; fiber)
  open FunctionBinders.AnonymousArrow using (arrow)
  coreFields = bind (var 4) (bind (fiber 4 0) (bind (arrow (fiber 5 3) (fiber 5 1))
    (result (ConstructorExport.Transfer.at 5 4 3 2 (var 1)))))
  dependent-fields : replayCore 0 surroundings header 2 (coreFields ∷ []) ≡
                     ready (family 2 (signature callable ∷ []))
  dependent-fields = refl
