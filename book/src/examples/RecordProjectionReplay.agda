{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordProjectionReplay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (just; nothing)
open import FunctionTerms
open import FunctionTyping using (Context; param)
open import FunctionNormalization using (module WithBudget; natEq)
open import FunctionChecking using (yes; no)
open import FunctionBinders using (Header; result; bind; signature; abstraction)
open import ConstructorScope using (smaller)
open import RecordFieldComparison using (Field; labelled; Attempt; done; invalid; pending;
                                         andThen; decision; compare)
open import RecordLiteralChecking using (project; Projection)
open import NominalWrapperReplay using (acceptsType; _and_)

-- Only field types see earlier fields. Keep their binders when substituting.
instantiate : Sub → List Field → List Field
instantiate σ [] = []
instantiate σ (labelled k A ∷ rest) =
  labelled k (sub σ A) ∷ instantiate (liftS inner σ) rest

width : List Field → Nat
width [] = 0
width (_ ∷ rest) = suc (width rest)

-- Unfold only the declared row, in its own order. The result initially sees
-- the first argument. Each field introduces one more binder.
curry : List Field → Term → Header
curry [] B = result B
curry (labelled _ A ∷ rest) B = bind A (curry rest (ren suc B))

position : Nat → List Field → Attempt Term
position k [] = invalid
position k (labelled j _ ∷ rest) with natEq k j
... | yes _ = done (var (width rest))
... | no _ = position k rest

typed : Nat → Context → Term → Term → Attempt Bool
typed fuel Γ A v = andThen (decision (WithBudget.replay fuel Γ A v)) λ _ → done true

-- Input carries the declared function type, both lambda annotations and the key.
data Selector : Set where
  selects : Term → List Field → Term → Term → List Field → Nat → Selector

producer : Nat → Context → Selector → Attempt Bool
producer fuel Γ (selects A fields B T row key) with smaller 0 B
... | nothing = pending
... | just C =
  compare fuel (param Γ A) fields row and
  (andThen (position key fields) λ v →
    typed fuel Γ (signature (bind A rest)) (abstraction (bind T rest) v))
  where rest = curry fields C

-- Both the consumer's literal annotation and the function type must agree.
call : Nat → Context → Selector → Term → List Field → List Field → Term → Attempt Bool
call fuel Γ d@(selects A fields B _ _ key) n row xs claim with smaller 0 B
... | nothing = pending
... | just C =
  producer fuel Γ d and
  typed fuel Γ A n and
  compare fuel Γ (instantiate (single n) fields) row and
  (andThen (project fuel Γ row xs key) λ p →
    typed fuel Γ (C [ n ]) (Projection.value p) and
    acceptsType fuel Γ (C [ n ]) claim)

module Example where
  open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
  open UnitReplay using (families; exported)

  -- Refl, Same, Next, Zero, Unary.
  N = var 4
  z = var 3
  one = App (var 2) z
  P = atEndpoints (var 1) N z
  witness = App (App (var 0) N) z
  premise = atEndpoints (var 2) (var 5) (var 4) (var 0)
  row : Nat → Term → List Field
  row k t = labelled k t ∷ []
  facts = row 0 premise
  fromFacts = selects N facts (ren suc premise) N facts 0

  valid : producer 2 families fromFacts ≡ done true
  valid = refl

  missing-key : producer 2 families (selects N facts (ren suc premise) N facts 1) ≡ invalid
  missing-key = refl

  atZero : call 2 families fromFacts z (row 0 exported) (row 0 witness) exported ≡ done true
  atZero = refl

  atOne : call 2 families fromFacts one (row 0 (P one)) (row 0 witness) (P one) ≡ invalid
  atOne = refl

  false-annotation : call 2 families fromFacts one (row 0 exported) (row 0 witness) exported ≡ done false
  false-annotation = refl

  -- The second field uses the first, which the projection returns.
  fields = labelled 0 (var 5) ∷ labelled 1 (atEndpoints (var 3) (var 6) (var 5) (var 0)) ∷ []
  first = selects N fields (var 6) N fields 0
  actual = labelled 0 N ∷ labelled 1 premise ∷ []
  entries : Term → List Field
  entries t = labelled 1 witness ∷ labelled 0 t ∷ []

  reordered : call 2 families first z actual (entries z) N ≡ done true
  reordered = refl

  ignored-field : call 2 families first z actual (entries one) N ≡ invalid
  ignored-field = refl

  -- The proof refers to the stored field a. The requested result mentions n.
  wrong-endpoint : producer 2 families (selects N fields (ren suc premise) N fields 1) ≡ invalid
  wrong-endpoint = refl

  -- Match the annotation by key, then find the slot in the declared order.
  extra = labelled 1 (var 5) ∷ labelled 0 (ren suc premise) ∷ []
  permuted = labelled 0 premise ∷ labelled 1 (var 6) ∷ []
  exchange : producer 2 families (selects N extra (ren suc premise) N permuted 0) ≡ done true
  exchange = refl

  wrong-argument : producer 2 families (selects N facts (ren suc premise) exported facts 0) ≡ invalid
  wrong-argument = refl

  outside-fragment : producer 2 families (selects N facts (var 0) N facts 0) ≡ pending
  outside-fragment = refl

  module Positions where
    open import FunctionConversion using (U)

    -- Shape : U 0, P : Shape → U 0. Supply P first in the literal.
    schema = labelled 0 (U 0) ∷ labelled 1 (Pi (var 0) (U 0)) ∷ []
    table : Term → List Field
    table body = labelled 1 (Lam N (U 0) body) ∷ labelled 0 N ∷ []

    -- x : table.P s, and choose has domain D.
    arguments : Nat → Term → Term → Term → Term → Attempt Bool
    arguments fuel body s x D = andThen (project fuel families schema (table body) 1) λ p →
      let A = App (Projection.value p) s in
      typed fuel families A x and acceptsType fuel families A D

    alwaysN = ren suc N
    numeral : Nat → Term
    numeral zero = z
    numeral (suc n) = App (var 2) (numeral n)

    selected : arguments 1 alwaysN z (numeral 7) N ≡ done true
    selected = refl

    needs-beta : arguments 0 alwaysN z (numeral 7) N ≡ pending
    needs-beta = refl

    discarded-argument : arguments 1 alwaysN witness (numeral 7) N ≡ invalid
    discarded-argument = refl

    wrong-domain : arguments 1 alwaysN z (numeral 7) (P z) ≡ done false
    wrong-domain = refl

    -- P s = Same Unary Zero s. Refl at zero fails at the successor.
    at-zero : arguments 1 premise z witness (P z) ≡ done true
    at-zero = refl

    at-one : arguments 1 premise one witness (P one) ≡ invalid
    at-one = refl

module OpenPositions where
  open import FunctionConversion using (U)
  open import FunctionTyping using (nil)

  -- Assume the two projections of r, then T = Tree 0 r, M : T → U 0, rec : (t : T) → M t.
  table = param (param nil (U 0)) (Pi (var 0) (U 0))
  motives = param (param table (U 0)) (Pi (var 0) (U 0))
  calls = param motives (Pi (var 1) (App (var 1) (var 0)))

  -- Extend by s : Shape, x : P s, choose : P s → T.
  positions = param (param calls (var 4)) (App (var 4) (var 0))
  Γ = param positions (Pi (App (var 5) (var 1)) (var 5))
  -- From nearest to farthest the binders are choose, x, s, rec, M, T, P, Shape.
  domain = App (var 6) (var 2)

  selected : typed 0 Γ (var 5) (App (var 0) (var 1)) ≡ done true
  selected = refl

  position-as-shape : typed 0 Γ (U 0) (App (var 6) (var 1)) ≡ invalid
  position-as-shape = refl

  -- Add s′ and x′ : P s′. The domain of choose remains P s.
  other = param (param Γ (var 7)) (App (var 7) (var 0))
  original-shape : typed 0 other (var 7) (App (var 2) (var 3)) ≡ done true
  original-shape = refl

  other-shape : typed 0 other (var 7) (App (var 2) (var 0)) ≡ invalid
  other-shape = refl

  -- Under y : P s, index 0 denotes y and 2 denotes x.
  child : Nat → Term
  child i = App (var 1) (var i)
  atChild : Nat → Term
  atChild i = App (var 5) (child i)
  -- Check λ y → rec (choose j) against (y : P s) → M (choose i).
  check : Nat → Nat → Attempt Bool
  check i j = typed 0 Γ (Pi domain (atChild i))
                (Lam domain (atChild i) (App (var 4) (child j)))

  each-child : check 0 0 ≡ done true
  each-child = refl

  only-x : check 2 2 ≡ done true
  only-x = refl

  wrong-child : check 0 2 ≡ invalid
  wrong-child = refl
