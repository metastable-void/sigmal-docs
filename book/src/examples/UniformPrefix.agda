{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module UniformPrefix where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionChecking using (Judgment; yes; no; incomplete; module Requests)
open import FunctionNormalization using (Work; complete; exhausted; absurd; Budget; module ParameterPrefix;
                                         outcome; accepted; rejected; module WithBudget)
import FunctionTyping as T
open import FunctionTyping using (param✓; nil✓; universe′; Formed; atLevel; variable′; hereP; skipP)
open import ReplayBudget using (limited)
open import WellFounded using (_≤_; z≤; s≤)

-- Each column is one header position, with one comparison per family
-- occurrence. Same is a fixed claim about the two resolved arguments.
-- It can ask whether a common type and conversion evidence exist;
-- stating that claim need not supply a homogeneous comparison yet.
module Prefix {Q : Set} (Same : Q → Set) where
  data All : List Q → Set where
    none : All []
    each : ∀ {q qs} → Same q → All qs → All (q ∷ qs)

  data Difference : List Q → Set where
    here : ∀ {q qs} → (Same q → Empty) → Difference (q ∷ qs)
    later : ∀ {q qs} → Difference qs → Difference (q ∷ qs)

  contradicts : ∀ {c} → Difference c → All c → Empty
  contradicts (here fails) (each p _) = fails p
  contradicts (later witness) (each _ ps) = contradicts witness ps

  data Split : List (List Q) → Nat → Set where
    end : Split [] zero
    index : ∀ {c cs} → Difference c → Split (c ∷ cs) zero
    param : ∀ {c cs n} → All c → Split cs n → Split (c ∷ cs) (suc n)

  unique-length : ∀ {cs n m} → Split cs n → Split cs m → n ≡ m
  unique-length end end = refl
  unique-length (index _) (index _) = refl
  unique-length (index fails) (param yesHere _) = absurd (contradicts fails yesHere)
  unique-length (param yesHere _) (index fails) = absurd (contradicts fails yesHere)
  unique-length (param _ left) (param _ right) = cong suc (unique-length left right)

  -- The header binders stay in order. Each old comparison is still
  -- required, although new constructors may contribute additional ones.
  data AddsOccurrences : List (List Q) → List (List Q) → Set where
    empty-header : AddsOccurrences [] []
    position : ∀ {c d cs ds} → (All d → All c) → AddsOccurrences cs ds →
               AddsOccurrences (c ∷ cs) (d ∷ ds)

  cannot-lengthen : ∀ {cs ds n m} → AddsOccurrences cs ds → Split cs n → Split ds m → m ≤ n
  cannot-lengthen empty-header end end = z≤
  cannot-lengthen (position _ _) _ (index _) = z≤
  cannot-lengthen (position keeps _) (index fails) (param p _) = absurd (contradicts fails (keeps p))
  cannot-lengthen (position _ rest) (param _ a) (param _ b) = s≤ (cannot-lengthen rest a b)

  module Using {E : Set} where
    -- A later comparison service can use conversion evidence from the
    -- prefix to put both operands at the same dependent argument type.
    data Rows : List Q → Set where
      empty : Rows []
      row : ∀ {q qs} → Judgment E (Same q) → Rows qs → Rows (q ∷ qs)

    data Checks : List (List Q) → Set where
      finished : Checks []
      column : ∀ {c cs} → Rows c → (All c → Checks cs) → Checks (c ∷ cs)

    data Compared (c : List Q) : Set where
      agrees : All c → Compared c
      differs : Difference c → Compared c
      pending : E → Compared c

    compare : ∀ {qs} → Rows qs → Compared qs
    compare empty = agrees none
    compare (row (incomplete e) _) = pending e
    compare (row (no refute) _) = differs (here refute)
    compare (row (yes p) rest) with compare rest
    ... | pending e = pending e
    ... | differs witness = differs (later witness)
    ... | agrees ps = agrees (each p ps)

    infer : ∀ {cs} → Checks cs → Work E (Σ Nat (Split cs))
    infer finished = complete (0 , end)
    infer (column rows next) with compare rows
    ... | pending e = exhausted e
    ... | differs witness = complete (0 , index witness)
    ... | agrees ps with infer (next ps)
    ...   | exhausted e = exhausted e
    ...   | complete (n , tail) = complete (suc n , param ps tail)

lengthOf : ∀ {E} {P : Nat → Set} → Work E (Σ Nat P) → Maybe Nat
lengthOf (complete (n , _)) = just n
lengthOf (exhausted _) = nothing

module Examples where
  open Requests
  open Prefix Claim
  open Using {Budget}
  open ParameterPrefix using (header; argumentType)
  oneType = param✓ nil✓ (universe′ 0)
  twoTypes = param✓ oneType (universe′ 0)
  Γ₂ = T.param ParameterPrefix.Γ (U 0)
  first : Formed Γ₂ (var 1)
  first = atLevel 0 (variable′ (skipP hereP))
  second : Formed Γ₂ (var 0)
  second = atLevel 0 (variable′ hereP)

  -- One occurrence applies the transparent identity to its type argument.
  beta = compareTypes oneType argumentType header
  plain = compareTypes oneType header header
  different = compareTypes twoTypes first second

  rows : (k : Nat) (qs : List Question) → Rows qs
  rows k [] = empty
  rows k (q ∷ qs) = row (query (limited k) q) (rows k qs)

  test : Nat → List (List Question) → Maybe Nat
  test k cs = lengthOf (infer (checks cs))
    where
      checks : (columns : List (List Question)) → Checks columns
      checks [] = finished
      checks (c ∷ tail) = column (rows k c) (λ _ → checks tail)

  -- Only the first column passes all its comparisons. Column three
  -- would pass as well if it were checked on its own.
  sample = (plain ∷ beta ∷ []) ∷ (plain ∷ different ∷ []) ∷ (plain ∷ []) ∷ []
  needs-conversion : test 0 sample ≡ nothing
  needs-conversion = refl
  exactly-one : test 1 sample ≡ just 1
  exactly-one = refl

  -- A disagreement settles the split without reaching a later beta redex.
  stop-here : test 0 ((different ∷ []) ∷ (beta ∷ []) ∷ []) ≡ just 0
  stop-here = refl

  empty-family : test 0 ([] ∷ [] ∷ []) ≡ just 2
  empty-family = refl

-- Model the types of the source arguments after name resolution.
-- N, z, S, Fin, First, and Pin are ordinary opaque dependencies here.
module Dependent where
  naturals = T.param T.nil (U 0)
  withZero = T.param naturals (var 0)
  withSucc = T.param withZero (Pi (var 1) (var 2))
  withFin = T.param withSucc (Pi (var 2) (U 0))
  withFirst = T.param withFin (Pi (var 3) (App (var 1) (App (var 2) (var 0))))
  familyType = Pi (var 4) (Pi (App (var 2) (App (var 3) (var 0))) (U 0))
  Γ = T.param withFirst familyType
  -- Nearest names: Pin, First, Fin, S, z, N.
  pinZero = App (var 0) (var 4)
  atZero = App (var 1) (var 4)
  atOne = App (var 1) (App (var 3) (var 4))

  good-result : outcome (WithBudget.replay 0 Γ (U 0) (App pinZero atZero)) ≡ accepted
  good-result = refl

  missing-index : outcome (WithBudget.replay 0 Γ (U 0) pinZero) ≡ rejected
  missing-index = refl

  wrong-bound : outcome (WithBudget.replay 0 Γ (U 0) (App pinZero atOne)) ≡ rejected
  wrong-bound = refl

  header = T.param Γ (var 5)
  -- First zero has type Fin (S zero). It does not check at Fin (S n)
  -- for the fresh header n, even though the complete result above checks.
  headerBound = App (var 3) (App (var 4) (var 0))
  wrong-expectation : outcome (WithBudget.replay 0 header headerBound (ren suc atZero)) ≡ rejected
  wrong-expectation = refl
