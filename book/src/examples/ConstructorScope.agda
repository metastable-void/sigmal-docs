{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorScope where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionChecking using (Decide; yes; no)
open import FunctionTyping using (nil; param)
open import FunctionNormalization using (absurd; outcome; accepted; rejected; module WithBudget)

-- Inserting a binding at depth k leaves k nearer binders untouched.
skip : Nat → Ren
skip zero = suc
skip (suc k) = liftR inner (skip k)

Index : Nat → Nat → Set
Index k i = Σ Nat (λ j → skip k j ≡ i)

suc-injective : ∀ {i j} → suc i ≡ suc j → i ≡ j
suc-injective refl = refl

removeIndex : ∀ k i → Decide (Index k i)
removeIndex zero zero = no (λ { (_ , ()) })
removeIndex zero (suc i) = yes (i , refl)
removeIndex (suc k) zero = yes (0 , refl)
removeIndex (suc k) (suc i) with removeIndex k i
... | yes (j , eq) = yes (suc j , cong suc eq)
... | no missing = no λ { (zero , ()); (suc j , eq) → missing (j , suc-injective eq) }

Preimage : Nat → Term → Set
Preimage k t = Σ Term (λ u → ren (skip k) u ≡ t)

Arguments : ∀ {ds} → Nat → Fields ds → Set
Arguments {ds} k fs = Σ (Fields ds) (λ us → renFields (skip k) us ≡ fs)

under : Scope → Nat → Nat
under outer k = k
under inner k = suc k

under-skip : ∀ d k t → ren (liftR d (skip k)) t ≡ ren (skip (under d k)) t
under-skip outer k t = refl
under-skip inner k t = refl

varIndex : ∀ {k i} → Preimage k (var i) → Index k i
varIndex (var j , refl) = j , refl

nodeFields : ∀ {k f fs} → Preimage k (node f fs) → Arguments k fs
nodeFields (node _ us , refl) = us , refl

firstField : ∀ {d ds k t ts} → Arguments {d ∷ ds} k (t ▹ ts) → Preimage (under d k) t
firstField {d} {k = k} ((u ▹ us) , refl) = u , sym (under-skip d k u)

laterFields : ∀ {d ds k t ts} → Arguments {d ∷ ds} k (t ▹ ts) → Arguments k ts
laterFields ((_ ▹ us) , refl) = us , refl

-- A successful result supplies the term in the smaller scope and
-- proves it reconstructs the input. A failure refutes every preimage.
mutual
  remove : ∀ k t → Decide (Preimage k t)
  remove k (var i) with removeIndex k i
  ... | yes (j , eq) = yes (var j , cong var eq)
  ... | no missing = no (λ possible → missing (varIndex {k = k} possible))
  remove k (node f ts) with removeFields k ts
  ... | yes (us , eq) = yes (node f us , cong (node f) eq)
  ... | no missing = no (λ possible → missing (nodeFields {k = k} possible))

  removeFields : ∀ {ds} k (ts : Fields ds) → Decide (Arguments k ts)
  removeFields k end = yes (end , refl)
  removeFields k (_▹_ {d} t ts) with remove (under d k) t
  ... | no missing = no (λ possible → missing (firstField {k = k} possible))
  ... | yes (u , eq) with removeFields k ts
  ...   | no missing = no (λ possible → missing (laterFields {k = k} possible))
  ...   | yes (us , rest) = yes (u ▹ us , cong₂ _▹_ (under-skip d k u ∙ eq) rest)

smaller : ∀ k t → Maybe Term
smaller k t with remove k t
... | yes (u , _) = just u
... | no _ = nothing

-- A closed filler keeps the inverse from introducing a reference to self.
-- The scope check rejects the missing slot before any inverse is used.
undo : Nat → Sub
undo zero = single (U 0)
undo (suc k) = liftS inner (undo k)

undo-index : ∀ k j → undo k (skip k j) ≡ var j
undo-index zero j = refl
undo-index (suc k) zero = refl
undo-index (suc k) (suc j) = cong (ren suc) (undo-index k j)

undo-term : ∀ k t → sub (undo k) (ren (skip k) t) ≡ t
undo-term k t = subRen (undo k) (skip k) var (undo-index k) t ∙ subId var (λ _ → refl) t

skip-injective : ∀ k {t u} → ren (skip k) t ≡ ren (skip k) u → t ≡ u
skip-injective k {t} {u} e = sym (undo-term k t) ∙ (cong (sub (undo k)) e ∙ undo-term k u)

round-trip : ∀ k t → smaller k (ren (skip k) t) ≡ just t
round-trip k t with remove k (ren (skip k) t)
... | no missing = absurd (missing (t , refl))
... | yes (u , eq) = cong just (skip-injective k eq)

module Cases where
  -- N : U 0, zero : N, an outer n : N, D : N -> U 0.
  values = param (param (param nil (U 0)) (var 0)) (var 1)
  Γ = param values (Pi (var 2) (U 0))
  -- Bind the header n. Nearest entries: n, D, outer n, zero, N.
  header = param Γ (var 3)
  atN = App (var 1) (var 0)
  atZero = App (var 1) (var 3)

  both-in-scope : outcome (WithBudget.replay 0 header (U 0) (Pi atZero (ren suc atN))) ≡ accepted
  both-in-scope = refl

  -- Mark has one stored natural. Its implicit result still refers to header n.
  shorthand = Pi (var 4) (ren suc atN)
  captured = Pi (var 4) (App (var 2) (var 0))
  -- Under the constructor binding, supply the outer natural, distinct from header n.
  call = App (var 0) (var 3)

  stored-field : outcome (WithBudget.replay 0 (param header shorthand) (ren suc atN) call) ≡ accepted
  stored-field = refl

  captured-result : outcome (WithBudget.replay 0 (param header captured) (ren suc atN) call) ≡ rejected
  captured-result = refl

  -- A value at the child index zero cannot pass at the header index n.
  child = param header atZero
  different-indices : outcome (WithBudget.replay 0 child (ren suc atN) (var 0)) ≡ rejected
  different-indices = refl

  -- Removing the header does not retarget n to the outer n.
  lost-result : smaller 0 atN ≡ nothing
  lost-result = refl

  zero-survives : smaller 0 atZero ≡ just (App (var 0) (var 2))
  zero-survives = refl

  -- Under local k and the recursive child, k is at 1 and header n at 2.
  stepAt : Nat → Term
  stepAt i = Pi (var 4) (Pi (App (var 2) (var 4)) (App (var 3) (var i)))
  repaired = Pi (var 3) (Pi (App (var 1) (var 3)) (App (var 2) (var 1)))

  field-survives : smaller 0 (stepAt 1) ≡ just repaired
  field-survives = refl

  header-still-unavailable : smaller 0 (stepAt 2) ≡ nothing
  header-still-unavailable = refl

  repaired-forms : outcome (WithBudget.replay 0 Γ (U 0) repaired) ≡ accepted
  repaired-forms = refl

-- Nearest binders in the source result level: length index, uniform u, successor.
module UniformLevelScope where
  levelOfU = App (var 2) (var 1)
  levelOfIndex = App (var 2) (var 0)

  parameter-survives : smaller 0 levelOfU ≡ just (App (var 1) (var 0))
  parameter-survives = refl

  index-escapes : smaller 0 levelOfIndex ≡ nothing
  index-escapes = refl

  -- Beta contraction substitutes the index for a variable the body discards.
  discarded-index : smaller 0 ((ren suc levelOfU) [ var 0 ]) ≡ just (App (var 1) (var 0))
  discarded-index = refl

module Indexed where
  data D : Nat → Set where
    base : D 0
    step : (k : Nat) → D 0 → D k

  example : D 3
  example = step 3 base

  eliminate : (P : (n : Nat) → D n → Set) → P 0 base →
              (∀ k (z : D 0) → P 0 z → P k (step k z)) → ∀ n (v : D n) → P n v
  eliminate P b s .0 base = b
  eliminate P b s .k (step k z) = s k z (eliminate P b s 0 z)

-- Qualification starts with a checked receiver and a resolved constructor.
-- Only arguments from the receiver's uniform prefix can be carried over.
module Qualification where
  qualify : Nat → Term → List Term → Maybe Term
  qualify _ ctor [] = just ctor
  qualify zero _ (_ ∷ _) = nothing
  qualify (suc remaining) ctor (a ∷ args) = qualify remaining (App ctor a) args

  -- A paired family head D : (A : U 0) → A → U 0. The two source
  -- signatures for Mark both become (A : U 0) → (x : A) → D A x.
  kind = Pi (U 0) (Pi (var 0) (U 0))
  markType = Pi (U 0) (Pi (var 0) (App (App (var 2) (var 1)) (var 0)))
  withMark = param (param nil kind) markType
  -- Extend with a type A and an element x. Nearest entries: x, A, Mark, D.
  Γ = param (param withMark (U 0)) (var 0)
  ctor = var 2
  A = var 1
  x = var 0
  bothArgs = A ∷ x ∷ []
  result = App (App (var 3) A) x

  first-argument : ∀ remaining → qualify (suc remaining) ctor (A ∷ []) ≡ just (App ctor A)
  first-argument remaining = refl

  two-parameters : qualify 2 ctor bothArgs ≡ just (App (App ctor A) x)
  two-parameters = refl

  one-parameter-one-index : qualify 1 ctor bothArgs ≡ nothing
  one-parameter-one-index = refl

  ordinary-call : outcome (WithBudget.replay 0 Γ result (App (App ctor A) x)) ≡ accepted
  ordinary-call = refl

  wrong-field-type : outcome (WithBudget.replay 0 Γ result (App (App ctor A) A)) ≡ rejected
  wrong-field-type = refl

  -- For the constant motive returning A, the indexed branch receives a
  -- field v : A. The parameter-only branch takes no arguments.
  branch = Lam A (ren suc A) (var 0)
  indexed-branch : outcome (WithBudget.replay 0 Γ (Pi A (ren suc A)) branch) ≡ accepted
  indexed-branch = refl

  fixed-branch : outcome (WithBudget.replay 0 Γ A branch) ≡ rejected
  fixed-branch = refl

module FieldLevels where
  open import Agda.Builtin.Nat using (_<_)
  open import Agda.Builtin.Bool using (true; false)
  open import FunctionTyping using (Valid; nil✓; param✓; universe′; atLevel)
  open import FunctionChecking using (incomplete; module Requests; module Rules)
  open import FunctionNormalization using (Outcome; unfinished)
  open import ReplayBudget using (limited)

  -- The starting context already contains the checked uniform parameters.
  -- Each checked field binds its value in the types of the remaining fields.
  checkFields : ∀ {Γ} → Nat → Nat → Valid Γ → List Term → Outcome
  checkFields _ _ _ [] = accepted
  checkFields fuel level g (t ∷ ts) with Requests.run (limited fuel) (Rules.formationOf g (Rules.infer g t))
  ... | incomplete _ = unfinished
  ... | no _ = rejected
  ... | yes (atLevel j p) with level < j
  ...   | true = rejected
  ...   | false = checkFields fuel level (param✓ g p) ts

  type-parameter : checkFields 0 0 (param✓ nil✓ (universe′ 0)) [] ≡ accepted
  type-parameter = refl

  type-field-too-large : checkFields 0 0 nil✓ (U 0 ∷ []) ≡ rejected
  type-field-too-large = refl

  type-field-at-one : checkFields 0 1 nil✓ (U 0 ∷ []) ≡ accepted
  type-field-at-one = refl

  type-and-item : checkFields 0 1 nil✓ (U 0 ∷ var 0 ∷ []) ≡ accepted
  type-and-item = refl
