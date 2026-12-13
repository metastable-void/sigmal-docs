{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedTyping where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; both; stop)
open import RawTyping true using (module Judgments; env; lookupUnique; maxN)
open import CheckedCodes using (Encoded; module Encoding)
open import DeclarationCode using (plain; sort; empty)
open import NestedConversion using (Meets; join; universeLevels)
open import NestedApplications using (In; compose; reverse; call; discharge; module Lookup)

open Judgments In public
open Encoding In
open Lookup In

reflAt : ∀ {t} → Encoded t → Meets t t
reflAt (_ , c) = join stop c stop c stop

self : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → In (env Γ) t t
self g t = reflAt (expandedTerm g t)

sortSelf : ∀ {i} → Meets (U i) (U i)
sortSelf = reflAt (_ , plain sort empty)

-- Validity supplies codes for definitions and for types recovered
-- from variable lookup. No assumption about normalization is needed.
mutual
  unique : ∀ {Γ t A B} → Valid Γ → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → In (env Γ) A B
  unique g (convert p _ eq) q = compose (reverse eq) (unique g p q)
  unique g p (convert q _ eq) = compose (unique g p q) eq
  unique g (variable′ p) (variable′ q) rewrite lookupUnique q p =
    reflAt (expandCode g (lookupCode g p))
  unique g (universe′ _) (universe′ _) = sortSelf
  unique g (product a b) (product c d)
    with universeLevels (unique g a c) | universeLevels (unique (param✓ g a) b d)
  ... | refl | refl = sortSelf
  unique g (lambda a b _) (lambda _ _ _) = self g (product a b)
  unique {Γ} g (apply′ {A} {B} {a = x} f a) (apply′ {C} {D} h b)
    with call {env Γ} {A} {B} {C} {D} {x} {x} (unique g f h) (self g a)
  ... | both _ eq = eq
  unique {Γ} g (let′ {v = v} {B = B} a x t) (let′ {B = D} _ _ u) =
    discharge {env Γ} {v} {B} {D} (unique (local✓ g a x) t u)
  unique g (literal′ _ t _ _ _) (literal′ _ _ _ _ _) = self g t
  unique g (get′ {on} h r p) (get′ {on} d s q) = projection g h d r s (unique g r s) (self g r) p q
  unique g (table′ h) (table′ d) with uniqueLevel g h d
  ... | refl = sortSelf

  uniqueLevel : ∀ {e h Γ ks js R i j} → Valid Γ → Row e Γ ks R i → Row h Γ js R j → i ≡ j
  uniqueLevel g emptyRow emptyRow = refl
  uniqueLevel g (column _ a b) (column _ c d) =
    cong₂ maxN (universeLevels (unique g a c)) (uniqueLevel (param✓ g a) b d)

module Example where
  open import RawTyping true using (nil; param; hereP; skipP; head; next)
  open import RawConversion true using (miss; none; Empty)
  open import RawEquality true using (Judgment; yes; no; incomplete)
  open import NestedConversion using (module Compare)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped; wrong)
  open import NestedExamples using (method; extract)

  -- X and Y exchange positions, but map still goes from X to Y.
  R : ∀ {Γ} → Row on Γ (0 ∷ 1 ∷ 2 ∷ []) original 1
  R = column (miss (λ ()) (miss (λ ()) none)) (universe′ 0)
        (column (miss (λ ()) none) (universe′ 0)
          (column none (product (variable′ (skipP hereP)) (variable′ (skipP hereP))) emptyRow))

  S : ∀ {Γ} → Row on Γ (1 ∷ 0 ∷ 2 ∷ []) swapped 1
  S = column (miss (λ ()) (miss (λ ()) none)) (universe′ 0)
        (column (miss (λ ()) none) (universe′ 0)
          (column none (product (variable′ hereP) (variable′ (skipP (skipP hereP)))) emptyRow))

  reversed : ∀ {Γ} → Row on Γ (1 ∷ 0 ∷ 2 ∷ []) wrong 1
  reversed = column (miss (λ ()) (miss (λ ()) none)) (universe′ 0)
        (column (miss (λ ()) none) (universe′ 0)
          (column none (product (variable′ (skipP hereP)) (variable′ (skipP hereP))) emptyRow))

  -- A computation must return the requested evidence, including for a rejection.
  Answer : ∀ {E P} → Judgment E P → Set
  Answer {P = P} (yes _) = P
  Answer {P = P} (no _) = P → Empty
  Answer {E} (incomplete _) = E

  evidence : ∀ {E P} (j : Judgment E P) → Answer j
  evidence (yes h) = h
  evidence (no h) = h
  evidence (incomplete e) = e

  Γ = param nil swapped
  valid : Valid Γ
  valid = param✓ nil✓ (table′ S)

  matches : In (env Γ) swapped original
  matches = evidence (Compare.check valid (table′ S) (table′ R) 0)

  wrongArrow : In (env Γ) swapped wrong → Empty
  wrongArrow = evidence (Compare.check valid (table′ S) (table′ reversed) 0)

  arg : Γ ⊢ var 0 ∶ original
  arg = convert (variable′ hereP) (table′ R) matches

  extractor : Γ ⊢ extract original ∶ Pi original method
  extractor = lambda (table′ R)
    (product (get′ R (variable′ hereP) head) (get′ R (variable′ (skipP hereP)) (next head)))
    (get′ R (variable′ hereP) (next (next head)))

  direct : Γ ⊢ App (extract original) (var 0) ∶ (method [ var 0 ])
  direct = apply′ extractor arg

  -- The application contracts to the same projection at either declaration.
  viaR viaS : Γ ⊢ Get on 2 (var 0) ∶ (method [ var 0 ])
  viaR = get′ R arg (next (next head))
  viaS = get′ S (variable′ hereP) (next (next head))
