{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WellFounded where

open import Agda.Builtin.Equality public using (_≡_; refl)

data Acc {A : Set} (R : A → A → Set) : A → Set where
  intro : (x : A) → ((y : A) → R y x → Acc R y) → Acc R x

wfRec : (A : Set) (R : A → A → Set) (P : A → Set) →
        ((x : A) → ((y : A) → R y x → P y) → P x) →
        (x : A) → Acc R x → P x
wfRec A R P step x (intro .x children) =
  step x (λ y edge → wfRec A R P step y (children y edge))

open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to N)

-- This library function applies the step before inspecting its witness.
-- Its recursive callback calls the standard recursor on the selected child.
module StepOrder (A : Set) (R : A → A → Set) where
  child : (x : A) → Acc R x → (y : A) → R y x → Acc R y
  child x (intro .x children) = children

  module WithStep (P : A → Set)
    (step : (x : A) → ((y : A) → R y x → P y) → P x) where
    standard = wfRec A R P step

    stepFirst : (x : A) → Acc R x → P x
    stepFirst x witness = step x (λ y e → standard y (child x witness y e))

    agree : (x : A) (witness : Acc R x) → standard x witness ≡ stepFirst x witness
    agree x (intro .x children) = refl

  module Seven = WithStep (λ _ → N) (λ _ _ → 7)

  early : (x : A) (c : Acc R x) → Seven.stepFirst x c ≡ 7
  early x c = refl

  on-witness : (x : A) (c : Acc R x) → Seven.standard x c ≡ 7
  on-witness = Seven.agree

data _≤_ : N → N → Set where
  z≤ : {n : N} → zero ≤ n
  s≤ : {m n : N} → m ≤ n → suc m ≤ suc n

_<_ : N → N → Set
m < n = suc m ≤ n

reflexive : (n : N) → n ≤ n
reflexive zero = z≤
reflexive (suc n) = s≤ (reflexive n)

transitive : {i j k : N} → i ≤ j → j ≤ k → i ≤ k
transitive z≤ _ = z≤
transitive (s≤ p) (s≤ q) = s≤ (transitive p q)

predecessors : {m n : N} → suc m ≤ suc n → m ≤ n
predecessors (s≤ p) = p

bounded : (n x : N) → x ≤ n → Acc _<_ x
bounded zero .zero z≤ = intro zero (λ y ())
bounded (suc n) x p = intro x (λ y q → bounded n y (predecessors (transitive q p)))

accessible : (x : N) → Acc _<_ x
accessible x = bounded x x (reflexive x)

data Option (A : Set) : Set where
  none : Option A
  some : A → Option A

less? : (m n : N) → Option (m < n)
less? _ zero = none
less? zero (suc n) = some (s≤ z≤)
less? (suc m) (suc n) with less? m n
... | none = none
... | some p = some (s≤ p)

record Remainder (b : N) : Set where
  constructor result
  field
    value   : N
    smaller : value < b

open Remainder

remainder : (a k : N) → Remainder (suc k)
remainder zero k = result zero (s≤ z≤)
remainder (suc a) k with remainder a k
... | prev with less? (suc (value prev)) (suc k)
...   | none = result zero (s≤ z≤)
...   | some p = result (suc (value prev)) p

divide : (a b : N) → Option (Remainder b)
divide a zero = none
divide a (suc k) = some (remainder a k)

module DivisionEquation where
  open import Agda.Builtin.Sigma using (Σ; _,_)

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  tight : ∀ {m n} → m ≤ n → less? m n ≡ none → m ≡ n
  tight {zero} {zero} z≤ _ = refl
  tight {zero} {suc n} z≤ ()
  tight {suc m} {suc n} (s≤ bound) noLess with less? m n in comparison
  ... | none = cong suc (tight bound comparison)
  ... | some p = impossible noLess
    where
      impossible : ∀ {A B : Set} {x : A} → some x ≡ none → B
      impossible ()

  _+_ : N → N → N
  x + zero = x
  x + suc y = suc (x + y)

  multiple : N → N → N
  multiple b zero = zero
  multiple b (suc q) = multiple b q + b

  wrap : ∀ q b r a → suc r ≡ b → multiple b q + r ≡ a →
         multiple b (suc q) ≡ suc a
  wrap q .(suc r) r a refl p = cong suc p

  quotient : (a k : N) → Σ N (λ q → multiple (suc k) q + value (remainder a k) ≡ a)
  quotient zero k = zero , refl
  quotient (suc a) k with remainder a k | quotient a k
  ... | prev | q , equation with less? (suc (value prev)) (suc k) in comparison
  ...   | none = suc q , wrap q (suc k) (value prev) a (tight (smaller prev) comparison) equation
  ...   | some _ = q , cong suc equation

gcdStep : (b : N) → ((y : N) → y < b → N → N) → N → N
gcdStep b down a with divide a b
... | none = a
... | some r = down (value r) (smaller r) b

gcd : N → N → N
gcd a b = wfRec N _<_ (λ _ → N → N) gcdStep b (accessible b) a

example : gcd 21 15 ≡ 3
example = refl

zeroDivisor : gcd 21 0 ≡ 21
zeroDivisor = refl

-- Agreement is chosen by the caller. In particular, function results can
-- agree on every argument without requiring equality of the functions.
module WitnessAgreement {A : Set} (R : A → A → Set) (P : A → Set)
  (step : (x : A) → ((y : A) → R y x → P y) → P x)
  (Agree : (x : A) → P x → P x → Set)
  (stepAgrees : (x : A) (f g : (y : A) → R y x → P y) →
                ((y : A) (e : R y x) → Agree y (f y e) (g y e)) →
                Agree x (step x f) (step x g)) where

  sameResult : (x : A) (c d : Acc R x) →
               Agree x (wfRec A R P step x c) (wfRec A R P step x d)
  sameResult x (intro .x first) (intro .x second) =
    stepAgrees x _ _ (λ y e → sameResult y (first y e) (second y e))

Pointwise : N → (N → N) → (N → N) → Set
Pointwise _ f g = (a : N) → f a ≡ g a

gcdStepAgrees : (b : N) (f g : (y : N) → y < b → N → N) →
                ((y : N) (e : y < b) → Pointwise y (f y e) (g y e)) →
                Pointwise b (gcdStep b f) (gcdStep b g)
gcdStepAgrees b f g agree a with divide a b
... | none = refl
... | some r = agree (value r) (smaller r) b

gcdWitnesses : (a b : N) (c d : Acc _<_ b) →
               wfRec N _<_ (λ _ → N → N) gcdStep b c a ≡
               wfRec N _<_ (λ _ → N → N) gcdStep b d a
gcdWitnesses a b c d =
  WitnessAgreement.sameResult _<_ (λ _ → N → N) gcdStep Pointwise gcdStepAgrees b c d a
