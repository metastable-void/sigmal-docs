{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CarrierTransfer where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DependentReductions using (Branded; wrap; unpack)

record Ops : Set₁ where
  constructor ops
  field
    T : Set
    make : Nat → T
    read : T → Nat
open Ops

-- A witness relating the small types lives at level one.
cast : ∀ {A B : Set} → A ≡ B → A → B
cast refl x = x

carry : (s t : Ops) → T s ≡ T t → T s → T t
carry s t e x = cast e x

rebuild : (s t : Ops) → T s → T t
rebuild s t x = make t (read s x)

ReadsMade : Ops → Set
ReadsMade t = ∀ n → read t (make t n) ≡ n

preserves-reading : ∀ s t → ReadsMade t → (x : T s) →
                    read t (rebuild s t x) ≡ read s x
preserves-reading s t law x = law (read s x)

record Row : Set where
  constructor row
  field left right : Nat
open Row

Pair = Branded 0 Row

leftOps rightOps : Ops
leftOps  = ops Pair (λ n → wrap (row n 0)) (λ p → left (unpack p))
rightOps = ops Pair (λ n → wrap (row 0 n)) (λ p → right (unpack p))

left-law : ReadsMade leftOps
left-law n = refl

right-law : ReadsMade rightOps
right-law n = refl

readLeft : (s : Ops) → T s ≡ Pair → T s → Nat
readLeft s e x = left (unpack (carry s leftOps e x))

example = make leftOps 7

carried : read rightOps (carry leftOps rightOps refl example) ≡ 0
carried = refl

rebuilt : read rightOps (rebuild leftOps rightOps example) ≡ 7
rebuilt = preserves-reading leftOps rightOps right-law example

projected : readLeft leftOps refl example ≡ 7
projected = refl
