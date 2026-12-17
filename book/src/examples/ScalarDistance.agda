{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarDistance where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_; _<_)
open import SequenceLiterals using (validScalar)

-- The recursive equations in coverage.sigmal.
pred : Nat → Nat
pred zero = zero
pred (suc n) = n

distance : Nat → Nat → Nat
distance h zero = h
distance h (suc n) = pred (distance h n)

step : ∀ h n → pred (h - n) ≡ h - suc n
step zero zero = refl
step zero (suc n) = refl
step (suc h) zero = refl
step (suc h) (suc n) = step h n

subtract : ∀ h n → distance h n ≡ h - n
subtract h zero = refl
subtract h (suc n) rewrite subtract h n = step h n

positive : Nat → Bool
positive zero = false
positive (suc _) = true

below : ∀ h n → positive (h - n) ≡ (n < h)
below zero zero = refl
below zero (suc n) = refl
below (suc h) zero = refl
below (suc h) (suc n) = below h n

test : ∀ h n → positive (distance h n) ≡ (n < h)
test h n rewrite subtract h n = below h n

-- Both projections of an index equality use the larger endpoint h.
irreflexive : ∀ h → (h < h) ≡ false
irreflexive zero = refl
irreflexive (suc h) = irreflexive h

atLimit : ∀ h → positive (distance h h) ≡ false
atLimit h rewrite test h h = irreflexive h

beforeLimit : ∀ h n → (n < h) ≡ true → positive (distance h n) ≡ true
beforeLimit h n p rewrite test h n = p

choose : Bool → Bool → Bool → Bool
choose true _ _ = true
choose false true _ = false
choose false false upper = upper

-- The three absolute limits in sequence-types.sigmal.
accept : Nat → Bool
accept n = choose (positive (distance 0xD800 n))
                  (positive (distance 0xE000 n))
                  (positive (distance 0x110000 n))

ranges : ∀ n → choose (n < 0xD800) (n < 0xE000) (n < 0x110000) ≡ validScalar n
ranges n with n < 0xD800 | n < 0xE000
... | true | _ = refl
... | false | true = refl
... | false | false = refl

correct : ∀ n → accept n ≡ validScalar n
correct n rewrite test 0xD800 n | test 0xE000 n | test 0x110000 n = ranges n
