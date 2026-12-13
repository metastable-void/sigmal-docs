{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}
module CallbackEntries where

open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Work at the fixed library brands, with the two metadata records as parameters.
data Role : Set where callbacks functions : Role

module Typed (Callback Supplied : Set) where
  data Entries : Role → Set where
    noCallbacks : Entries callbacks
    noFunctions : Entries functions
    calls : Callback → Entries functions → Entries callbacks → Entries callbacks
    offers : Supplied → Entries callbacks → Entries functions → Entries functions

  -- The tail stays at the same role. The nested entries switch roles.
  count : ∀ {r} → Entries r → Nat
  count noCallbacks = 0
  count noFunctions = 0
  count (calls _ fs cs) = suc (count fs + count cs)
  count (offers _ cs fs) = suc (count cs + count fs)

  firstLevel : Entries callbacks → Nat
  firstLevel noCallbacks = 0
  firstLevel (calls _ _ cs) = suc (firstLevel cs)

  branch : Callback → Supplied → Entries callbacks
  branch c f = calls c (offers f noCallbacks noFunctions) noCallbacks

  example : ∀ c f → count (branch c f) ≡ 2
  example c f = refl

  direct : ∀ c f → firstLevel (branch c f) ≡ 1
  direct c f = refl
