{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality --erasure #-}

-- An experiment for an unsettled proposal: a binder marked erased may be used in types
-- and in other erased positions only, and the checker enforces it.
module ErasureProposal where

open import Agda.Builtin.Nat using (Nat; zero; suc)

data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

-- The length index is erased. Code can still be typed by it.
data Vec (A : Set) : @0 Nat → Set where
  nil : Vec A zero
  cons : ∀ {@0 n} → A → Vec A n → Vec A (suc n)

head : ∀ {A} {@0 n} → Vec A (suc n) → A
head (cons x _) = x

-- A run-time length comes from the cells, since the index is gone.
length : ∀ {A} {@0 n} → Vec A n → Nat
length nil = zero
length (cons _ xs) = suc (length xs)

-- A membership witness decides the returned position, so it stays at run time.
-- The member and the list only type the witness and can be erased.
data Member {A : Set} (@0 x : A) : @0 List A → Set where
  here : ∀ {@0 xs} → Member x (x ∷ xs)
  there : ∀ {@0 y xs} → Member x xs → Member x (y ∷ xs)

position : ∀ {A} {@0 x : A} {@0 xs} → Member x xs → Nat
position here = zero
position (there m) = suc (position m)
