{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CycleCleanup where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import FunctionConversion using (Empty)

-- The cleanup scope holds one parent reference. These are the other owners.
data Back : Set where
  strong cleared : Back

others : Back → Nat → Nat
others strong n = suc n
others cleared n = n

data Plan : Set where
  returnOnly closeParent : Plan
  clearThen : Plan → Plan
  onResult : Plan → Plan → Plan

-- Extra owners and outstanding loans stay fixed during this short cleanup.
data Checks (extra loans : Nat) : Back → Plan → Set where
  lastOwner : ∀ {b} → others b extra ≡ zero → loans ≡ zero → Checks extra loans b closeParent
  clear : ∀ {b p} → Checks extra loans cleared p → Checks extra loans b (clearThen p)
  branches : ∀ {b p q} → Checks extra loans b p → Checks extra loans b q →
             Checks extra loans b (onResult p q)

data Event : Set where
  unlink close : Event

-- Select an outcome at each branch, including paths in unchecked plans.
data Path : Plan → Set where
  atReturn : Path returnOnly
  atClose : Path closeParent
  afterUnlink : ∀ {p} → Path p → Path (clearThen p)
  success : ∀ {p q} → Path p → Path (onResult p q)
  failure : ∀ {p q} → Path q → Path (onResult p q)

events : ∀ {p} → Path p → List Event
events atReturn = []
events atClose = close ∷ []
events (afterUnlink path) = unlink ∷ events path
events (success path) = events path
events (failure path) = events path

-- Every such trace ends with one close. Starting strong also requires an unlink.
data Closes : Back → List Event → Set where
  finish : Closes cleared (close ∷ [])
  afterCut : ∀ {b es} → Closes cleared es → Closes b (unlink ∷ es)

sound : ∀ {n k b p} → Checks n k b p → (path : Path p) → Closes b (events path)
sound (lastOwner {strong} () _) atClose
sound (lastOwner {cleared} _ _) atClose = finish
sound (clear c) (afterUnlink path) = afterCut (sound c path)
sound (branches good _) (success path) = sound good path
sound (branches _ bad) (failure path) = sound bad path

normalExit : Checks zero zero strong (clearThen closeParent)
normalExit = clear (lastOwner refl refl)

skipsError : Checks zero zero strong (onResult (clearThen closeParent) returnOnly) → Empty
skipsError (branches _ ())

stillOwned : ∀ {n k b p} → Checks (suc n) k b p → Empty
stillOwned (lastOwner {strong} () _)
stillOwned (lastOwner {cleared} () _)
stillOwned (clear c) = stillOwned c
stillOwned (branches good _) = stillOwned good

stillBorrowed : ∀ {n k b p} → Checks n (suc k) b p → Empty
stillBorrowed (lastOwner _ ())
stillBorrowed (clear c) = stillBorrowed c
stillBorrowed (branches good _) = stillBorrowed good
