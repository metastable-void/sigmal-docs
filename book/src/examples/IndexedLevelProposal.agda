{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

-- An experiment for an unsettled proposal: a family whose result universe follows a number.
-- Agda refuses that number as an index (SortCannotDependOnItsIndex), so each form below
-- reaches the same types another way.
module IndexedLevelProposal where

open import Agda.Primitive using (Level; lzero; lsuc; Setω)
open import Agda.Builtin.Nat using (Nat; zero; suc)

level : Nat → Level
level zero = lzero
level (suc n) = lsuc (level n)

-- As a uniform parameter the number may fix the universe, and the stored type fits one level up.
data Stored (n : Nat) : Set (level (suc n)) where
  keep : Set (level n) → Stored n

-- A family whose constructors differ by the number is a match that computes a type.
data Base : Set where
  base : Nat → Base

Tower : (n : Nat) → Set (level n)
Tower zero = Base
Tower (suc n) = Stored n

unstep : ∀ n → Tower (suc n) → Set (level n)
unstep n (keep A) = A

-- A constructor that stores a type of every finite level puts its family above all of them.
data AnyType : Setω where
  pack : ∀ n → Set (level n) → AnyType

levelOf : AnyType → Nat
levelOf (pack n _) = n
