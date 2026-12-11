{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module UnitElimination where

open import DependentReductions using (_≡_; refl)
open import NaturalCoverage using (Unit; unit)

module Sections (P : Unit → Set) where
  extend : P unit → (u : Unit) → P u
  extend b unit = b

  atUnit : ((u : Unit) → P u) → P unit
  atUnit f = f unit

  at-extend : (b : P unit) → atUnit (extend b) ≡ b
  at-extend b = refl

  pointwise : (f : (u : Unit) → P u) (u : Unit) →
              extend (atUnit f) u ≡ f u
  pointwise f unit = refl

  at-constructor : (f : (u : Unit) → P u) → pointwise f unit ≡ refl
  at-constructor f = refl

data Only : Unit → Set where
  at-unit : Only unit

at-every-index : (u : Unit) → Only u
at-every-index = Sections.extend Only at-unit

at-the-index : at-every-index unit ≡ at-unit
at-the-index = refl
