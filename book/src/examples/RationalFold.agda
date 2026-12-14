{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalFold where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (param; _⊢_∶_; product; lambda; variable′; hereP; renameTyped; weakenP; substitute)
open import ArithmeticScope using (Compare; module J; placed; copy)
open import ArithmeticInstances using (Checked; initial; module Caller; module B)
import ArithmeticConversion as A
import ArithmeticPreservation as Pr
import EuclidEvaluation as E
open import ArithmeticSteps using (Z)
open import ArithmeticRoots using (old)
open import PreludeExports using (earlier)
open import PreludeRationals using (Δ)
open import RationalClient using (Rat; module Installed)
open import RationalLiteral using (Signed; Canonical; nonnegative; valid-sound)
import RationalWitness as W
open import FunctionConversion using (Empty)

module Use = Caller A.Equation
module Here = Use.At 29 Δ W.Standard.installed
open Here using (nat; step)

natural : Δ ⊢ nat ∶ U 0
natural = substitute (earlier 29 Δ W.Standard.installed) (old Pr.natural)

zeroOK : Δ ⊢ placed 29 Z ∶ nat
zeroOK = substitute (earlier 29 Δ W.Standard.installed) (old (E.natural 0))

-- Ignore the predecessor and keep the recursive result.
module Keep {T} (a : Δ ⊢ T ∶ U 0) where
  B′ = ren suc T
  C = ren suc B′
  method = Lam nat (Pi B′ C) (Lam B′ C (var 0))
  typedStep : Δ ⊢ method ∶ step T
  typedStep = lambda natural (product b c) (lambda b c (variable′ hereP))
    where
      b : param Δ nat ⊢ B′ ∶ U 0
      b = renameTyped weakenP a
      c : param (param Δ nat) B′ ⊢ C ∶ U 0
      c = renameTyped weakenP b

open Keep Installed.Client.formed

module Fold (p : Signed) (q : Nat) where
  base = Installed.value p q
  σ = Here.args Rat base method (placed 29 Z)
  call = sub σ (App B.fold (placed 4 Z))

  checked : Canonical p q → Checked Compare Δ call base Rat
  checked c = Use.specialize (Here.fold (copy Installed.Client.formed)
    (Installed.checked p q c) (copy typedStep) (copy zeroOK)) initial

  operator : ∀ {f x A} → Δ J.⊢ App f x ∶ A → Σ Term λ T → Δ J.⊢ f ∶ T
  operator (J.apply′ f _) = _ , f
  operator (J.convert t _ _) = operator t

  required : ∀ {A} → Δ J.⊢ call ∶ A → Canonical p q
  required t = Installed.required p q (snd (operator (snd (operator t))))

half : Δ J.⊢ Fold.call (nonnegative 1) 2 ∶ Rat
half = Checked.input (Fold.checked (nonnegative 1) 2 (valid-sound _ _ refl))

unreduced : ∀ {A} → Δ J.⊢ Fold.call (nonnegative 2) 4 ∶ A → Empty
unreduced t = W.unreduced (W.Standard.accepts (nonnegative 2) 4 (Fold.required (nonnegative 2) 4 t))
