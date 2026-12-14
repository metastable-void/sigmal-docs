{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalFold where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (param; _⊢_∶_; product; lambda; variable′; hereP; renameTyped; weakenP; substitute)
open import ArithmeticScope using (Compare; module J; placed; copy; scoped)
open import ArithmeticInstances using (Checked; initial; module Caller; module B)
import ArithmeticConversion as A
open import ArithmeticSubstitution using (Gives)
import ArithmeticSpines as S
import ArithmeticPreservation as Pr
import EuclidEvaluation as E
open import ArithmeticSteps using (Z)
open import ArithmeticRoots using (old)
open import PreludeExports using (earlier)
open import PreludeRationals using (Δ; envOK)
open import RationalClient using (Rat; module Installed; module Exclude)
open import RationalLiteral using (Signed; Canonical; nonnegative; valid-sound)
import RationalWitness as W
open import FunctionConversion using (Empty; Both; both)
import ArithmeticSeparation as Model
open import PreludeArithmetic using (module Later)

module Proof = S.Using A.Equation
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

module Zero {T} (a : Δ ⊢ T ∶ U 0) (base : Term) where
  open Keep a
  σ = Here.args T base method (placed 29 Z)
  call = sub σ (App B.fold (placed 4 Z))
  args : Δ J.⊢ base ∶ T → Gives B.Δ Δ σ
  args b = Here.fold (copy a) b (copy typedStep) (copy zeroOK)

  certified : Δ J.⊢ base ∶ T → Proof.Result Δ call T
  certified b = Proof.done (Proof.specialize (args b) (S.foldHead (placed 4 Z)) (Checked.input initial))

  reduce : ∀ {X} → Δ J.⊢ base ∶ T → Proof.Result Δ call X → Δ J.⊢ base ∶ X
  reduce b = Proof.At.Cases.initial 29 Δ W.Standard.installed envOK
    (copy a) b (copy typedStep) (copy zeroOK)

module Fold (p : Signed) (q : Nat) where
  base = Installed.value p q
  module OnZero = Zero Installed.Client.formed base
  open OnZero public using (call)

  checked : Canonical p q → Checked Compare Δ call base Rat
  checked c = Use.specialize (OnZero.args (Installed.checked p q c)) initial

  operator : ∀ {f x A} → Δ J.⊢ App f x ∶ A → Σ Term λ T → Δ J.⊢ f ∶ T
  operator (J.apply′ f _) = _ , f
  operator (J.convert t _ _) = operator t

  required : ∀ {A} → Δ J.⊢ call ∶ A → Canonical p q
  required t = Installed.required p q (snd (operator (snd (operator t))))

  -- The 29 declarations after Make move the Nat eliminator from index 9 to 38.
  module Wrong = Exclude {call}
    (Model.appliedTo (Model.appliedTo (Model.appliedTo (Model.appliedTo (Model.named 38)))))
    (λ t → Checked.input (checked (required t)))

  reduce : ∀ {T} → Proof.Result Δ call T → Δ J.⊢ base ∶ T
  reduce t = OnZero.reduce (Installed.checked p q (required (Proof.input t))) t

half : Δ J.⊢ Fold.call (nonnegative 1) 2 ∶ Rat
half = Checked.input (Fold.checked (nonnegative 1) 2 (valid-sound _ _ refl))

halfReduced : Δ J.⊢ Installed.value (nonnegative 1) 2 ∶ Rat
halfReduced = Fold.reduce (nonnegative 1) 2
  (Fold.OnZero.certified (nonnegative 1) 2 (Installed.checked (nonnegative 1) 2 (valid-sound _ _ refl)))

unreduced : ∀ {A} → Δ J.⊢ Fold.call (nonnegative 2) 4 ∶ A → Empty
unreduced t = W.unreduced (W.Standard.accepts (nonnegative 2) 4 (Fold.required (nonnegative 2) 4 t))

-- Convert the whole call after specialization, before contracting the fold.
module CastResult {T X z} (tr : W.Standard.TypeReplay X T) (x : A.Δ ⊢ z ∶ T) where
  right : ∀ {X Y : Set} → Both X Y → Y
  right (both _ y) = y
  a = right (W.Standard.types tr)
  b = W.left (W.Standard.types tr)
  open Later 29 Δ W.Standard.installed using (σ; m; module Up)
  module F = Zero (substitute m a) (sub σ z)
  base = copy (substitute m x)

  converted : Proof.Result Δ F.call (sub σ X)
  converted = Proof.convert (F.certified base) (copy (substitute m b))
    (scoped 29 Δ W.Standard.installed refl (Up.move refl (A.under tr)))

  after : Δ J.⊢ sub σ z ∶ sub σ X
  after = F.reduce base converted

-- The returned Refl must still have the equality type required by Make.
module Witness (p : Signed) (q : Nat) (c : Canonical p q) =
  CastResult (W.Standard.evaluate p q) (W.Standard.accepts p q c)
