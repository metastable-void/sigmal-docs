{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalFold where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; beta; stay) renaming (step to reduceStep)
import RawDefinitions true as D
open import RawTyping true using (env; param; _⊢_∶_; product; lambda; variable′; hereP; renameTyped; weakenP; substitute)
open import ArithmeticScope using (Compare; module J; placed; copy; scoped)
open import ArithmeticInstances using (Checked; initial; module Caller; module B)
import ArithmeticConversion as A
open import ArithmeticSubstitution using (Gives)
import ArithmeticTyping as Typing
import ArithmeticPreservation as Pr
import EuclidEvaluation as E
open import ArithmeticSteps using (Z)
open import ArithmeticRoots using (old; _⇒_; result)
open import PreludeExports using (earlier)
open import PreludeRationals using (Δ; envOK)
open import RationalClient using (Rat; module Installed; module Exclude)
open import RationalLiteral using (Signed; Canonical; nonnegative; valid-sound)
import RationalWitness as W
open import FunctionConversion using (Empty; Both; both)
import ArithmeticSeparation as Model
open import PreludeArithmetic using (module Later)

module Proof = Typing.In 29 Δ W.Standard.installed envOK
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

  checked : Δ J.⊢ base ∶ T → Checked Compare Δ call base T
  checked b = Use.specialize (args b) initial

  reduce : ∀ {X} → Δ J.⊢ call ∶ X → Δ J.⊢ base ∶ X
  reduce = Proof.zeroStep (Lam nat (U 0) (ren suc T)) base method

module Fold (p : Signed) (q : Nat) where
  base = Installed.value p q
  module OnZero = Zero Installed.Client.formed base
  open OnZero public using (call; reduce)

  checked : Canonical p q → Checked Compare Δ call base Rat
  checked c = OnZero.checked (Installed.checked p q c)

  required : ∀ {A} → Δ J.⊢ call ∶ A → Canonical p q
  required t = Installed.necessary p q (reduce t)

  -- The 29 declarations after Make move the Nat eliminator from index 9 to 38.
  module Wrong = Exclude {call}
    (Model.appliedTo (Model.appliedTo (Model.appliedTo (Model.appliedTo (Model.named 38)))))
    (λ t → Checked.input (checked (required t)))

half : Δ J.⊢ Fold.call (nonnegative 1) 2 ∶ Rat
half = Checked.input (Fold.checked (nonnegative 1) 2 (valid-sound _ _ refl))

halfReduced : Δ J.⊢ Installed.value (nonnegative 1) 2 ∶ Rat
halfReduced = Fold.reduce (nonnegative 1) 2 half

unreduced : ∀ {A} → Δ J.⊢ Fold.call (nonnegative 2) 4 ∶ A → Empty
unreduced t = W.unreduced (W.Standard.accepts (nonnegative 2) 4 (Fold.required (nonnegative 2) 4 t))

-- Convert the result type of the partial application before supplying Zero.
module C = A.Closure A.Equation (env Δ) (placed 29)

change : ∀ N T X → C.Compare (env Δ) T X →
  Compare (env Δ) (result N (Lam N (U 0) (ren suc T))) (N ⇒ X)
change N T X q = scoped 29 Δ W.Standard.installed refl
  (C.trans (C.ordinary (D.localPi (D.raw (D.equality refl)) body))
    (C.trans (C.reverse (apply T)) (C.trans (C.app (C.ordinary (D.raw (D.equality refl))) q) (apply X))))
  where
    body : D.In (D.assume (env Δ)) (App (ren suc (Lam N (U 0) (ren suc T))) (var 0)) (ren suc T)
    body = D.trans (D.raw (reduceStep (beta (stay _) (stay _)))) (D.raw (D.equality
      (cong (λ t → t [ var 0 ]) (renWeaken suc T) ∙ D.dropRaised (var 0) (ren suc T))))
    arrow = Lam (U 0) (U 0) (Pi (ren suc N) (var 1))
    apply : ∀ t → C.Compare (env Δ) (App arrow t) (N ⇒ t)
    apply t = C.ordinary (D.trans (D.raw (reduceStep (beta (stay _) (stay _))))
      (D.raw (D.equality (cong (λ d → d ⇒ t) (D.dropRaised t N)))))

-- Compare conversion before the last application with conversion afterwards.
module CastResult {T X z} (tr : W.Standard.TypeReplay X T) (x : A.Δ ⊢ z ∶ T) where
  right : ∀ {X Y : Set} → Both X Y → Y
  right (both _ y) = y
  a = right (W.Standard.types tr)
  b = W.left (W.Standard.types tr)
  open Later 29 Δ W.Standard.installed using (σ; m; module Up)
  module F = Zero (substitute m a) (sub σ z)
  base = copy (substitute m x)

  replay = Up.move refl (A.under tr)
  module Args = Proof.Fold.Arguments (Lam nat (U 0) (ren suc (sub σ T))) (sub σ z)
    (Keep.method (substitute m a)) (placed 29 Z) (Checked.input (F.checked base))

  early : Δ J.⊢ F.call ∶ sub σ X
  early = Proof.Calls.call (sub σ X) (J.convert Args.fold
    (copy (product natural (renameTyped weakenP (substitute m b))))
    (change nat (sub σ T) (sub σ X) replay)) (copy zeroOK)

  before : Δ J.⊢ sub σ z ∶ sub σ X
  before = F.reduce early

  converted : Δ J.⊢ F.call ∶ sub σ X
  converted = J.convert (Checked.input (F.checked base)) (copy (substitute m b))
    (scoped 29 Δ W.Standard.installed refl replay)

  after : Δ J.⊢ sub σ z ∶ sub σ X
  after = F.reduce converted

-- The returned Refl must still have the equality type required by Make.
module Witness (p : Signed) (q : Nat) (c : Canonical p q) =
  CastResult (W.Standard.evaluate p q) (W.Standard.accepts p q c)
