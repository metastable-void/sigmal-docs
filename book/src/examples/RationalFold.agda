{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalFold where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; beta; stay) renaming (step to reduceStep)
import RawDefinitions true as D
open import RawTyping true using (apply′; convert; universe′; env; param; _⊢_∶_; product; lambda;
  variable′; hereP; renameTyped; weakenP; substitute)
open import ArithmeticScope using (Compare; module J; placed; copy; scoped; ordinary)
open import ArithmeticInstances as I using (Checked; initial; module Caller; module B)
import ArithmeticConversion as A
open import ArithmeticSubstitution using (Gives; known)
import ArithmeticTyping as Typing
import ArithmeticProducts as Products
import ArithmeticPreservation as Pr
import EuclidEvaluation as E
open import ArithmeticSteps using (Z; S)
open import ArithmeticRoots using (old; _⇒_; result)
open import PreludeExports using (earlier)
open import PreludeRationals using (Δ; envOK)
open import RationalClient using (Rat; module Installed; module Exclude)
open import RationalLiteral using (Signed; Canonical; nonnegative; valid-sound)
import RationalWitness as W
open import FunctionConversion using (Empty; Both; both)
import ArithmeticSeparation as Model
open import PreludeArithmetic using (module Later)

module Proof = Typing.In 29 Δ W.Standard.installed (known envOK)
module Use = Caller A.Equation
module Here = Use.At 29 Δ W.Standard.installed
open Here using (nat; step)

natural : Δ ⊢ nat ∶ U 0
natural = substitute (earlier 29 Δ W.Standard.installed) (old Pr.natural)

zeroOK : Δ ⊢ placed 29 Z ∶ nat
zeroOK = substitute (earlier 29 Δ W.Standard.installed) (old (E.natural 0))

-- A constant motive still has to check at the dependent branch types.
constantAt : ∀ T x → D.In (D.assume (env Δ)) (App (ren suc (Lam nat (U 0) (ren suc T))) x) (ren suc T)
constantAt T x = D.trans (D.raw (reduceStep (beta (stay _) (stay _)))) (D.raw (D.equality
  (cong (λ t → t [ x ]) (renWeaken suc T) ∙ D.dropRaised x (ren suc T))))

module Keep {T} (a : Δ ⊢ T ∶ U 0) where
  M = Lam nat (U 0) (ren suc T)
  m : Δ ⊢ M ∶ Pi nat (U 0)
  m = lambda natural (universe′ 0) (renameTyped weakenP a)

  next = App (placed 30 S) (var 0)
  B′ = App (ren suc M) (var 0)
  C = App (ren suc M) next
  method = Lam nat (Pi (ren suc T) (ren suc (ren suc T)))
    (Lam (ren suc T) (ren suc (ren suc T)) (var 0))

  -- The original constant branch needs no change to its annotations.
  kept : Δ ⊢ method ∶ Pi nat (Pi (ren suc T) (ren suc (ren suc T)))
  kept = lambda natural (product b c) (lambda b c (variable′ hereP))
    where
      b : param Δ nat ⊢ ren suc T ∶ U 0
      b = renameTyped weakenP a
      c : param (param Δ nat) (ren suc T) ⊢ ren suc (ren suc T) ∶ U 0
      c = renameTyped weakenP b

  typedStep : Δ ⊢ method ∶ step M
  typedStep = convert kept (product natural (product b c)) (D.reverse
    (D.localPi (D.raw (D.equality refl)) (D.localPi (constantAt T (var 0))
      (D.renameIn suc (λ p → D.unfold (D.pastVar p)) (constantAt T next)))))
    where
      b : param Δ nat ⊢ B′ ∶ U 0
      b = apply′ (renameTyped weakenP m) (variable′ hereP)
      successor = substitute (earlier 30 (param Δ nat) W.Standard.installed) (old Pr.successorOK)
      c : param (param Δ nat) B′ ⊢ ren suc C ∶ U 0
      c = renameTyped weakenP (apply′ (renameTyped weakenP m) (apply′ successor (variable′ hereP)))

  atZero : D.In (env Δ) (App M (placed 29 Z)) T
  atZero = D.trans (D.raw (reduceStep (beta (stay _) (stay _))))
    (D.raw (D.equality (D.dropRaised (placed 29 Z) T)))

module Zero {T} (a : Δ ⊢ T ∶ U 0) (base : Term) where
  open Keep a
  σ = Here.args M base method (placed 29 Z)
  call = sub σ (App B.fold (placed 4 Z))
  args : Δ J.⊢ base ∶ T → Gives B.Δ Δ σ
  args b = Here.fold (copy m) (J.convert b (copy (apply′ m zeroOK))
    (ordinary (D.reverse atZero))) (copy typedStep) (copy zeroOK)

  checked : Δ J.⊢ base ∶ T → Checked Compare Δ call base T
  checked b = I.checked (J.convert (Checked.input instance′) (copy a) (ordinary atZero))
    b (Checked.equation {Δ = Δ} instance′)
    where
      instance′ : Checked Compare Δ call base (App M (placed 29 Z))
      instance′ = Use.specialize (args b) initial

  reduce : ∀ {X} → Δ J.⊢ call ∶ X → Δ J.⊢ base ∶ X
  reduce = Proof.zeroStep M base method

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

change : ∀ T X → C.Compare (env Δ) T X →
  Compare (env Δ) (result nat (Lam nat (U 0) (ren suc T))) (nat ⇒ X)
change T X q = scoped 29 Δ W.Standard.installed refl
  (C.trans (C.ordinary (D.localPi (D.raw (D.equality refl)) (constantAt T (var 0))))
    (Products.At.fill 29 Δ W.Standard.installed (Pi (ren suc nat) (var 1)) q))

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
    (change (sub σ T) (sub σ X) replay)) (copy zeroOK)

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
