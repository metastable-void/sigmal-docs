{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticFunctions where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Assigns; param; substitute; lambda; product; universe′;
  variable′; hereP; skipP; renameTyped; weakenP)
open import FunctionConversion using (U; Both; both; _≈_; keep; _▸_; done; stay)
open import ScalarInstall using (_⇒_)
open import ResolvedKeyConversion using (up)
open import OctetKeys using (obtain)
open import ArithmeticPreservation using () renaming (natural to typeN)
open import ArithmeticSteps using (Γ; Z; S; module F; module Sign)
open import ArithmeticAssignments using (module Naturals; module Integers)
open import RationalCheck using (N)
import InterfaceSubstitution as I
import ScalarSteps as NatStep
import ArithmeticConversion as A
import ArithmeticSeparation as Sem
open import ArithmeticModel using (zeroRule; nextRule; posRule; negRule)
open import LocalDefinitions using (mapConversion)

-- Abstract the inputs in the original context, before the client binds any names.
method = up 2 N ⇒ var 1 ⇒ var 1
branches = param (param (param Γ (U 0)) (var 0)) method
domain = param branches (up 3 N)
payload = param Γ N

raise : Nat → List Term → List Term
raise k [] = []
raise k (t ∷ ts) = up k t ∷ raise k ts

baseArgs = var 8 ∷ up 3 Z ∷ var 0 ∷ var 1 ∷ var 2 ∷ raise 3 Naturals.inputs
stepArgs = var 9 ∷ var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ raise 4 Naturals.inputs
signArgs = var 2 ∷ var 0 ∷ up 1 S ∷ raise 1 Integers.inputs

baseOK : Assigns NatStep.Δ branches (I.images baseArgs)
baseOK = obtain (I.assignment 6 NatStep.Δ branches baseArgs) refl
stepOK : Assigns NatStep.Δ domain (I.images stepArgs)
stepOK = obtain (I.assignment 6 NatStep.Δ domain stepArgs) refl
signOK : Assigns Integers.Δ payload (I.images signArgs)
signOK = obtain (I.assignment 6 Integers.Δ payload signArgs) refl

over : Term → Term → Term
over B t = Lam (U 0) (Pi (var 0) (Pi method B)) (Lam (var 0) (Pi method B) (Lam method B t))

base next signed : Term → Term
base t = over (var 2) (sub (I.images baseArgs) t)
next t = over (Pi (up 3 N) (var 3)) (Lam (up 3 N) (var 3) (sub (I.images stepArgs) t))
signed t = Lam N (up 1 N) (sub (I.images signArgs) t)

-- Each right side is the body certified by F.atZero, F.atNext, Sign.same
-- or Sign.more. Both sides use the same substitution under the lambdas.
data Law : Term → Term → Set where
  fixed : ∀ {x y} → A.Equation x y → Law x y
  initial : Law (base (F.call F.z)) (base (var 3))
  advance : Law (next (F.call F.s)) (next F.body)
  positive : Law (signed (Sign.call Sign.pos)) (signed (App (ren suc Sign.keep) (var 1)))
  negative : Law (signed (Sign.call Sign.neg)) (signed (App (ren suc Sign.increase) (var 1)))

private
  twice = param (param Γ (U 0)) (var 0)
  methodOK : twice ⊢ method ∶ U 0
  methodOK = product (renameTyped weakenP (renameTyped weakenP typeN))
    (product (variable′ (skipP (skipP hereP))) (variable′ (skipP (skipP (skipP hereP)))))

  close : ∀ {t B} → branches ⊢ B ∶ U 0 → branches ⊢ t ∶ B →
          Γ ⊢ over B t ∶ Pi (U 0) (Pi (var 0) (Pi method B))
  close b t = lambda (universe′ 0) (product (variable′ hereP) (product methodOK b))
    (lambda (variable′ hereP) (product methodOK b) (lambda methodOK b t))

  baseTyped : ∀ {t} → NatStep.Δ ⊢ t ∶ var 4 → Γ ⊢ base t ∶ Pi (U 0) (Pi (var 0) (Pi method (var 2)))
  baseTyped t = close (variable′ (skipP (skipP hereP))) (substitute baseOK t)

  nextTyped : ∀ {t} → NatStep.Δ ⊢ t ∶ var 4 →
    Γ ⊢ next t ∶ Pi (U 0) (Pi (var 0) (Pi method (Pi (up 3 N) (var 3))))
  nextTyped t = close (product n b) (lambda n b (substitute stepOK t))
    where
      n : branches ⊢ up 3 N ∶ U 0
      n = renameTyped weakenP (renameTyped weakenP (renameTyped weakenP typeN))
      b : domain ⊢ var 3 ∶ U 0
      b = variable′ (skipP (skipP (skipP hereP)))

  signTyped : ∀ {t} → Integers.Δ ⊢ t ∶ var 6 → Γ ⊢ signed t ∶ N ⇒ N
  signTyped t = lambda typeN (renameTyped weakenP typeN) (substitute signOK t)

typed : ∀ {v w} → Law v w → Σ Term λ A → Both (Γ ⊢ v ∶ A) (Γ ⊢ w ∶ A)
typed (fixed e) = A.typed e
typed initial = _ , both (baseTyped NatStep.baseCall) (baseTyped NatStep.baseResult)
typed advance = _ , both (nextTyped NatStep.stepCall) (nextTyped NatStep.stepResult)
typed positive = _ , both (signTyped Integers.positive) (signTyped Integers.keep)
typed negative = _ , both (signTyped Integers.negative) (signTyped Integers.increase)

-- Only the four displayed pairs need congruence under their own binders.
private
  body : ∀ {A B x y} → x ≈ y → Lam A B x ≈ Lam A B y
  body {A} {B} = mapConversion (Lam A B) (λ p → keep (stay A ▸ stay B ▸ p ▸ done))

root : ∀ {x y} → Law x y → Sem.model x ≈ Sem.model y
root (fixed e) = Sem.root e
root initial = body (body (body (zeroRule _ _ _ _)))
root advance = body (body (body (body (nextRule _ _ _ _ _))))
root positive = body (posRule _ _ _ _ _)
root negative = body (negRule _ _ _ _ _)
