{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticFunctions where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Assigns; param; substitute; lambda; Valid; param✓; typeFormed;
  module Formed; renameTyped; weakenP)
open import FunctionConversion using (Both; both; _≈_; keep; _▸_; done; stay)
open import ScalarInstall using (_⇒_)
open import ResolvedKeyConversion using (up) renaming (base to checkedContext)
open import FunctionNormalization using (module WithBudget)
open import OctetKeys using (obtain)
open import ArithmeticPreservation using () renaming (natural to typeN)
open import ArithmeticSteps using (Γ; Z; S; module F; module Sign)
open import ArithmeticAssignments using (module Naturals; module Integers)
open import RationalCheck using (N)
import InterfaceSubstitution as I
import DependentSteps as D
import ArithmeticConversion as A
import ArithmeticSeparation as Sem
open import ArithmeticModel using (zeroRule; nextRule; posRule; negRule)
open import LocalDefinitions using (mapConversion)

-- Abstract the inputs in the original context, before the client binds any names.
motive = D.familyType N
start = D.initial Z
method = D.method N S
branches = param (param (param Γ motive) start) method
domain = param branches (up 3 N)
payload = param Γ N

raise : Nat → List Term → List Term
raise k [] = []
raise k (t ∷ ts) = up k t ∷ raise k ts

baseArgs = var 8 ∷ up 3 Z ∷ var 0 ∷ var 1 ∷ var 2 ∷ raise 3 Naturals.inputs
stepArgs = var 9 ∷ var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ raise 4 Naturals.inputs
signArgs = var 2 ∷ var 0 ∷ up 1 S ∷ raise 1 Integers.inputs

private
  valid : Valid domain
  valid = checkedContext (WithBudget.replay 6 domain (up 4 N) (var 0)) refl

  prior : ∀ {Δ A} → Valid (param Δ A) → Valid Δ
  prior (param✓ g _) = g

  source = checkedContext (WithBudget.replay 8 D.Δ (D.result F.z) (var 3)) refl

baseOK : Assigns D.Δ branches (I.images baseArgs)
baseOK = obtain (I.Verify.check 6 (prior valid) source baseArgs) refl
stepOK : Assigns D.Δ domain (I.images stepArgs)
stepOK = obtain (I.Verify.check 6 valid source stepArgs) refl
signOK : Assigns Integers.Δ payload (I.images signArgs)
signOK = obtain (I.assignment 6 Integers.Δ payload signArgs) refl

over : Term → Term → Term
over B t = Lam motive (Pi start (Pi method B)) (Lam start (Pi method B) (Lam method B t))

atBase = App (var 2) (up 3 Z)
atSucc = App (var 3) (App (up 4 S) (var 0))

base next signed : Term → Term
base t = over atBase (sub (I.images baseArgs) t)
next t = over (Pi (up 3 N) atSucc) (Lam (up 3 N) atSucc (sub (I.images stepArgs) t))
signed t = Lam N (up 1 N) (sub (I.images signArgs) t)

-- Each right side is the body certified by D.atZero, D.atNext, Sign.same
-- or Sign.more. Both sides use the same substitution under the lambdas.
data Law : Term → Term → Set where
  fixed : ∀ {x y} → A.Equation x y → Law x y
  initial : Law (base (D.call F.z)) (base (var 3))
  advance : Law (next (D.call F.s)) (next D.body)
  positive : Law (signed (Sign.call Sign.pos)) (signed (App (ren suc Sign.keep) (var 1)))
  negative : Law (signed (Sign.call Sign.neg)) (signed (App (ren suc Sign.increase) (var 1)))

private
  bind : ∀ {Δ A B t} → Valid (param Δ A) → param Δ A ⊢ t ∶ B → Δ ⊢ Lam A B t ∶ Pi A B
  bind g@(param✓ _ a) t = lambda a (Formed.formation (typeFormed g t)) t

  close : ∀ {t B} → branches ⊢ t ∶ B → Γ ⊢ over B t ∶ Pi motive (Pi start (Pi method B))
  close t = bind (prior (prior g)) (bind (prior g) (bind g t))
    where g = prior valid

  baseTyped : ∀ {t} → D.Δ ⊢ t ∶ D.result F.z → Γ ⊢ base t ∶ Pi motive (Pi start (Pi method atBase))
  baseTyped t = close (substitute baseOK t)

  nextTyped : ∀ {t} → D.Δ ⊢ t ∶ D.result F.s →
    Γ ⊢ next t ∶ Pi motive (Pi start (Pi method (Pi (up 3 N) atSucc)))
  nextTyped t = close (bind valid (substitute stepOK t))

  signTyped : ∀ {t} → Integers.Δ ⊢ t ∶ var 6 → Γ ⊢ signed t ∶ N ⇒ N
  signTyped t = lambda typeN (renameTyped weakenP typeN) (substitute signOK t)

typed : ∀ {v w} → Law v w → Σ Term λ A → Both (Γ ⊢ v ∶ A) (Γ ⊢ w ∶ A)
typed (fixed e) = A.typed e
typed initial = _ , both (baseTyped D.baseCall) (baseTyped D.baseResult)
typed advance = _ , both (nextTyped D.stepCall) (nextTyped D.stepResult)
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
