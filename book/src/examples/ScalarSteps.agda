{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarSteps where

open import FunctionTerms
open import FunctionTyping using (param; _⊢_∶_; Assigns; assignParam; variable′; hereP)
open import FunctionConversion using (U)
open import FunctionNormalization using (module WithBudget)
open import FamilyConstructors using (ready; _>>=_)
open import ResolvedKeyConversion using (up)
open import OctetKeys using (term)
open import ScalarInstall using (Γ; N; _⇒_; lastType; packed; cast; raiseArrow; src)
import ScalarBranch as B
import KeyedElimination as E
import InterfaceSubstitution as I
module F = B.Fold
module C = B.Calculation

-- The open step context includes T, the base, the method and the predecessor.
client = B.R.prepare >>= F.C.instantiate >>= λ c → ready (F.C.Instance.context c)
Δ = param (E.extend ScalarInstall.minimal F.locals) (up 1 (lastType src))

built : client ≡ ready Δ
built = refl

baseCall : Δ ⊢ F.call F.z ∶ var 4
baseCall = term (WithBudget.replay 8 Δ (var 4) (F.call F.z)) refl
stepCall : Δ ⊢ F.call F.s ∶ var 4
stepCall = term (WithBudget.replay 8 Δ (var 4) (F.call F.s)) refl
baseResult : Δ ⊢ var 3 ∶ var 4
baseResult = term (WithBudget.replay 8 Δ (var 4) (var 3)) refl
stepResult : Δ ⊢ F.body ∶ var 4
stepResult = term (WithBudget.replay 8 Δ (var 4) F.body) refl

-- Restrict the assignment to the verified family and eliminator slots.
images : Term → Term → Term → Term → Sub
images T b h p = I.images (var 0 ∷ p ∷ h ∷ b ∷ T ∷ ScalarInstall.inputs)

install : ∀ {T b h p} → Γ ⊢ T ∶ U 0 → Γ ⊢ b ∶ T → Γ ⊢ h ∶ N ⇒ T ⇒ T → Γ ⊢ p ∶ N →
          Assigns Δ Γ (images T b h p)
install {T} a t f x =
  let l = assignParam {A = U 0} packed a
      m = assignParam {A = var 0} l t
      n = assignParam {A = Pi (up 2 B.A) (Pi (var 2) (var 3))} m (cast (cong (Pi N) (raiseArrow T T)) f)
      o = assignParam {A = up 3 B.A} n x
  in assignParam {A = lastType Δ} o (variable′ hereP)

methodType = B.N ⇒ B.F ⇒ B.F
method : src ⊢ B.step (var 1) ∶ methodType
method = term (WithBudget.replay 8 src methodType (B.step (var 1))) refl

