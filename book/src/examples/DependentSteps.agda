{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DependentSteps where

open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Sigma using (fst)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (param; _⊢_∶_)
open import FunctionNormalization using (module WithBudget; outcome; rejected)
open import FamilyConstructors using (ready; _>>=_)
open import ResolvedKeyConversion using (up)
open import OctetKeys using (term)
open import ScalarBranch using (A; module R; module Fold)
open import ScalarInstall using (minimal; lastType)
import ScalarSteps
open import KeyedElimination using (extend)
open import NullaryProfile using (source; family)
open import NumericKeys using (module K; cs; module Steps)

-- The same family, keys and branches as Fold, with an arbitrary motive.
familyType : Term → Term
familyType N = Pi N (U 0)

initial : Term → Term
initial Z = App (var 0) (up 1 Z)

method : Term → Term → Term
method N S = Pi (up 2 N) (Pi (App (var 2) (var 0)) (App (var 3) (App (up 4 S) (var 1))))

locals = familyType A ∷ initial (App (var 1) (var 3)) ∷ method A (App (var 0) (var 3)) ∷ up 3 A ∷ []
module C = R.Client locals Fold.ps
module Test = Steps.Run 6 source (family 1) 1 cs 0 locals Fold.ps (var 3) []

Δ = param (extend minimal locals) (lastType ScalarSteps.Δ)
built : (R.prepare >>= C.instantiate >>= λ c → ready (C.Instance.context c)) ≡ ready Δ
built = refl

call : Term → Term
call v = C.Call.term (var 3) [] v (K.arguments (fst Fold.order))
body = App (App (var 2) (var 1)) (call (var 0))

atZero : Test.run Fold.z Fold.arms ≡ ready (just (var 3))
atZero = refl
atNext : Test.run Fold.s Fold.arms ≡ ready (just body)
atNext = refl
neutral : Test.run (var 0) Fold.arms ≡ ready nothing
neutral = refl

result : Term → Term
result v = App (var 4) (ren suc v)

baseCall : Δ ⊢ call Fold.z ∶ result Fold.z
baseCall = term (WithBudget.replay 8 Δ (result Fold.z) (call Fold.z)) refl
baseResult : Δ ⊢ var 3 ∶ result Fold.z
baseResult = term (WithBudget.replay 8 Δ (result Fold.z) (var 3)) refl
stepCall : Δ ⊢ call Fold.s ∶ result Fold.s
stepCall = term (WithBudget.replay 8 Δ (result Fold.s) (call Fold.s)) refl
stepResult : Δ ⊢ body ∶ result Fold.s
stepResult = term (WithBudget.replay 8 Δ (result Fold.s) body) refl

-- The recursive answer is at M n. The step must produce M (S n).
wrongIndex : outcome (WithBudget.replay 8 Δ (result Fold.s) (call (var 0))) ≡ rejected
wrongIndex = refl
