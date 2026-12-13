{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SourceLets where

open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionTyping using (Context; Valid; local✓; typeFormed; module Formed)
open import FunctionChecking using (Judgment; yes; no; incomplete; module Check)
open import FunctionNormalization using (module WithBudget; module WithNormalForms)
open import FamilyConstructors using (Result; ready; invalid; unfinished; _>>=_)

-- The final expression is checked at the client's required type after elaboration.
data Body : Set where
  return′ : Term → Body
  inferred : Term → Body → Body
  written : Term → Term → Body → Body

assign : Sub → Body → Body
assign σ (return′ t) = return′ (sub σ t)
assign σ (inferred v b) = inferred (sub σ v) (assign (liftS inner σ) b)
assign σ (written A v b) = written (sub σ A) (sub σ v) (assign (liftS inner σ) b)

private
  verdict : ∀ {E A} → Judgment E A → Result A
  verdict (yes p) = ready p
  verdict (no _) = invalid
  verdict (incomplete _) = unfinished

module Using (fuel : Nat) where
  module C = Check (WithNormalForms.conversion (WithBudget.service fuel))

  extend : ∀ {Γ} → Valid Γ → Body → Result Term
  extend g (return′ t) = ready t
  extend g (inferred v b) = verdict (C.infer g v) >>= λ { (A , x) →
    extend (local✓ g (Formed.formation (typeFormed g x)) x) b >>= λ t → ready (Let A v t) }
  extend g (written A v b) =
    verdict (C.formationOf g (C.infer g A)) >>= λ a →
    verdict (C.checking g a (C.infer g v)) >>= λ x →
    extend (local✓ g (Formed.formation a) x) b >>= λ t → ready (Let A v t)

  elaborate : Context → Body → Result Term
  elaborate Γ b = verdict (C.validateContext Γ) >>= λ g → extend g b
