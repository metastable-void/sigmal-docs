{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SourceLets where

open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionTyping using (Context; Valid; local✓; typeFormed; module Formed)
open import FunctionChecking using (module Rules)
open import FunctionNormalization using (module WithBudget)
import FamilyConstructors as Family
open import RecordFieldComparison using (Result; invalid; stopped; done; andThen; Normalizer)
                                renaming (module Using to Run)

-- The final expression is checked at the client's required type after elaboration.
data Body : Set where
  return′ : Term → Body
  inferred : Term → Body → Body
  written : Term → Term → Body → Body

assign : Sub → Body → Body
assign σ (return′ t) = return′ (sub σ t)
assign σ (inferred v b) = inferred (sub σ v) (assign (liftS inner σ) b)
assign σ (written A v b) = written (sub σ A) (sub σ v) (assign (liftS inner σ) b)

module Build {E} (service : Normalizer E) where
  open Run service using (inspect)
  open Rules using (infer; formationOf; checking; validateContext)

  extend : ∀ {Γ} → Valid Γ → Body → Result E Term
  extend g (return′ t) = done t
  extend g (inferred v b) = andThen (inspect (infer g v)) λ { (A , x) →
    andThen (extend (local✓ g (Formed.formation (typeFormed g x)) x) b) λ t → done (Let A v t) }
  extend g (written A v b) =
    andThen (inspect (formationOf g (infer g A))) λ a →
    andThen (inspect (checking g a (infer g v))) λ x →
    andThen (extend (local✓ g (Formed.formation a) x) b) λ t → done (Let A v t)

  body : Context → Body → Result E Term
  body Γ b = andThen (inspect (validateContext Γ)) λ g → extend g b

finish : ∀ {E} → Result E Term → Family.Result Term
finish (done t) = Family.ready t
finish invalid = Family.invalid
finish (stopped _) = Family.unfinished

module Using (fuel : Nat) where
  elaborate : Context → Body → Family.Result Term
  elaborate Γ b = finish (Build.body (WithBudget.service fuel) Γ b)
