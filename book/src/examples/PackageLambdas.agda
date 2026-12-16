{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PackageLambdas where

open import Agda.Builtin.Sigma using (_,_)
import FunctionTerms as T
open T using (Nat; zero; suc; List; Term)
import FunctionConversion as C
open import FunctionTyping using (Context; Valid; nil; param; local; env; _⊢_∶_; param✓;
                                   lambda; typeFormed; module Formed; unique)
open import LocalDefinitions using (In; localLam; raw)
open import FunctionChecking using (module Rules)
open import FunctionNormalization using (Outcome; outcome; module WithBudget)
open import RecordFieldComparison using (module Using)
open import SourceLets using (finish)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import ClosedIdentityReplay using (module UnitReplay)
open UnitReplay using (Declaration; contextAfter)

-- A body type obtained under the written domain is already in the right scope.
complete : ∀ {Γ A B t i} → Valid Γ → Γ ⊢ A ∶ C.U i → param Γ A ⊢ t ∶ B →
           Γ ⊢ T.Lam A B t ∶ T.Pi A B
complete g a t = lambda a (Formed.formation (typeFormed (param✓ g a) t)) t

-- Compare two checked completions of the same domain and body.
agree : ∀ {Γ A B D t} → param Γ A ⊢ t ∶ B → param Γ A ⊢ t ∶ D →
        In (env Γ) (T.Lam A B t) (T.Lam A D t)
agree b d = localLam (raw C.equal) (unique b d) (raw C.equal)

-- The reader supplies one expression per form. Only Lam needs a typing
-- judgment here. Replay checks the entire result, including unused arguments.
Expr : Set
Expr = Nat → Context → Result Term

module Forms where
  -- Declaration slots count from the oldest binding. Convert once, at the use.
  depth : Context → Nat
  depth nil = 0
  depth (param Γ _) = suc (depth Γ)
  depth (local Γ _ _) = suc (depth Γ)

  slot : Nat → Nat → Result Term
  slot _ zero = invalid
  slot zero (suc n) = ready (T.var n)
  slot (suc i) (suc n) = slot i n

  global var U : Nat → Expr
  global i _ Γ = slot i (depth Γ)
  var i _ _ = ready (T.var i)
  U i _ _ = ready (C.U i)

  Pi Lam App : Expr → Expr → Expr
  Pi A B k Γ = A k Γ >>= λ a → B k (param Γ a) >>= λ b → ready (T.Pi a b)
  App f v k Γ = f k Γ >>= λ t → v k Γ >>= λ u → ready (T.App t u)
  Lam A body k Γ = A k Γ >>= λ a →
    let Δ = param Γ a
        run = Using.inspect (WithBudget.service k)
    in finish (run (Rules.validateContext Δ)) >>= λ g →
    body k Δ >>= λ t →
    finish (run (Rules.infer g t)) >>= λ where
      (B , _) → ready (T.Lam a B t)

  Let : Expr → Expr → Expr → Expr
  Let A v body k Γ = A k Γ >>= λ a → v k Γ >>= λ u →
    body k (local Γ a u) >>= λ t → ready (T.Let a u t)

record Input : Set where
  pattern
  constructor package
  field
    families : List Declaration
    body : Expr

elaborate : Nat → Input → Result UnitReplay.Reading
elaborate k (package ds body) = contextAfter k nil ds >>= λ Γ →
  body k Γ >>= λ t → ready (UnitReplay.reading ds t)

check : Nat → Input → Term → Result Outcome
check k (package ds body) expected = contextAfter k nil ds >>= λ Γ →
  body k Γ >>= λ t → ready (outcome (WithBudget.replay k Γ expected t))
