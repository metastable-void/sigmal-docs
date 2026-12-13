{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawWitnesses (records : Bool) where

open import RawTerms records
open import RawConversion records using (U)
open import RawDefinitions records using (Env)
open import RawTyping records using (Context; param; module Judgments)

module Signature (C : Env → Term → Term → Set) where
  open Judgments C

  -- Add an opaque assumption and give its checked meaning in the base context.
  data Witnesses (Δ : Context) : Context → Ren → Sub → Set where
    base : Valid Δ → Witnesses Δ Δ (λ i → i) var
    add : ∀ {Γ ρ σ A i t} → Witnesses Δ Γ ρ σ →
          Γ ⊢ A ∶ U i → Δ ⊢ t ∶ sub σ A →
          Witnesses Δ (param Γ A) (λ j → suc (ρ j)) (consSub t σ)

  -- Every variable of the original context retains its meaning.
  originalVariable : ∀ {Δ Γ ρ σ} → Witnesses Δ Γ ρ σ → ∀ i → σ (ρ i) ≡ var i
  originalVariable (base _) i = refl
  originalVariable (add w _ _) i = originalVariable w i

  baseValid : ∀ {Δ Γ ρ σ} → Witnesses Δ Γ ρ σ → Valid Δ
  baseValid (base g) = g
  baseValid (add w _ _) = baseValid w

  restore : ∀ {Δ Γ ρ σ t} → Witnesses Δ Γ ρ σ → (C : Term) →
            Δ ⊢ t ∶ sub σ (ren ρ C) → Δ ⊢ t ∶ C
  restore {ρ = ρ} {σ} w C p rewrite subRen σ ρ var (originalVariable w) C | subId var (λ _ → refl) C = p