{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordWitnesses where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (fst; snd)
open import RawTerms true
open import RawConversion true using (U; Empty; equal)
open import RawDefinitions true using (expand)
open import RawExchange true using (reduces)
open import RawTyping true using (env; param; hereP; skipP) renaming (nil to closed)
open import NestedApplications using (In)
open import NestedTyping
open import NestedTransport using (Gives; substitute)
open Gives
open import DeclarationCode using (index)
open import CheckedCodes using (module Encoding)
open Encoding In using (expandedTerm)
open import RawWitnesses true using (module Signature)
open Signature In
open import RecordConsistency using (every; fixType; consistency; noFix; rejects)
open import NestedBudget using (Halts)
open import NestedChecking using (module Run)
open import RecordReplay using (outcome; rejected)
open import ReplayBudget using (Eventually)

-- The client sees a parameter. Only the interpretation expands the
-- witness, using the definitions of the original context.
assignment : ∀ {Δ Γ ρ σ} → Witnesses Δ Γ ρ σ → Gives Γ Δ σ
typed (assignment (base _)) {A = A} p rewrite subId var (λ _ → refl) A = variable′ p
after (assignment (base _)) = var
codes (assignment (base _)) = var
proper (assignment (base _)) _ = index
atIndex (assignment {Δ} (base _)) i rewrite subId var (λ _ → refl) (expand (env Δ) i) = reduces equal
typed (assignment (add {σ = σ} {A} {t = t} w _ x)) hereP
  rewrite subRen (consSub t σ) suc σ (λ _ → refl) A = x
typed (assignment (add {σ = σ} {t = t} w _ _)) (skipP {B = B} p)
  rewrite subRen (consSub t σ) suc σ (λ _ → refl) B = typed (assignment w) p
after (assignment {Δ} (add {t = t} w _ _)) = consSub (sub (expand (env Δ)) t) (after (assignment w))
codes (assignment (add w _ x)) = consSub (fst (expandedTerm (baseValid w) x)) (codes (assignment w))
proper (assignment (add w _ x)) zero = snd (expandedTerm (baseValid w) x)
proper (assignment (add w _ x)) (suc i) = proper (assignment w) i
atIndex (assignment (add w _ x)) zero = reduces equal
atIndex (assignment w′@(add {Γ} w _ x)) (suc i)
  rewrite subRen (after (assignment w′)) suc (after (assignment w)) (λ _ → refl) (expand (env Γ) i) =
  atIndex (assignment w) i

originalClaim : ∀ {Δ Γ ρ σ t} (w : Witnesses Δ Γ ρ σ) (C : Term) →
                Γ ⊢ t ∶ ren ρ C → Δ ⊢ sub σ t ∶ C
originalClaim w C proof = restore w C (substitute (assignment w) proof)

noChoice : ∀ {Γ ρ σ i t} → Halts → Witnesses closed Γ ρ σ → Γ ⊢ t ∶ every i → Empty
noChoice {i = i} h w p = consistency h (originalClaim w (every i) p)

noOperator : ∀ {Γ ρ σ i t} → Halts → Witnesses closed Γ ρ σ → Γ ⊢ t ∶ fixType i → Empty
noOperator {i = i} h w p = noFix h (originalClaim w (fixType i) p)

rejectsOperator : ∀ {Γ ρ σ} → Halts → Witnesses closed Γ ρ σ → ∀ i t →
                  Eventually (λ k → outcome (Run.replay k Γ (fixType i) t) ≡ rejected)
rejectsOperator {Γ} h w i = rejects h {Γ} {fixType i} (noOperator h w)

module Test where
  open import NestedReplay using (replay)
  open import RecordReplay using (accepted)
  open RecordConsistency.Test using (R; empty)

  assumptions = param (param closed (U 0)) (var 0)

  joint : Witnesses closed assumptions (λ i → suc (suc i)) (consSub empty (single R))
  joint = add (add (base nil✓) (universe′ 0) (table′ emptyRow)) (variable′ hereP)
    (literal′ emptyRow (table′ emptyRow) (self nil✓ (table′ emptyRow)) (λ n → n) complete)

  interpreted : closed ⊢ empty ∶ R
  interpreted = substitute (assignment joint) (variable′ hereP)

  atDeclaredType : replay 0 assumptions (var 1) (var 0) ≡ accepted
  atDeclaredType = refl

  hiddenMeaning : replay 0 assumptions R (var 0) ≡ rejected
  hiddenMeaning = refl

  -- The checker accepts an explicit premise. It need not have a witness.
  asPremise : replay 0 (param closed (fixType 0)) (fixType 0) (var 0) ≡ accepted
  asPremise = refl