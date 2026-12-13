{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordAssignments where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (fst; snd)
open import RawTerms true
open import RawConversion true using (equal)
open import RawDefinitions true using (expand)
open import RawExchange true using (reduces)
open import RawTyping true using (nil; env; param; local; hereP; skipP; hereD; skipD)
open import NestedApplications using (In)
open import NestedTyping
open import NestedTransport using (Gives; commute; substitute)
open Gives
open import DeclarationCode using (index)
open import CheckedCodes using (module Encoding)
open Encoding In using (expansion; expandedTerm)

start : ∀ {Δ} → Valid Δ → Gives nil Δ var
typed (start _) ()
after (start {Δ} _) = expand (env Δ)
codes (start d) = fst (expansion d)
proper (start d) = snd (expansion d)
atIndex (start d) i = reduces equal

supply : ∀ {Γ Δ σ A x} → Valid Δ → Gives Γ Δ σ → Δ ⊢ x ∶ sub σ A →
         Gives (param Γ A) Δ (consSub x σ)
typed (supply {σ = σ} {A} {x} d m p) hereP
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) A = p
typed (supply {σ = σ} {x = x} d m p) (skipP {B = B} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) B = typed m q
after (supply {Δ = Δ} {x = x} d m p) = consSub (sub (expand (env Δ)) x) (after m)
codes (supply d m p) = consSub (fst (expandedTerm d p)) (codes m)
proper (supply d m p) zero = snd (expandedTerm d p)
proper (supply d m p) (suc i) = proper m i
atIndex (supply d m p) zero = reduces equal
atIndex (supply {Γ} {Δ} {x = x} d m p) (suc i)
  rewrite subRen (consSub (sub (expand (env Δ)) x) (after m)) suc (after m)
    (λ _ → refl) (expand (env Γ) i) = atIndex m i

-- Expansion removes the newest definition. Its unused slot in the
-- expanded substitution can therefore contain a variable.
define : ∀ {Γ Δ σ A v} → Gives Γ Δ σ → Γ ⊢ v ∶ A →
         Gives (local Γ A v) Δ (consSub (sub σ v) σ)
typed (define {σ = σ} {A} {v} m p) hereD
  rewrite subRen (consSub (sub σ v) σ) suc σ (λ _ → refl) A = substitute m p
typed (define {σ = σ} {v = v} m p) (skipD {B = B} q)
  rewrite subRen (consSub (sub σ v) σ) suc σ (λ _ → refl) B = typed m q
after (define m p) = consSub (var 0) (after m)
codes (define m p) = consSub (var 0) (codes m)
proper (define m p) zero = index
proper (define m p) (suc i) = proper m i
atIndex (define {Γ} {v = v} m p) zero
  rewrite subRen (consSub (var 0) (after m)) suc (after m)
    (λ _ → refl) (sub (expand (env Γ)) v) = commute m v
atIndex (define {Γ} m p) (suc i)
  rewrite subRen (consSub (var 0) (after m)) suc (after m)
    (λ _ → refl) (expand (env Γ) i) = atIndex m i
