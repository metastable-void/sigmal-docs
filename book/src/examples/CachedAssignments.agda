{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CachedAssignments where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import RawTerms true
open import RawConversion true using (equal; U)
open import RawExchange true using (reduces)
open import RawDefinitions true using (expand)
open import RawTyping true using (Context; env; nil; param; local; Lookup; hereP; skipP; hereD; skipD)
open import CheckedCodes using (module Encoding)
open import NestedConversion using (toCodes)
open import NestedApplications using (In; reverse; compose)
open import NestedTyping using (Valid; nil✓; param✓; local✓; _⊢_∶_; convert; self)
open import NestedTransport using (Gives; substitute)
open import RecordAssignments using (start; supply; define)
open import EquivalentImages using (Pair; pair; Images; Alternative)
open Encoding In using (expandedTerm; expansion)

-- Proposed images refer to Δ. A cache hit still owes both checks.
data Checked (Δ : Context) : Context → Sub → Set where
  empty : Checked Δ nil var
  argument : ∀ {Γ τ A x} → Checked Δ Γ τ → Δ ⊢ x ∶ sub τ A →
             Checked Δ (param Γ A) (consSub x τ)
  cached : ∀ {Γ τ A v x} → Checked Δ Γ τ → Δ ⊢ x ∶ sub τ A →
           In (env Δ) (sub τ v) x → Checked Δ (local Γ A v) (consSub x τ)

record Match (Γ Δ : Context) (τ : Sub) : Set where
  field
    σ : Sub
    direct : Gives Γ Δ σ
    checked : ∀ {i A} → Lookup Γ i A → Δ ⊢ τ i ∶ sub τ A
    images : Images (env Δ) σ (env Δ) τ

  alternative : Valid Γ → Alternative Γ Δ τ
  alternative g = record
    { valid = g ; direct = Δ ; σ = σ ; canonical = direct ; typed = checked ; same = images }

  agree : Valid Γ → ∀ {t A} → Γ ⊢ t ∶ A → In (env Δ) (sub σ t) (sub τ t)
  agree g p = Alternative.across (alternative g) p

open Match

compare : ∀ {Δ t u A B} → Valid Δ → Δ ⊢ t ∶ A → Δ ⊢ u ∶ B → In (env Δ) t u →
          Pair (sub (expand (env Δ)) t) (sub (expand (env Δ)) u)
compare d p q h with expandedTerm d p | expandedTerm d q
... | _ , c | _ , e = pair _ _ c e (toCodes c e h)

-- Keep a second assignment that always uses the body. Each new
-- parameter is the same term in both, at convertible types.
match : ∀ {Γ Δ τ} → Valid Γ → Valid Δ → Checked Δ Γ τ → Match Γ Δ τ
σ (match nil✓ d empty) = var
direct (match nil✓ d empty) = start d
checked (match nil✓ d empty) ()
images (match nil✓ d empty) i = pair _ _ c c (reduces equal)
  where c = snd (expansion d) i
σ (match (param✓ g a) d (argument {x = x} w _)) = consSub x (σ (match g d w))
direct (match (param✓ g a) d (argument w p)) =
  supply d (direct m) (convert p (substitute (direct m) a) (reverse (agree m g a)))
  where m = match g d w
checked (match (param✓ {A = A} g a) d (argument {τ = τ} {x = x} w p)) hereP
  rewrite subRen (consSub x τ) suc τ (λ _ → refl) A = p
checked (match (param✓ g a) d (argument {τ = τ} {x = x} w p)) (skipP {B = B} q)
  rewrite subRen (consSub x τ) suc τ (λ _ → refl) B = checked (match g d w) q
images (match (param✓ g a) d (argument w p)) zero = compare d p p (self d p)
images (match (param✓ g a) d (argument w p)) (suc i) = images (match g d w) i
σ (match (local✓ {v = v} g a t) d (cached w p h)) = consSub (sub (σ m) v) (σ m)
  where m = match g d w
direct (match (local✓ g a t) d (cached w p h)) = define (direct (match g d w)) t
checked (match (local✓ {A = A} g a t) d (cached {τ = τ} {x = x} w p h)) hereD
  rewrite subRen (consSub x τ) suc τ (λ _ → refl) A = p
checked (match (local✓ g a t) d (cached {τ = τ} {x = x} w p h)) (skipD {B = B} q)
  rewrite subRen (consSub x τ) suc τ (λ _ → refl) B = checked (match g d w) q
images (match (local✓ g a t) d (cached w p h)) zero =
  compare d (substitute (direct m) t) p (compose (agree m g t) h)
  where m = match g d w
images (match (local✓ g a t) d (cached w p h)) (suc i) = images (match g d w) i

transport : ∀ {Γ Δ τ t T} → Valid Γ → Valid Δ → Checked Δ Γ τ →
            Γ ⊢ t ∶ T → Δ ⊢ sub τ t ∶ sub τ T
transport g d w = EquivalentImages.substitute (alternative (match g d w) g)
