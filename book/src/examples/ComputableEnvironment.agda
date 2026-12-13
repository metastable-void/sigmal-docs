{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComputableEnvironment where

open import Agda.Primitive using (Setω)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; equal)
open import RawExchange true using (Converts; reduces; follows; backwards)
open import RawDefinitions true using (expand; substAll; atVariables; dropRaised)
open import RawTyping true using (Context; nil; param; local; env; Lookup; hereP; skipP; hereD; skipD)
open import DeclarationCode using (Code; Related; index; extend; unique; module Rename; module Substitute)
open import CheckedCodes using (module Encoding)
open import NestedApplications using (In)
open import NestedConversion using (toCodes)
open import NestedTyping using (_⊢_∶_; Valid; nil✓; param✓; local✓)
open import ComputableFunctions using (Has)
open Encoding In using (lookupCode)

-- A substitution respects both the type of each variable and the
-- defining equation of each transparent local.
record Model (Γ : Context) (σ : Sub) : Setω where
  field
    valid : Valid Γ
    typed : ∀ {i A a} → Lookup Γ i A → Code A a → Has (σ i) (sub σ a)
    after : Sub
    proper : Related (expand (env Γ)) after
    equation : ∀ i → Converts (sub σ (after i)) (σ i)

open Model public

origin : Model nil var
valid origin = nil✓
typed origin ()
after origin = var
proper origin i = index
equation origin i = reduces equal

commute : ∀ {Γ σ} (m : Model Γ σ) t → Converts (sub σ (sub (after m) t)) (sub σ t)
commute {σ = σ} m t
  rewrite subSub σ (after m) (λ i → sub σ (after m i)) (λ _ → refl) t =
    atVariables _ σ (equation m) t

compare : ∀ {Γ σ A B a b} → Model Γ σ → Code A a → Code B b → In (env Γ) A B →
          Converts (sub σ a) (sub σ b)
compare {σ = σ} {a = a} {b} m c d eq = follows (backwards (commute m a))
  (follows (substAll σ (toCodes (Substitute.term (proper m) c) (Substitute.term (proper m) d) eq))
           (commute m b))

drop : ∀ x σ t → sub (consSub x σ) (ren suc t) ≡ sub σ t
drop x σ = subRen (consSub x σ) suc σ (λ _ → refl)

openSub : ∀ σ x t → sub (consSub x σ) t ≡ (sub (liftS inner σ) t [ x ])
openSub σ x t = sym (subSub (single x) (liftS inner σ) (consSub x σ)
  (λ { zero → refl ; (suc i) → dropRaised x (σ i) }) t)

weaken : ∀ {A a b σ t} x → Code A a → Has t (sub σ a) → Code (ren suc A) b →
         Has t (sub (consSub x σ) b)
weaken {a = a} {σ = σ} x c h d rewrite unique d (Rename.term {suc} refl c) | drop x σ a = h

older : ∀ {Γ σ i B b} x → Model Γ σ → Lookup Γ i B → Code (ren suc B) b →
        Has (σ i) (sub (consSub x σ) b)
older {σ = σ} x m p d with lookupCode (valid m) p
... | _ , c = weaken {σ = σ} x c (typed m p c) d

assume : ∀ {Γ σ A i a x} → Model Γ σ → Γ ⊢ A ∶ U i → Code A a → Has x (sub σ a) →
         Model (param Γ A) (consSub x σ)
valid (assume m a c h) = param✓ (valid m) a
typed (assume {σ = σ} m a c h) hereP = weaken {σ = σ} _ c h
typed (assume m a c h) (skipP p) = older _ m p
after (assume m a c h) = liftS inner (after m)
proper (assume m a c h) = extend inner (proper m)
equation (assume m a c h) zero = reduces equal
equation (assume {σ = σ} {x = x} m a c h) (suc i) rewrite drop x σ (after m i) = equation m i

define : ∀ {Γ σ A v i a w} → Model Γ σ → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A → Code A a → Code v w →
         Has (sub σ w) (sub σ a) → Model (local Γ A v) (consSub (sub σ w) σ)
valid (define m a v c d h) = local✓ (valid m) a v
typed (define {σ = σ} m a v c d h) hereD = weaken {σ = σ} _ c h
typed (define m a v c d h) (skipD p) = older _ m p
after (define {w = w} m a v c d h) = consSub (ren suc (sub (after m) w)) (λ i → ren suc (after m i))
proper (define m a v c d h) zero = Rename.term {suc} refl (Substitute.term (proper m) d)
proper (define m a v c d h) (suc i) = Rename.term {suc} refl (proper m i)
equation (define {σ = σ} {w = w} m a v c d h) zero
  rewrite drop (sub σ w) σ (sub (after m) w) = commute m w
equation (define {σ = σ} {w = w} m a v c d h) (suc i)
  rewrite drop (sub σ w) σ (after m i) = equation m i
