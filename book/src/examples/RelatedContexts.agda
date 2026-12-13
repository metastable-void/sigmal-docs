{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RelatedContexts where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; stop)
open import RawTyping true using (Context; env; param; local; Lookup; hereP; skipP; hereD; skipD)
open import RawDefinitions true using (expand; expandShift; substAll; atVariables)
open import RawExchange true using (Permutes; by-order; follows)
open import DeclarationCode using (Code; index; module Substitute)
open import CheckedCodes using (module Encoding)
open import NestedConversion using (Meets; join; fromCodes; toCodes)
open import NestedApplications using (In)
open import NestedTransport using (rename)
open import NestedTyping
open Encoding In using (expansion)

-- Each term expands in its own context. The variables keep their indices.
Between : Context → Context → Term → Term → Set
Between Γ Δ t u = Meets (sub (expand (env Γ)) t) (sub (expand (env Δ)) u)

record Aligned (Γ Δ : Context) : Set where
  field
    left : Valid Γ
    right : Valid Δ
    images : ∀ i → Meets (expand (env Γ) i) (expand (env Δ) i)
    types : ∀ {i A B} → Lookup Γ i A → Lookup Δ i B → Between Γ Δ A B
open Aligned

same : ∀ {Γ} → Valid Γ → Aligned Γ Γ
left (same g) = g
right (same g) = g
images (same g) i with expansion g
... | _ , h = join stop (h i) stop (h i) stop
types (same g) p q = unique g (variable′ p) (variable′ q)

-- A literal permutation in the codes remains a conversion after
-- expanding the two terms with corresponding local definitions.
compare : ∀ {Γ Δ t u a b} → Aligned Γ Δ → Code t a → Code u b → Permutes a b → Between Γ Δ t u
compare {b = b} h c d p with expansion (left h) | expansion (right h)
... | σ , e | τ , f = fromCodes (Substitute.term e c) (Substitute.term f d)
  (follows (substAll σ (by-order p)) (atVariables σ τ (λ i → toCodes (e i) (f i) (images h i)) b))

assume : ∀ {Γ Δ A B i j} → Aligned Γ Δ → Γ ⊢ A ∶ U i → Δ ⊢ B ∶ U j → Between Γ Δ A B →
         Aligned (param Γ A) (param Δ B)
left (assume h a b e) = param✓ (left h) a
right (assume h a b e) = param✓ (right h) b
images (assume h a b e) zero = join stop index stop index stop
images (assume h a b e) (suc i) = rename suc (images h i)
types (assume {Γ} {Δ} {A} {B} h a b e) hereP hereP
  rewrite expandShift (expand (env Γ)) (expand (env (param Γ A))) (λ _ → refl) A
        | expandShift (expand (env Δ)) (expand (env (param Δ B))) (λ _ → refl) B = rename suc e
types (assume {Γ} {Δ} {A} {B} h a b e) (skipP {B = C} p) (skipP {B = D} q)
  rewrite expandShift (expand (env Γ)) (expand (env (param Γ A))) (λ _ → refl) C
        | expandShift (expand (env Δ)) (expand (env (param Δ B))) (λ _ → refl) D = rename suc (types h p q)

define : ∀ {Γ Δ A B v w i j} → Aligned Γ Δ → Γ ⊢ A ∶ U i → Δ ⊢ B ∶ U j →
         Γ ⊢ v ∶ A → Δ ⊢ w ∶ B → Between Γ Δ A B → Between Γ Δ v w →
         Aligned (local Γ A v) (local Δ B w)
left (define h a b x y e p) = local✓ (left h) a x
right (define h a b x y e p) = local✓ (right h) b y
images (define h a b x y e p) zero = rename suc p
images (define h a b x y e p) (suc i) = rename suc (images h i)
types (define {Γ} {Δ} {A} {B} {v} {w} h a b x y e p) hereD hereD
  rewrite expandShift (expand (env Γ)) (expand (env (local Γ A v))) (λ _ → refl) A
        | expandShift (expand (env Δ)) (expand (env (local Δ B w))) (λ _ → refl) B = rename suc e
types (define {Γ} {Δ} {A} {B} {v} {w} h a b x y e p) (skipD {B = C} l) (skipD {B = D} r)
  rewrite expandShift (expand (env Γ)) (expand (env (local Γ A v))) (λ _ → refl) C
        | expandShift (expand (env Δ)) (expand (env (local Δ B w))) (λ _ → refl) D = rename suc (types h l r)
