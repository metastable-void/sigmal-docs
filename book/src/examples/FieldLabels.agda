{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FieldLabels where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; Empty; Absent; none; miss; Select; first; skip; pick)
open Traversal

Labels = Nat → Nat

keys : Labels → List Nat → List Nat
keys f [] = []
keys f (k ∷ ks) = f k ∷ keys f ks

-- Use the same map for declaration fields and data in source terms.
-- In comparison codes the declaration wrapper has a fixed tag.
module Map (f tag : Labels) where
  mutual
    term : Term → Term
    term (var i) = var i
    term (U i) = U i
    term (node (constant i) end) = node (constant i) end
    term (Pi A B) = Pi (term A) (term B)
    term (Lam A B t) = Lam (term A) (term B) (term t)
    term (App t x) = App (term t) (term x)
    term (Let A v t) = Let (term A) (term v) (term t)
    term (RNil on) = RNil on
    term (RCons on k A B) = RCons on (tag k) (term A) (term B)
    term (Get on k t) = Get on (f k) (term t)
    term (Rec on ks T xs) = Rec on (keys f ks) (term T) (entries ks xs)

    entries : ∀ ks → Fields (slots ks) → Fields (slots (keys f ks))
    entries [] end = end
    entries (_ ∷ ks) (x ▹ xs) = term x ▹ entries ks xs

  module Commutes {E : Set} (w : Traversal E) (P : E → E → Set)
    (point : ∀ {x y} → P x y → ∀ i → term (at w x i) ≡ at w y i)
    (lift : ∀ {x y} → P x y → P (under w inner x) (under w inner y))
    (flat : ∀ x → under w outer x ≡ x) where
    mutual
      mapTerm : ∀ {x y} → P x y → ∀ t → term (walk w x t) ≡ walk w y (term t)
      mapTerm p (var i) = point p i
      mapTerm p (U i) = refl
      mapTerm p (node (constant i) end) = refl
      mapTerm {x} {y} p (Pi A B) rewrite flat x | flat y | mapTerm p A | mapTerm (lift p) B = refl
      mapTerm {x} {y} p (Lam A B t)
        rewrite flat x | flat y | mapTerm p A | mapTerm (lift p) B | mapTerm (lift p) t = refl
      mapTerm {x} {y} p (App t v) rewrite flat x | flat y | mapTerm p t | mapTerm p v = refl
      mapTerm {x} {y} p (Let A v t)
        rewrite flat x | flat y | mapTerm p A | mapTerm p v | mapTerm (lift p) t = refl
      mapTerm p (RNil on) = refl
      mapTerm {x} {y} p (RCons on k A B) rewrite flat x | flat y | mapTerm p A | mapTerm (lift p) B = refl
      mapTerm {x} {y} p (Get on k t) rewrite flat x | flat y | mapTerm p t = refl
      mapTerm {x} {y} p (Rec on ks T xs)
        rewrite flat x | flat y | mapTerm p T | mapEntries p ks xs = refl

      mapEntries : ∀ {x y} → P x y → ∀ ks xs →
                   entries ks (walkFields w x xs) ≡ walkFields w y (entries ks xs)
      mapEntries p [] end = refl
      mapEntries {x} {y} p (_ ∷ ks) (t ▹ ts)
        rewrite flat x | flat y | mapTerm p t | mapEntries p ks ts = refl

  rename : ∀ ρ t → term (ren ρ t) ≡ ren ρ (term t)
  rename ρ = Commutes.mapTerm names _≡_ (λ { refl i → refl }) (cong (liftR inner)) (λ _ → refl) {ρ} refl

  Related : Sub → Sub → Set
  Related σ τ = ∀ i → term (σ i) ≡ τ i

  below : ∀ {σ τ} → Related σ τ → Related (liftS inner σ) (liftS inner τ)
  below p zero = refl
  below {σ} p (suc i) = rename suc (σ i) ∙ cong (ren suc) (p i)

  open Commutes terms Related (λ p → p) below (λ _ → refl) public
    renaming (mapTerm to replace; mapEntries to replaceEntries)

  singleAt : ∀ t x → term (t [ x ]) ≡ (term t [ term x ])
  singleAt t x = replace {single x} {single (term x)} (λ { zero → refl ; (suc _) → refl }) t

module Source (f : Labels) = Map f f
module CodeMap (f : Labels) = Map f (λ k → k)

Injective : Labels → Set
Injective f = ∀ {j k} → f j ≡ f k → j ≡ k

module Keys (f : Labels) (inj : Injective f) where
  absent : ∀ {k ks} → Absent k ks → Absent (f k) (keys f ks)
  absent none = none
  absent (miss n d) = miss (λ e → n (inj e)) (absent d)

  select : ∀ {k ks} → Select k ks → Select (f k) (keys f ks)
  select (first e d) = first (cong f e) (absent d)
  select (skip n p) = skip (λ e → n (inj e)) (select p)

  open Source f
  selected : ∀ {k ks} (p : Select k ks) xs → term (pick p xs) ≡ pick (select p) (entries ks xs)
  selected (first _ _) (_ ▹ _) = refl
  selected (skip _ p) (_ ▹ xs) = selected p xs
