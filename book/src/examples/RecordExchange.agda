{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordExchange where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The input is a well-formed record with distinct keys. Every suffix keeps
-- its list of keys, even when its field types depend on earlier values.
data Fields (ℓ : Level) : List Nat → Set (lsuc ℓ) where
  end : Fields ℓ []
  cons : ∀ {ks} (k : Nat) (A : Set ℓ) → (A → Fields ℓ ks) → Fields ℓ (k ∷ ks)

data Row {ℓ : Level} : ∀ {ks} → Fields ℓ ks → Set (lsuc ℓ) where
  empty : Row end
  put : ∀ {k ks A} {rest : A → Fields ℓ ks} (a : A) →
        Row (rest a) → Row (cons k A rest)

data Slot (k : Nat) : List Nat → Set where
  here : ∀ {ks} → Slot k (k ∷ ks)
  later : ∀ {j ks} → Slot k ks → Slot k (j ∷ ks)

-- Return the field type together with its inhabitant.
observe : ∀ {ℓ k ks} {R : Fields ℓ ks} → Slot k ks → Row R → Σ (Set ℓ) (λ A → A)
observe here (put {A = A} a tail) = A , a
observe (later s) (put a tail) = observe s tail

exchangeSlot : ∀ {k x y ks} → Slot k (x ∷ y ∷ ks) → Slot k (y ∷ x ∷ ks)
exchangeSlot here = later here
exchangeSlot (later here) = here
exchangeSlot (later (later s)) = later (later s)

module Exchange {ℓ} {x y : Nat} {ks} (A B : Set ℓ) (rest : A → B → Fields ℓ ks) where
  before = cons x A (λ a → cons y B (λ b → rest a b))
  after  = cons y B (λ b → cons x A (λ a → rest a b))

  exchange : Row before → Row after
  exchange (put a (put b tail)) = put b (put a tail)

  preserves : ∀ {k} (s : Slot k (x ∷ y ∷ ks)) (r : Row before) →
              observe (exchangeSlot s) (exchange r) ≡ observe s r
  preserves here (put a (put b tail)) = refl
  preserves (later here) (put a (put b tail)) = refl
  preserves (later (later s)) (put a (put b tail)) = refl
