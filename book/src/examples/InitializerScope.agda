{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InitializerScope where

open import RecordSource using (Partial; here; push; lift; instantiate; arguments)
open import FamilyConstructors using (Result; ready; unavailable)
open import Agda.Builtin.Bool using (true)
open import RawTerms true

-- A lookup may fail because the source mentions a slot we had to skip.
-- If it succeeds, putting the slots back must recover the original syntax.
data Restores {A : Set} (back : A → A) : A → Result A → Set where
  missing : ∀ {x} → Restores back x unavailable
  kept : ∀ y → Restores back (back y) (ready y)

RestoresSlots : Ren → Partial → Set
RestoresSlots ρ σ = ∀ i → Restores (ren ρ) (var i) (σ i)

start : RestoresSlots (λ i → i) here
start i = kept (var i)

-- Searching past an initializer removes its slot in the reading.
skip : ∀ {ρ σ} → RestoresSlots ρ σ → RestoresSlots (λ i → suc (ρ i)) (push unavailable σ)
skip ok zero = missing
skip {σ = σ} ok (suc i) with σ i | ok i
... | unavailable | missing = missing
... | ready (node _ _) | ()
... | ready (var j) | kept _ = kept (var j)

-- Entering a binder in the initializer preserves its own nearest variable.
under : ∀ {ρ σ} d → RestoresSlots ρ σ → RestoresSlots (liftR d ρ) (lift d σ)
under outer ok i = ok i
under inner ok zero = kept (var zero)
under {σ = σ} inner ok (suc i) with σ i | ok i
... | unavailable | missing = missing
... | ready (node _ _) | ()
... | ready (var j) | kept _ = kept (var (suc j))

mutual
  term : ∀ {ρ σ} → RestoresSlots ρ σ →
         ∀ t → Restores (ren ρ) t (instantiate σ t)
  term ok (var i) = ok i
  term {σ = σ} ok (node f ts) with arguments σ ts | fields ok ts
  ... | unavailable | missing = missing
  ... | ready _ | kept us = kept (node f us)

  fields : ∀ {ρ σ ds} → RestoresSlots ρ σ →
           (ts : Fields ds) → Restores (renFields ρ) ts (arguments σ ts)
  fields ok end = kept end
  fields {σ = σ} ok (_▹_ {d} t ts)
    with instantiate (lift d σ) t | term (under d ok) t | arguments σ ts | fields ok ts
  ... | unavailable | missing | _ | _ = missing
  ... | ready _ | kept u | unavailable | missing = missing
  ... | ready _ | kept u | ready _ | kept us = kept (u ▹ us)

-- Conversely, if we start with a term from the smaller scope and put
-- the skipped slots back, the lookup must return that term.
ReadsSlots : Ren → Partial → Set
ReadsSlots ρ σ = ∀ i → σ (ρ i) ≡ ready (var i)

read-start : ReadsSlots (λ i → i) here
read-start i = refl

read-skip : ∀ {ρ σ} → ReadsSlots ρ σ → ReadsSlots (λ i → suc (ρ i)) (push unavailable σ)
read-skip ok i = ok i

read-under : ∀ {ρ σ} d → ReadsSlots ρ σ → ReadsSlots (liftR d ρ) (lift d σ)
read-under outer ok i = ok i
read-under inner ok zero = refl
read-under inner ok (suc i) rewrite ok i = refl

mutual
  read-term : ∀ {ρ σ} → ReadsSlots ρ σ →
              ∀ t → instantiate σ (ren ρ t) ≡ ready t
  read-term ok (var i) = ok i
  read-term {ρ} {σ} ok (node f ts) rewrite read-fields {ρ} {σ} ok ts = refl

  read-fields : ∀ {ρ σ ds} → ReadsSlots ρ σ →
                (ts : Fields ds) → arguments σ (renFields ρ ts) ≡ ready ts
  read-fields ok end = refl
  read-fields {ρ} {σ} ok (_▹_ {d} t ts)
    rewrite read-term {liftR d ρ} {lift d σ} (read-under {ρ} {σ} d ok) t
          | read-fields {ρ} {σ} ok ts = refl
