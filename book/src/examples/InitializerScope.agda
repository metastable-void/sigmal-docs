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

-- A successful lookup and a well-typed call force the same domain,
-- even after restoring the skipped local bindings of the caller.
open import Agda.Builtin.Sigma using (_,_)
open import RawEquality true using (yes; no; incomplete; natEq)
open import RawConversion true using (both)
open import RecordSource using (nextDomain; caller; raw)
open import NestedChecking using (module Run; argumentBy; byKey)
open import NestedTransport using (Moves; renameTyped)
open import NestedTyping using (Valid; _⊢_∶_; unique; productParts; Formed)
open import NestedReduction using (validType)
open import RawChecking true using (module Model)
open import RawTyping true using (env)

forced : ∀ {Γ Δ ρ b f x A T} (g : Valid Γ) → Valid Δ → Moves Γ Δ ρ →
         nextDomain b g f ≡ ready A →
         Δ ⊢ App (ren ρ f) x ∶ T → Δ ⊢ x ∶ ren ρ A
forced {Δ = Δ} {ρ} {b} {f} g d m q typing with Run.functionOf b g (Run.infer b g f) | q
... | no _ | ()
... | incomplete _ | ()
... | yes (A , B , op) | refl with productParts (Formed.formation (validType d (renameTyped m op)))
...     | both dom _ = argumentBy (Formed.formation dom)
           (λ {C} {D} p → Model.Support.domains byKey {env Δ} {C} {D}
                {ren ρ A} {ren (liftR inner ρ) B} (unique d p (renameTyped m op))) typing

caller-domain : ∀ {Γ Δ ρ σ b i j f h A T} (g : Valid Γ) → Valid Δ →
                Moves Γ Δ ρ → RestoresSlots ρ σ →
                caller σ i (raw (App f (var j))) ≡ ready h → nextDomain b g h ≡ ready A →
                Δ ⊢ App f (var j) ∶ T → Δ ⊢ var i ∶ ren ρ A
caller-domain {ρ = ρ} {σ} {b} {i} {j} {f} g d m ok picked q typing with natEq i j | picked
... | no _ | ()
... | yes refl | p with instantiate σ f | term ok f | p
...   | _ | missing | ()
...   | _ | kept h | refl = forced {b = b} {f = h} g d m q typing
