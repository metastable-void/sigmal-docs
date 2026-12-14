{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperBudget where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawTyping true using (env)
open import RawDefinitions true using (expand)
open import RawEquality true using (Judgment; yes; no; incomplete; Decide; module Answers)
open Answers using (Settled; proved; refuted)
open import RecordConversion using (Limit; run; extend)
open import RecordBudget using (via; from; Ready)
open import ReplayBudget using (Eventually; after; mapAt; bothAt)
open import WellFounded using (reflexive)
open import NestedChecking using (module Requests; limited; stable)
open import RecordDecisions using (finishes; atThreshold)
open import NestedApplications using (In)
open import NestedTyping using (Valid; _⊢_∶_)
open import NestedTransport using (substitute)
open import NestedExpansion using (assignment)
open import NestedConversion using (module Compare)
open import RecordAccessibility using (budget)
open import RecordNormalization using (normalization)

-- A failure of the prerequisite refutes the whole request via its projection.
requireCheck : ∀ {P Q} → Judgment Limit P → (Q → P) → (P → Judgment Limit Q) → Judgment Limit Q
requireCheck (yes p) _ next = next p
requireCheck (no bad) get _ = no (λ q → bad (get q))
requireCheck (incomplete e) _ _ = incomplete e

record Check (P : Set) : Set where
  constructor bound
  field
    test : Nat → Judgment Limit P
    settles : Eventually (λ k → Settled (test k))
    persists : ∀ k d → Settled (test k) → test (k + d) ≡ test k
open Check public

decide : ∀ {P} → Check P → Decide P
decide c = atThreshold (test c) (settles c)

immediate : ∀ {P} → Decide P → Check P
immediate (yes p) = bound (λ _ → yes p) (after 0 (λ _ _ → proved)) (λ _ _ _ → refl)
immediate (no n) = bound (λ _ → no n) (after 0 (λ _ _ → refuted)) (λ _ _ _ → refl)
immediate (incomplete ())

-- Keep the exact earlier proof when a later check depends on it.
sequence : ∀ {P Q} → Check P → (Q → P) → (P → Check Q) → Check Q
test (sequence a need b) k = requireCheck (test a k) need (λ p → test (b p) k)
settles (sequence a need b) with settles a
... | after k finish with test a k in eq | finish k (reflexive k)
...   | yes p | proved =
  bothAt (from {P = λ n → test a n ≡ yes p} k (λ d → persists a k d (via eq proved) ∙ eq))
    (settles (b p))
    λ n same ready → via (cong (λ j → requireCheck j need (λ q → test (b q) n)) same) ready
...   | no bad | refuted =
  mapAt (from {P = λ n → test a n ≡ no bad} k (λ d → persists a k d (via eq refuted) ∙ eq))
    λ n same → via (cong (λ j → requireCheck j need (λ q → test (b q) n)) same) refuted
persists (sequence a need b) k d h with test a k in eq
... | yes p rewrite persists a k d (via eq proved) ∙ eq = persists (b p) k d h
... | no bad rewrite persists a k d (via eq refuted) ∙ eq = refl
... | incomplete _ with h
...   | ()

prepared : ∀ {P} → Requests.Plan P → Check P
prepared p = bound (λ k → Requests.run (limited k) p) (finishes p) (λ k d → stable k d p)

expanded : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A →
           Eventually (λ k → Ready (run k (sub (expand (env Γ)) t)))
expanded {Γ} {t} g x with budget (normalization g (substitute (assignment g) x))
... | k , ok = from k λ d e → ok (sym (extend k d _ ok) ∙ e)

compared : ∀ {Γ t u T V} (g : Valid Γ) (x : Γ ⊢ t ∶ T) (y : Γ ⊢ u ∶ V) →
           Check (In (env Γ) t u)
compared g x y = bound (Compare.check g x y)
  (bothAt (expanded g x) (expanded g y) (Compare.complete g x y)) (Compare.persists g x y)
