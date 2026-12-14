{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperBudget where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (Empty)
open import RawTyping true using (env)
open import RawDefinitions true using (expand)
open import RawEquality true using (Judgment; yes; no; incomplete; Decide; module Answers)
open Answers using (Settled; proved; refuted)
open import RecordConversion using (Limit; run; extend)
open import RecordBudget using (via; from; Ready)
open import ReplayBudget using (Eventually; after; bothAt)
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

follow : ∀ {P Q} → Judgment Limit P → (P → Judgment Limit Q) →
         ((P → Empty) → Judgment Limit Q) → Judgment Limit Q
follow (yes p) ok _ = ok p
follow (no n) _ bad = bad n
follow (incomplete e) _ _ = incomplete e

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

-- The next check can depend on either kind of evidence.
consider : ∀ {P Q} → Check P → (P → Check Q) → ((P → Empty) → Check Q) → Check Q
test (consider a b c) k = follow (test a k) (λ p → test (b p) k) (λ n → test (c n) k)
settles (consider a b c) with settles a
... | after k finish with test a k in eq | finish k (reflexive k)
...   | yes p | proved =
  bothAt (from {P = λ n → test a n ≡ yes p} k (λ d → persists a k d (via eq proved) ∙ eq))
    (settles (b p))
    λ n same ready → via (cong (λ j → follow j (λ q → test (b q) n) (λ r → test (c r) n)) same) ready
...   | no bad | refuted =
  bothAt (from {P = λ n → test a n ≡ no bad} k (λ d → persists a k d (via eq refuted) ∙ eq))
    (settles (c bad))
    λ n same ready → via (cong (λ j → follow j (λ q → test (b q) n) (λ r → test (c r) n)) same) ready
persists (consider a b c) k d h with test a k in eq
... | yes p rewrite persists a k d (via eq proved) ∙ eq = persists (b p) k d h
... | no bad rewrite persists a k d (via eq refuted) ∙ eq = persists (c bad) k d h
... | incomplete _ with h
...   | ()

-- A failed prerequisite rules out the whole request.
sequence : ∀ {P Q} → Check P → (Q → P) → (P → Check Q) → Check Q
sequence a need b = consider a b (λ bad → immediate (no (λ q → bad (need q))))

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
