{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordDecisions where

open import Agda.Builtin.Bool using (true; false; Bool)
open import RawTerms true
open import RawConversion true using (U; Empty; Steps)
open import RawTyping true using (nil; param)
open import RawChecking true using (module Using)
open import RawEquality true using (Judgment; Decide; yes; no)
open import RawWitnesses true using (module Signature)
open import NestedApplications using (In)
open Signature In using (Witnesses)
open import NestedTyping using (Valid; _⊢_∶_)
open import NestedChecking using (limited; query-stable; Typed; module Requests; byKey;
  module Persistence; module Run)
module Rules = Using.Rules In byKey
open Requests using (Plan; run)
open Persistence using (Settled; proved; refuted)
open Using.ReplayEvidence In byKey using (Interface)
open import RecordBudget using (module Bounds)
open Bounds limited query-stable using (plans)
open import NestedBudget using (questions)
open import ReplayBudget using (Eventually; after)
open import WellFounded using (reflexive)
open import RecordNormalization using (halts)
open import InitializerBudget using (restrict)
open import RecordSelectors using (unaryType; binaryType; Uniform; unary; binary)
open import RecordConsistency using (every; fixType; consistency; noFix)
open import RecordWitnesses using (rejectsOperator)
open import RecordReplay using (outcome; rejected)

-- Run the existing bounded checker at the threshold supplied by the proof.
finishes : ∀ {P} (p : Plan P) → Eventually (λ k → Settled (run (limited k) p))
finishes = plans (questions halts)

atThreshold : ∀ {P E} (test : Nat → Judgment E P) → Eventually (λ k → Settled (test k)) → Decide P
atThreshold test (after k done) with test k | done k (reflexive k)
... | yes a | proved = yes a
... | no n | refuted = no n

decide : ∀ {P} → Plan P → Decide P
decide p = atThreshold (λ k → run (limited k) p) (finishes p)

context : ∀ Γ → Decide (Valid Γ)
context Γ = decide (Rules.validateContext Γ)

infer : ∀ {Γ} → Valid Γ → ∀ t → Decide (Typed Γ t)
infer g t = decide (Rules.infer g t)

replay : ∀ Γ T t → Decide (Interface Γ T t)
replay Γ T t = decide (Rules.replay Γ T t)

noSelector : ∀ {i t} → nil ⊢ t ∶ every i → Empty
noSelector = consistency halts

noOperator : ∀ {i t} → nil ⊢ t ∶ fixType i → Empty
noOperator = noFix halts

rejectsWithWitnesses : ∀ {Γ ρ σ} → Witnesses nil Γ ρ σ → ∀ i t →
  Eventually (λ k → outcome (Run.replay k Γ (fixType i) t) ≡ rejected)
rejectsWithWitnesses = rejectsOperator halts

identity : ∀ {i f} → nil ⊢ f ∶ unaryType i → ∀ A x → Steps (App (App f A) x) x
identity = unary (restrict halts)

fixedPosition : ∀ {i f} → nil ⊢ f ∶ binaryType i → Uniform f
fixedPosition = binary (restrict halts)

module Test where
  accepts : ∀ {P} → Decide P → Bool
  accepts (yes _) = true
  accepts (no _) = false

  R = RCons on 3 (U 0) (RNil on)
  r = Rec on (3 ∷ []) R (RNil on ▹ end)

  projected : accepts (replay nil (U 0) (Get on 3 r)) ≡ true
  projected = refl

  absent : accepts (replay nil (U 0) (Get on 4 r)) ≡ false
  absent = refl

  -- Compare with the bounded runs in NestedReplay.
  open import NestedExamples using (Δ; method)
  open import NestedReplay using (crossed; forward)
  open import CompareDeclarations using (module Cases)
  open Cases using (swapped; original; wrong)

  reorderedDomain : accepts (replay nil (Pi swapped method) forward) ≡ true
  reorderedDomain = refl
  badDomain : accepts (replay (param nil wrong) original (var 0)) ≡ false
  badDomain = refl

  bothProjections : accepts (replay Δ (Pi (var 2) (var 2)) crossed) ≡ true
  bothProjections = refl
  reversedResult : accepts (replay Δ (Pi (var 1) (var 3)) crossed) ≡ false
  reversedResult = refl
