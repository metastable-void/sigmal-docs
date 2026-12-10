{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ReplayBudget where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (Empty; U)
open import FunctionTyping using (Context; nil; local; param; Valid; Formed; atLevel; maxN)
open import FunctionChecking
open Requests
open import FunctionNormalization using
  (FiniteTermination; Budget; Answer; Work; complete; normalize; bounded;
   extendBudget; sufficientBudget; compareAnswers; sortAnswer; productAnswer; liftDecision;
   outcome; unfinished; accepted; rejected; module WithBudget; module DecideTypes; module WithNormalForms)
open import WellFounded using (_≤_; z≤; s≤; reflexive; transitive)

record Eventually (P : Nat → Set) : Set where
  pattern
  constructor after
  field threshold : Nat
        larger : ∀ k → threshold ≤ k → P k

leftBound : ∀ i j → i ≤ maxN i j
leftBound zero j = z≤
leftBound (suc i) zero = reflexive (suc i)
leftBound (suc i) (suc j) = s≤ (leftBound i j)

rightBound : ∀ i j → j ≤ maxN i j
rightBound zero j = reflexive j
rightBound (suc i) zero = z≤
rightBound (suc i) (suc j) = s≤ (rightBound i j)

mapAt : ∀ {P Q : Nat → Set} → Eventually P → (∀ k → P k → Q k) → Eventually Q
mapAt (after i p) f = after i (λ k le → f k (p k le))

bothAt : ∀ {P Q R : Nat → Set} → Eventually P → Eventually Q →
         (∀ k → P k → Q k → R k) → Eventually R
bothAt (after i p) (after j q) f = after (maxN i j) λ k le →
  f k (p k (transitive (leftBound i j) le)) (q k (transitive (rightBound i j) le))

padding : ∀ {i j} → i ≤ j → Σ Nat (λ d → i + d ≡ j)
padding {zero} {j} z≤ = j , refl
padding (s≤ p) with padding p
... | d , eq = d , cong suc eq

lift-twice : ∀ {P} (d : Decide P) →
             liftDecision {Budget} (liftDecision {Empty} d) ≡ liftDecision d
lift-twice (yes _) = refl
lift-twice (no _) = refl

on-yes : ∀ {E P} (c : Conversion E) q (next : Claim q → Plan P) needed p →
         query c q ≡ yes p → run c (ask q next needed) ≡ run c (next p)
on-yes c q next needed p eq with query c q | eq
... | yes .p | refl = refl

on-no : ∀ {E P} (c : Conversion E) q (next : Claim q → Plan P) needed absent →
        query c q ≡ no absent → run c (ask q next needed) ≡ no (λ x → absent (needed x))
on-no c q next needed absent eq with query c q | eq
... | no .absent | refl = refl

limited : Nat → Conversion Budget
limited k = WithNormalForms.conversion (WithBudget.service k)

extend-normal : ∀ {Γ t} b k (g : Valid Γ) (a : Formed Γ t) result → b ≤ k →
                WithBudget.service b g a ≡ complete result → WithBudget.service k g a ≡ complete result
extend-normal b k g (atLevel _ p) result enough finished with padding enough
... | d , refl = extendBudget b d g p result finished

module Stability (termination : FiniteTermination) where
  module Full = DecideTypes termination
  full = WithNormalForms.conversion Full.unlimited

  normal : ∀ {Γ t} (g : Valid Γ) (p : Formed Γ t) → Answer Γ t (Formed.level p)
  normal g (atLevel _ p) = normalize g p (termination g p)

  full-normal : ∀ {Γ t} (g : Valid Γ) (p : Formed Γ t) →
                Full.unlimited g p ≡ complete (normal g p)
  full-normal g (atLevel _ p) = refl

  bounded-normal : ∀ {Γ t} (g : Valid Γ) (a : Formed Γ t) →
                   Eventually (λ k → WithBudget.service k g a ≡ complete (normal g a))
  bounded-normal g (atLevel i p) with sufficientBudget g p (termination g p)
  ... | b , at-b = after b (λ k enough → extend-normal b k g (atLevel i p) _ enough at-b)

  query-budget : (q : Question) →
                 Eventually (λ k → query (limited k) q ≡ liftDecision (query full q))
  query-budget q@(compareTypes g a b) = bothAt (bounded-normal g a) (bounded-normal g b) agree
    where
      agree : ∀ k → WithBudget.service k g a ≡ complete (normal g a) →
                    WithBudget.service k g b ≡ complete (normal g b) →
                    query (limited k) q ≡ liftDecision (query full q)
      agree k pa pb rewrite pa | pb | full-normal g a | full-normal g b =
        sym (lift-twice (compareAnswers (normal g a) (normal g b)))
  query-budget q@(exposeSort g a) = mapAt (bounded-normal g a) agree
    where
      agree : ∀ k → WithBudget.service k g a ≡ complete (normal g a) →
                    query (limited k) q ≡ liftDecision (query full q)
      agree k pa rewrite pa | full-normal g a = sym (lift-twice (sortAnswer (normal g a)))
  query-budget q@(exposeProduct g a) = mapAt (bounded-normal g a) agree
    where
      agree : ∀ k → WithBudget.service k g a ≡ complete (normal g a) →
                    query (limited k) q ≡ liftDecision (query full q)
      agree k pa rewrite pa | full-normal g a = sym (lift-twice (productAnswer (normal g a)))

  plan-budget : ∀ {P} (plan : Plan P) →
                Eventually (λ k → run (limited k) plan ≡ liftDecision (run full plan))
  plan-budget (prove p) = after 0 (λ _ _ → refl)
  plan-budget (refute absent) = after 0 (λ _ _ → refl)
  plan-budget plan@(ask q next needed) with query full q in reference
  ... | yes p = bothAt (query-budget q) (plan-budget (next p)) agree
    where
      agree : ∀ k → query (limited k) q ≡ liftDecision (query full q) →
              run (limited k) (next p) ≡ liftDecision (run full (next p)) →
              run (limited k) plan ≡ liftDecision (run full (next p))
      agree k same tail = on-yes (limited k) q next needed p (same ∙ cong liftDecision reference) ∙ tail
  ... | no absent = mapAt (query-budget q) agree
    where
      agree : ∀ k → query (limited k) q ≡ liftDecision (query full q) →
              run (limited k) plan ≡ no (λ x → absent (needed x))
      agree k same = on-no (limited k) q next needed absent (same ∙ cong liftDecision reference)

  inference-budget : ∀ {Γ} (g : Valid Γ) t →
    Eventually (λ k → WithBudget.infer k g t ≡ liftDecision (Full.infer g t))
  inference-budget g t = plan-budget (Rules.infer g t)

  replay-budget : ∀ Γ T t →
    Eventually (λ k → WithBudget.replay k Γ T t ≡ liftDecision (Full.replay Γ T t))
  replay-budget Γ T t = plan-budget (Rules.replay Γ T t)

-- A completed bounded run also persists at larger allowances even
-- without an external normalization theorem.
data Settled {P : Set} : Judgment Budget P → Set where
  proved : ∀ {p} → Settled (yes p)
  refuted : ∀ {absent} → Settled (no absent)

query-extends : ∀ b k → b ≤ k → (q : Question) →
  Settled (query (limited b) q) → query (limited k) q ≡ query (limited b) q
query-extends b k le (compareTypes g a a′) with WithBudget.service b g a in left | WithBudget.service b g a′ in right
... | Work.exhausted _ | _ = λ ()
... | complete _ | Work.exhausted _ = λ ()
... | complete l | complete r rewrite extend-normal b k g a l le left | extend-normal b k g a′ r le right = λ _ → refl
query-extends b k le (exposeSort g a) with WithBudget.service b g a in at-b
... | Work.exhausted _ = λ ()
... | complete r rewrite extend-normal b k g a r le at-b = λ _ → refl
query-extends b k le (exposeProduct g a) with WithBudget.service b g a in at-b
... | Work.exhausted _ = λ ()
... | complete r rewrite extend-normal b k g a r le at-b = λ _ → refl

run-extends : ∀ {P} b k → b ≤ k → (plan : Plan P) →
  Settled (run (limited b) plan) → run (limited k) plan ≡ run (limited b) plan
run-extends b k le (prove _) _ = refl
run-extends b k le (refute _) _ = refl
run-extends b k le (ask q next needed) settled with query (limited b) q in original
... | incomplete _ with settled
...   | ()
run-extends b k le (ask q next needed) settled | yes p =
  on-yes (limited k) q next needed p (query-extends b k le q at-b ∙ original)
  ∙ run-extends b k le (next p) settled
  where
    at-b : Settled (query (limited b) q)
    at-b rewrite original = proved
run-extends b k le (ask q next needed) settled | no absent =
  on-no (limited k) q next needed absent (query-extends b k le q at-b ∙ original)
  where
    at-b : Settled (query (limited b) q)
    at-b rewrite original = refuted

-- At one step the checker can expose the function's product type.
-- Checking its argument needs two steps to unfold B, then A.
module Calls where
  A = local nil (U 1) (U 0)
  B = local A (U 1) (var 0)
  F = local B (U 1) (Pi (U 0) (U 0))
  Γ = param (param F (var 0)) (var 2)
  callTerm = App (var 1) (var 0)

  zero-stops : outcome (WithBudget.replay 0 Γ (U 0) callTerm) ≡ unfinished
  zero-stops = refl

  one-stops : outcome (WithBudget.replay 1 Γ (U 0) callTerm) ≡ unfinished
  one-stops = refl

  two-accept : outcome (WithBudget.replay 2 Γ (U 0) callTerm) ≡ accepted
  two-accept = refl

  one-cannot-reject : outcome (WithBudget.replay 1 Γ (U 1) callTerm) ≡ unfinished
  one-cannot-reject = refl

  two-reject : outcome (WithBudget.replay 2 Γ (U 1) callTerm) ≡ rejected
  two-reject = refl

  still-accepts : ∀ k → 2 ≤ k → outcome (WithBudget.replay k Γ (U 0) callTerm) ≡ accepted
  still-accepts k le = cong outcome (run-extends 2 k le (Rules.replay Γ (U 0) callTerm) proved)
                       ∙ two-accept

  still-rejects : ∀ k → 2 ≤ k → outcome (WithBudget.replay k Γ (U 1) callTerm) ≡ rejected
  still-rejects k le = cong outcome (run-extends 2 k le (Rules.replay Γ (U 1) callTerm) refuted)
                       ∙ two-reject
