{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DefaultBudget where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (Both; both)
open import FunctionTyping
open import FunctionChecking using (Conversion; Judgment; Decide; yes; no; incomplete; module Requests)
open Requests using (Question; compareTypes; Claim; query)
open import FunctionNormalization using (FiniteTermination; Work; complete; exhausted; Budget; liftDecision)
open import LexicalDefaults
open import ReplayBudget using (Eventually; after; bothAt; mapAt; limited; lift-twice; Settled; proved; refuted;
                                query-extends; module Stability)
open import WellFounded using (_≤_; z≤; reflexive)

module At {Γ : Context} {T : Term} (g : Valid Γ) (t : Formed Γ T) where
  open Search g t
  Scan = λ es → Σ (List Nat) (Matches es)
  Result = λ scopes → Σ (List Nat) (Nearest scopes)

  scan-hit : ∀ {E i A} (s : Conversion E) (ref : Lookup Γ i A) es eq ids p →
    query s (compareTypes g (lookupFormed g ref) t) ≡ yes eq →
    Using.scan s es ≡ complete (ids , p) →
    Using.scan s (entry i ref ∷ es) ≡ complete (i ∷ ids , hit eq p)
  scan-hit s ref es eq ids p here tail rewrite here | tail = refl

  scan-miss : ∀ {E i A} (s : Conversion E) (ref : Lookup Γ i A) es neq ids p →
    query s (compareTypes g (lookupFormed g ref) t) ≡ no neq →
    Using.scan s es ≡ complete (ids , p) →
    Using.scan s (entry i ref ∷ es) ≡ complete (ids , miss neq p)
  scan-miss s ref es neq ids p here tail rewrite here | tail = refl

  use-inner : ∀ {E} (s : Conversion E) es scopes i ids p →
    Using.scan s es ≡ complete (i ∷ ids , p) →
    Using.lookup s (es ∷ scopes) ≡ complete (i ∷ ids , found p)
  use-inner s es scopes i ids p here rewrite here = refl

  use-outer : ∀ {E} (s : Conversion E) es scopes p ids rest →
    Using.scan s es ≡ complete ([] , p) →
    Using.lookup s scopes ≡ complete (ids , rest) →
    Using.lookup s (es ∷ scopes) ≡ complete (ids , skip p rest)
  use-outer s es scopes p ids rest here tail rewrite here | tail = refl

  -- Reproduce only the comparisons reached by the completed search.
  module Replay {E : Set} (source : Conversion E) (dest : Nat → Conversion Budget)
    (answers : (q : Question) (d : Decide (Claim q)) → query source q ≡ liftDecision d →
               Eventually (λ k → query (dest k) q ≡ liftDecision d)) where
    scan-agrees : ∀ es (answer : Scan es) → Using.scan source es ≡ complete answer →
                  Eventually (λ k → Using.scan (dest k) es ≡ complete answer)
    scan-agrees [] _ refl = after 0 (λ _ _ → refl)
    scan-agrees (entry i ref ∷ es) answer with query source (compareTypes g (lookupFormed g ref) t) in reply
    ... | incomplete _ = λ ()
    ... | yes eq with Using.scan source es in tail
    ...   | exhausted _ = λ ()
    ...   | complete (ids , p) = λ { refl →
        bothAt (answers (compareTypes g (lookupFormed g ref) t) (yes eq) reply) (scan-agrees es (ids , p) tail)
               (λ k → scan-hit (dest k) ref es eq ids p) }
    scan-agrees (entry i ref ∷ es) answer | no neq with Using.scan source es in tail
    ... | exhausted _ = λ ()
    ... | complete (ids , p) = λ { refl →
        bothAt (answers (compareTypes g (lookupFormed g ref) t) (no neq) reply) (scan-agrees es (ids , p) tail)
               (λ k → scan-miss (dest k) ref es neq ids p) }

    lookup-agrees : ∀ scopes (answer : Result scopes) → Using.lookup source scopes ≡ complete answer →
                    Eventually (λ k → Using.lookup (dest k) scopes ≡ complete answer)
    lookup-agrees [] _ refl = after 0 (λ _ _ → refl)
    lookup-agrees (es ∷ scopes) answer with Using.scan source es in here
    ... | exhausted _ = λ ()
    ... | complete (i ∷ ids , p) = λ { refl →
      mapAt (scan-agrees es (i ∷ ids , p) here) (λ k → use-inner (dest k) es scopes i ids p) }
    ... | complete ([] , p) with Using.lookup source scopes in tail
    ...   | exhausted _ = λ ()
    ...   | complete (ids , rest) = λ { refl →
      bothAt (scan-agrees es ([] , p) here) (lookup-agrees scopes (ids , rest) tail)
             (λ k → use-outer (dest k) es scopes p ids rest) }

  module Sufficient (termination : FiniteTermination) where
    open Stability termination using (full; query-budget)

    same : (q : Question) (d : Decide (Claim q)) → query full q ≡ liftDecision d →
           Eventually (λ k → query (limited k) q ≡ liftDecision d)
    same q d eq = mapAt (query-budget q) (λ _ agrees → agrees ∙ (cong liftDecision eq ∙ lift-twice d))

    lookup-budget : ∀ scopes → Σ (Result scopes) (λ answer →
      Both (Using.lookup full scopes ≡ complete answer)
           (Eventually (λ k → Using.lookup (limited k) scopes ≡ complete answer)))
    lookup-budget scopes with Using.lookup full scopes in original
    ... | exhausted ()
    ... | complete answer = answer , both refl (Replay.lookup-agrees full limited same scopes answer original)

  proved-at : ∀ {P} {j : Judgment Budget P} (d : Decide P) → j ≡ liftDecision d → Settled j
  proved-at (yes _) refl = proved
  proved-at (no _) refl = refuted

  -- Fix the larger allowance k. Every comparison reached at b already
  -- agrees at k, so the destination below is constant in the index.
  lookup-extends : ∀ b k → b ≤ k → ∀ scopes (answer : Result scopes) →
    Using.lookup (limited b) scopes ≡ complete answer → Using.lookup (limited k) scopes ≡ complete answer
  lookup-extends b k le scopes answer completed with
    Replay.lookup-agrees (limited b) (λ _ → limited k) stable scopes answer completed
    where
      stable : (q : Question) (d : Decide (Claim q)) → query (limited b) q ≡ liftDecision d →
               Eventually (λ _ → query (limited k) q ≡ liftDecision d)
      stable q d eq = after 0 (λ _ _ → query-extends b k le q (proved-at d eq) ∙ eq)
  ... | after threshold all = all threshold (reflexive threshold)

  observed : ∀ k scopes ids p → Using.lookup (limited k) scopes ≡ complete (ids , p) →
             run k g t scopes ≡ finished ids
  observed k scopes ids p done rewrite done = refl

  result-extends : ∀ b k → b ≤ k → ∀ scopes ids →
    run b g t scopes ≡ finished ids → run k g t scopes ≡ finished ids
  result-extends b k le scopes ids with Using.lookup (limited b) scopes in original
  ... | exhausted _ = λ ()
  ... | complete (actual , p) = λ { refl →
    observed k scopes actual p (lookup-extends b k le scopes (actual , p) original) }

module Examples where
  open Cases
  open Refined using (okΓ; atA; x; y)

  -- The outer candidate y requires unfolding B. The inner x already
  -- settles the search even at zero, and keeps winning at every budget.
  outer-alias = (x ∷ []) ∷ (y ∷ []) ∷ []
  shadow-forever : ∀ k → run k okΓ atA outer-alias ≡ finished (1 ∷ [])
  shadow-forever k = At.result-extends okΓ atA 0 k z≤ outer-alias _ refl

  -- At zero the second registration may still compete. At one it
  -- matches, and both positions stay in the diagnostic at larger budgets.
  at-zero : run 0 okΓ atA Refined.both ≡ pending
  at-zero = refl

  ambiguity-persists : ∀ k → 1 ≤ k → run k okΓ atA Refined.both ≡ finished (1 ∷ 0 ∷ [])
  ambiguity-persists k enough = At.result-extends okΓ atA 1 k enough Refined.both _ refl

  all-miss = (Generic.y ∷ []) ∷ [] ∷ []
  no-default : ∀ k → run k Generic.okΓ Generic.atA all-miss ≡ finished []
  no-default k = At.result-extends Generic.okΓ Generic.atA 0 k z≤ all-miss _ refl
