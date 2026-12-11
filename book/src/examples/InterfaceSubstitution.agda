{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InterfaceSubstitution where

open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (In)
open import FunctionTyping
open import FunctionChecking using (module Check; module Rules; module Requests; module ReplayEvidence)
open import ReplayBudget using (limited)
open import FunctionNormalization using (bounded; complete; exhausted; compareAnswers; liftDecision; module WithBudget;
                                         module WithNormalForms; outcome; accepted)
open import RecordFieldComparison using (Attempt; done; invalid; pending; stopped; andThen; decision)

-- One destination term per source entry, newest first in this representation.
images : List Term → Sub
images [] = var
images (x ∷ xs) = consSub x (images xs)

emptyAssignment : ∀ {Δ} → Assigns nil Δ var
Assigns.typed emptyAssignment ()
Assigns.equations emptyAssignment ()

module Verify (fuel : Nat) {Δ : Context} (g : Valid Δ) where
  module Service = WithNormalForms (WithBudget.service fuel)

  checkAt : ∀ {A i} → Δ ⊢ A ∶ U i → (x : Term) → Attempt (Δ ⊢ x ∶ A)
  checkAt type x = decision (Requests.run Service.conversion
    (Rules.checking g (atLevel _ type) (Rules.infer g x)))

  sameTerm : ∀ {x y A} → Δ ⊢ x ∶ A → Δ ⊢ y ∶ A → Attempt (In (env Δ) x y)
  sameTerm p q with bounded fuel g p | bounded fuel g q
  ... | exhausted e | _ = stopped e
  ... | complete _ | exhausted e = stopped e
  ... | complete a | complete b = decision (liftDecision (compareAnswers a b))

  -- Source types and bodies are scoped over the preceding entries.
  -- Candidate images already refer to Δ; never substitute into those candidates.
  check : ∀ {Γ} → Valid Γ → (xs : List Term) → Attempt (Assigns Γ Δ (images xs))
  check nil✓ [] = done emptyAssignment
  check nil✓ (_ ∷ _) = invalid
  check (param✓ _ _) [] = invalid
  check (local✓ _ _ _) [] = invalid
  check (param✓ before a) (x ∷ xs) = andThen (check before xs) λ m →
    andThen (checkAt (substitute m a) x) λ p → done (assignParam m p)
  check (local✓ before a v) (x ∷ xs) = andThen (check before xs) λ m →
    andThen (checkAt (substitute m a) x) λ p →
    andThen (sameTerm p (substitute m v)) λ eq → done (assignLocal m p eq)

  transport : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → (xs : List Term) →
              Attempt (Δ ⊢ sub (images xs) t ∶ sub (images xs) A)
  transport source derivation xs = andThen (check source xs) λ m → done (substitute m derivation)

-- Verify an assignment even when the eventual comparison will stop at the
-- family header without reaching a constructor or exported term.
assignment : ∀ fuel Γ Δ xs → Attempt (Assigns Γ Δ (images xs))
assignment fuel Γ Δ xs =
  andThen (decision (Check.validateContext (limited fuel) Γ)) λ source →
  andThen (decision (Check.validateContext (limited fuel) Δ)) λ destination →
  Verify.check fuel destination source xs

-- The input references have been resolved. Check both raw contexts and the
-- original claim before transporting it along the proposed assignment.
replay : ∀ fuel Γ Δ T t xs → Attempt (Δ ⊢ sub (images xs) t ∶ sub (images xs) T)
replay fuel Γ Δ T t xs = andThen (decision (WithBudget.replay fuel Γ T t)) λ original →
  andThen (decision (Requests.run Service.conversion (Rules.validateContext Δ))) λ g →
  Verify.transport fuel g (ReplayEvidence.Interface.contextOK original)
                          (ReplayEvidence.Interface.resultTerm original) xs
  where module Service = WithNormalForms (WithBudget.service fuel)

data Verdict : Set where passes fails unfinished : Verdict

verdict : ∀ {P} → Attempt P → Verdict
verdict (done _) = passes
verdict invalid = fails
verdict pending = unfinished

module Example where
  -- A : U 0, left : A, right : A, chosen : A = left.
  three = param (param (param nil (U 0)) (var 0)) (var 1)
  source = local three (var 2) (var 1)
  result = Lam (var 3) (var 4) (var 1)
  claim = Pi (var 3) (var 4)
  -- T : U 0, q : T, p : T, cached : T = p, Extra : U 0.
  destination = param (local three (var 2) (var 0)) (U 0)
  mapping : Term → List Term
  mapping chosen = chosen ∷ var 3 ∷ var 2 ∷ var 4 ∷ []

  run : Nat → List Term → Verdict
  run fuel xs = verdict (replay fuel source destination claim result xs)

  -- Checking the cached alias against p requires unfolding it once.
  needs-body : run 0 (mapping (var 1)) ≡ unfinished
  needs-body = refl
  cached-alias : run 1 (mapping (var 1)) ≡ passes
  cached-alias = refl
  inline-body : run 0 (mapping (var 2)) ≡ passes
  inline-body = refl
  other-value : run 1 (mapping (var 3)) ≡ fails
  other-value = refl
  wrong-type : run 1 (mapping (var 0)) ≡ fails
  wrong-type = refl

  translated-term : sub (images (mapping (var 1))) result ≡ Lam (var 4) (var 5) (var 2)
  translated-term = refl
  translated-type : sub (images (mapping (var 1))) claim ≡ Pi (var 4) (var 5)
  translated-type = refl

  -- Independently replaying the wrong result at the translated type still succeeds.
  wrong-result-checks : outcome (WithBudget.replay 1 destination (Pi (var 4) (var 5))
                                 (Lam (var 4) (var 5) (var 4))) ≡ accepted
  wrong-result-checks = refl

  -- Swapping the inputs and consistently changing chosen satisfies the pure
  -- substitution rules. A fixed reference still has to resolve to its producer.
  exchanged-inputs : run 0 (var 3 ∷ var 2 ∷ var 3 ∷ var 4 ∷ []) ≡ passes
  exchanged-inputs = refl

  same-argument : run 0 (var 2 ∷ var 2 ∷ var 2 ∷ var 4 ∷ []) ≡ passes
  same-argument = refl

  -- Add F : A → U 0 and w : F chosen to the source interface.
  -- The destination has F : T → U 0 and witnesses ep : F p and eq : F q.
  withWitness = param (param source (Pi (var 3) (U 0))) (App (var 0) (var 1))
  withFamily = param destination (Pi (var 4) (U 0))
  withBoth = param (param withFamily (App (var 0) (var 3))) (App (var 1) (var 5))

  carryWitness : Term → Verdict
  carryWitness w = verdict (replay 1 withWitness withBoth
    (Pi (var 5) (App (var 2) (var 3))) (Lam (var 5) (App (var 2) (var 3)) (var 1))
    (w ∷ var 2 ∷ var 4 ∷ var 6 ∷ var 5 ∷ var 7 ∷ []))

  witness-for-p : carryWitness (var 1) ≡ passes
  witness-for-p = refl

  witness-for-q : carryWitness (var 0) ≡ fails
  witness-for-q = refl
