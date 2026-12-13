{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteSelection where

open import Agda.Builtin.Maybe using (nothing; just)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; env; Assigns)
open import FunctionConversion using (U)
open import FunctionChecking using (yes; no; incomplete; module ReplayEvidence)
open import FunctionNormalization using (lambdaView; isLambda; other; module WithBudget)
open import FunctionSelectors using (valid; beta; zeta; operator; Weak; module At)
open import LocalDefinitions using (In; substIn)
open import ConstructorStep using (head-step; Head; stop; more; agrees; preserves; expose; module Exposed)
open import FamilyConstructors using (Result; ready; invalid; unfinished; unavailable; _>>=_)
open import ClosedSymbols using (Key; local)
open import SiteParameters using (rename; module Carrier)
open import WellFounded using (_<_)

-- The evaluator may also unfold definitions. It never stops on a head redex.
stopped : ∀ {Γ t} → head-step Γ t ≡ nothing → Weak t
stopped () beta
stopped () zeta
stopped {Γ} {App f a} done (operator step) with lambdaView f | done
... | isLambda _ _ _ refl | ()
... | other _ | d with head-step Γ f in eq | d
...   | just _ | ()
...   | nothing | _ = stopped eq step

last : ∀ {Γ t v} → Head Γ t v → Weak v
last (stop eq) = stopped eq
last (more _ rest) = last rest

module From (n : Nat) where
  open At 0 n
  open Selection
  open ReplayEvidence.Interface using (resultTerm)

  returned : ∀ {t v} → Γ ⊢ t ∶ var n → Head (env Γ) t v →
             Σ (Selection t) (λ s → v ≡ var (position s))
  returned p h = observe (last h) (preserves (valid 0 n) p h) (agrees h)

  atCaller : ∀ {t Δ σ} (s : Selection t) → Assigns Γ Δ σ →
             In (env Δ) (sub σ t) (σ (position s))
  atCaller s m = substIn _ (Assigns.equations m) (atPosition s)

  check : Nat → (t : Term) → Result (Selection t)
  check k t with WithBudget.replay k Γ (var n) t
  ... | no _ = invalid
  ... | incomplete _ = unfinished
  ... | yes p = expose k (env Γ) t >>= λ e →
    ready (fst (returned (resultTerm p) (Exposed.steps e)))

  -- Only the final lookup has access to the caller's site values.
  Sites : Set → Set
  Sites L = (i : Nat) → i < n → L

  run : ∀ {L} → Nat → Term → Sites L → Result (Key L)
  run k t xs = check k t >>= λ s → ready (local (xs (position s) (inRange s)))

  follows : ∀ {L R} k t (xs : Sites L) (f : L → R) →
            run k t (λ i p → f (xs i p)) ≡ (run k t xs >>= λ a → ready (rename f a))
  follows k t xs f with check k t
  ... | ready _ = refl
  ... | invalid = refl
  ... | unfinished = refl
  ... | unavailable = refl

module Example where
  open From 2
  open import WellFounded using (s≤)
  open import RecordFieldComparison using (done)
  open import FunctionNormalization using (accepted)

  -- In X : U 0, x y : X, expose the local identity, then apply it to x.
  idX = Lam (var 2) (var 3) (var 0)
  body = App (Let (Pi (var 2) (var 3)) idX (var 0)) (var 1)

  sites : ∀ {L} → L → L → Sites L
  sites x y zero _ = y
  sites x y 1 _ = x
  sites x y (suc (suc i)) (s≤ (s≤ ()))

  tooSoon : run 1 body (sites 8 9) ≡ unfinished
  tooSoon = refl

  picksFirst : ∀ {L} (x y : L) → run 2 body (sites x y) ≡ ready (local x)
  picksFirst x y = refl

  -- Beta alone would discard the ill-typed argument and give y.
  bad = App (Lam (var 2) (var 3) (var 1)) (U 0)

  rejected : run 2 bad (sites 8 9) ≡ invalid
  rejected = refl

  noThird : run 2 (var 3) (sites 8 9) ≡ invalid
  noThird = refl

  -- The same body checks as the payload of L in the larger family context.
  injected : Carrier.check (App (Carrier.at 5 4 3 2) body) ≡ done (ready accepted)
  injected = refl
