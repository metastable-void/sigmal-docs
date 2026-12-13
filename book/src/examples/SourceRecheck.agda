{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SourceRecheck where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (Empty; U; equal; Both; both)
open import FunctionTyping using (env; Context; Valid; _⊢_∶_; local; local✓; typeFormed; module Formed;
                                  let′; convert; unique; changeLocal; Assigns; substitute)
open import LocalDefinitions using (raw; In)
open import FunctionChecking using (Judgment; yes; no; incomplete; letParts; definition;
                                    module Requests; module Rules; module ReplayEvidence)
open import FunctionNormalization using (Budget; absurd; module WithBudget; bounded; complete;
                                          exhausted; FiniteTermination)
open ReplayEvidence.Interface using (contextOK; resultTerm)
open import ReplayBudget using (limited; Eventually; after)
open import WellFounded using (reflexive)
open import SourceLets
open import SourceAssignment using (module Alias; Completion; fill; keep; final; mapped; module Proof)
open import SourceBudget using (evaluate; module Sufficient)
open import FamilyConstructors using (Result; ready; invalid; unfinished; unavailable; _>>=_)
import RecordFieldComparison as R
open import UniformFieldLevels using (normal; completed)

-- A well-typed completion rules out rejection, even if inference chooses other annotations.
data Checks (Γ : Context) (T : Term) : R.Result Budget Term → Set where
  pending : ∀ {e} → Checks Γ T (R.stopped e)
  typed : ∀ {t} → Γ ⊢ t ∶ T → Checks Γ T (R.done t)

continue : ∀ {P Γ T} (j : Judgment Budget P) {f : P → R.Result Budget Term} →
           P → (∀ p → Checks Γ T (f p)) → Checks Γ T (R.andThen (R.decision j) f)
continue (incomplete _) _ _ = pending
continue (no absent) p _ = absurd (absent p)
continue (yes p) _ next = next p

wrap : ∀ {Γ T A v B u i r} → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A →
       Γ ⊢ T ∶ U u → In (env Γ) (B [ v ]) T →
       Checks (local Γ A v) B r → Checks Γ T (R.andThen r (λ t → R.done (Let A v t)))
wrap a x _ _ pending = pending
wrap a x h eq (typed p) = typed (convert (let′ a x p) h eq)

data Outcome : Result Term → Set where
  more-steps : Outcome unfinished
  value : ∀ {v} → Outcome (ready v)

module Recheck (k : Nat) where
  open Build (WithBudget.service k) using (extend; body)
  open Rules using (infer; formationOf; checking; validateContext)
  open Requests using (run)

  bindings : ∀ {Γ b t T} (g : Valid Γ) → Completion b t → Γ ⊢ t ∶ T → Checks Γ T (extend g b)
  bindings g final p = typed p
  bindings g (fill {v = v} A rest) p with letParts p
  ... | definition a x (B , y) =
    continue (run (limited k) (infer g v)) (A , x) λ { (C , z) →
    let c = Formed.formation (typeFormed g z) in
    wrap c z (Formed.formation (typeFormed g p)) (unique (let′ (Formed.formation a) x y) p)
      (bindings (local✓ g c z) rest (changeLocal (Formed.formation a) (unique x z) (raw equal) y)) }
  bindings g (keep {A} {v = v} rest) p with letParts p
  ... | definition a x (B , y) =
    continue (run (limited k) (formationOf g (infer g A))) a λ c →
    continue (run (limited k) (checking g c (infer g v))) x λ z →
    wrap (Formed.formation c) z (Formed.formation (typeFormed g p)) (unique (let′ (Formed.formation a) x y) p)
      (bindings (local✓ g (Formed.formation c) z) rest y)

  recheck : ∀ {Γ b t T} → Valid Γ → Completion b t → Γ ⊢ t ∶ T → Checks Γ T (body Γ b)
  recheck {Γ} g s p = continue (run (limited k) (validateContext Γ)) g λ h → bindings h s p

  finish-check : ∀ {Γ T r} → Valid Γ → Checks Γ T r → Outcome (finish r >>= normal k Γ T)
  finish-check g pending = more-steps
  finish-check {Γ} {T} g (typed {t} p) with WithBudget.replay k Γ T t
  ... | no absent = absurd (absent (ReplayEvidence.checked g (typeFormed g p) p))
  ... | incomplete _ = more-steps
  ... | yes q with bounded k (contextOK q) (resultTerm q)
  ...   | complete _ = value
  ...   | exhausted _ = more-steps

  no-error : ∀ {Γ b t T} → Valid Γ → Completion b t → Γ ⊢ t ∶ T → Outcome (evaluate k Γ T b)
  no-error g s p = finish-check g (recheck g s p)

-- Transferring the typing judgment does not require computing the producer's value.
no-rejection : ∀ i k Γ Δ σ T b {t} → Valid Δ → Assigns Γ Δ σ →
               Using.elaborate i Γ b ≡ ready t → Γ ⊢ t ∶ T →
               Outcome (evaluate k Δ (sub σ T) (assign σ b))
no-rejection i k Γ Δ σ T b h m eq p =
  Recheck.no-error k h (mapped σ (Proof.elaborated (WithBudget.service i) Γ b eq)) (substitute m p)

impossible : ∀ {r} → Outcome r → r ≡ invalid → Empty
impossible more-steps ()
impossible value ()

-- A returned value witnesses that filling the omitted annotations was possible.
witness : ∀ k Γ T b {v} → evaluate k Γ T b ≡ ready v →
          Σ Term λ t → Both (Completion b t) (Γ ⊢ t ∶ T)
witness k Γ T b with Using.elaborate k Γ b in eq
... | invalid = λ ()
... | unfinished = λ ()
... | unavailable = λ ()
... | ready t = λ ok → t , both (Proof.elaborated (WithBudget.service k) Γ b eq)
                                 (Rules.left (completed k Γ T t ok))

eventually : FiniteTermination → ∀ {Γ T b t} → Valid Γ → Completion b t → Γ ⊢ t ∶ T →
             Σ Term λ w → Eventually (λ k → evaluate k Γ T b ≡ ready w)
eventually h {Γ} {T} {b} g s p with Sufficient.all-inputs h Γ T b
... | R.done w , holds = w , holds
... | R.invalid , after n holds =
  absurd (impossible (Recheck.no-error n g s p) (holds n (reflexive n)))

module Examples where
  open import FunctionTyping using (param; nil; nil✓; param✓; universe′; variable′;
                                    hereP; hereD; skipP; skipD)
  open import LocalDefinitions using (pastVar)

  alias-context : Valid Alias.Δ
  alias-context = param✓ (local✓ (param✓ nil✓ (universe′ 0)) (universe′ 0) (variable′ hereP))
                         (variable′ (skipD hereP))

  producer-term : Alias.Γ ⊢ Alias.original ∶ var 1
  producer-term = let′ (variable′ (skipP hereP)) (variable′ hereP) (variable′ hereD)

  checked-alias : ∀ k → Outcome (evaluate k Alias.Δ (var 1) (assign var Alias.body))
  checked-alias k = no-rejection 1 k Alias.Γ Alias.Δ var (var 1) Alias.body
    alias-context Alias.mapping Alias.source producer-term

  -- The converse fails. Mapping both A and C to B hides an error in z : C = x.
  Γ = param (param (param nil (U 0)) (U 0)) (var 1)
  Δ = param (param nil (U 0)) (var 0)
  collapse = consSub (var 0) (λ _ → var 1)

  assignment : Assigns Γ Δ collapse
  Assigns.typed assignment hereP = variable′ hereP
  Assigns.typed assignment (skipP hereP) = variable′ (skipP hereP)
  Assigns.typed assignment (skipP (skipP hereP)) = variable′ (skipP hereP)
  Assigns.typed assignment (skipP (skipP (skipP ())))
  Assigns.equations assignment (pastVar (pastVar (pastVar ())))

  claim = written (var 1) (var 0) (return′ (var 0))

  producer : evaluate 1 Γ (var 1) claim ≡ invalid
  producer = refl

  producer-context : Valid Γ
  producer-context = param✓ (param✓ (param✓ nil✓ (universe′ 0)) (universe′ 0))
                            (variable′ (skipP hereP))

  no-completion : ∀ {t} → Completion claim t → Γ ⊢ t ∶ var 1 → Empty
  no-completion s p = impossible (Recheck.no-error 1 producer-context s p) producer

  consumer : evaluate 1 Δ (collapse 1) (assign collapse claim) ≡ ready (var 0)
  consumer = refl
