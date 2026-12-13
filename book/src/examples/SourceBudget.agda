{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SourceBudget where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (Empty; U)
open import FunctionTyping using (Context; nil; Valid; env; local✓; _⊢_∶_; typeFormed; module Formed; let′; universe′; letValue)
open import FunctionChecking using (yes; no; incomplete; module Rules; module Requests; module ReplayEvidence)
open import FunctionNormalization using
  (FiniteTermination; Terminates; allSteps; normalize; NormalAt; bounded; sufficientBudget; extendBudget;
   complete; exhausted; Budget; outcome; accepted; module WithBudget; module DecideTypes; liftDecision; absurd)
open import ReplayBudget using (Eventually; after; mapAt; bothAt; limited; padding; run-extends;
                                proved; refuted; Settled; module Stability)
open import WellFounded using (_≤_; reflexive)
open import FamilyConstructors using (Result; ready; invalid; unfinished; _>>=_)
open import UniformFieldLevels using (normal)
open ReplayEvidence.Interface using (contextOK; resultTerm)
open import RecordComparisonBudget using (embed; embed-self; Replays; chain; keep-done; module Extension)
                                   renaming (module Sufficient to Plans)
import RecordFieldComparison as R
open R using (Normalizer) renaming (module Using to Run)
open import SourceLets using (Body; return′; inferred; written; module Using; module Build; finish)

Final : Result Term → Set
Final x = x ≡ unfinished → Empty

-- Each binding uses the evidence obtained for the preceding bindings.
module Replay {E} (source : Normalizer E) (dest : Nat → Normalizer Budget)
  (plans : ∀ {P} (p : Requests.Plan P) →
    Replays (Run.inspect source p) (λ k → Run.inspect (dest k) p)) where

  extend : ∀ {Γ} (g : Valid Γ) b →
    Replays (Build.extend source g b) (λ k → Build.extend (dest k) g b)
  extend g (return′ t) = keep-done t
  extend g (inferred v b) =
    chain (plans (Rules.infer g v)) λ { (A , x) →
    chain (extend (local✓ g (Formed.formation (typeFormed g x)) x) b) λ t → keep-done (Let A v t) }
  extend g (written A v b) =
    chain (plans (Rules.formationOf g (Rules.infer g A))) λ a →
    chain (plans (Rules.checking g a (Rules.infer g v))) λ x →
    chain (extend (local✓ g (Formed.formation a) x) b) λ t → keep-done (Let A v t)

  body : ∀ Γ b → Replays (Build.body source Γ b) (λ k → Build.body (dest k) Γ b)
  body Γ b = chain (plans (Rules.validateContext Γ)) λ g → extend g b

preserveBody : ∀ b k → b ≤ k → ∀ Γ v (d : R.Result Empty Term) →
               Build.body (WithBudget.service b) Γ v ≡ embed d →
               Build.body (WithBudget.service k) Γ v ≡ embed d
preserveBody b k le Γ v d ok with Replay.body (WithBudget.service b) (λ _ → WithBudget.service k)
                                  (Extension.plans b k le) Γ v d ok
... | after n all = all n (reflexive n)

persists : ∀ b k → b ≤ k → ∀ Γ v → Final (Using.elaborate b Γ v) →
           Using.elaborate k Γ v ≡ Using.elaborate b Γ v
persists b k le Γ v with Build.body (WithBudget.service b) Γ v in old
... | R.invalid = λ _ → cong finish (preserveBody b k le Γ v R.invalid old)
... | R.done t = λ _ → cong finish (preserveBody b k le Γ v (R.done t) old)
... | R.stopped _ = λ proved → absurd (proved refl)

-- Every reduction of the initializer lifts to a reduction inside the let.
typedTermination : FiniteTermination → ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → Terminates (env Γ) t
typedTermination all {Γ} {t} {A} g p =
  extract (all g (let′ (Formed.formation (typeFormed g p)) p (universe′ 0)))
  where
  extract : ∀ {v} → Terminates (env Γ) (Let A v (U 0)) → Terminates (env Γ) v
  extract (allSteps steps) = allSteps (λ r → extract (steps (letValue r)))

settled-at : ∀ {P} {b k} → b ≤ k → (q : Requests.Plan P) → ∀ {d} →
             Requests.run (limited b) q ≡ d → Settled d → Requests.run (limited k) q ≡ d
settled-at {b = b} {k} le q refl ok = run-extends b k le q ok

more : ∀ {Γ t A} b k → b ≤ k → (g : Valid Γ) (p : Γ ⊢ t ∶ A) (a : NormalAt Γ t A) →
       bounded b g p ≡ complete a → bounded k g p ≡ complete a
more b k le g p a ok with padding le
... | n , refl = extendBudget b n g p a ok

stable : ∀ b k → b ≤ k → ∀ Γ T t → Final (normal b Γ T t) → normal k Γ T t ≡ normal b Γ T t
stable b k le Γ T t with WithBudget.replay b Γ T t in old
... | incomplete _ = λ completed → absurd (completed refl)
... | no _ rewrite settled-at le (Rules.replay Γ T t) old refuted = λ _ → refl
... | yes p rewrite settled-at le (Rules.replay Γ T t) old proved
  with bounded b (contextOK p) (resultTerm p) in value
...   | exhausted _ = λ completed → absurd (completed refl)
...   | complete a rewrite more b k le (contextOK p) (resultTerm p) a value = λ _ → refl

evaluate : Nat → Context → Term → Body → Result Term
evaluate k Γ T v = Using.elaborate k Γ v >>= normal k Γ T

preserve : ∀ b k → b ≤ k → ∀ Γ T v →
           Final (evaluate b Γ T v) → evaluate k Γ T v ≡ evaluate b Γ T v
preserve b k le Γ T v ok =
  cong (λ x → x >>= normal k Γ T) (persists b k le Γ v finished) ∙ follow (Using.elaborate b Γ v) ok
  where
  finished : Final (Using.elaborate b Γ v)
  finished eq = ok (cong (λ x → x >>= normal b Γ T) eq)
  follow : ∀ r → Final (r >>= normal b Γ T) → (r >>= normal k Γ T) ≡ (r >>= normal b Γ T)
  follow (ready t) = stable b k le Γ T t
  follow invalid _ = refl
  follow unfinished _ = refl
  follow FamilyConstructors.unavailable _ = refl

-- A sufficient allowance exists separately for each fixed input.
Settles : (Nat → Result Term) → Set
Settles f = Σ (R.Result Empty Term) λ d → Eventually (λ k → f k ≡ finish d)

module Sufficient (termination : FiniteTermination) where
  module Full = DecideTypes termination
  open Stability termination using (replay-budget)

  module Prefix = Replay Full.unlimited WithBudget.service (Plans.plans termination)

  bindings : ∀ Γ v → let d = Build.body Full.unlimited Γ v in
    Eventually (λ k → Using.elaborate k Γ v ≡ finish (embed {Budget} d))
  bindings Γ v = mapAt (Prefix.body Γ v _ (sym (embed-self _))) λ k eq → cong finish eq

  normals : ∀ Γ T t → Settles (λ k → normal k Γ T t)
  normals Γ T t with Full.replay Γ T t in ref
  ... | no absent = R.invalid , mapAt (replay-budget Γ T t) λ k same →
    failed k (same ∙ cong liftDecision ref)
    where
    failed : ∀ k → WithBudget.replay k Γ T t ≡ no absent → normal k Γ T t ≡ invalid
    failed k eq rewrite eq = refl
  ... | yes p with sufficientBudget (contextOK p) (resultTerm p)
                     (typedTermination termination (contextOK p) (resultTerm p))
  ...   | b , ok = R.done (NormalAt.value nf) ,
    bothAt (replay-budget Γ T t) enough (λ k same value → computed k (same ∙ cong liftDecision ref) value)
    where
    g = contextOK p
    x = resultTerm p
    nf = normalize g x (typedTermination termination g x)
    enough : Eventually (λ k → bounded k g x ≡ complete nf)
    enough = after b (λ k le → more b k le g x nf ok)
    computed : ∀ k → WithBudget.replay k Γ T t ≡ yes p → bounded k g x ≡ complete nf →
               normal k Γ T t ≡ ready (NormalAt.value nf)
    computed k checked evaluated rewrite checked | evaluated = refl

  combine : ∀ Γ T v (d : R.Result Empty Term) →
            Eventually (λ k → Using.elaborate k Γ v ≡ finish (embed {Budget} d)) →
            Settles (λ k → evaluate k Γ T v)
  combine Γ T v R.invalid e = R.invalid , mapAt e (λ k eq → cong (λ r → r >>= normal k Γ T) eq)
  combine Γ T v (R.done t) e with normals Γ T t
  ... | d , doneAt = d , bothAt e doneAt (λ k eq rest → cong (λ r → r >>= normal k Γ T) eq ∙ rest)

  all-inputs : ∀ Γ T v → Settles (λ k → evaluate k Γ T v)
  all-inputs Γ T v = combine Γ T v (Build.body Full.unlimited Γ v) (bindings Γ v)

-- The type check needs no reduction. Computing the result still contracts a let.
module Example where
  body = inferred (U 0) (return′ (U 0))
  term = Let (U 1) (U 0) (U 0)

  elaborated : Using.elaborate 0 nil body ≡ ready term
  elaborated = refl

  checked : outcome (WithBudget.replay 0 nil (U 1) term) ≡ accepted
  checked = refl

  pending : evaluate 0 nil (U 1) body ≡ unfinished
  pending = refl

  computed : evaluate 1 nil (U 1) body ≡ ready (U 0)
  computed = refl
