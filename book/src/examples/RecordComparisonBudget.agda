{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordComparisonBudget where

open import Agda.Builtin.Bool using (true; false)
open import FunctionTerms
open import FunctionConversion using (Empty)
open import FunctionTyping using (Valid; Formed; atLevel; param✓)
open import FunctionChecking using (Judgment; Decide; yes; no; incomplete; module Requests; module Rules)
open import FunctionNormalization using (FiniteTermination; Budget; Work; complete; exhausted; liftDecision;
                                          module WithBudget; module DecideTypes)
open import RecordFieldComparison
open import ReplayBudget using (Eventually; after; mapAt; bothAt; limited; Settled; proved; refuted;
                                extend-normal; run-extends; module Stability)
open import WellFounded using (_≤_; reflexive)

embed : ∀ {E P} → Result Empty P → Result E P
embed invalid = invalid
embed (done p) = done p

-- Only completed results constrain a subsequent run. The destination
-- can increase its allowance before it reaches the same next field.
Replays : ∀ {E P} → Result E P → (Nat → Result Budget P) → Set
Replays {P = P} x ys = (d : Result Empty P) → x ≡ embed d → Eventually (λ k → ys k ≡ embed d)

keep-done : ∀ {E P} (p : P) → Replays (done {E} p) (λ _ → done p)
keep-done p (done .p) refl = after 0 (λ _ _ → refl)

keep-invalid : ∀ {E P} → Replays (invalid {E} {P}) (λ _ → invalid)
keep-invalid invalid refl = after 0 (λ _ _ → refl)

chain : ∀ {E P Q} {x : Result E P} {ys : Nat → Result Budget P}
        {f : P → Result E Q} {fs : Nat → P → Result Budget Q} →
        Replays x ys → (∀ p → Replays (f p) (λ k → fs k p)) →
        Replays (andThen x f) (λ k → andThen (ys k) (fs k))
chain {x = stopped _} _ _ invalid ()
chain {x = stopped _} _ _ (done _) ()
chain {x = invalid} {fs = fs} prior _ invalid refl =
  mapAt (prior invalid refl) (λ k same → cong (λ t → andThen t (fs k)) same)
chain {x = done p} {fs = fs} prior later d eq =
  bothAt (prior (done p) refl) (later p d eq) λ k same rest →
    cong (λ t → andThen t (fs k)) same ∙ rest

module Replay {E} (source : Normalizer E) (dest : Nat → Normalizer Budget)
  (judgments : ∀ {P} (p : Requests.Plan P) →
    Replays (Using.inspect source p) (λ k → Using.inspect (dest k) p))
  (normals : ∀ {Γ t} (g : Valid Γ) (a : Formed Γ t) →
    Replays (normalValue (source g a)) (λ k → normalValue (dest k g a))) where

  check : ∀ {Γ} (g : Valid Γ) earlier fs →
    Replays (Using.check source g earlier fs) (λ k → Using.check (dest k) g earlier fs)
  check g earlier [] = keep-done end
  check g earlier (labelled label A ∷ fs) with contains label earlier
  ... | true = keep-invalid
  ... | false = chain (judgments (Rules.formationOf g (Rules.infer g A))) λ { (atLevel i p) →
    chain (check (param✓ g p) (label ∷ earlier) fs) λ tail → keep-done (bind label (atLevel i p) tail) }

  collect : ∀ {Γ} (g : Valid Γ) earlier (t : Telescope Γ) →
    Replays (Using.collect source g earlier t) (λ k → Using.collect (dest k) g earlier t)
  collect g earlier end = keep-done []
  collect g earlier (bind label a@(atLevel _ p) tail) =
    chain (normals g a) λ t →
    chain (collect (param✓ g p) (label ∷ earlier) tail) λ fs →
    keep-done (labelled label (ren (references earlier) t) ∷ fs)

  keys-match : ∀ {Γ} (g : Valid Γ) a b l r →
    Replays (Using.byKeys source g a b l r) (λ k → Using.byKeys (dest k) g a b l r)
  keys-match g a b true true =
    chain (collect g [] a) λ xs → chain (collect g [] b) λ ys → keep-done (allMatch xs ys)
  keys-match g a b true false = keep-done false
  keys-match g a b false r = keep-done false

  fields : ∀ Γ xs ys → Replays (Using.compareFields source Γ xs ys)
                               (λ k → Using.compareFields (dest k) Γ xs ys)
  fields Γ xs ys =
    chain (judgments (Rules.validateContext Γ)) λ g →
    chain (check g [] xs) λ left → chain (check g [] ys) λ right →
    keys-match g left right (included (keys xs) (keys ys)) (included (keys ys) (keys xs))

decision-lift : ∀ {E P} (d : Decide P) → decision (liftDecision {E} d) ≡ embed (decision d)
decision-lift (yes _) = refl
decision-lift (no _) = refl

embed-self : ∀ {P} (d : Result Empty P) → embed d ≡ d
embed-self invalid = refl
embed-self (done _) = refl

module Sufficient (termination : FiniteTermination) where
  module Full = DecideTypes termination
  open Stability termination using (full; plan-budget; normal; bounded-normal; full-normal)

  plans : ∀ {P} (p : Requests.Plan P) →
    Replays (Using.inspect Full.unlimited p) (λ k → Using.inspect (WithBudget.service k) p)
  plans p d eq = mapAt (plan-budget p) λ k same →
    cong decision same ∙ (decision-lift (Requests.run full p) ∙ cong embed (eq ∙ embed-self d))

  values : ∀ {Γ t} (g : Valid Γ) (a : Formed Γ t) →
    Replays (normalValue (Full.unlimited g a)) (λ k → normalValue (WithBudget.service k g a))
  values g a d eq = mapAt (bounded-normal g a) λ k same →
    cong normalValue same ∙ cong embed (sym (cong normalValue (full-normal g a)) ∙ (eq ∙ embed-self d))

  all-fields : ∀ Γ xs ys → let d = Using.compareFields Full.unlimited Γ xs ys in
    Eventually (λ k → compare k Γ xs ys ≡ embed d)
  all-fields Γ xs ys = Replay.fields Full.unlimited WithBudget.service plans values Γ xs ys _
    (sym (embed-self _))

-- Persistence uses no termination premise. Replay the completed path
-- at a fixed larger allowance, represented by a constant destination.
module Extension (b k : Nat) (le : b ≤ k) where
  settled : ∀ {P} (j : Judgment Budget P) (d : Result Empty P) → decision j ≡ embed d → Settled j
  settled (yes _) _ _ = proved
  settled (no _) _ _ = refuted
  settled (incomplete _) invalid ()
  settled (incomplete _) (done _) ()

  plans : ∀ {P} (p : Requests.Plan P) →
    Replays (Using.inspect (WithBudget.service b) p) (λ _ → Using.inspect (WithBudget.service k) p)
  plans p d eq = after 0 λ _ _ →
    cong decision (run-extends b k le p (settled (Requests.run (limited b) p) d eq)) ∙ eq

  values : ∀ {Γ t} (g : Valid Γ) (a : Formed Γ t) →
    Replays (normalValue (WithBudget.service b g a)) (λ _ → normalValue (WithBudget.service k g a))
  values g a d with WithBudget.service b g a in old
  ... | complete ans = λ eq → after 0 λ _ _ → cong normalValue (extend-normal b k g a ans le old) ∙ eq
  ... | exhausted _ with d
  ...   | invalid = λ ()
  ...   | done _ = λ ()

  persists : ∀ Γ xs ys d → compare b Γ xs ys ≡ embed d → compare k Γ xs ys ≡ embed d
  persists Γ xs ys d finished with Replay.fields (WithBudget.service b) (λ _ → WithBudget.service k)
                                    plans values Γ xs ys d finished
  ... | after n all = all n (reflexive n)

module Order where
  open import FunctionConversion using (U)
  open import FunctionTyping using (nil; local; param)

  -- S := U 0, X : S. Establishing that X is a type unfolds S.
  Γ = param (local nil (U 1) (U 0)) (var 0)
  slow = labelled 0 (var 0) ∷ []
  bad = labelled 0 (var 8) ∷ []

  left-stops : compare 0 Γ slow bad ≡ pending
  left-stops = refl

  right-first : compare 0 Γ bad slow ≡ invalid
  right-first = refl

  both-settle : ∀ k → 1 ≤ k → compare k Γ slow bad ≡ invalid
  both-settle k le = Extension.persists 1 k le Γ slow bad invalid refl

  unequal-keys-still-need-formation : compare 0 Γ slow [] ≡ pending
  unequal-keys-still-need-formation = refl

  different : ∀ k → 1 ≤ k → compare k Γ slow [] ≡ done false
  different k le = Extension.persists 1 k le Γ slow [] (done false) refl

  transparent : ∀ k → 2 ≤ k → compare k Cases.Γ Cases.left Cases.right ≡ done true
  transparent k le = Extension.persists 2 k le Cases.Γ Cases.left Cases.right (done true) refl
