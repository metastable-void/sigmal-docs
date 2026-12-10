{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProfileAssumptions where

open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (pastVar; unfold)
open import FunctionTyping
import FunctionNormalization as Normalization
open Normalization using (outcome; accepted; rejected)
open Normalization.WithBudget 3 using (replay)

-- Add an opaque assumption and give its checked meaning in the base context.
extend : Term → Sub → Sub
extend t σ zero = t
extend t σ (suc i) = σ i

data Witnesses (Δ : Context) : Context → Ren → Sub → Set where
  base : Valid Δ → Witnesses Δ Δ (λ i → i) var
  add : ∀ {Γ ρ σ A i t} → Witnesses Δ Γ ρ σ →
        Γ ⊢ A ∶ U i → Δ ⊢ t ∶ sub σ A →
        Witnesses Δ (param Γ A) (λ j → suc (ρ j)) (extend t σ)

assignment : ∀ {Δ Γ ρ σ} → Witnesses Δ Γ ρ σ → Assigns Γ Δ σ
Assigns.typed (assignment (base _)) {A = A} p
  rewrite subId var (λ _ → refl) A = variable′ p
Assigns.equations (assignment (base _)) {v = v} p
  rewrite subId var (λ _ → refl) v = unfold p
Assigns.typed (assignment (add {σ = σ} {A} {t = t} w _ x)) hereP
  rewrite subRen (extend t σ) suc σ (λ _ → refl) A = x
Assigns.typed (assignment (add {σ = σ} {t = t} w _ _)) (skipP {B = B} p)
  rewrite subRen (extend t σ) suc σ (λ _ → refl) B = Assigns.typed (assignment w) p
Assigns.equations (assignment (add {σ = σ} {t = t} w _ _)) (pastVar {v = v} p)
  rewrite subRen (extend t σ) suc σ (λ _ → refl) v = Assigns.equations (assignment w) p

-- Every variable of the original context retains its meaning.
originalVariable : ∀ {Δ Γ ρ σ} → Witnesses Δ Γ ρ σ → ∀ i → σ (ρ i) ≡ var i
originalVariable (base _) i = refl
originalVariable (add w _ _) i = originalVariable w i

originalClaim : ∀ {Δ Γ ρ σ t} (w : Witnesses Δ Γ ρ σ) (C : Term) →
                Γ ⊢ t ∶ ren ρ C → Δ ⊢ sub σ t ∶ C
originalClaim {Δ} {Γ} {ρ} {σ} {t} w C proof = restore (substitute (assignment w) proof)
  where
    restore : Δ ⊢ sub σ t ∶ sub σ (ren ρ C) → Δ ⊢ sub σ t ∶ C
    restore p rewrite subRen σ ρ var (originalVariable w) C | subId var (λ _ → refl) C = p

-- T : U 2, x : T. Interpreting T as U 1 makes U 0 a witness for x.
two = param (param nil (U 2)) (var 0)
twoMeanings : Witnesses nil two (λ i → suc (suc i)) (extend (U 0) (extend (U 1) var))
twoMeanings = add (add (base nil✓) (universe′ 2) (universe′ 1)) (variable′ hereP) (universe′ 0)

resultAtChosenType : nil ⊢ U 0 ∶ U 1
resultAtChosenType = substitute (assignment twoMeanings) (variable′ hereP)

-- The identity has a witness even when clients see only its type.
idType = Pi (U 0) smallIdentityType
opaqueId = param nil idType

realizedId : Witnesses nil opaqueId suc (extend poly var)
realizedId = add (base nil✓) (product (universe′ 0)
  (product (variable′ hereP) (variable′ (skipP hereP)))) polyChecked

recoverIdentity : nil ⊢ poly ∶ idType
recoverIdentity = originalClaim realizedId idType (variable′ hereP)

-- Ask whether a type E and its image under a type-level identity convert.
-- In each context E : U 0, x : E, I : U 0 -> U 0.
typeMap = Pi (U 0) (U 0)
idMap = Lam (U 0) (U 0) (var 0)
inputs = param oneType (var 0)
mapped = App (var 0) (var 2)

opaqueApplication : outcome (replay (param inputs typeMap) mapped (var 1)) ≡ rejected
opaqueApplication = refl

knownApplication : outcome (replay (local inputs typeMap idMap) mapped (var 1)) ≡ accepted
knownApplication = refl

-- A universal inhabitant is well-formed as a premise. Applying it still depends on the premise.
choiceType = Pi (U 0) (var 0)
conditional : outcome (replay (param oneType choiceType) (var 1)
                        (App (var 0) (var 1))) ≡ accepted
conditional = refl

data Void : Set where
contradiction : ((A : Set) → A) → Void
contradiction choose = choose Void

-- Each smaller signature has a model. These two choices of T cannot be combined.
module JointSignature where
  open import Agda.Builtin.Unit using (⊤; tt)

  witness : ⊤
  witness = tt

  refute : Void → Void
  refute e = e

  incompatible : (T : Set) → T → (T → Void) → Void
  incompatible T x reject = reject x

-- The only variable in this context is a type X : U 0.
module NoUniversalInhabitant where
  open import FunctionConversion using (One; Empty; equal; inside; here; contractApp; contractLet)
  open import LocalDefinitions using (In; raw; reverse; trans)
  open import FunctionNormalization using (Finished; finished; sortShape; piShape; absurd;
                                           Terminates; allSteps; advance; halt; next)
  open import TranslatedTyping using (TargetNormalization; sourceNormalization)

  Normal : Term → Set
  Normal t = ∀ {u} → One t u → Empty

  data Shape : Term → Term → Set where
    typeTerm : ∀ {t T} i → In (env oneType) T (U i) → Shape t T
    functionTerm : ∀ {A B b T} → In (env oneType) T (Pi A B) → Shape (Lam A B b) T

  retag : ∀ {t T V} → In (env oneType) T V → Shape t T → Shape t V
  retag e (typeTerm i t) = typeTerm i (trans (reverse e) t)
  retag e (functionTerm f) = functionTerm (trans (reverse e) f)

  sortIsNotPi : ∀ {i A B} → In (env oneType) (Pi A B) (U i) → Empty
  sortIsNotPi {i} eq with piShape {t = U i} (finished (λ { (inside ()) }) refl) (reverse eq)
  ... | ()

  classify : ∀ {t T} → Normal t → oneType ⊢ t ∶ T → Shape t T
  classify n (variable′ hereP) = typeTerm 0 (raw equal)
  classify n (variable′ (skipP ()))
  classify n (universe′ i) = typeTerm (suc i) (raw equal)
  classify n (product {i = i} {j} _ _) = typeTerm (maxN i j) (raw equal)
  classify n (lambda _ _ _) = functionTerm (raw equal)
  classify n (apply′ f _) with classify (λ step → n (inside (here step))) f
  ... | typeTerm i eq = absurd (sortIsNotPi eq)
  ... | functionTerm _ = absurd (n contractApp)
  classify n (let′ _ _ _) = absurd (n contractLet)
  classify n (convert p _ eq) = retag eq (classify n p)

  X-normal : Finished (env oneType) (var 0)
  X-normal = finished (λ ()) refl

  noNormalX : ∀ {t} → Normal t → oneType ⊢ t ∶ var 0 → Empty
  noNormalX n p with classify n p
  ... | typeTerm i e with sortShape X-normal e
  ...   | ()
  noNormalX n p | functionTerm e with piShape X-normal e
  ...   | ()

  noX : ∀ {t} → oneType ⊢ t ∶ var 0 → Terminates (env oneType) t → Empty
  noX {t} p (allSteps smaller) with next (env oneType) t
  ... | halt done = noNormalX (Finished.normal done) p
  ... | advance step = noX (preserve oneType✓ p step) (smaller step)

  opened : ∀ {t} → nil ⊢ t ∶ choiceType → oneType ⊢ App (ren suc t) (var 0) ∶ var 0
  opened p = apply′ (renameTyped weakenP p) (variable′ hereP)

  noClosedChoice : TargetNormalization → ∀ {t} → nil ⊢ t ∶ choiceType → Empty
  noClosedChoice target p = noX use (sourceNormalization target oneType✓ use)
    where use = opened p

  noChoiceWithWitnesses : ∀ {Γ ρ σ t} → TargetNormalization → Witnesses nil Γ ρ σ →
                          Γ ⊢ t ∶ choiceType → Empty
  noChoiceWithWitnesses target w proof = noClosedChoice target (originalClaim w choiceType proof)

  module Replay (target : TargetNormalization) where
    open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence)
    open ReplayEvidence using (Interface)
    open Normalization using (Budget; liftDecision; module WithBudget)
    open import TranslatedTyping using (finiteNormalization)
    open import ReplayBudget using (Eventually; mapAt; module Stability)
    module Runs = Stability (finiteNormalization target)

    verdict : ∀ {t} (d : Decide (Interface nil choiceType t)) →
              outcome (liftDecision {Budget} d) ≡ rejected
    verdict (yes entry) = absurd (noClosedChoice target (Interface.resultTerm entry))
    verdict (no _) = refl
    verdict (incomplete ())

    rejects : ∀ t → Eventually (λ k → outcome (WithBudget.replay k nil choiceType t) ≡ rejected)
    rejects t = mapAt (Runs.replay-budget nil choiceType t)
      (λ k eq → cong outcome eq ∙ verdict (Runs.Full.replay nil choiceType t))

  self-as-value : outcome (replay nil choiceType (Lam (U 0) (var 0) (var 0))) ≡ rejected
  self-as-value = refl

  ordinary-identity : outcome (replay nil idType poly) ≡ accepted
  ordinary-identity = refl
