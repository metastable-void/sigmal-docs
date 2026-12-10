{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProfileAssumptions where

open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (unfold)
open import FunctionTerms public using () renaming (consSub to extend)
open import FunctionTyping
import FunctionNormalization as Normalization
open Normalization using (outcome; accepted; rejected)
open Normalization.WithBudget 3 using (replay)

-- Add an opaque assumption and give its checked meaning in the base context.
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
assignment (add w _ x) = assignParam (assignment w) x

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
  open import FunctionConversion using (Empty)
  open Normalization using (absurd; Terminates)
  open import TranslatedTyping using (TargetNormalization; sourceNormalization)
  import FunctionSelectors as Selectors

  noValue : ∀ u {t} → Selectors.arguments u 0 ⊢ t ∶ var 0 →
            Terminates (env (Selectors.arguments u 0)) t → Empty
  noValue u p sn with Selectors.At.selection u 0 p sn
  ... | Selectors.At.selects _ () _

  opened : ∀ {t} → nil ⊢ t ∶ choiceType → oneType ⊢ App (ren suc t) (var 0) ∶ var 0
  opened p = apply′ (renameTyped weakenP p) (variable′ hereP)

  noClosedChoice : TargetNormalization → ∀ {t} → nil ⊢ t ∶ choiceType → Empty
  noClosedChoice target p = noValue 0 use (sourceNormalization target oneType✓ use)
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

  -- Give a purported fixed-point operator the identity on a fresh type.
  fixType : Nat → Term
  fixType u = Pi (U u) (Pi smallIdentityType (var 1))

  noClosedFix : ∀ u {t} → TargetNormalization → nil ⊢ t ∶ fixType u → Empty
  noClosedFix u {t} target p = noValue u call (sourceNormalization target (Selectors.valid u 0) call)
    where
      idX = Lam (var 0) (var 1) (var 0)
      call : Selectors.arguments u 0 ⊢ App (App (ren suc t) (var 0)) idX ∶ var 0
      call = apply′ (apply′ (renameTyped weakenP p) (variable′ hereP))
                    (lambda (variable′ hereP) (variable′ (skipP hereP)) (variable′ hereP))

  noFixWithWitnesses : ∀ u {Γ ρ σ t} → TargetNormalization → Witnesses nil Γ ρ σ →
                       Γ ⊢ t ∶ fixType u → Empty
  noFixWithWitnesses u target w p = noClosedFix u target (originalClaim w (fixType u) p)

  fixUniverse : outcome (replay nil (U 1) (fixType 0)) ≡ accepted
  fixUniverse = refl

  tooSmall : outcome (replay nil (U 0) (fixType 0)) ≡ rejected
  tooSmall = refl

  assumeFix : outcome (replay (param nil (fixType 0)) (fixType 0) (var 0)) ≡ accepted
  assumeFix = refl

  chooseFromFix = Lam (fixType 0) choiceType
    (Lam (U 0) (var 0) (App (App (var 1) (var 0)) (Lam (var 0) (var 1) (var 0))))

  conditionalChoice : outcome (replay nil (Pi (fixType 0) choiceType) chooseFromFix) ≡ accepted
  conditionalChoice = refl

  returnsFunction = Lam (U 0) (Pi smallIdentityType (var 1))
    (Lam smallIdentityType (var 1) (var 0))

  wrongBody : outcome (replay nil (fixType 0) returnsFunction) ≡ rejected
  wrongBody = refl

-- At a single inhabited carrier, the equation matters even when the type is inhabited.
module BooleanFixedPoint where
  open import Agda.Builtin.Bool using (Bool; true; false)

  flip : Bool → Bool
  flip true = false
  flip false = true

  noFixedBit : (b : Bool) → b ≡ flip b → Void
  noFixedBit false ()
  noFixedBit true ()

  pickFalse : (Bool → Bool) → Bool
  pickFalse _ = false

  noSolver : (pick : (Bool → Bool) → Bool) →
             ((g : Bool → Bool) → pick g ≡ g (pick g)) → Void
  noSolver pick law = noFixedBit (pick flip) (law flip)
