{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EquivalentImages where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (fst; snd; _,_)
open import RawTerms true
open import RawConversion true using (equal; U)
open import RawExchange true using (Converts; reduces)
open import RawDefinitions true using (Env; expand; renameAll; atVariables; expandShift; assume; define)
open import RawTyping true using (Context; env; param; local; Lookup; hereP; skipP; hereD; skipD;
  module Substitution)
open import DeclarationCode using (Code; index; module Rename; module Substitute)
open import CheckedCodes using (Encoded; module Encoding)
open import NestedConversion using (Meets; fromCodes; toCodes)
open import NestedApplications using (In; reverse; compose)
open import NestedTyping using (Valid; param✓; local✓; _⊢_∶_; variable′; atLevel)
open import NestedTransport using (Gives; giveP; giveD; giveEq; raisedImage; renameTyped; weakerP; weakerD)
open import NestedReduction using (validType)
open Encoding In using (encode)

record Pair (t u : Term) : Set where
  constructor pair
  field
    a b : Term
    left : Code t a
    right : Code u b
    agrees : Converts a b

  meets : Meets t u
  meets = fromCodes left right agrees

open Pair

weaken : ∀ {t u} → Pair t u → Pair (ren suc t) (ren suc u)
weaken p = pair _ _ (Rename.term {suc} refl (left p)) (Rename.term {suc} refl (right p))
  (renameAll suc (agrees p))

-- A transparent binding can have different bodies in the two contexts.
Images : Env → Sub → Env → Sub → Set
Images E σ F τ = ∀ i → Pair (sub (expand E) (σ i)) (sub (expand F) (τ i))

apply : ∀ {E σ F τ} → Images E σ F τ → ∀ t → Encoded t →
        Pair (sub (expand E) (sub σ t)) (sub (expand F) (sub τ t))
apply {E} {σ} {F} {τ} h t (c , p)
  rewrite subSub (expand E) σ (λ i → sub (expand E) (σ i)) (λ _ → refl) t
        | subSub (expand F) τ (λ i → sub (expand F) (τ i)) (λ _ → refl) t =
  pair _ _ (Substitute.term (λ i → left (h i)) p) (Substitute.term (λ i → right (h i)) p)
       (atVariables (λ i → a (h i)) (λ i → b (h i)) (λ i → agrees (h i)) c)

underP : ∀ {E σ F τ} → Images E σ F τ →
         Images (assume E) (liftS inner σ) (assume F) (liftS inner τ)
underP h zero = pair _ _ index index (reduces equal)
underP {E} {σ} {F} {τ} h (suc i)
  rewrite raisedImage (expand E) (σ i) | raisedImage (expand F) (τ i) = weaken (h i)

underD : ∀ {E σ F τ} → Images E σ F τ → ∀ v → Encoded v →
         Images (define E (sub σ v)) (liftS inner σ) (define F (sub τ v)) (liftS inner τ)
underD {E} {σ} {F} {τ} h v p zero = weaken (apply {E} {σ} {F} {τ} h v p)
underD {E} {σ} {F} {τ} h v p (suc i)
  rewrite expandShift (expand E) (expand (define E (sub σ v))) (λ _ → refl) (σ i)
        | expandShift (expand F) (expand (define F (sub τ v))) (λ _ → refl) (τ i) = weaken (h i)

-- The direct assignment uses the translated body at each definition.
-- The candidate assignment τ may instead use a checked equivalent.
record Alternative (Γ Δ : Context) (τ : Sub) : Set where
  field
    valid : Valid Γ
    direct : Context
    σ : Sub
    canonical : Gives Γ direct σ
    typed : ∀ {i A} → Lookup Γ i A → Δ ⊢ τ i ∶ sub τ A
    same : Images (env direct) σ (env Δ) τ

  across : ∀ {t A} → Γ ⊢ t ∶ A →
           Meets (sub (expand (env direct)) (sub σ t)) (sub (expand (env Δ)) (sub τ t))
  across {t} p = meets (apply {env direct} {σ} {env Δ} {τ} same t (encode p))

open Alternative

parameter : ∀ {Γ Δ τ A i} → Alternative Γ Δ τ → Γ ⊢ A ∶ U i →
            Alternative (param Γ A) (param Δ (sub τ A)) (liftS inner τ)
valid (parameter m a) = param✓ (valid m) a
direct (parameter {A = A} m _) = param (direct m) (sub (σ m) A)
σ (parameter m _) = liftS inner (σ m)
canonical (parameter m _) = giveP _ (canonical m)
typed (parameter {τ = τ} {A} m _) hereP rewrite raisedImage τ A = variable′ hereP
typed (parameter {τ = τ} m _) (skipP {B = B} p)
  rewrite raisedImage τ B = renameTyped weakerP (typed m p)
same (parameter {Δ = Δ} {τ} m _) = underP {env (direct m)} {σ m} {env Δ} {τ} (same m)

binding : ∀ {Γ Δ τ A v i} → Alternative Γ Δ τ → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A →
          Alternative (local Γ A v) (local Δ (sub τ A) (sub τ v)) (liftS inner τ)
valid (binding m a x) = local✓ (valid m) a x
direct (binding {A = A} {v} m _ _) = local (direct m) (sub (σ m) A) (sub (σ m) v)
σ (binding m _ _) = liftS inner (σ m)
canonical (binding m _ _) = giveD _ _ (canonical m)
typed (binding {τ = τ} {A} m _ _) hereD rewrite raisedImage τ A = variable′ hereD
typed (binding {τ = τ} m _ _) (skipD {B = B} p)
  rewrite raisedImage τ B = renameTyped weakerD (typed m p)
same (binding {Δ = Δ} {τ} {v = v} m _ p) =
  underD {env (direct m)} {σ m} {env Δ} {τ} (same m) v (encode p)

-- Only the producer's typing derivations are needed to encode A and B.
preserve : ∀ {Γ Δ τ A B x i} → Alternative Γ Δ τ → Γ ⊢ x ∶ A → Γ ⊢ B ∶ U i →
           In (env Γ) A B → In (env Δ) (sub τ A) (sub τ B)
preserve {A = A} {B} m x b eq with validType (valid m) x
... | atLevel _ a = compose (reverse (across m a))
  (compose (giveEq {t = A} {B} (canonical m) eq) (across m b))

open Substitution In Alternative typed parameter binding preserve public using (substitute)
