{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SourceAssignment where

open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty; _⇒_; zeta; stay; step; _≈_; chain; back; Both; both)
open import FunctionTyping using (nil; param; local; Valid; local✓; typeFormed; module Formed;
                                  env; variable′; hereP; hereD; skipP; convert; Assigns)
open import LocalDefinitions using (In; raw; unfold; reverse; trans; newest; pastVar)
open import FunctionNormalization using (Finished; sameNormal; module WithBudget)
open import SourceLets
open import FamilyConstructors using (ready; invalid; unfinished; unavailable)
open import SourceBudget using (evaluate)
open import FunctionChecking using (module Rules)
import RecordFieldComparison as R
open import UniformFieldLevels using (normal; completed; transferResult)

-- Contract just the local bindings introduced by this body.
inline : Body → Term
inline (return′ t) = t
inline (inferred v b) = inline b [ v ]
inline (written _ v b) = inline b [ v ]

-- A completion fills only missing annotations and keeps every other term.
data Completion : Body → Term → Set where
  final : ∀ {t} → Completion (return′ t) t
  fill : ∀ {b v t} A → Completion b t → Completion (inferred v b) (Let A v t)
  keep : ∀ {A b v t} → Completion b t → Completion (written A v b) (Let A v t)

contract : ∀ {b t} → Completion b t → t ⇒ inline b
contract (final {t}) = stay t
contract (fill {v = v} _ p) = zeta (stay v) (contract p)
contract (keep {v = v} p) = zeta (stay v) (contract p)

mapped : ∀ σ {b t} → Completion b t → Completion (assign σ b) (sub σ t)
mapped σ final = final
mapped σ (fill A p) = fill (sub σ A) (mapped (liftS inner σ) p)
mapped σ (keep p) = keep (mapped (liftS inner σ) p)

private
  Yields : ∀ {E} → R.Result E Term → Body → Set
  Yields r b = ∀ {t} → finish r ≡ ready t → Completion b t

  proceed : ∀ {E P} (r : R.Result E P) {f : P → R.Result E Term} {b} →
            (∀ p → r ≡ R.done p → Yields (f p) b) → Yields (R.andThen r f) b
  proceed R.invalid _ ()
  proceed (R.stopped _) _ ()
  proceed (R.done p) next = next p refl

module Proof {E} (service : R.Normalizer E) where
  open R.Using service using (inspect)
  open Build service using (extend; body)
  open Rules using (validateContext; infer; checking; formationOf)

  shape : ∀ {Γ} (g : Valid Γ) b → Yields (extend g b) b
  shape g (return′ t) refl = final
  shape g (inferred v b) =
    proceed (inspect (infer g v)) λ { (A , x) _ →
    let h = local✓ g (Formed.formation (typeFormed g x)) x in
    proceed (extend h b) λ t ok → λ { refl → fill A (shape h b (cong finish ok)) } }
  shape g (written A v b) =
    proceed (inspect (formationOf g (infer g A))) λ a _ →
    proceed (inspect (checking g a (infer g v))) λ x _ →
    let h = local✓ g (Formed.formation a) x in
    proceed (extend h b) λ t ok → λ { refl → keep (shape h b (cong finish ok)) }

  elaborated : ∀ Γ b → Yields (body Γ b) b
  elaborated Γ b = proceed (inspect (validateContext Γ)) λ g _ → shape g b

-- This comparison depends only on where the elaborator inserts annotations.
agree : ∀ {E F} (src : R.Normalizer E) (dst : R.Normalizer F) Γ Δ σ b {t u} →
        finish (Build.body src Γ b) ≡ ready t → finish (Build.body dst Δ (assign σ b)) ≡ ready u →
        sub σ t ≈ u
agree src dst Γ Δ σ b p q =
  chain (step (contract (mapped σ (Proof.elaborated src Γ b p))))
        (back (step (contract (Proof.elaborated dst Δ (assign σ b) q))))

values : ∀ k j Γ Δ σ T b {v w} → Assigns Γ Δ σ →
         evaluate k Γ T b ≡ ready v → evaluate j Δ (sub σ T) (assign σ b) ≡ ready w →
         Both (In (env Δ) (sub σ v) w) (Finished (env Δ) w)
values k j Γ Δ σ T b m with Using.elaborate k Γ b in p
... | invalid = λ ()
... | unavailable = λ ()
... | unfinished = λ ()
... | ready t with Using.elaborate j Δ (assign σ b) in q
...   | invalid = λ _ ()
...   | unavailable = λ _ ()
...   | unfinished = λ _ ()
...   | ready u = compare
  where
  agreement : sub σ t ≈ u
  agreement = agree (WithBudget.service k) (WithBudget.service j) Γ Δ σ b p q

  compare : ∀ {v w} → normal k Γ T t ≡ ready v → normal j Δ (sub σ T) u ≡ ready w →
            Both (In (env Δ) (sub σ v) w) (Finished (env Δ) w)
  compare old new with transferResult k Γ T t m old | completed j Δ (sub σ T) u new
  ... | both _ eq | both _ (both eq′ f) =
    both (trans (reverse eq) (trans (raw agreement) eq′)) f

-- The previous value may have acquired new redexes under σ.
same-value : ∀ k j Γ Δ σ T b {v w u} → Assigns Γ Δ σ →
             evaluate k Γ T b ≡ ready v → evaluate j Δ (sub σ T) (assign σ b) ≡ ready w →
             In (env Δ) (sub σ v) u → Finished (env Δ) u → u ≡ w
same-value k j Γ Δ σ T b {v} m p q eq f with values k j Γ Δ σ T b m p q
... | both proof done = sameNormal f done (trans (reverse eq) proof)

module Alias where
  -- Producer A, x : A. Consumer B, Alias = B, y : B.
  Γ = param (param nil (U 0)) (var 0)
  Δ = param (local (param nil (U 0)) (U 0) (var 0)) (var 1)

  mapping : Assigns Γ Δ var
  Assigns.typed mapping hereP =
    convert (variable′ hereP) (variable′ (skipP hereD)) (reverse (unfold (pastVar newest)))
  Assigns.typed mapping (skipP hereP) = variable′ (skipP hereD)
  Assigns.typed mapping (skipP (skipP ()))
  Assigns.equations mapping (pastVar (pastVar ()))

  body = inferred (var 0) (return′ (var 0))
  original = Let (var 1) (var 0) (var 0)
  fresh = Let (var 2) (var 0) (var 0)

  before : evaluate 1 Γ (var 1) body ≡ ready (var 0)
  before = refl

  source : Using.elaborate 1 Γ body ≡ ready original
  source = refl

  destination : Using.elaborate 1 Δ (assign var body) ≡ ready fresh
  destination = refl

  different : sub var original ≡ fresh → Empty
  different ()

  annotated = written (var 1) (var 0) (return′ (var 0))

  checked-before : Using.elaborate 0 Γ annotated ≡ ready original
  checked-before = refl

  needs-conversion : Using.elaborate 0 Δ (assign var annotated) ≡ unfinished
  needs-conversion = refl

  kept : Using.elaborate 1 Δ (assign var annotated) ≡ ready (sub var original)
  kept = refl

  carried-value : normal 1 Δ (var 1) (sub var original) ≡ ready (var 0)
  carried-value = refl

  fresh-value : evaluate 1 Δ (var 1) (assign var body) ≡ ready (var 0)
  fresh-value = refl

  agreement : Both (In (env Δ) (var 0) (var 0)) (Finished (env Δ) (var 0))
  agreement = values 1 1 Γ Δ var (var 1) body mapping before fresh-value

  -- Inlining a body before checking would hide a bad initializer.
  bad = inferred (App (var 0) (var 0)) (return′ (var 1))

  discarded : inline bad ≡ var 0
  discarded = refl

  rejected : evaluate 1 Γ (var 1) bad ≡ invalid
  rejected = refl
