{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedExpansion where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; Steps; stop; _then_; equal)
open import RawExchange true using (reduces)
open import RawDefinitions true using (Env; expand; empty; assume; define; expandShift)
open import RawTyping true using (env; param; hereP; hereD; skipP; skipD)
open import NestedApplications using (In; compose)
open import NestedTyping
open import NestedTransport using
  (Gives; substitute; weakerP; weakerD; renameTyped; moveEq)
open Gives
open import DeclarationCode using (index)
open import NestedPreservation using (equation; preserve; many)

-- Expansion leaves every slot in place and expands each definition
-- using the earlier ones. A second pass therefore leaves it alone.
mutual
  twice : ∀ E t → sub (expand E) (sub (expand E) t) ≡ sub (expand E) t
  twice E t = subSub (expand E) (expand E) (expand E) (once E) t

  once : ∀ E i → sub (expand E) (expand E i) ≡ expand E i
  once empty i = refl
  once (assume E) zero = refl
  once (assume E) (suc i) =
    expandShift (expand E) (expand (assume E)) (λ _ → refl) (expand E i) ∙ cong (ren suc) (once E i)
  once (define E v) zero =
    expandShift (expand E) (expand (define E v)) (λ _ → refl) (sub (expand E) v) ∙ cong (ren suc) (twice E v)
  once (define E v) (suc i) =
    expandShift (expand E) (expand (define E v)) (λ _ → refl) (expand E i) ∙ cong (ren suc) (once E i)

unfold : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → In (env Γ) t (sub (expand (env Γ)) t)
unfold {Γ} {t} g p rewrite twice (env Γ) t = self g p

assignment : ∀ {Γ} → Valid Γ → Gives Γ Γ (expand (env Γ))
typed (assignment nil✓) ()
typed (assignment (param✓ {Γ} {A} g a)) hereP
  rewrite expandShift (expand (env Γ)) (expand (assume (env Γ))) (λ i → refl) A =
    convert (variable′ hereP) (renameTyped weakerP (substitute (assignment g) a))
      (moveEq {Γ} {param Γ A} {suc} {A} {sub (expand (env Γ)) A} weakerP (unfold g a))
typed (assignment (param✓ {Γ} g a)) (skipP {B = B} p)
  rewrite expandShift (expand (env Γ)) (expand (assume (env Γ))) (λ i → refl) B =
    renameTyped weakerP (typed (assignment g) p)
typed (assignment (local✓ {Γ} {A} {v} g a x)) hereD
  rewrite expandShift (expand (env Γ)) (expand (define (env Γ) v)) (λ i → refl) A =
    renameTyped weakerD (substitute (assignment g) x)
typed (assignment (local✓ {Γ} {v = v} g a x)) (skipD {B = B} p)
  rewrite expandShift (expand (env Γ)) (expand (define (env Γ) v)) (λ i → refl) B =
    renameTyped weakerD (typed (assignment g) p)
after (assignment _) = var
codes (assignment _) = var
proper (assignment _) _ = index
atIndex (assignment {Γ} _) i rewrite subId var (λ _ → refl) (expand (env Γ) i) | once (env Γ) i = reduces equal

formedResult : ∀ {Γ T i x} → Valid Γ → Γ ⊢ T ∶ U i → Steps (sub (expand (env Γ)) T) x →
               Γ ⊢ x ∶ U i
formedResult g a ps = many g (substitute (assignment g) a) ps

steps : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Steps t u → In (env Γ) t u
steps g t stop = self g t
steps g t (p then ps) = compose (equation g t p) (steps g (preserve g t p) ps)

resultEq : ∀ {Γ T i x} → Valid Γ → Γ ⊢ T ∶ U i → Steps (sub (expand (env Γ)) T) x →
           In (env Γ) T x
resultEq g a ps = compose (unfold g a) (steps g (substitute (assignment g) a) ps)
