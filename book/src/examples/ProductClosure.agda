{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductClosure where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import NaturalNormalForms using (Context; empty; nat; here; there)
open import NaturalEvaluation using (Term; var; z)
open import NaturalConversion using (Map; terms; walk; cons; lift)
import NaturalConversion as C
open import OpenNaturalConversion using (nf; nfEq; subEq; normalize; result; sameTerm)
open import JointNaturalLevels using (More; Bound; single; joint; replay; module Products)
import JointNaturalLevels as J
import RecursiveLevels as R
import LevelModel as L
open Products using (shift; close)
open import FunctionChecking using (Decide; yes; no)

private variable
  Γ Δ Θ : Context

module Fusion = C.AfterSub terms refl C.shiftSub

normal : (t : Term Γ nat) → nf t C.≈ t
normal t with normalize t
... | result v p = C.flip p

finiteSub : (σ : Map Term Γ Δ) (k : Term Γ nat) →
            nf (walk terms σ (nf k)) ≡ nf (walk terms σ k)
finiteSub σ k = nfEq (subEq σ (normal k))

weaken : ∀ {A} (t : Term Γ A) → walk terms shift t ≡ C.walk C.names there t
weaken t = sym (C.AfterRename.fusion terms {σ = var} {τ = there} {υ = shift} (λ _ → refl) t)
           ∙ C.identitySub (λ _ → refl) (C.walk C.names there t)

combine : {σ : Map Term Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} →
          Fusion.Law σ τ υ → ∀ l → replay σ (replay τ l) ≡ replay υ l
combine {σ = σ} {τ} p (single (R.finite k)) = cong (λ t → single (R.finite t))
  (finiteSub σ (walk terms τ k) ∙ cong nf (Fusion.fusion p k))
combine p (single R.omega) = refl
combine {σ = σ} {τ} p (single (R.supNat t)) = cong single
  (sym (R.again σ (R.assign τ t)) ∙ cong R.level (Fusion.fusion (Fusion.under p) t))
combine {σ = σ} {τ} p (joint t) =
  sym (J.again σ (J.assign τ t)) ∙ cong J.bound (Fusion.fusion (Fusion.under (Fusion.under p)) t)

-- Zero suggests a candidate. The equality under a fresh binder is
-- what establishes that the level can leave its scope.
probe : Bound (More Γ) → Bound Γ
probe = replay (cons z var)

Independent : Bound (More Γ) → Set
Independent l = replay shift (probe l) ≡ l

data Closes {Γ : Context} : Bound (More Γ) → Bound Γ → Set where
  ordinary : ∀ l → Closes (single l) (close l)
  constant : ∀ l → Independent l → Closes l (probe l)

private
  probeShift : (l : Bound Γ) → probe (replay shift l) ≡ replay var l
  probeShift = combine {σ = cons z var} {shift} {var} (λ _ → refl)

constantAt : ∀ {l : Bound (More Γ)} → Independent l →
             ∀ a → replay (cons a var) l ≡ probe l
constantAt {l = l} p a =
  cong (replay (cons a var)) (sym p) ∙
  (combine {σ = cons a var} {shift} {var} (λ _ → refl) (probe l) ∙
   (sym (probeShift (probe l)) ∙ cong probe p))

private
  shifted : (σ : Map Term Γ Δ) (l : Bound Γ) →
            replay (lift terms σ) (replay shift l) ≡ replay shift (replay σ l)
  shifted σ l =
    combine {υ = λ x → C.walk C.names there (σ x)} (λ _ → refl) l ∙
    sym (combine {υ = λ x → C.walk C.names there (σ x)} (λ x → weaken (σ x)) l)

atArgument : (σ : Map Term Γ Δ) (a : Term Γ nat) →
             Fusion.Law (cons (walk terms σ a) var) (lift terms σ) (cons (walk terms σ a) σ)
atArgument σ a here = refl
atArgument σ a (there x) = C.AfterRename.fusion terms {υ = var} (λ _ → refl) (σ x) ∙
                           C.identitySub (λ _ → refl) (σ x)

private
  probed : (σ : Map Term Γ Δ) (l : Bound (More Γ)) →
           probe (replay (lift terms σ) l) ≡ replay σ (probe l)
  probed σ l = combine (atArgument σ z) l ∙
    sym (combine {υ = cons z σ} (λ { here → refl ; (there _) → refl }) l)

  coherent : (l : R.Level (More Γ)) → Independent (single l) → close l ≡ probe (single l)
  coherent {Γ} l eq = cong close (sym (inject eq)) ∙
    (Products.independent (R.replay (cons z var) l) ∙
     combine {σ = var} {cons z var} {cons z var} (λ x → C.identitySub (λ _ → refl) _) (single l))
    where
    inject : ∀ {a b : R.Level (More Γ)} → single a ≡ single b → a ≡ b
    inject refl = refl

unique : ∀ {l : Bound (More Γ)} {a b} → Closes l a → Closes l b → a ≡ b
unique (ordinary l) (ordinary .l) = refl
unique (ordinary l) (constant _ p) = coherent l p
unique (constant _ p) (ordinary l) = sym (coherent l p)
unique (constant _ _) (constant _ _) = refl

specialize : (σ : Map Term Γ Δ) → ∀ {l b} → Closes l b →
             Closes (replay (lift terms σ) l) (replay σ b)
specialize σ (ordinary l) rewrite sym (Products.specialize σ l) = ordinary _
specialize σ (constant l p) rewrite sym (probed σ l) = constant _
  (cong (replay shift) (probed σ l) ∙
    (sym (shifted σ (probe l)) ∙ cong (replay (lift terms σ)) p))

-- Adding an unused argument preserves the normalized outer level.
outside : (l : Bound Γ) → Closes (replay shift l) (replay var l)
outside {Γ} l = transfer (probeShift l) (constant _ (cong (replay shift) (probeShift l) ∙
  combine {σ = shift} {var} {shift} (λ _ → refl) l))
  where
  transfer : ∀ {a b} {c : Bound (More Γ)} → a ≡ b → Closes c a → Closes c b
  transfer refl p = p

module Meaning {Γ} (σ : Map Term Γ empty) (b : L.Lv) where
  open import FunctionConversion using (Both; both)
  open J.Meaning σ using (Covers; allArguments)

  Every : Bound (More Γ) → Set
  Every l = ∀ n → Covers b (replay (cons (C.numeral n) var) l)

  correct : ∀ {l a} → Closes l a → Both (Covers b a → Every l) (Every l → Covers b a)
  correct (ordinary l) = allArguments b l
  correct (constant l p) = both
    (λ h n → cast (sym (constantAt {l = l} p (C.numeral n))) h) (λ h → h 0)
    where
    cast : ∀ {a c} → a ≡ c → Covers b a → Covers b c
    cast refl h = h

-- Try the joint case only after the ordinary rule is exhausted.
private
  jointEq : (a : Bound Γ) (t : J.Table Γ) → Decide (a ≡ joint t)
  jointEq (single _) _ = no (λ ())
  jointEq (joint u) t with sameTerm u t
  ... | yes p = yes (cong joint p)
  ... | no n = no (λ { refl → n refl })

decide : (l : Bound (More Γ)) → Decide (Σ (Bound Γ) (Closes l))
decide (single l) = yes (_ , ordinary l)
decide l@(joint t) with jointEq (replay shift (probe l)) t
... | yes p = yes (_ , constant l p)
... | no n = no (λ { (_ , constant _ p) → n p })
