{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DelayedKey where

open import Agda.Builtin.Bool using (false)
open import FunctionTerms using (Nat; zero; suc; _≡_; refl; cong; _∙_)
open import NaturalNormalForms using (Type; Context; nat; _⇒_; empty; extend; here; there)
open import NaturalEvaluation using (Term; var; lam; app; s; z; recN)
open import NaturalConversion using (_≈_; same; chain; beta; applyC; atZero; atSucc; openBody;
  cons; fromEq; walk; names; terms; module AfterRename; identitySub)
open import OpenNaturalConversion using (copyNat; parameter; compareOpen; accepts)

private variable
  Γ : Context
  A : Type

-- Match on the argument first. The successor arm ignores the recursive result.
branch : Term Γ (nat ⇒ A) → Term (extend (extend Γ nat) A) A
branch f = app (walk names there (walk names there f)) (s (var (there here)))

delayed : Term Γ (nat ⇒ A) → Term Γ nat → Term Γ A
delayed f = recN (app f z) (lam (lam (branch f)))

at-zero : (f : Term Γ (nat ⇒ A)) → delayed f z ≈ app f z
at-zero f = atZero _ _

at-next : (f : Term Γ (nat ⇒ A)) (n : Term Γ nat) → delayed f (s n) ≈ app f (s n)
at-next f n = chain (atSucc _ _ _) (chain (applyC (beta _ _) same)
  (chain (beta _ _) (fromEq (openBody (cons n var) (branch f) (delayed f n) ∙
    cong (λ g → app g (s n)) (AfterRename.fusion terms {υ = cons n var} (λ _ → refl)
      (walk names there f) ∙ (AfterRename.fusion terms {υ = var} (λ _ → refl) f ∙
      identitySub (λ _ → refl) f))))))

-- One free function and one free number.
Δ = extend (extend empty (nat ⇒ nat)) nat

unknown : Term Δ (nat ⇒ nat)
unknown = var (there here)

n : Term Δ nat
n = var here

-- A visible tag around a recursive count, represented here by successor.
visible : Term Γ (nat ⇒ nat)
visible = lam (s (copyNat (var here)))

opaque-call : accepts (compareOpen (delayed unknown n) (app unknown n)) ≡ false
opaque-call = refl

transparent-call : accepts (compareOpen (delayed visible n) (app visible n)) ≡ false
transparent-call = refl

under-variable : accepts (compareOpen (app unknown (delayed visible n))
                                      (app unknown (app visible n))) ≡ false
under-variable = refl

as-functions : accepts (compareOpen (lam (delayed visible parameter)) visible) ≡ false
as-functions = refl

-- Check the dependent client in Agda, outside the simply typed fragment.
module Client {K : Set} (original : Nat → K) where
  selected : Nat → K
  selected zero = original zero
  selected (suc m) = original (suc m)

  pointwise : ∀ m → original m ≡ selected m
  pointwise zero = refl
  pointwise (suc _) = refl

  cast : (P : K → Set) {x y : K} → x ≡ y → P x → P y
  cast P refl v = v

  byProof : ∀ m (P : K → Set) → P (original m) → P (selected m)
  byProof m P = cast P (pointwise m)
