{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticScope where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawTyping true using (Context; param; local; env)
import RawDefinitions true as D
import FunctionTerms as F
import ArithmeticConversion as A
import RationalWitness as W
open import PreludeExports using (before; shift)
open import WellFounded using (module DivisionEquation)
open DivisionEquation using () renaming (_+_ to _⊕_)
open import GreatestDivisor using (cancel; zero-left; suc-left)

-- Judgments pass just the definitions to conversion. The typing theorems
-- require the full typed prefix, including the types erased by env.
Prefix : Nat → Context → Set
Prefix k Γ = before k Γ ≡ just A.Δ

depth : D.Env → Nat
depth D.empty = 0
depth (D.assume e) = suc (depth e)
depth (D.define e _) = suc (depth e)

private
  length : ∀ g k Γ → before k Γ ≡ just g → depth (env Γ) ≡ k ⊕ depth (env g)
  length g zero Γ refl = sym (zero-left (depth (env g)))
  length g (suc k) (param Γ A) p = cong suc (length g k Γ p) ∙ sym (suc-left k (depth (env g)))
  length g (suc k) (local Γ A v) p = cong suc (length g k Γ p) ∙ sym (suc-left k (depth (env g)))

  unique : ∀ g k j Γ Δ → before k Γ ≡ just g → before j Δ ≡ just g → env Γ ≡ env Δ → k ≡ j
  unique g k j Γ Δ p q same = cancel {k} {j} (depth (env g))
    (sym (length g k Γ p) ∙ (cong depth same ∙ length g j Δ q))

placed : Nat → F.Term → Term
placed k t = sub (shift k) (A.here t)

-- A substitution can change the suffix but must leave the old slots in place.
Fixed : Nat → Nat → Sub → Set
Fixed k j σ = ∀ i → σ (k + i) ≡ var (j + i)

module With (Law : F.Term → F.Term → Set) where
  -- Moving a comparison requires both the ordinary definitions and the
  -- installed equations to have the same images in the destination.
  module Transport {E : F.Term → F.Term → Set} (carry : ∀ {x y} → E x y → Law x y)
      {a b : D.Env} {f g : F.Term → Term} (σ : Sub)
      (defs : D.Respects a b σ) (place : ∀ t → sub σ (f t) ≡ g t) where
    module From = A.Closure E a f
    module To = A.Closure Law b g

    ordinary : ∀ {e t u} → e ≡ a → D.In e t u → To.Compare b (sub σ t) (sub σ u)
    ordinary refl p = To.ordinary (D.substIn σ defs p)

    stepAt : ∀ {t u x y} → t ≡ g x → u ≡ g y → E x y → To.Compare b t u
    stepAt refl refl p = To.generated (carry p)

    move : ∀ {e t u} → e ≡ a → From.Compare e t u → To.Compare b (sub σ t) (sub σ u)
    move eq (From.ordinary p) = ordinary eq p
    move eq (From.generated {x} {y} p) = stepAt (place x) (place y) p
    move eq (From.app p q) = To.app (move eq p) (move eq q)
    move eq (From.reverse p) = To.reverse (move eq p)
    move eq (From.trans p q) = To.trans (move eq p) (move eq q)

  At : Nat → D.Env → Term → Term → Set
  At k e = A.Closure.Compare Law e (placed k) e

  -- A comparison carries its origin. Its user must also check Prefix on the
  -- actual context, since equal environments can have different parameter types.
  data Compare (e : D.Env) (x y : Term) : Set where
    ordinary : D.In e x y → Compare e x y
    scoped : ∀ k Γ → Prefix k Γ → env Γ ≡ e → At k e x y → Compare e x y

  recover : ∀ k Γ → Prefix k Γ → ∀ {t u} → Compare (env Γ) t u → At k (env Γ) t u
  recover k Γ p (ordinary c) = A.Closure.ordinary c
  recover k Γ p (scoped j Δ q same c) = change (unique A.Δ j k Δ Γ q p same) c
    where
      change : ∀ {a b e x y} → a ≡ b → At a e x y → At b e x y
      change refl proof = proof

  open W.Extend {Compare} ordinary public

  cast : ∀ {Γ t A B} → A ≡ B → Γ J.⊢ t ∶ A → Γ J.⊢ t ∶ B
  cast refl p = p

  move : ∀ k j Γ Δ σ → Prefix k Γ → Prefix j Δ → D.Respects (env Γ) (env Δ) σ →
         Fixed k j σ → ∀ {t u} → Compare (env Γ) t u → Compare (env Δ) (sub σ t) (sub σ u)
  move k j Γ Δ σ p q defs fixed c = scoped j Δ q refl (M.move refl (recover k Γ p c))
    where
      module M = Transport {Law} (λ e → e) {env Γ} {env Δ} {placed k} {placed j} σ defs
        (λ t → subSub σ (shift k) (shift j) fixed (A.here t))

open With A.Equation public
