{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalSource where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true public using (Term; Lam; Get; on; var; Nat; _≡_; refl)
open import RawTerms true using (zero; suc; App; ren; _[_]; cong; sym; _∙_)
open import RawConversion true using (Empty; _⇒_; beta; atom; stay; zeta; Steps; _then_; stop)
open import RawDefinitions true using (dropRaised)
open import RationalBindings public using (unit; Shape)
import RationalBindings as B
import RationalWitness as W
import ArithmeticSubstitution as Subst
open import RationalLiteral using (nonnegative; reduced)
open import RationalReduction using (normalize; pair; module Reduction)
open Reduction
import PreludeRationals as L
open import ArithmeticScope using (module J; copy)
open import RationalClient using (pass; Rat; module Installed)

-- 10^k − 1 gives normalize a positive denominator by construction.
nines : Nat → Nat
nines zero = 0
nines (suc k) = 9 + 10 * nines k

identity : ∀ p f x → f ≡ pass (var 0) → App (f [ p ]) x ⇒ x
identity p ._ x refl = beta atom (stay x)

transport : (P : Term → Set) → ∀ {f g} → f ≡ g → P g → P f
transport P refl t = t

-- Both substitutions undo the shifts past the two binders.
restore : ∀ p f x → x ≡ ((B.raise x [ f ]) [ p ])
restore p f x = sym (cong (λ a → a [ p ]) (dropRaised f (ren suc x)) ∙ dropRaised p x)

bindings : ∀ p f h x → unit p f h x ⇒ App ((h [ f ]) [ p ]) x
bindings p f h x = transport (λ t → unit p f h x ⇒ App ((h [ f ]) [ p ]) t)
  (restore p f x)
  (zeta (stay p) (zeta (stay f) (stay (App h (ren suc (ren suc x))))))

expand : Σ Nat (λ _ → Nat) → Term
expand (u , v) = Installed.value (nonnegative u) v

module Read (fn head : Term) (m k : Nat) where
  source = normalize m (nines k)
  Value : Nat → Nat → Set
  Value u v = pair source ≡ (u , v)

  n = nonnegative (numerator source)
  d = suc (denominator-minus-one source)
  literal = expand (pair source)

  call = App ((head [ fn ]) [ L.prelude ]) literal

  run : Shape fn head → Steps (unit L.prelude fn head literal) literal
  run shape = bindings L.prelude fn head literal then
              identity L.prelude (head [ fn ]) literal (B.callee fn head shape) then stop

module Expect (fn head : Term) (m k u v : Nat) (shape : Shape fn head)
              (value : Read.Value fn head m k u v) where
  module R = Read fn head m k
  exact : R.literal ≡ Installed.value (nonnegative u) v
  exact = cong expand value

  module Proof = B.Literal.Valid R.n R.d (reduced (coprime R.source))

  whole : L.Δ J.⊢ unit L.prelude fn head R.literal ∶ Rat
  whole = Proof.resolved fn head shape

  typed : L.Δ J.⊢ R.call ∶ Rat
  typed = transport (λ x → L.Δ J.⊢ App ((head [ fn ]) [ L.prelude ]) x ∶ Rat)
    (restore L.prelude fn R.literal) (Subst.inlineBoth 29 W.Standard.installed whole)

  returns : Steps (unit L.prelude fn head R.literal) (Installed.value (nonnegative u) v)
  returns = transport (Steps (unit L.prelude fn head R.literal)) (sym exact) (R.run shape)

  -- The identity returns its argument. Discharge both definitions in the
  -- argument derivation, keeping the original references inside the literal.
  returned : L.Δ J.⊢ R.literal ∶ Rat
  returned = transport (λ x → L.Δ J.⊢ x ∶ Rat) (restore L.prelude (pass (var 0)) R.literal)
    (Subst.substitute (Subst.initializer 29 W.Standard.installed (copy L.exports))
      (Subst.substitute (Subst.initializer 30 W.Standard.installed (copy B.Local.function))
        Proof.argument))

  result : L.Δ J.⊢ Installed.value (nonnegative u) v ∶ Rat
  result = transport (λ t → L.Δ J.⊢ t ∶ Rat) (sym exact) returned

module ChangedFunction (fn head : Term) (m k : Nat)
                       (different : Shape fn head → Empty) where
