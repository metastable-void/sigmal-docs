{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalSource where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true public using (Term; Lam; Get; on; var; Nat; _≡_; refl)
open import RawTerms true using (zero; suc; App; Let; ren; _[_]; cong; sym; _∙_)
open import RawConversion true using (Empty; _⇒_; beta; atom; stay; zeta; Steps; _then_; stop)
open import RawDefinitions true using (dropRaised)
import PreludeExports as P
open import RationalLiteral using (nonnegative; reduced)
open import RationalReduction using (normalize; pair; module Reduction)
open Reduction
import PreludeRationals as L
open import RationalClient using (pass; signature; Rat; module Installed)

-- 10^k − 1 gives normalize a positive denominator by construction.
nines : Nat → Nat
nines zero = 0
nines (suc k) = 9 + 10 * nines k

inline : ∀ p f → f ≡ pass (var 0) → (f [ p ]) ≡ pass p
inline p ._ refl = refl

identity : ∀ p f x → f ≡ pass (var 0) → App (f [ p ]) x ⇒ x
identity p ._ x refl = beta atom (stay x)

transport : (P : Term → Set) → ∀ {f g} → f ≡ g → P g → P f
transport P refl t = t

-- The literal refers to earlier declarations. Shift it past both new binders.
unit : Term → Term → Term → Term → Term
unit p f h x = Let P.R.row p (Let (signature (var 0)) f (App h (ren suc (ren suc x))))

bindings : ∀ p f h x → unit p f h x ⇒ App ((h [ f ]) [ p ]) x
bindings p f h x = transport (λ t → unit p f h x ⇒ App ((h [ f ]) [ p ]) t)
  (sym (cong (λ a → a [ p ]) (dropRaised f (ren suc x)) ∙ dropRaised p x))
  (zeta (stay p) (zeta (stay f) (stay (App h (ren suc (ren suc x))))))

expand : Σ Nat (λ _ → Nat) → Term
expand (u , v) = Installed.value (nonnegative u) v

module Read (fn head : Term) (m k : Nat) where
  -- Inline the function first. The prelude is still a variable here.
  Shape = (head [ fn ]) ≡ pass (var 0)
  source = normalize m (nines k)
  Value : Nat → Nat → Set
  Value u v = pair source ≡ (u , v)

  n = nonnegative (numerator source)
  d = suc (denominator-minus-one source)
  literal = expand (pair source)

  typed : L.Δ Installed.J.⊢ App (pass L.prelude) literal ∶ Rat
  typed = Installed.received n d (reduced (coprime source))

  call = App ((head [ fn ]) [ L.prelude ]) literal

  checked : Shape → L.Δ Installed.J.⊢ call ∶ Rat
  checked shape = transport (λ f → L.Δ Installed.J.⊢ App f literal ∶ Rat)
    (inline L.prelude (head [ fn ]) shape) typed

  run : Shape → Steps (unit L.prelude fn head literal) literal
  run shape = bindings L.prelude fn head literal then
              identity L.prelude (head [ fn ]) literal shape then stop

module Expect (fn head : Term) (m k u v : Nat) (shape : Read.Shape fn head m k)
              (value : Read.Value fn head m k u v) where
  module R = Read fn head m k
  exact : R.literal ≡ Installed.value (nonnegative u) v
  exact = cong expand value

  typed : L.Δ Installed.J.⊢ R.call ∶ Rat
  typed = R.checked shape

  returns : Steps (unit L.prelude fn head R.literal) (Installed.value (nonnegative u) v)
  returns = transport (Steps (unit L.prelude fn head R.literal)) (sym exact) (R.run shape)

  result : L.Δ Installed.J.⊢ Installed.value (nonnegative u) v ∶ Rat
  result = transport (λ t → L.Δ Installed.J.⊢ t ∶ Rat) (sym exact)
    (Installed.checked R.n R.d (reduced (coprime R.source)))

module ChangedFunction (fn head : Term) (m k : Nat)
                       (different : Read.Shape fn head m k → Empty) where
