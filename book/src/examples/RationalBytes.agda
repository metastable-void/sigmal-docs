{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalBytes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import WellFounded using (N; zero; suc; _≡_; refl; _<_; Acc; intro; accessible; wfRec;
                              remainder; module Remainder; gcd; gcdStep; gcdWitnesses)
open WellFounded.DivisionEquation using (_+_; multiple; cong; quotient)
open import GreatestDivisor using (_∙_; sym; assoc; mult-add; one-times)
open import RationalReduction using (swap-factors)
open import ResidueWidths using (rem; one-period; multiple-period)
import RationalLiteral as R

-- The denominator is suc k. Dropping a multiple of it before the next digit
-- gives the same remainder as appending the digit to the entire prefix.
append : N → N → N → N
append base n d = multiple base n + d

drop-prefix : ∀ k base n d → rem k (append base n d) ≡ rem k (append base (rem k n) d)
drop-prefix k base n d with quotient n k
... | q , eq =
  cong (λ x → rem k (append base x d)) (sym eq) ∙
  cong (λ x → rem k (x + d)) (mult-add base (multiple (suc k) q) (rem k n) ∙
    cong (_+ multiple base (rem k n)) (swap-factors base (suc k) q)) ∙
  cong (rem k) (assoc (multiple (suc k) (multiple base q)) (multiple base (rem k n)) d) ∙
  multiple-period {k} {suc k} (one-period k) (multiple base q) (append base (rem k n) d)

-- Read the most significant digit first. The second fold keeps the
-- accumulator below the denominator after each digit.
whole : N → N → List N → N
whole base n [] = n
whole base n (d ∷ ds) = whole base (append base n d) ds

stream : N → N → N → List N → N
stream k base r [] = r
stream k base r (d ∷ ds) = stream k base (rem k (append base r d)) ds

stream-agrees : ∀ k base n ds → stream k base (rem k n) ds ≡ rem k (whole base n ds)
stream-agrees k base n [] = refl
stream-agrees k base n (d ∷ ds) =
  cong (λ r → stream k base r ds) (sym (drop-prefix k base n d)) ∙
  stream-agrees k base (append base n d) ds

-- Adding the sign case is the same step with multiplier one.
adjust : ∀ k n bit → rem k (n + bit) ≡ rem k (rem k n + bit)
adjust k n bit =
  cong (λ y → rem k (y + bit)) (sym (one-times n)) ∙ drop-prefix k 1 n bit ∙
  cong (λ y → rem k (y + bit)) (one-times (rem k n))

first-step : ∀ n k (proof : Acc _<_ (suc k)) →
  wfRec N _<_ (λ _ → N → N) gcdStep (suc k) proof n ≡ gcd (suc k) (rem k n)
first-step n k (intro .(suc k) down) =
  gcdWitnesses (suc k) (rem k n) (down _ (Remainder.smaller (remainder n k))) (accessible _)

signed : Bool → N → R.Signed
signed false = R.nonnegative
signed true = R.negative

caseBit : Bool → N
caseBit false = 0
caseBit true = 1

magnitude : ∀ neg n → R.magnitude (signed neg n) ≡ n + caseBit neg
magnitude false n = refl
magnitude true n = refl

check : Bool → List N → N → Bool
check neg digits zero = false
check neg digits (suc k) = R.isOne (gcd (suc k) (rem k (stream k 256 0 digits + caseBit neg)))

agrees : ∀ neg ds q → R.valid (signed neg (whole 256 0 ds)) q ≡ check neg ds q
agrees neg ds zero = refl
agrees neg ds (suc k) =
  cong (λ x → R.isOne (gcd x (suc k))) (magnitude neg n) ∙
  cong R.isOne (first-step (n + bit) k (accessible _)) ∙
  cong (λ r → R.isOne (gcd (suc k) r))
    (adjust k n bit ∙ cong (λ r → rem k (r + bit)) (sym (stream-agrees k 256 0 ds)))
  where
    bit = caseBit neg
    n = whole 256 0 ds
