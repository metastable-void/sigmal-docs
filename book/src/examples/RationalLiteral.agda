{-# OPTIONS --safe --without-K --no-cumulativity #-}

module RationalLiteral where

open import WellFounded using (N; zero; suc; gcd)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Int public using ()
  renaming (Int to Signed; pos to nonnegative; negsuc to negative)

magnitude : Signed → N
magnitude (nonnegative n) = n
magnitude (negative n) = suc n

isOne : N → Bool
isOne (suc zero) = true
isOne _ = false

valid : Signed → N → Bool
valid p zero = false
valid p q@(suc _) = isOne (gcd (magnitude p) q)

record Rational : Set where
  constructor rational
  field
    numerator : Signed
    denominator : N
    canonical : valid numerator denominator ≡ true

decode-at : ∀ p q (flag : Bool) → valid p q ≡ flag → Maybe Rational
decode-at p q true checked = just (rational p q checked)
decode-at p q false _ = nothing

decode : Signed → N → Maybe Rational
decode p q = decode-at p q (valid p q) refl

half : decode (nonnegative 1) 2 ≡ just (rational (nonnegative 1) 2 refl)
half = refl

negativeHalf : decode (negative 0) 2 ≡ just (rational (negative 0) 2 refl)
negativeHalf = refl

zeroOverOne : decode (nonnegative 0) 1 ≡ just (rational (nonnegative 0) 1 refl)
zeroOverOne = refl

unreduced : decode (nonnegative 2) 4 ≡ nothing
unreduced = refl

noncanonicalZero : decode (nonnegative 0) 7 ≡ nothing
noncanonicalZero = refl

noDenominator : ∀ p → decode p 0 ≡ nothing
noDenominator p = refl

-- A positive denominator and no common divisor other than one.
open import GreatestDivisor using (Coprime; coprime-from-one; one-from-coprime;
                                   divides-zero; divides-self)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Canonical (p : Signed) : N → Set where
  reduced : ∀ {k} → Coprime (magnitude p) (suc k) → Canonical p (suc k)

only-one : ∀ n → isOne n ≡ true → n ≡ 1
only-one zero ()
only-one (suc zero) _ = refl
only-one (suc (suc n)) ()

valid-sound : ∀ p q → valid p q ≡ true → Canonical p q
valid-sound p zero ()
valid-sound p (suc k) eq =
  reduced (coprime-from-one (only-one (gcd (magnitude p) (suc k)) eq))

valid-complete : ∀ p q → Canonical p q → valid p q ≡ true
valid-complete p (suc k) (reduced coprime) rewrite one-from-coprime coprime = refl

decode-at-sound : ∀ p q flag checked {r} → decode-at p q flag checked ≡ just r → Canonical p q
decode-at-sound p q true checked _ = valid-sound p q checked
decode-at-sound p q false checked ()

decode-sound : ∀ p q {r} → decode p q ≡ just r → Canonical p q
decode-sound p q = decode-at-sound p q (valid p q) refl

decode-at-complete : ∀ p q flag checked → flag ≡ true →
                     Σ Rational (λ r → decode-at p q flag checked ≡ just r)
decode-at-complete p q true checked _ = rational p q checked , refl
decode-at-complete p q false checked ()

decode-complete : ∀ p q → Canonical p q → Σ Rational (λ r → decode p q ≡ just r)
decode-complete p q canonical = decode-at-complete p q (valid p q) refl (valid-complete p q canonical)

zero-numerator-needs-one : ∀ q {r} → decode (nonnegative 0) q ≡ just r → q ≡ 1
zero-numerator-needs-one q evidence with decode-sound (nonnegative 0) q evidence
... | reduced coprime = coprime _ (divides-zero _) (divides-self _)
