{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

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

valid-magnitude : N → N → Bool
valid-magnitude n zero = false
valid-magnitude n q@(suc _) = isOne (gcd n q)

valid : Signed → N → Bool
valid p q = valid-magnitude (magnitude p) q

record Rational : Set where
  constructor rational
  pattern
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

-- Reuse the original canonicality witness when applying ordinary rational negation.
module Negation where
  open Rational

  negate-fields : (p : Signed) (q : N) → valid p q ≡ true → Rational
  negate-fields (nonnegative zero) q proof = rational (nonnegative zero) q proof
  negate-fields (nonnegative (suc n)) q proof = rational (negative n) q proof
  negate-fields (negative n) q proof = rational (nonnegative (suc n)) q proof

  negate : Rational → Rational
  negate r = negate-fields (numerator r) (denominator r) (canonical r)

  twice : ∀ p q proof → negate (negate (rational p q proof)) ≡ rational p q proof
  twice (nonnegative zero) q proof = refl
  twice (nonnegative (suc n)) q proof = refl
  twice (negative n) q proof = refl

  twice-decoded : ∀ p q {r} → decode p q ≡ just r → negate (negate r) ≡ r
  twice-decoded p q = on-flag (valid p q) refl
    where
      on-flag : ∀ flag (checked : valid p q ≡ flag) {r} →
                decode-at p q flag checked ≡ just r → negate (negate r) ≡ r
      on-flag true checked refl = twice p q checked
      on-flag false checked ()

  zero-stays-zero : negate (rational (nonnegative 0) 1 refl) ≡ rational (nonnegative 0) 1 refl
  zero-stays-zero = refl

  half-changes-sign : negate (rational (nonnegative 1) 2 refl) ≡ rational (negative 0) 2 refl
  half-changes-sign = refl

-- A proof-carrying rational can have a witness supplied by its caller.
module Witnesses where
  open import FunctionTerms using (cong; sym; _∙_)
  open Rational

  choose : (a b : Bool) → a ≡ b → a ≡ b
  choose false false _ = refl
  choose true true _ = refl
  choose false true ()
  choose true false ()

  -- Equality elimination varies the right endpoint. At reflexivity
  -- the Boolean case determines which defining equation for choose applies.
  choose-original : (a : Bool) {b : Bool} (e : a ≡ b) → choose a b e ≡ e
  choose-original false refl = refl
  choose-original true refl = refl

  unique : (b : Bool) (e f : b ≡ true) → e ≡ f
  unique false ()
  unique true e f = sym (choose-original true e) ∙ choose-original true f

  recover-at : ∀ p q b (test : valid p q ≡ b) (w : valid p q ≡ true) →
               decode-at p q b test ≡ just (rational p q w)
  recover-at p q true test w = cong (λ e → just (rational p q e)) (unique (valid p q) test w)
  recover-at p q false test w with sym test ∙ w
  ... | ()

  recover : (r : Rational) → decode (numerator r) (denominator r) ≡ just r
  recover (rational p q w) = recover-at p q (valid p q) refl w

  makeHalf : true ≡ true → Rational
  makeHalf h = rational (nonnegative 1) 2 h

  -- The original producer preserves even a still-unknown argument.
  keeps-witness : (h : true ≡ true) → canonical (makeHalf h) ≡ h
  keeps-witness h = refl

  at-reflexivity : decode (nonnegative 1) 2 ≡ just (makeHalf refl)
  at-reflexivity = refl

  half-with-witness : (h : true ≡ true) → makeHalf h ≡ makeHalf refl
  half-with-witness h = cong makeHalf (unique true h refl)
