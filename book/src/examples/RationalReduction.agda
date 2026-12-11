{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalReduction where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (Maybe; just)
open import WellFounded using (N; zero; suc; _≡_; refl; gcd; accessible; module DivisionEquation)
open DivisionEquation using (_+_; multiple; cong)
open import GreatestDivisor
open import RationalLiteral using (Rational; nonnegative; decode; decode-complete; reduced)

-- Cancelling a common factor needs it to be positive.
cancel-positive : ∀ g u v → multiple (suc g) u ≡ multiple (suc g) v → u ≡ v
cancel-positive g zero zero eq = refl
cancel-positive g zero (suc v) ()
cancel-positive g (suc u) zero ()
cancel-positive g (suc u) (suc v) eq = cong suc (cancel-positive g u v (cancel (suc g) eq))

scaled-divisor : ∀ g {d a} → d ∣ a → multiple g d ∣ multiple g a
scaled-divisor g {d} (t , refl) = t , mult-assoc g d t

coprime-quotients : ∀ g u v → Greatest (multiple (suc g) u) (multiple (suc g) v) (suc g) → Coprime u v
coprime-quotients g u v greatest-factor d du dv with
  Greatest.common greatest-factor (multiple (suc g) d) (scaled-divisor (suc g) du) (scaled-divisor (suc g) dv)
... | t , product-is-factor = one-divisor (t , cancel-positive g (multiple d t) 1
  (sym (mult-assoc (suc g) d t) ∙ product-is-factor ∙ sym (zero-left (suc g))))

record Reduction (a b : N) : Set where
  pattern
  constructor reduction
  field
    numerator denominator-minus-one factor-minus-one : N
    original-numerator : multiple (suc factor-minus-one) numerator ≡ a
    original-denominator : multiple (suc factor-minus-one) (suc denominator-minus-one) ≡ b
    coprime : Coprime numerator (suc denominator-minus-one)
open Reduction

-- The divisibility witnesses supply both quotients, including 0/g = 0.
from-factors : ∀ g u v {a k} → multiple g u ≡ a → multiple g v ≡ suc k →
               Greatest a (suc k) g → Reduction a (suc k)
from-factors zero u v eu ev great with sym (zero-product v) ∙ ev
... | ()
from-factors (suc g) u zero eu () great
from-factors (suc g) u (suc v) refl refl great =
  reduction u v g refl refl (coprime-quotients g u (suc v) great)

normalize : ∀ a k → Reduction a (suc k)
normalize a k with gcd-correct a (suc k)
... | great with Greatest.left great | Greatest.right great
...   | u , eu | v , ev = from-factors (gcd a (suc k)) u v eu ev great

-- The interface decoder accepts the reduced source pair.
replay : ∀ {a b} (result : Reduction a b) →
  Σ Rational (λ r → decode (nonnegative (numerator result)) (suc (denominator-minus-one result)) ≡ just r)
replay result = decode-complete _ _ (reduced (coprime result))

pair : ∀ {a b} → Reduction a b → Σ N (λ _ → N)
pair r = numerator r , suc (denominator-minus-one r)

-- A cross product characterizes equality of fractions at positive denominators.
Cross : N → N → N → N → Set
Cross a b c d = multiple d a ≡ multiple b c

suc-factor : ∀ b n → multiple (suc b) n ≡ multiple b n + n
suc-factor b zero = refl
suc-factor b (suc n) = cong suc
  (cong (_+ b) (suc-factor b n) ∙ switch (multiple b n) n b)

mult-commute : ∀ a b → multiple a b ≡ multiple b a
mult-commute a zero = sym (zero-product a)
mult-commute a (suc b) = cong (_+ a) (mult-commute a b) ∙ sym (suc-factor b a)

swap-factors : ∀ a b n → multiple a (multiple b n) ≡ multiple b (multiple a n)
swap-factors a b n =
  sym (mult-assoc a b n) ∙ cong (λ t → multiple t n) (mult-commute a b) ∙ mult-assoc b a n

-- If a/b is reduced and equals c/d, its denominator divides d.
denominator-divides : ∀ a b c d → Coprime a b → Cross a b c d → b ∣ d
denominator-divides a b c d coprime cross with
  Greatest.common (scaled-at d a b (accessible b)) b (c , sym cross) (d , mult-commute b d)
... | t , eq = t , (eq ∙ cong (multiple d) (one-from-coprime coprime) ∙ zero-left d)

mutual-divisors : ∀ b d → suc b ∣ d → d ∣ suc b → suc b ≡ d
mutual-divisors b ._ (u , refl) (v , eq) with one-divisor {u} (v , cancel-positive b (multiple u v) 1
  (sym (mult-assoc (suc b) u v) ∙ eq ∙ sym (zero-left (suc b))))
... | refl = sym (zero-left (suc b))

reduced-unique : ∀ a b c d → Coprime a (suc b) → Coprime c (suc d) →
                 Cross a (suc b) c (suc d) → (a , suc b) ≡ (c , suc d)
reduced-unique a b c d left right cross with
  mutual-divisors b (suc d) (denominator-divides a (suc b) c (suc d) left cross)
                            (denominator-divides c (suc d) a (suc b) right (sym cross))
... | refl = cong (_, suc b) (cancel-positive b a c cross)

-- Removing a positive common factor from one side preserves cross equality.
cancel-left : ∀ {a b c d} (r : Reduction a b) → Cross a b c d →
              Cross (numerator r) (suc (denominator-minus-one r)) c d
cancel-left {c = c} {d = d} (reduction u v g eu ev reduced-pair) eq =
  cancel-positive g (multiple d u) (multiple (suc v) c)
    (swap-factors (suc g) d u ∙ cong (multiple d) eu ∙ eq ∙
     cong (λ x → multiple x c) (sym ev) ∙ mult-assoc (suc g) (suc v) c)

same-pair : ∀ {a b c d} (r : Reduction a b) (s : Reduction c d) → Cross a b c d → pair r ≡ pair s
same-pair {c = c} {d = d} r s eq = reduced-unique _ _ _ _ (coprime r) (coprime s)
  (sym (cancel-left {c = numerator r} {d = suc (denominator-minus-one r)} s
    (sym (cancel-left {c = c} {d = d} r eq))))

decode-pair : Σ N (λ _ → N) → Maybe Rational
decode-pair (a , b) = decode (nonnegative a) b

same-value : ∀ a b c d → Cross a (suc b) c (suc d) →
  decode-pair (pair (normalize a b)) ≡ decode-pair (pair (normalize c d))
same-value a b c d eq = cong decode-pair (same-pair (normalize a b) (normalize c d) eq)

-- Appending a zero to the fractional part multiplies both raw values by ten.
trailing-zero : ∀ a k →
  decode-pair (pair (normalize a k)) ≡
  decode-pair (pair (normalize (multiple 10 a) (multiple 10 k + 9)))
trailing-zero a k = same-value a k (multiple 10 a) (multiple 10 k + 9)
  (mult-assoc 10 (suc k) a ∙ swap-factors 10 (suc k) a)

twenty-hundredths : pair (normalize 20 99) ≡ (1 , 5)
twenty-hundredths = refl

two-tenths : pair (normalize 2 9) ≡ (1 , 5)
two-tenths = refl

zero-tenths : pair (normalize 0 9) ≡ (0 , 1)
zero-tenths = refl

an-integer : pair (normalize 20 9) ≡ (2 , 1)
an-integer = refl

-- The factor represented by k is suc k, so scaling always preserves the sign.
module SignedPairs where
  open import RationalLiteral using (Signed; negative; magnitude; Canonical; decode-sound)
  open import IntegerConversions using (justValue)
  open import Agda.Builtin.Maybe using (nothing)

  signed-scale : N → Signed → Signed
  signed-scale k (nonnegative n) = nonnegative (multiple (suc k) n)
  signed-scale k (negative n) = negative (multiple (suc k) n + k)

  signed-scale-magnitude : ∀ k z → magnitude (signed-scale k z) ≡ multiple (suc k) (magnitude z)
  signed-scale-magnitude k (nonnegative n) = refl
  signed-scale-magnitude k (negative n) = refl

  magnitude-pair : ∀ p b q d → Canonical p (suc b) → Canonical q (suc d) →
                   signed-scale d p ≡ signed-scale b q →
                   (magnitude p , suc b) ≡ (magnitude q , suc d)
  magnitude-pair p b q d (reduced lp) (reduced rp) eq =
    reduced-unique (magnitude p) b (magnitude q) d lp rp
      (sym (signed-scale-magnitude d p) ∙ cong magnitude eq ∙ signed-scale-magnitude b q)

  unique-pair : ∀ p b q d → Canonical p (suc b) → Canonical q (suc d) →
                signed-scale d p ≡ signed-scale b q → (p , suc b) ≡ (q , suc d)
  unique-pair (nonnegative n) b (negative m) d lp rp ()
  unique-pair (negative n) b (nonnegative m) d lp rp ()
  unique-pair (nonnegative n) b (nonnegative m) d lp rp eq
    with magnitude-pair (nonnegative n) b (nonnegative m) d lp rp eq
  ... | refl = refl
  unique-pair (negative n) b (negative m) d lp rp eq
    with magnitude-pair (negative n) b (negative m) d lp rp eq
  ... | refl = refl

  decode-signed : Σ Signed (λ _ → N) → Maybe Rational
  decode-signed (p , q) = decode p q

  same-accepted-value : ∀ p b q d {x y} →
    decode p (suc b) ≡ just x → decode q (suc d) ≡ just y →
    signed-scale d p ≡ signed-scale b q → x ≡ y
  same-accepted-value p b q d left right eq = justValue
    (sym left ∙ cong decode-signed
      (unique-pair p b q d (decode-sound p (suc b) left) (decode-sound q (suc d) right) eq) ∙ right)

  -- −1/2 and −2/4 agree under cross multiplication; only one input is canonical.
  common-negative-ratio : signed-scale 3 (negative 0) ≡ signed-scale 1 (negative 1)
  common-negative-ratio = refl

  unreduced-negative : decode (negative 1) 4 ≡ nothing
  unreduced-negative = refl

  -- Include values constructed with an arbitrary checked witness.
  open import RationalLiteral using (rational; module Witnesses)
  open Rational

  scale-signed : N → Signed → Signed
  scale-signed zero p = nonnegative 0
  scale-signed (suc k) p = signed-scale k p

  SameFraction : Rational → Rational → Set
  SameFraction x y = scale-signed (denominator y) (numerator x) ≡ scale-signed (denominator x) (numerator y)

  from-cross-products : (x y : Rational) → SameFraction x y → x ≡ y
  from-cross-products (rational p zero ()) _
  from-cross-products (rational p (suc b) h) (rational q zero ())
  from-cross-products x@(rational p (suc b) h) y@(rational q (suc d) k) cross =
    same-accepted-value p b q d (Witnesses.recover x) (Witnesses.recover y) cross

  to-cross-products : {x y : Rational} → x ≡ y → SameFraction x y
  to-cross-products refl = refl
