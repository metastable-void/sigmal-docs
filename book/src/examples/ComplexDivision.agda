{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComplexDivision where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import RationalLiteral using (Signed; nonnegative; negative; Rational; rational;
  magnitude; valid-magnitude; valid-complete; valid-sound; reduced; module Negation)
open import RationalReduction using (Reduction; normalize; module SignedPairs)
open import FunctionTerms using (cong; cong₂; sym)
open import GreatestDivisor using (_∙_)
open import WellFounded using (module DivisionEquation)
open DivisionEquation using (multiple)

-- Swapping the two positive magnitudes preserves their common divisors.
swap-proof : ∀ a b → valid-magnitude (suc a) (suc b) ≡ true →
                      valid-magnitude (suc b) (suc a) ≡ true
swap-proof a b h with valid-sound (nonnegative (suc a)) (suc b) h
... | reduced coprime = valid-complete (nonnegative (suc b)) (suc a)
  (reduced (λ d db da → coprime d da db))

reciprocal : Rational → Maybe Rational
reciprocal (rational p zero ())
reciprocal (rational (nonnegative zero) (suc b) h) = nothing
reciprocal (rational (nonnegative (suc a)) (suc b) h) =
  just (rational (nonnegative (suc b)) (suc a) (swap-proof a b h))
reciprocal (rational (negative a) (suc b) h) =
  just (rational (negative b) (suc a) (swap-proof a b h))

-- The branch proof uses the checked reduction contract for arbitrary inputs.
module Arithmetic (reduce : ∀ n k → Reduction n (suc k)) where
  -- Build the scalar operations from the existing reduction to lowest terms.
  unsigned-ratio : Nat → Nat → Rational
  unsigned-ratio n k with reduce n k
  ... | r = rational (nonnegative a) (suc b) (valid-complete (nonnegative a) (suc b)
      (reduced (Reduction.coprime r)))
    where
    a = Reduction.numerator r
    b = Reduction.denominator-minus-one r

  ratio : Signed → Nat → Rational
  ratio (nonnegative n) k = unsigned-ratio n k
  ratio (negative n) k = Negation.negate (unsigned-ratio (suc n) k)

  difference : Nat → Nat → Signed
  difference a zero = nonnegative a
  difference zero (suc b) = negative b
  difference (suc a) (suc b) = difference a b

  add-integers : Signed → Signed → Signed
  add-integers (nonnegative a) (nonnegative b) = nonnegative (a + b)
  add-integers (nonnegative a) (negative b) = difference a (suc b)
  add-integers (negative a) (nonnegative b) = difference b (suc a)
  add-integers (negative a) (negative b) = negative (suc (a + b))

  mul-integers : Signed → Signed → Signed
  mul-integers (nonnegative a) (nonnegative b) = nonnegative (a * b)
  mul-integers (nonnegative a) (negative b) = difference 0 (a * suc b)
  mul-integers (negative a) (nonnegative b) = difference 0 (suc a * b)
  mul-integers (negative a) (negative b) = nonnegative (suc a * suc b)

  -- The product of denominators (1 + b)(1 + d) has predecessor b + d + bd.
  combine : (Signed → Nat → Signed → Nat → Signed) → Rational → Rational → Rational
  combine f (rational p zero ()) y
  combine f x (rational q zero ())
  combine f (rational p (suc b) _) (rational q (suc d) _) =
    ratio (f p (suc b) q (suc d)) (b + d + b * d)

  add mul sub : Rational → Rational → Rational
  add = combine (λ p b q d → add-integers (SignedPairs.scale-signed d p) (SignedPairs.scale-signed b q))
  mul = combine (λ p _ q _ → mul-integers p q)
  sub x y = add x (Negation.negate y)

  Complex = Σ Rational (λ _ → Rational)

  map-success : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
  map-success f nothing = nothing
  map-success f (just a) = just (f a)

  divide : Complex → Complex → Maybe Complex
  divide (a , b) (c , d) = map-success
    (λ k → mul k (add (mul a c) (mul b d)) , mul k (sub (mul b c) (mul a d)))
    (reciprocal (add (mul c c) (mul d d)))

  -- Classify the error branch for all inputs to the computation above.
  nonzero : Nat → Bool
  nonzero zero = false
  nonzero (suc _) = true

  _or_ : Bool → Bool → Bool
  false or b = b
  true  or b = true

  nz : Rational → Bool
  nz x = nonzero (magnitude (Rational.numerator x))

  nz-scale : ∀ k a → nonzero (multiple (suc k) a) ≡ nonzero a
  nz-scale k zero = refl
  nz-scale k (suc a) = refl

  -- The common factor cancelled during normalization is always positive.
  nz-reduced : ∀ {a k} (r : Reduction a (suc k)) → nonzero (Reduction.numerator r) ≡ nonzero a
  nz-reduced r = sym (nz-scale (Reduction.factor-minus-one r) (Reduction.numerator r))
               ∙ cong nonzero (Reduction.original-numerator r)

  nz-add : ∀ a b → nonzero (a + b) ≡ (nonzero a or nonzero b)
  nz-add zero b = refl
  nz-add (suc a) b = refl

  nz-sum : ∀ a k b l → nz (add (unsigned-ratio a k) (unsigned-ratio b l)) ≡ (nonzero a or nonzero b)
  nz-sum a k b l = nz-reduced (reduce (left + right) (i + j + i * j))
                 ∙ nz-add left right
                 ∙ cong₂ _or_ (nz-scale j u ∙ nz-reduced x) (nz-scale i v ∙ nz-reduced y)
    where
    x = reduce a k
    y = reduce b l
    u = Reduction.numerator x
    v = Reduction.numerator y
    i = Reduction.denominator-minus-one x
    j = Reduction.denominator-minus-one y
    left  = multiple (suc j) u
    right = multiple (suc i) v

  square-form : ∀ p b h → let x = rational p (suc b) h in
    mul x x ≡ unsigned-ratio (magnitude p * magnitude p) (b + b + b * b)
  square-form (nonnegative x) b h = refl
  square-form (negative x) b h = refl

  nz-square : ∀ n → nonzero (n * n) ≡ nonzero n
  nz-square zero = refl
  nz-square (suc n) = refl

  nz-norm : ∀ c d → nz (add (mul c c) (mul d d)) ≡ (nz c or nz d)
  nz-norm (rational p zero ()) d
  nz-norm c (rational q zero ())
  nz-norm (rational p (suc b) hp) (rational q (suc l) hq)
    = cong nz (cong₂ add (square-form p b hp) (square-form q l hq))
    ∙ nz-sum (magnitude p * magnitude p) (b + b + b * b)
           (magnitude q * magnitude q) (l + l + l * l)
    ∙ cong₂ _or_ (nz-square (magnitude p)) (nz-square (magnitude q))

  succeeds : ∀ {A : Set} → Maybe A → Bool
  succeeds nothing = false
  succeeds (just _) = true

  reciprocal-succeeds : ∀ r → succeeds (reciprocal r) ≡ nz r
  reciprocal-succeeds (rational p zero ())
  reciprocal-succeeds (rational (nonnegative zero) (suc b) _) = refl
  reciprocal-succeeds (rational (nonnegative (suc a)) (suc b) _) = refl
  reciprocal-succeeds (rational (negative a) (suc b) _) = refl

  map-succeeds : ∀ {A B : Set} (f : A → B) r → succeeds (map-success f r) ≡ succeeds r
  map-succeeds f nothing = refl
  map-succeeds f (just _) = refl

  division-succeeds : ∀ x c d → succeeds (divide x (c , d)) ≡ (nz c or nz d)
  division-succeeds (a , b) c d = map-succeeds
    (λ k → mul k (add (mul a c) (mul b d)) , mul k (sub (mul b c) (mul a d))) (reciprocal norm)
    ∙ reciprocal-succeeds norm ∙ nz-norm c d
    where norm = add (mul c c) (mul d d)

open Arithmetic normalize

-- Compare the public numerators and denominators of the two canonical results.
Fields = Σ Signed (λ _ → Nat)
fields : Rational → Fields
fields r = Rational.numerator r , Rational.denominator r

observed : Maybe Complex → Maybe (Σ Fields (λ _ → Fields))
observed nothing = nothing
observed (just (x , y)) = just (fields x , fields y)

zeroR = rational (nonnegative 0) 1 refl
oneR  = rational (nonnegative 1) 1 refl
twoR  = rational (nonnegative 2) 1 refl
half  = rational (nonnegative 1) 2 refl

zero-divisor : ∀ x → divide x (zeroR , zeroR) ≡ nothing
zero-divisor (a , b) = refl

one-over-one-plus-two-i : observed (divide (oneR , zeroR) (oneR , twoR)) ≡
  just ((nonnegative 1 , 5) , (negative 1 , 5))
one-over-one-plus-two-i = refl

-- (1/2 + i/2) / (1/2 - i/2) = i; the cancelled real part is 0/1.
fractional-divisor : observed (divide (half , half) (half , Negation.negate half)) ≡
  just ((nonnegative 0 , 1) , (nonnegative 1 , 1))
fractional-divisor = refl

negative-reciprocal : reciprocal (rational (negative 1) 3 refl) ≡
  just (rational (negative 2) 2 refl)
negative-reciprocal = refl

threeR = rational (nonnegative 3) 1 refl
fourR  = rational (nonnegative 4) 1 refl

both-components : observed (divide (oneR , twoR) (threeR , fourR)) ≡
  just ((nonnegative 11 , 25) , (nonnegative 2 , 25))
both-components = refl

times : Complex → Complex → Complex
times (a , b) (c , d) = sub (mul a c) (mul b d) , add (mul a d) (mul b c)

round-trip : observed (map-success (λ q → times q (oneR , twoR))
  (divide (oneR , zeroR) (oneR , twoR))) ≡ just ((nonnegative 1 , 1) , (nonnegative 0 , 1))
round-trip = refl
