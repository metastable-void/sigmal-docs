{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module GreatestDivisor where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import WellFounded using (N; zero; suc; _≡_; refl; Acc; intro; _<_; wfRec;
                              gcdStep; gcd; accessible; remainder; module Remainder;
                              module DivisionEquation)
open DivisionEquation using (_+_; multiple; cong; quotient)
open Remainder

infixr 2 _∙_
_∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ p = p

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

zero-left : ∀ n → zero + n ≡ n
zero-left zero = refl
zero-left (suc n) = cong suc (zero-left n)

suc-left : ∀ a b → suc a + b ≡ suc (a + b)
suc-left a zero = refl
suc-left a (suc b) = cong suc (suc-left a b)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc a b zero = refl
assoc a b (suc c) = cong suc (assoc a b c)

commute : ∀ a b → a + b ≡ b + a
commute a zero = sym (zero-left a)
commute a (suc b) = cong suc (commute a b) ∙ sym (suc-left b a)

switch : ∀ a b c → (a + b) + c ≡ (a + c) + b
switch a b c = assoc a b c ∙ cong (a +_) (commute b c) ∙ sym (assoc a c b)

cancel : ∀ {a b} c → a + c ≡ b + c → a ≡ b
cancel zero eq = eq
cancel (suc c) eq = cancel c (cong pred eq)
  where pred : N → N
        pred zero = zero
        pred (suc n) = n

mult-add : ∀ d m n → multiple d (m + n) ≡ multiple d m + multiple d n
mult-add d m zero = refl
mult-add d m (suc n) =
  cong (_+ d) (mult-add d m n) ∙ assoc (multiple d m) (multiple d n) d

mult-assoc : ∀ g d t → multiple (multiple g d) t ≡ multiple g (multiple d t)
mult-assoc g d zero = refl
mult-assoc g d (suc t) =
  cong (_+ multiple g d) (mult-assoc g d t) ∙ sym (mult-add g (multiple d t) d)

one-times : ∀ n → multiple 1 n ≡ n
one-times zero = refl
one-times (suc n) = cong suc (one-times n)

infix 4 _∣_
_∣_ : N → N → Set
d ∣ n = Σ N (λ q → multiple d q ≡ n)

divides-zero : ∀ d → d ∣ zero
divides-zero d = 0 , refl

divides-self : ∀ d → d ∣ d
divides-self d = 1 , zero-left d

add-divisible : ∀ {d a b} → d ∣ a → d ∣ b → d ∣ (a + b)
add-divisible {d} (m , refl) (n , refl) = (m + n) , mult-add d m n

scale : ∀ {d b} q → d ∣ b → d ∣ multiple b q
scale {d} zero db = divides-zero d
scale (suc q) db = add-divisible (scale q db) db

-- Remove a common multiple from a sum, including when the divisor is zero.
difference : ∀ d u v r → multiple d u + r ≡ multiple d v → d ∣ r
difference d zero v r eq = v , (sym eq ∙ zero-left r)
difference d (suc u) zero zero eq = divides-zero d
difference d (suc u) zero (suc r) ()
difference d (suc u) (suc v) r eq = difference d u v r
  (cancel d (sym (switch (multiple d u) d r) ∙ eq))

remove : ∀ {d a prefix} r → d ∣ prefix → d ∣ a → prefix + r ≡ a → d ∣ r
remove {d} r (u , refl) (v , refl) eq = difference d u v r eq

record Greatest (a b g : N) : Set where
  constructor greatest
  field
    left : g ∣ a
    right : g ∣ b
    common : ∀ d → d ∣ a → d ∣ b → d ∣ g
open Greatest

-- a = q b + r gives the same common divisors on the two calls.
previous : ∀ {a b r g} q → multiple b q + r ≡ a → Greatest b r g → Greatest a b g
previous q refl next = greatest (add-divisible (scale q (left next)) (right next)) (left next)
  (λ d da db → common next d db (remove _ (scale q db) da refl))

-- The same Euclidean step works on the scaled dividend, divisor, and remainder.
scaled-equation : ∀ s b q r a → multiple b q + r ≡ a →
                  multiple (multiple s b) q + multiple s r ≡ multiple s a
scaled-equation s b q r a eq =
  cong (_+ multiple s r) (mult-assoc s b q) ∙ sym (mult-add s (multiple b q) r) ∙ cong (multiple s) eq

scaled-at : ∀ s a b (cert : Acc _<_ b) →
            Greatest (multiple s a) (multiple s b) (multiple s (wfRec N _<_ (λ _ → N → N) gcdStep b cert a))
scaled-at s a zero (intro .zero children) =
  greatest (divides-self (multiple s a)) (divides-zero (multiple s a)) (λ _ da _ → da)
scaled-at s a (suc k) (intro .(suc k) children) with quotient a k
... | q , equation = previous q (scaled-equation s (suc k) q (value r) a equation)
  (scaled-at s (suc k) (value r) (children (value r) (smaller r)))
  where r = remainder a k

unscale-one : ∀ a b g → Greatest (multiple 1 a) (multiple 1 b) (multiple 1 g) → Greatest a b g
unscale-one a b g rewrite one-times a | one-times b | one-times g = λ spec → spec

correct-at : (a b : N) (cert : Acc _<_ b) →
             Greatest a b (wfRec N _<_ (λ _ → N → N) gcdStep b cert a)
correct-at a b cert = unscale-one a b _ (scaled-at 1 a b cert)

gcd-correct : ∀ a b → Greatest a b (gcd a b)
gcd-correct a b = correct-at a b (accessible b)

-- Only one divides one. The zero-divisor case works for every proposed multiplier.
zero-product : ∀ q → multiple zero q ≡ zero
zero-product zero = refl
zero-product (suc q) = zero-product q

one-divisor : ∀ {d} → d ∣ 1 → d ≡ 1
one-divisor {zero} (q , eq) with sym (zero-product q) ∙ eq
... | ()
one-divisor {suc zero} witness = refl
one-divisor {suc (suc d)} (zero , ())
one-divisor {suc (suc d)} (suc q , ())

Coprime : N → N → Set
Coprime a b = ∀ d → d ∣ a → d ∣ b → d ≡ 1

coprime-from-one : ∀ {a b} → gcd a b ≡ 1 → Coprime a b
coprime-from-one {a} {b} eq d da db with common (gcd-correct a b) d da db
... | q , witness = one-divisor (q , (witness ∙ eq))

one-from-coprime : ∀ {a b} → Coprime a b → gcd a b ≡ 1
one-from-coprime {a} {b} coprime =
  coprime (gcd a b) (left (gcd-correct a b)) (right (gcd-correct a b))
