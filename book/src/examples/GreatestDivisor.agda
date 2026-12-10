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

correct-at : (a b : N) (cert : Acc _<_ b) →
             Greatest a b (wfRec N _<_ (λ _ → N → N) gcdStep b cert a)
correct-at a zero (intro .zero children) =
  greatest (divides-self a) (divides-zero a) (λ _ da _ → da)
correct-at a (suc k) (intro .(suc k) children) with quotient a k
... | q , equation = previous q equation (correct-at (suc k) (value r) (children (value r) (smaller r)))
  where r = remainder a k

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
