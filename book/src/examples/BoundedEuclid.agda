{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module BoundedEuclid where

open import WellFounded
open DivisionEquation using (cong; tight; _+_)
open import GreatestDivisor using (sym; _∙_; zero-left; suc-left; cancel)
open Remainder using (value; smaller)

-- For divisor S k, count the distance to k, wrapping at zero.
tick : N → N → N
tick k zero = k
tick k (suc c) = c

count : N → N → N
count zero k = k
count (suc a) k = tick k (count a k)

pred : N → N
pred = tick zero

minus : N → N → N
minus k zero = k
minus k (suc c) = pred (minus k c)

rest : N → N → N
rest a k = minus k (count a k)

private
  impossible : ∀ {A : Set} {k} → suc k ≤ k → A
  impossible (s≤ e) = impossible e

  wrap : ∀ k c r → c + r ≡ k → suc r ≡ suc k → tick k c + zero ≡ k
  wrap k c .k eq refl rewrite cancel k (eq ∙ sym (zero-left k)) = refl

  advance : ∀ k c r → c + r ≡ k → suc r ≤ k → tick k c + suc r ≡ k
  advance k zero r eq p rewrite zero-left r with eq
  ... | refl = impossible p
  advance k (suc c) r eq p = sym (suc-left c r) ∙ eq

gap : ∀ a k → count a k + value (remainder a k) ≡ k
gap zero k = refl
gap (suc a) k with remainder a k | gap a k
... | prev | eq with less? (suc (value prev)) (suc k) in test
...   | none = wrap k (count a k) (value prev) eq (tight (smaller prev) test)
...   | some p = advance k (count a k) (value prev) eq (predecessors p)

private
  slide : ∀ k c → pred (minus (suc k) c) ≡ minus k c
  slide k zero = refl
  slide k (suc c) = cong pred (slide k c)

  remove : ∀ c r → minus (c + r) c ≡ r
  remove zero r = zero-left r
  remove (suc c) r rewrite suc-left c r | slide (c + r) c = remove c r

correct : ∀ a k → rest a k ≡ value (remainder a k)
correct a k = cong (λ n → minus n (count a k)) (sym (gap a k)) ∙ remove (count a k) (value (remainder a k))

run : N → N → N → N
run zero a b = a
run (suc n) a zero = a
run (suc n) a (suc k) = run n (suc k) (rest a k)

-- Every positive step consumes one unit of the bound and decreases the divisor.
enough : ∀ n a b → b ≤ n → ∀ (w : Acc _<_ b) →
  run n a b ≡ wfRec N _<_ (λ _ → N → N) gcdStep b w a
enough zero a zero _ (intro _ _) = refl
enough (suc n) a zero _ (intro _ _) = refl
enough (suc n) a (suc k) (s≤ p) (intro _ child) rewrite correct a k =
  enough n (suc k) (value r) (transitive (predecessors (smaller r)) p) (child (value r) (smaller r))
  where r = remainder a k

agrees : ∀ a b → run b a b ≡ gcd a b
agrees a b = enough b a b (reflexive b) (accessible b)

short : run 1 1 5 ≡ 5
short = refl

full : run 5 1 5 ≡ 1
full = refl
