{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WellFounded where

data Acc {A : Set} (R : A → A → Set) : A → Set where
  intro : (x : A) → ((y : A) → R y x → Acc R y) → Acc R x

wfRec : (A : Set) (R : A → A → Set) (P : A → Set) →
        ((x : A) → ((y : A) → R y x → P y) → P x) →
        (x : A) → Acc R x → P x
wfRec A R P step x (intro .x children) =
  step x (λ y edge → wfRec A R P step y (children y edge))

data N : Set where
  zero : N
  suc  : N → N

{-# BUILTIN NATURAL N #-}

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data _≤_ : N → N → Set where
  z≤ : {n : N} → zero ≤ n
  s≤ : {m n : N} → m ≤ n → suc m ≤ suc n

_<_ : N → N → Set
m < n = suc m ≤ n

reflexive : (n : N) → n ≤ n
reflexive zero = z≤
reflexive (suc n) = s≤ (reflexive n)

transitive : {i j k : N} → i ≤ j → j ≤ k → i ≤ k
transitive z≤ _ = z≤
transitive (s≤ p) (s≤ q) = s≤ (transitive p q)

predecessors : {m n : N} → suc m ≤ suc n → m ≤ n
predecessors (s≤ p) = p

bounded : (n x : N) → x ≤ n → Acc _<_ x
bounded zero .zero z≤ = intro zero (λ y ())
bounded (suc n) x p = intro x (λ y q → bounded n y (predecessors (transitive q p)))

accessible : (x : N) → Acc _<_ x
accessible x = bounded x x (reflexive x)

data Option (A : Set) : Set where
  none : Option A
  some : A → Option A

less? : (m n : N) → Option (m < n)
less? _ zero = none
less? zero (suc n) = some (s≤ z≤)
less? (suc m) (suc n) with less? m n
... | none = none
... | some p = some (s≤ p)

record Remainder (b : N) : Set where
  constructor result
  field
    value   : N
    smaller : value < b

open Remainder

remainder : (a k : N) → Remainder (suc k)
remainder zero k = result zero (s≤ z≤)
remainder (suc a) k with remainder a k
... | prev with less? (suc (value prev)) (suc k)
...   | none = result zero (s≤ z≤)
...   | some p = result (suc (value prev)) p

divide : (a b : N) → Option (Remainder b)
divide a zero = none
divide a (suc k) = some (remainder a k)

gcdStep : (b : N) → ((y : N) → y < b → N → N) → N → N
gcdStep b down a with divide a b
... | none = a
... | some r = down (value r) (smaller r) b

gcd : N → N → N
gcd a b = wfRec N _<_ (λ _ → N → N) gcdStep b (accessible b) a

example : gcd 21 15 ≡ 3
example = refl

zeroDivisor : gcd 21 0 ≡ 21
zeroDivisor = refl
