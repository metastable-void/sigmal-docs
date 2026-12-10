{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DependentReductions where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record Package : Set₁ where
  field
    Carrier : Set
    item    : Carrier
    Family  : Carrier → Set
    payload : Family item

open Package

make : (A : Set) (x : A) (P : A → Set) → P x → Package
make A x P y = record { payload = y; Family = P; item = x; Carrier = A }

readPayload : (d : Package) → Family d (item d)
readPayload d = payload d

reduces : (A : Set) (x : A) (P : A → Set) (y : P x) →
          (let d = make A x P y in readPayload d) ≡ y
reduces A x P y = refl

keepOuter : (A : Set) (outer other : A) →
            ((λ (x : A) → λ (outer : A) → x) outer other) ≡ outer
keepOuter A outer other = refl

data N : Set where
  zero : N
  succ : N → N

data Vec (A : Set) : N → Set where
  nil  : Vec A zero
  cons : (n : N) → A → Vec A n → Vec A (succ n)

module VectorElimination
  (A : Set) (P : (n : N) → Vec A n → Set)
  (base : P zero nil)
  (step : (n : N) (x : A) (xs : Vec A n) →
          P n xs → P (succ n) (cons n x xs))
  where

  elim : (n : N) (xs : Vec A n) → P n xs
  elim .zero nil = base
  elim .(succ n) (cons n x xs) = step n x xs (elim n xs)

  consStep : (n : N) (x : A) (xs : Vec A n) →
             elim (succ n) (cons n x xs) ≡ step n x xs (elim n xs)
  consStep n x xs = refl
