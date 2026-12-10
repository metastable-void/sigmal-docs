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

open import Agda.Builtin.Nat public using (zero) renaming (Nat to N; suc to succ)

data Branded (key : N) : Set₁ where
  wrap : Package → Branded key

unpack : ∀ {key} → Branded key → Package
unpack (wrap p) = p

readBranded : ∀ {key} (u : Branded key) → Family (unpack u) (item (unpack u))
readBranded u = payload (unpack u)

brandedReduction : (key : N) (A : Set) (x : A) (P : A → Set) (y : P x) →
                   readBranded (wrap {key} (make A x P y)) ≡ y
brandedReduction key A x P y = refl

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

data Tree : Set where
  leaf : Tree
  fork : (N → Tree) → Tree

foldTree : {A : Set} → A → ((N → A) → A) → Tree → A
foldTree base branch leaf = base
foldTree base branch (fork children) = branch (λ i → foldTree base branch (children i))

chain : N → Tree
chain zero = leaf
chain (succ n) = fork (λ _ → chain n)

fan : Tree
fan = fork chain

depth : Tree → N → N
depth = foldTree (λ _ → zero) (λ ih i → succ (ih i i))

succEq : {m n : N} → m ≡ n → succ m ≡ succ n
succEq refl = refl

chainDepth : (n i : N) → depth (chain n) i ≡ n
chainDepth zero i = refl
chainDepth (succ n) i = succEq (chainDepth n i)

fanDepth : (n : N) → depth fan n ≡ succ n
fanDepth n = succEq (chainDepth n n)
