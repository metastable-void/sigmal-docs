{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalCoverage where

open import DependentReductions using (N; zero; succ; _≡_; refl)

-- A hole stands for a well-typed residual natural-number expression.
data Index : Set where
  hole : N → Index
  z    : Index
  s    : Index → Index

value : (N → N) → Index → N
value env (hole i) = env i
value env z = zero
value env (s x) = succ (value env x)

data Clash : Index → Index → Set where
  zeroSucc : {y : Index} → Clash z (s y)
  succZero : {x : Index} → Clash (s x) z
  underSuc : {x y : Index} → Clash x y → Clash (s x) (s y)

data Maybe (A : Set) : Set where
  none : Maybe A
  some : A → Maybe A

search : (x y : Index) → Maybe (Clash x y)
search z (s y) = some zeroSucc
search (s x) z = some succZero
search (s x) (s y) with search x y
... | some p = some (underSuc p)
... | none = none
search _ _ = none

data Empty : Set where
data Unit : Set where
  unit : Unit

classify : N → Set
classify zero = Unit
classify (succ _) = Empty

transport : (F : N → Set) {x y : N} → x ≡ y → F x → F y
transport F refl v = v

sym : {x y : N} → x ≡ y → y ≡ x
sym refl = refl

pred : N → N
pred zero = zero
pred (succ n) = n

peel : {x y : N} → x ≡ y → pred x ≡ pred y
peel refl = refl

replay : {x y : Index} → Clash x y → (env : N → N) →
         value env x ≡ value env y → Empty
replay zeroSucc env e = transport classify e unit
replay succZero env e = transport classify (sym e) unit
replay (underSuc p) env e = replay p env (peel e)

-- Two equal outer constructors hide a contradiction at the third.
two : Index
two = s (s z)

threeMore : Index
threeMore = s (s (s (hole zero)))

findsClash : search two threeMore ≡ some (underSuc (underSuc zeroSucc))
findsClash = refl

-- Assigning zero to the residual would make the two indices equal.
stuck : search (s (hole zero)) (s z) ≡ none
stuck = refl

-- The constructor search stops here. Induction on the shared input supplies a proof.
noNext : (n : N) → n ≡ succ n → Empty
noNext zero e = transport classify e unit
noNext (succ k) e = noNext k (peel e)

fromEmpty : {A : Set} → Empty → A
fromEmpty ()

data Reading (n m : N) : Set where
  payload : N → Reading n m
  step    : n ≡ succ m → Reading n m

readSame : (n : N) → Reading n n → N
readSame n (payload x) = x
readSame n (step e) = fromEmpty (noNext n e)

payloadRoundTrip : (n : N) (w : Reading n n) → payload (readSame n w) ≡ w
payloadRoundTrip n (payload x) = refl
payloadRoundTrip n (step e) = fromEmpty (noNext n e)

reachableStep : (m : N) → Reading (succ m) m
reachableStep m = step refl
