{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalCoverage where

open import DependentReductions using (N; zero; succ; succEq; _≡_; refl)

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

module EqualityProofs where
  J : ∀ {A : Set} (x : A) (P : (y : A) → x ≡ y → Set) →
      P x refl → (y : A) (p : x ≡ y) → P y p
  J x P branch .x refl = branch

  fixed : ∀ {A : Set} (x : A) → x ≡ x → N
  fixed x = J x (λ y p → N) 7 x

  fixed-at-refl : ∀ {A : Set} (x : A) → fixed x refl ≡ 7
  fixed-at-refl x = refl

  record Endpoint {A : Set} (x : A) : Set where
    constructor pack
    field
      y : A
      path : x ≡ y

  packed-equality : ∀ {A : Set} (x y : A) (q : x ≡ y) →
                    pack {x = x} y q ≡ pack x refl
  packed-equality x y q = J x (λ y q → pack y q ≡ pack x refl) refl y q

  Code : N → N → Set
  Code zero zero = Unit
  Code zero (succ n) = Empty
  Code (succ m) zero = Empty
  Code (succ m) (succ n) = Code m n

  base : ∀ m → Code m m
  base zero = unit
  base (succ m) = base m

  encode : ∀ m n → m ≡ n → Code m n
  encode m n p = transport (Code m) p (base m)

  decode : ∀ m n → Code m n → m ≡ n
  decode zero zero unit = refl
  decode zero (succ n) ()
  decode (succ m) zero ()
  decode (succ m) (succ n) c = succEq (decode m n c)

  map-eq : ∀ {A B : Set} (f : A → B) {a b} → a ≡ b → f a ≡ f b
  map-eq f refl = refl

  decode-base : ∀ m → decode m m (base m) ≡ refl
  decode-base zero = refl
  decode-base (succ m) = map-eq succEq (decode-base m)

  decode-encode : ∀ m n (p : m ≡ n) → decode m n (encode m n p) ≡ p
  decode-encode m .m refl = decode-base m

  unique-code : ∀ m n (a b : Code m n) → a ≡ b
  unique-code zero zero unit unit = refl
  unique-code zero (succ n) ()
  unique-code (succ m) zero ()
  unique-code (succ m) (succ n) = unique-code m n

  connect : ∀ {A : Set} {a b c d : A} → b ≡ a → b ≡ c → c ≡ d → a ≡ d
  connect refl refl refl = refl

  unique-nat-equality : ∀ m n (p q : m ≡ n) → p ≡ q
  unique-nat-equality m n p q = connect (decode-encode m n p)
    (map-eq (decode m n) (unique-code m n (encode m n p) (encode m n q)))
    (decode-encode m n q)
