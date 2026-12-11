{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DependentReductions where

data _≡_ {ℓ} {A : Set ℓ} (x : A) : A → Set ℓ where
  refl : x ≡ x

module ClosedIdentity where
  data Unary : Set where
    base : Unary
    next : Unary → Unary

  identity : (A : Set) → A → A
  identity A x = x

  proof : identity Unary base ≡ base
  proof = refl

  data Empty : Set where

  unequal : identity Unary base ≡ next base → Empty
  unequal ()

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

-- Numbers stand for resolved brand keys. The payload stays a parameter at every level.
data Branded {ℓ} (key : N) (R : Set ℓ) : Set ℓ where
  wrap : R → Branded key R

unpack : ∀ {ℓ key} {R : Set ℓ} → Branded key R → R
unpack (wrap p) = p

readBranded : ∀ {key} (u : Branded key Package) → Family (unpack u) (item (unpack u))
readBranded u = payload (unpack u)

brandedReduction : (key : N) (A : Set) (x : A) (P : A → Set) (y : P x) →
                   readBranded (wrap {key = key} (make A x P y)) ≡ y
brandedReduction key A x P y = refl

rewrap : ∀ {key} {R : Set} (x : Branded key R) → wrap (unpack x) ≡ x
rewrap (wrap r) = refl

module Destructure (key : N) where
  Box = Branded key Package

  projected-type : Box → Set
  projected-type p = Carrier (unpack p)

  matched-type : Box → Set
  matched-type (wrap r) = Carrier r

  selected : (p : Box) → projected-type p
  selected p = item (unpack p)

  -- The explicit motive is checked for an arbitrary package.
  eliminate : ∀ {ℓ} (P : Box → Set ℓ) → ((r : Package) → P (wrap r)) → (p : Box) → P p
  eliminate P arm (wrap r) = arm r

  matched : (p : Box) → projected-type p
  matched = eliminate projected-type item

  at-matched-type : (p : Box) → matched-type p
  at-matched-type = eliminate matched-type item

  values-agree : (p : Box) → selected p ≡ matched p
  values-agree = eliminate (λ p → selected p ≡ matched p) (λ r → refl)

  types-agree : (p : Box) → projected-type p ≡ matched-type p
  types-agree = eliminate (λ p → projected-type p ≡ matched-type p) (λ r → refl)

  convert-item : (p : Box) → projected-type p → matched-type p
  convert-item = eliminate (λ q → projected-type q → matched-type q) (λ r x → x)

  at-constructor : (r : Package) (x : Carrier r) → convert-item (wrap r) x ≡ x
  at-constructor r x = refl

record Cell (A : Set) : Set where
  constructor cell
  field value : A

module BranchReplay where
  open import Agda.Builtin.Bool using (Bool; false; true)

  elim : (P : Bool → Set) → P false → P true → (b : Bool) → P b
  elim P f t false = f
  elim P f t true = t

  fromFalse : N
  fromFalse = Cell.value (elim (λ _ → Cell N) (cell 0) (cell 1) false)

  first : fromFalse ≡ 0
  first = refl

module WrapClient (brand : N) where
  generic : (A : Set) → Set
  generic A = Branded brand (Cell A)

  concrete : Set
  concrete = Branded brand (Cell N)

  read : concrete → N
  read x = Cell.value (unpack x)

  receive : generic N → concrete
  receive w = w

  makeFromRow : Cell N → concrete
  makeFromRow = wrap

  agreement : (x : N) → read (receive (makeFromRow (cell x))) ≡ x
  agreement x = refl

module StandardFlags where
  -- The two sites have already been resolved against their logical producers.
  data Site : Set where
    standard other : Site

  data FlagAt (brand : Site) : Set where
    False True : FlagAt brand

  Bool = FlagAt standard

  data Copy : Set where
    False True : Copy

  toBool : Copy → Bool
  toBool False = FlagAt.False
  toBool True = FlagAt.True

  fromBool : Bool → Copy
  fromBool False = Copy.False
  fromBool True = Copy.True

  round-trip : (b : Bool) → toBool (fromBool b) ≡ b
  round-trip False = refl
  round-trip True = refl

  elim : ∀ {ℓ} (P : Bool → Set ℓ) → P FlagAt.False → P FlagAt.True → (b : Bool) → P b
  elim P f t False = f
  elim P f t True = t

  data Reading : Bool → Set where
    on : N → Reading FlagAt.True
    off : Reading FlagAt.False

  read : Reading FlagAt.True → N
  read (on n) = n

  idle : Reading FlagAt.False → N
  idle off = 0

  stored : ∀ n → read (on n) ≡ n
  stored n = refl

  empty-reading : idle off ≡ 0
  empty-reading = refl

data Vec (A : Set) : N → Set where
  nil  : Vec A zero
  cons : (n : N) → A → Vec A n → Vec A (succ n)

module UnnamedFields where
  tailOf : ∀ {A n} → Vec A (succ n) → Vec A n
  tailOf (cons _ _ rest) = rest

  tail-of-cons : ∀ {A} n (x : A) rest → tailOf (cons n x rest) ≡ rest
  tail-of-cons n x rest = refl

  data Packet : Set₁ where
    pack : (A : Set) → A → (A → N) → Packet

  read : Packet → N
  read (pack _ x f) = f x

  read-packed : ∀ A (x : A) f → read (pack A x f) ≡ f x
  read-packed A x f = refl

module VectorElimination
  {ℓ} (A : Set) (P : (n : N) → Vec A n → Set ℓ)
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

module Membership where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Occurs (x : N) : List N → Set where
    here : ∀ tail → Occurs x (x ∷ tail)
    later : ∀ y tail → Occurs x tail → Occurs x (y ∷ tail)

  position : ∀ {x xs} → Occurs x xs → N
  position (here tail) = zero
  position (later y tail p) = succ (position p)

  two = 7 ∷ 7 ∷ []

  first second : Occurs 7 two
  first = here (7 ∷ [])
  second = later 7 (7 ∷ []) (here [])

  first-position : position first ≡ 0
  first-position = refl

  second-position : position second ≡ 1
  second-position = refl

  data Empty : Set where

  clash : ∀ {n} → n ≡ 0 → n ≡ 1 → Empty
  clash refl ()

  cannot-forget-position :
    (f : N → List N → N) → (∀ x xs (p : Occurs x xs) → f x xs ≡ position p) → Empty
  cannot-forget-position f agrees = clash (agrees 7 two first) (agrees 7 two second)

  -- Read the list element selected by the evidence.
  element : ∀ {x} (xs : List N) → Occurs x xs → N
  element (head ∷ tail) (here .tail) = head
  element (head ∷ tail) (later .head .tail p) = element tail p

  element-is-member : ∀ x xs (p : Occurs x xs) → element xs p ≡ x
  element-is-member x .(x ∷ tail) (here tail) = refl
  element-is-member x .(y ∷ tail) (later y tail p) = element-is-member x tail p
