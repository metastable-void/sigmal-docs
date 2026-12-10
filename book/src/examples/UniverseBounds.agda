{-# OPTIONS --safe --without-K --no-cumulativity #-}

module UniverseBounds where

open import Agda.Primitive using (Level; lzero; lsuc; Setω)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)

fixed : Set₁
fixed = Nat → Set

genericIdentity : Setω
genericIdentity = (u : Level) (A : Set u) → A → A

omegaUniverse : Setω₁
omegaUniverse = Setω

data _≤_ : Nat → Nat → Set where
  zero≤ : {n : Nat} → zero ≤ n
  suc≤  : {m n : Nat} → m ≤ n → suc m ≤ suc n

data Empty : Set where

aboveSelf : (n : Nat) → suc n ≤ n → Empty
aboveSelf zero ()
aboveSelf (suc n) (suc≤ p) = aboveSelf n p

level : Bool → Nat → Nat
level true  n = zero
level false n = n

Bound : Bool → Nat → Set
Bound b k = (n : Nat) → suc (level b n) ≤ k

oneBoundsTrue : Bound true 1
oneBoundsTrue n = suc≤ zero≤

oneIsLeast : (k : Nat) → Bound true k → 1 ≤ k
oneIsLeast k bound = bound zero

falseHasNoFiniteBound : (k : Nat) → Bound false k → Empty
falseHasNoFiniteBound k bound = aboveSelf k (bound k)

asLevel : Nat → Level
asLevel zero = lzero
asLevel (suc n) = lsuc (asLevel n)

record Packet : Setω where
  field
    n       : Nat
    Carrier : Set (asLevel n)
    item    : Carrier

open Packet

small : Packet
small = record { n = 0; Carrier = Nat; item = 7 }

large : Packet
large = record { n = 1; Carrier = Set; item = Nat }

unpack : (p : Packet) → Carrier p
unpack p = item p

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

readSmall : unpack small ≡ 7
readSmall = refl

readLarge : unpack large
readLarge = 7

choose : Bool → Nat
choose true = 0
choose false = 3

fourBounds : (b : Bool) → suc (choose b) ≤ 4
fourBounds true = suc≤ zero≤
fourBounds false = suc≤ (suc≤ (suc≤ (suc≤ zero≤)))

fourIsLeast : (k : Nat) → ((b : Bool) → suc (choose b) ≤ k) → 4 ≤ k
fourIsLeast k bound = bound false

module EnumApplication (g : (b : Bool) → Set (asLevel (choose b))) where
  first : Set
  first = g true

  second : Set₃
  second = g false

idAt : (u : Nat) (A : Set (asLevel u)) → A → A
idAt u A x = x

forward : (p : Packet) → Carrier p
forward p = idAt (n p) (Carrier p) (item p)

forwardSmall : forward small ≡ 7
forwardSmall = refl
