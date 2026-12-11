{-# OPTIONS --safe --without-K --no-cumulativity #-}

module BoundedPositionLevels where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive using (Setω)
open import OptionWire using (Fin; first; next)
open import UniverseBounds using (_≤_; zero≤; suc≤; asLevel)

Position : Set
Position = Σ Nat Fin
Counts : Set
Counts = Σ Nat (λ _ → Nat)

place : (before after : Nat) → Fin (suc (before + after))
place zero after = first
place (suc before) after = next (place before after)

decode : Counts → Position
decode (b , a) = suc (b + a) , place b a

before : ∀ {n} → Fin n → Nat
before first = 0
before (next i) = suc (before i)

after : ∀ {n} → Fin n → Nat
after {suc a} first = a
after (next i) = after i

encode : Position → Counts
encode (n , i) = before i , after i

cong : ∀ {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

decode-encode : (p : Position) → decode (encode p) ≡ p
decode-encode (suc a , first) = refl
decode-encode (suc n , next i) =
  cong (λ p → suc (fst p) , next (snd p)) (decode-encode (n , i))

encode-decode : (q : Counts) → encode (decode q) ≡ q
encode-decode (zero , a) = refl
encode-decode (suc b , a) =
  cong (λ q → suc (fst q) , snd q) (encode-decode (b , a))

module Bounds (f : (n : Nat) → Fin n → Nat) (k : Nat) where
  level : Position → Nat
  level (n , i) = suc (f n i)

  onPositions onCounts : Set
  onPositions = (p : Position) → level p ≤ k
  onCounts = (q : Counts) → level (decode q) ≤ k

  forward : onPositions → onCounts
  forward bounded q = bounded (decode q)

  along : ∀ {p p′} → p ≡ p′ → level p ≤ k → level p′ ≤ k
  along refl proof = proof

  backward : onCounts → onPositions
  backward bounded p = along (decode-encode p) (bounded (encode p))

record Package (f : (n : Nat) → Fin n → Nat) : Setω where
  field
    left right : Nat
    Carrier : Set (asLevel (f (suc (left + right)) (place left right)))
    item : Carrier

-- Ignoring the index still leaves no input at length zero.
atLength : Nat → Nat
atLength zero = 5
atLength (suc _) = 0

onValidPositions : (n : Nat) (i : Fin n) → suc (atLength n) ≡ 1
onValidPositions zero ()
onValidPositions (suc _) _ = refl

oneOccurs : suc (atLength 1) ≡ 1
oneOccurs = onValidPositions 1 first

leSelf : (n : Nat) → n ≤ n
leSelf zero = zero≤
leSelf (suc n) = suc≤ (leSelf n)

sixBoundsAllLengths : (n : Nat) → suc (atLength n) ≤ 6
sixBoundsAllLengths zero = leSelf 6
sixBoundsAllLengths (suc _) = suc≤ zero≤

onUnrestrictedLengths : (k : Nat) → ((n : Nat) → suc (atLength n) ≤ k) → 6 ≤ k
onUnrestrictedLengths k bounded = bounded 0

-- One position before the selected element and two after it give index 1 at length 4.
example : Package (λ _ i → after i)
example = record { left = 1; right = 2; Carrier = Set₁; item = Set }

position-example : decode (1 , 2) ≡ (4 , next first)
position-example = refl

item-example : Package.item example ≡ Set
item-example = refl

-- Carry the computed level and an ordinary proof relating it to the selected position.
record Selection : Setω where
  field
    levelAt : (n : Nat) → Fin n → Nat
    length : Nat
    position : Fin length
    stored : Nat
    agrees : stored ≡ levelAt length position
    Carrier : Set (asLevel stored)
    item : Carrier

pack : (u : Nat) (A : Set (asLevel u)) (x : A)
       (f : (n : Nat) → Fin n → Nat) (n : Nat) (i : Fin n) →
       u ≡ f n i → Selection
pack u A x f n i eq = record
  { levelAt = f; length = n; position = i; stored = u
  ; agrees = eq; Carrier = A; item = x }

pick : (n : Nat) → Fin n → Nat
pick (suc k) first = k
pick (suc _) (next _) = 0

firstOfTwo secondOfTwo : Selection
firstOfTwo = pack 1 Set Nat pick 2 first refl
secondOfTwo = pack 0 Nat 7 pick 2 (next first) refl

get : (p : Selection) → Selection.Carrier p
get p = Selection.item p

read-first : get firstOfTwo
read-first = 7

read-second : get secondOfTwo ≡ read-first
read-second = refl

wrong-position : 1 ≡ pick 2 (next first) → UniverseBounds.Empty
wrong-position ()

along-bound : (n m : Nat) → n ≡ m → Fin n → Fin m
along-bound n .n refl j = j

forward : (p : Selection) → Fin (Selection.stored p) →
          Fin (Selection.levelAt p (Selection.length p) (Selection.position p))
forward p = along-bound _ _ (Selection.agrees p)

first-forward : forward firstOfTwo first ≡ first
first-forward = refl
