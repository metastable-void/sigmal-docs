{-# OPTIONS --safe --without-K --no-cumulativity #-}

module TelescopeBounds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Agda.Primitive using (Setω)
open import OptionWire using (Fin; first; next)
open import UniverseBounds using (_≤_; asLevel; Empty; suc≤; zero≤)
open import BoundedPositionLevels
  using (Position; Package; place; before; after; decode; encode; decode-encode; pick; atLength)

-- The direct declaration. The level of Carrier mentions a position and its length.
record Direct (f : (n : Nat) → Fin n → Nat) : Setω where
  field
    length : Nat
    position : Fin length
    Carrier : Set (asLevel (f length position))
    item : Carrier

-- A payload at one instance of the telescope.
record At (f : (n : Nat) → Fin n → Nat) (p : Position) : Setω where
  field
    Carrier : Set (asLevel (f (fst p) (snd p)))
    item : Carrier

move : ∀ {f} {p q : Position} → p ≡ q → At f q → At f p
move refl x = x

-- Every record with two counts is a direct record at the decoded position.
fromCounts : ∀ {f} → Package f → Direct f
fromCounts p = record
  { length = suc (Package.left p + Package.right p)
  ; position = place (Package.left p) (Package.right p)
  ; Carrier = Package.Carrier p
  ; item = Package.item p
  }

-- Every direct record has a counts form. The payload moves along the round trip.
toCounts : ∀ {f} → Direct f → Package f
toCounts {f} d = record
  { left = before (Direct.position d)
  ; right = after (Direct.position d)
  ; Carrier = At.Carrier moved
  ; item = At.item moved
  }
  where
  here : Position
  here = Direct.length d , Direct.position d
  moved : At f (decode (encode here))
  moved = move (decode-encode here)
    (record { Carrier = Direct.Carrier d ; item = Direct.item d })

-- At length two, the first position stores a type and the second stores a number.
firstDirect : Direct pick
firstDirect = record { length = 2 ; position = first ; Carrier = Set ; item = Nat }

secondDirect : Direct pick
secondDirect = record { length = 2 ; position = next first ; Carrier = Nat ; item = 7 }

counts-of-second : Package.left (toCounts secondDirect) ≡ 1
counts-of-second = refl

item-of-second : Package.item (toCounts secondDirect) ≡ 7
item-of-second = refl

item-of-first : Package.item (toCounts firstDirect) ≡ Nat
item-of-first = refl

back-to-second : Direct.item (fromCounts (toCounts secondDirect)) ≡ 7
back-to-second = refl

-- A bound computed without the unused selector covers every actual record.
module Support (A : Set) (D : A → Set) (level : A → Nat) (k : Nat) where
  withSelector withoutSelector : Set
  withSelector = (x : A) (i : D x) → level x ≤ k
  withoutSelector = (x : A) → level x ≤ k

  restore : withoutSelector → withSelector
  restore bounded x _ = bounded x

  drop : ((x : A) → D x) → withSelector → withoutSelector
  drop choose bounded x = bounded x (choose x)

module Drop (g : Nat → Nat) (k : Nat) where
  open Support Nat (λ n → Fin (suc n)) g k

  exact : withSelector → withoutSelector
  exact = drop (λ _ → first)

module Missing where
  open Support Nat Fin (λ n → suc (atLength n)) 1

  onRecords : withSelector
  onRecords zero ()
  onRecords (suc n) _ = suc≤ zero≤

  noConverse : (withSelector → withoutSelector) → Empty
  noConverse convert with convert onRecords zero
  ... | suc≤ ()
