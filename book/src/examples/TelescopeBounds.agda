{-# OPTIONS --safe --without-K --no-cumulativity #-}

module TelescopeBounds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Agda.Primitive using (Setω)
open import OptionWire using (Fin; first; next)
open import UniverseBounds using (_≤_; asLevel)
open import BoundedPositionLevels
  using (Position; Package; place; before; after; decode; encode; decode-encode; pick)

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

-- A selector can leave the bound when its domain is inhabited at every earlier
-- instance. Fin (suc n) always has a first position. Fin n has none at zero.
module Drop (g : Nat → Nat) (k : Nat) where
  withPosition withoutPosition : Set
  withPosition = (n : Nat) (i : Fin (suc n)) → g n ≤ k
  withoutPosition = (n : Nat) → g n ≤ k

  drop : withPosition → withoutPosition
  drop bounded n = bounded n first

  restore : withoutPosition → withPosition
  restore bounded n _ = bounded n
