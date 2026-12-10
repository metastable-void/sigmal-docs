{-# OPTIONS --safe --without-K --no-cumulativity #-}

module OptionWire where

open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Fin n has exactly n values. The first two values at n = 256 are byte 0 and byte 1.
data Fin : Nat → Set where
  first : ∀ {n} → Fin (suc n)
  next : ∀ {n} → Fin n → Fin (suc n)

Byte : Set
Byte = Fin 256

same : ∀ {n} → Fin n → Fin n → Bool
same first first = true
same first (next y) = false
same (next x) first = false
same (next x) (next y) = same x y

data Option : Set where
  none : Option
  some : Byte → Option

data Result : Set where
  ok : Option → Result
  error : Result

record Wire : Set where
  constructor bytes
  field tag payload : Byte

encode : Option → Wire
encode none = bytes first first
encode (some b) = bytes (next first) b

whenZero : Bool → Result
whenZero true = ok none
whenZero false = error

whenTagged : Bool → Byte → Result
whenTagged true b = ok (some b)
whenTagged false b = error

decode : Wire → Result
decode (bytes tag payload) with same tag first
... | true = whenZero (same payload first)
... | false = whenTagged (same tag (next first)) payload

roundTrip : (x : Option) → decode (encode x) ≡ ok x
roundTrip none = refl
roundTrip (some b) = refl

canonical : (w : Wire) (x : Option) → decode w ≡ ok x → encode x ≡ w
canonical (bytes first first) .none refl = refl
canonical (bytes first (next b)) x ()
canonical (bytes (next first) b) .(some b) refl = refl
canonical (bytes (next (next t)) b) x ()
