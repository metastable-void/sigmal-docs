{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SequenceLiterals where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; _<_)
open import IntegerConversions using (within; magnitude; recognize; withinValue;
                                       justValue; impossible; absurd)
open import OptionWire using (Byte)

-- D76 of Unicode 17.0.0. The comparisons use mathematical naturals.
validScalar : Nat → Bool
validScalar n with n < 0xD800 | n < 0xE000
... | true  | _     = true
... | false | true  = false
... | false | false = n < 0x110000

data Holds : Bool → Set where
  yes : Holds true

permit : (b : Bool) → Maybe (Holds b)
permit true = just yes
permit false = nothing

recognizeProof : ∀ {b} (p : Holds b) → permit b ≡ just p
recognizeProof yes = refl

data Scalar : Set where
  scalar : (n : Nat) → Holds (validScalar n) → Scalar

number : Scalar → Nat
number (scalar n _) = n

readScalar : Nat → Maybe Scalar
readScalar n with permit (validScalar n)
... | nothing = nothing
... | just p = just (scalar n p)

recognizeScalar : ∀ s → readScalar (number s) ≡ just s
recognizeScalar (scalar n p) rewrite recognizeProof p = refl

scalarValue : ∀ n {s} → readScalar n ≡ just s → number s ≡ n
scalarValue n p with permit (validScalar n)
... | nothing = absurd (impossible p)
... | just h with justValue p
...   | refl = refl

module Lists where
  _++_ : ∀ {X : Set} → List X → List X → List X
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Sequence (A : Set) (read : Nat → Maybe A) (code : A → Nat)
                (recognizes : ∀ x → read (code x) ≡ just x)
                (preserves : ∀ n {x} → read n ≡ just x → code x ≡ n) where

  encode : List A → List Nat
  encode [] = []
  encode (x ∷ xs) = code x ∷ encode xs

  prepend : Maybe A → Maybe (List A) → Maybe (List A)
  prepend (just x) (just xs) = just (x ∷ xs)
  prepend _ _ = nothing

  replay : List Nat → Maybe (List A)
  replay [] = just []
  replay (n ∷ ns) = prepend (read n) (replay ns)

  roundTrip : ∀ xs → replay (encode xs) ≡ just xs
  roundTrip [] = refl
  roundTrip (x ∷ xs) rewrite recognizes x | roundTrip xs = refl

  exact : ∀ ns {xs} → replay ns ≡ just xs → encode xs ≡ ns
  exact [] refl = refl
  exact (n ∷ ns) p with read n in head | replay ns in tail
  ... | nothing | _ = absurd (impossible p)
  ... | just x | nothing = absurd (impossible p)
  ... | just x | just xs with justValue p
  ...   | refl rewrite preserves n head | exact ns tail = refl

  open Lists public using (_++_)

  rejectsAt : ∀ prefix n suffix → read n ≡ nothing →
              replay (prefix ++ (n ∷ suffix)) ≡ nothing
  rejectsAt [] n suffix bad rewrite bad = refl
  rejectsAt (m ∷ prefix) n suffix bad rewrite rejectsAt prefix n suffix bad with read m
  ... | nothing = refl
  ... | just _ = refl

module Text = Sequence Scalar readScalar number recognizeScalar scalarValue
module Bytes = Sequence Byte (within 256) magnitude recognize (withinValue 256)

-- Retain a leading U+FEFF, noncharacters, NUL, and both sides of the surrogate gap.
boundaryText : Text.replay (0xFEFF ∷ 0 ∷ 0xD7FF ∷ 0xE000 ∷ 0xFFFF ∷ 0x10FFFF ∷ []) ≡
  just (scalar 0xFEFF yes ∷ scalar 0 yes ∷ scalar 0xD7FF yes ∷
        scalar 0xE000 yes ∷ scalar 0xFFFF yes ∷ scalar 0x10FFFF yes ∷ [])
boundaryText = refl

firstSurrogate : Text.replay (0xD800 ∷ []) ≡ nothing
firstSurrogate = refl

surrogatePair : Text.replay (65 ∷ 0xD83D ∷ 0xDE00 ∷ []) ≡ nothing
surrogatePair = refl

lastSurrogate : Text.replay (0xDFFF ∷ []) ≡ nothing
lastSurrogate = refl

aboveMaximum : Text.replay (0x110000 ∷ []) ≡ nothing
aboveMaximum = refl

largeOctet : Bytes.replay (0 ∷ 255 ∷ 256 ∷ []) ≡ nothing
largeOctet = refl

-- Reading C3 A9 as two scalar numbers does not perform a UTF-8 decoding step.
twoScalars : Text.replay (0xC3 ∷ 0xA9 ∷ []) ≡ just (scalar 0xC3 yes ∷ scalar 0xA9 yes ∷ [])
twoScalars = refl

supplementary : Text.replay (0x1F600 ∷ []) ≡ just (scalar 0x1F600 yes ∷ [])
supplementary = refl

-- An implementation checking these logical naturals must retain their high bits.
largeScalar : Text.replay (0x100000041 ∷ []) ≡ nothing
largeScalar = refl

truncatedOctet : Bytes.replay (0x100000041 ∷ []) ≡ nothing
truncatedOctet = refl
