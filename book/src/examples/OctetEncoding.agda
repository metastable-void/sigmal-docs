{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module OctetEncoding where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (fst; snd)
open import Agda.Builtin.Unit using (tt)
open import FunctionTerms using (List; []; _∷_; _≡_; refl; cong; cong₂; sym; _∙_)
open import FunctionNormalization using (absurd)
open import JointLevelComparison using (left; right)
open import OptionWire using (Fin; first; next; Byte)
open import IntegerConversions using (magnitude)
open import TargetWord using (add-suc)
open import FiniteSums using (bits; octet; size; model; twice; apart; module Block)
open Block using (Tree; rank; unique)
open import KeyPayloads using (zeros; ones)
open import KeyPayloadTyping using (module Literals)
open Literals using (byte; inRange; byteTrees)
open import FamilyConstructors using (mapList)

Digits : Nat → Set
Digits w = Tree (model (bits w))

bound : Nat → Nat
bound w = size (bits w)

number : ∀ w → Digits w → Nat
number w = rank (model (bits w))

-- The high input bit and the carry from the lower bits are both one
-- precisely when the result needs its extra digit.
high : ∀ w → Digits (suc w) → Digits (suc (suc w))
high w (left x) = left (right x)
high w (right x) = right (left x)

increase : ∀ w → Digits w → Digits (suc w)
increase zero tt = right tt
increase (suc w) (left x) = left (increase w x)
increase (suc w) (right x) = high w (increase w x)

low : ∀ w → Digits (suc w) → Digits w
low w (left x) = x
low w (right x) = x

-- The motive returns the same width at every index of Fin.
encode : ∀ w {n} → Fin n → Digits w
encode w first = zeros w
encode w (next i) = low w (increase w (encode w i))

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c = cong suc (assoc a b c)

offset : ∀ w x → number (suc (suc w)) (high w x) ≡ bound w + number (suc w) x
offset w (left x) = refl
offset w (right x) = cong (_+ number w x) (sym (twice (bound w))) ∙
                     assoc (bound w) (bound w) (number w x)

raised : ∀ w x → number (suc w) (increase w x) ≡ suc (number w x)
raised zero tt = refl
raised (suc w) (left x) = raised w x
raised (suc w) (right x) = offset w (increase w x) ∙
  (cong (bound w +_) (raised w x) ∙ add-suc (bound w) (number w x))

fits : ∀ w x → (number (suc w) x < bound w) ≡ true →
       number w (low w x) ≡ number (suc w) x
fits w (left x) _ = refl
fits w (right x) p = absurd (apart (bound w) _ (number w x) p refl)

smaller : ∀ m n → (suc m < n) ≡ true → (m < n) ≡ true
smaller _ zero ()
smaller zero (suc n) _ = refl
smaller (suc m) (suc n) = smaller m n

zeroValue : ∀ w → number w (zeros w) ≡ 0
zeroValue zero = refl
zeroValue (suc w) = zeroValue w

exact : ∀ w {n} (i : Fin n) → (magnitude i < bound w) ≡ true →
        number w (encode w i) ≡ magnitude i
exact w first _ = zeroValue w
exact w (next i) p =
  let y = increase w (encode w i)
      eq = raised w (encode w i) ∙ cong suc (exact w i (smaller (magnitude i) (bound w) p))
  in fits w y (cong (_< bound w) eq ∙ p) ∙ eq

agrees : ∀ (i : Byte) → encode 8 i ≡ fst (byte i)
agrees i = unique (model octet) _ _ (exact 8 i (inRange i) ∙ sym (snd (byte i)))

payload : ∀ (xs : List Byte) → mapList (encode 8) xs ≡ byteTrees xs
payload [] = refl
payload (x ∷ xs) = cong₂ _∷_ (agrees x) (payload xs)

empty : encode 0 (first {0}) ≡ tt
empty = refl

-- Dropping the carry is only exact under the numeric bound.
tooLarge : encode 1 (next (next (first {0}))) ≡ zeros 1
tooLarge = refl

bitOrder : encode 2 (next (first {2})) ≡ left (right tt)
bitOrder = refl

middle : increase 8 (left (ones 7)) ≡ left (right (zeros 7))
middle = refl

overflow : increase 8 (ones 8) ≡ right (zeros 8)
overflow = refl
