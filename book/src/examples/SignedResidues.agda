{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SignedResidues where

open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import OptionWire using (Fin; first; next)
open import IntegerConversions using (magnitude)
open import WellFounded using
  (N; zero; suc; _≤_; z≤; s≤; _<_; predecessors; _≡_; refl; Remainder; remainder)
open WellFounded.DivisionEquation using (_+_; multiple; quotient; cong)
open Remainder

-- Construct a finite index from a value no greater than the largest index k.
boundedIndex : ∀ {r k} → r ≤ k → Fin (suc k)
boundedIndex z≤ = first
boundedIndex (s≤ p) = next (boundedIndex p)

indexValue : ∀ {r k} (p : r ≤ k) → magnitude (boundedIndex p) ≡ r
indexValue z≤ = refl
indexValue (s≤ p) = cong suc (indexValue p)

last : (k : N) → Fin (suc k)
last zero = first
last (suc k) = next (last k)

lastValue : ∀ k → magnitude (last k) ≡ k
lastValue zero = refl
lastValue (suc k) = cong suc (lastValue k)

weaken : ∀ {n} → Fin n → Fin (suc n)
weaken first = first
weaken (next i) = next (weaken i)

weakenValue : ∀ {n} (i : Fin n) → magnitude (weaken i) ≡ magnitude i
weakenValue first = refl
weakenValue (next i) = cong suc (weakenValue i)

-- The negative tag with payload n denotes −(n + 1).
complement : ∀ {r k} → r ≤ k → Fin (suc k)
complement {k = k} z≤ = last k
complement (s≤ p) = weaken (complement p)

zeroLeft : ∀ n → zero + n ≡ n
zeroLeft zero = refl
zeroLeft (suc n) = cong suc (zeroLeft n)

succLeft : ∀ a b → suc a + b ≡ suc (a + b)
succLeft a zero = refl
succLeft a (suc b) = cong suc (succLeft a b)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc a b zero = refl
assoc a b (suc c) = cong suc (assoc a b c)

fills : ∀ {r k} (p : r ≤ k) → r + magnitude (complement p) ≡ k
fills {k = k} z≤ rewrite lastValue k = zeroLeft k
fills (s≤ {m = r} p) rewrite weakenValue (complement p)
                           | succLeft r (magnitude (complement p)) | fills p = refl

residue : Int → (k : N) → Fin (suc k)
residue (pos n) k = boundedIndex (predecessors (smaller (remainder n k)))
residue (negsuc n) k = complement (predecessors (smaller (remainder n k)))

positiveEquation : ∀ n k → Σ N (λ q → multiple (suc k) q + magnitude (residue (pos n) k) ≡ n)
positiveEquation n k with remainder n k | quotient n k
... | prev | q , eq rewrite indexValue (predecessors (smaller prev)) = q , eq

negativeEquation : ∀ n k →
  Σ N (λ q → suc n + magnitude (residue (negsuc n) k) ≡ multiple (suc k) (suc q))
negativeEquation n k with remainder n k | quotient n k
... | prev | q , eq = q , finish q (value prev) (predecessors (smaller prev)) eq
  where
    finish : ∀ q r (p : r ≤ k) {a} → multiple (suc k) q + r ≡ a →
             suc a + magnitude (complement p) ≡ multiple (suc k) (suc q)
    finish q r p refl
      rewrite succLeft (multiple (suc k) q + r) (magnitude (complement p))
            | assoc (multiple (suc k) q) r (magnitude (complement p)) | fills p = refl

-- The largest index at width w is 2^w − 1.
mask : N → N
mask zero = zero
mask (suc w) = suc (mask w + mask w)

powerOfTwo : N → N
powerOfTwo w = suc (mask w)

doubles : ∀ w → powerOfTwo (suc w) ≡ powerOfTwo w + powerOfTwo w
doubles w rewrite succLeft (mask w) (mask w) = refl

lowBits : (w : N) → 0 < w → Int → Fin (powerOfTwo w)
lowBits w _ z = residue z (mask w)

sameWidth : ∀ w (p q : 0 < w) z → lowBits w p z ≡ lowBits w q z
sameWidth w p q z = refl

fiveBitsOfZero : magnitude (lowBits 5 (s≤ z≤) (pos 0)) ≡ 0
fiveBitsOfZero = refl

fiveBitsOfMinusOne : magnitude (lowBits 5 (s≤ z≤) (negsuc 0)) ≡ 31
fiveBitsOfMinusOne = refl

fiveBitsOfMinusThirtyTwo : magnitude (lowBits 5 (s≤ z≤) (negsuc 31)) ≡ 0
fiveBitsOfMinusThirtyTwo = refl

fiveBitsOfMinusThirtyThree : magnitude (lowBits 5 (s≤ z≤) (negsuc 32)) ≡ 31
fiveBitsOfMinusThirtyThree = refl
