{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteRanges where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import FunctionConversion using (Empty)
open import FunctionChecking using (Decide; yes; no; incomplete)
open import FunctionTyping using (maxN)
open import ReplayBudget using (leftBound; rightBound)
open import WellFounded using (_≤_; _<_; z≤; s≤; predecessors; reflexive; transitive)
open WellFounded.DivisionEquation using (_+_)

-- Coordinates refer to bytes of the same live storage.
record Range : Set where
  constructor span
  field start length : Nat
  end = start + length
open Range

record Member (r : Range) (i : Nat) : Set where
  constructor inside
  pattern
  field lower : start r ≤ i
        upper : i < end r
open Member

record Common (a b : Range) : Set where
  constructor byte
  pattern
  field position : Nat
        inLeft  : Member a position
        inRight : Member b position
open Common

decide≤ : ∀ i j → Decide (i ≤ j)
decide≤ zero j = yes z≤
decide≤ (suc i) zero = no (λ ())
decide≤ (suc i) (suc j) with decide≤ i j
... | yes p = yes (s≤ p)
... | no reject = no (λ p → reject (predecessors p))

leastMax : ∀ {a b i} → a ≤ i → b ≤ i → maxN a b ≤ i
leastMax z≤ q = q
leastMax (s≤ p) z≤ = s≤ p
leastMax (s≤ p) (s≤ q) = s≤ (leastMax p q)

-- Every common byte must reach both starts. Test the first possible byte.
findCommon : (a b : Range) → Decide (Common a b)
findCommon a b with decide≤ (suc candidate) (end a) | decide≤ (suc candidate) (end b)
  where candidate = maxN (start a) (start b)
... | yes p | yes q = yes (byte _ (inside (leftBound _ _) p) (inside (rightBound _ _) q))
... | no reject | _ = no λ c → reject
  (transitive (s≤ (leastMax (lower (inLeft c)) (lower (inRight c)))) (upper (inLeft c)))
... | yes _ | no reject = no λ c → reject
  (transitive (s≤ (leastMax (lower (inLeft c)) (lower (inRight c)))) (upper (inRight c)))

-- A child must have valid endpoints even when it contains no bytes.
record Within (child parent : Range) : Set where
  constructor subrange
  pattern
  field begins : start parent ≤ start child
        ends   : end child ≤ end parent

widen : ∀ {r p i} → Within r p → Member r i → Member p i
widen (subrange lo hi) (inside x y) = inside (transitive lo x) (transitive y hi)

childrenApart : ∀ {r s p q} → Within r p → Within s q →
                (Common p q → Empty) → Common r s → Empty
childrenApart rp sq apart (byte i x y) = apart (byte i (widen rp x) (widen sq y))

firstByte : (a b : Range) → Maybe Nat
firstByte a b with findCommon a b
... | yes c = just (position c)
... | no _ = nothing

emptyInterior : firstByte (span 4 0) (span 0 8) ≡ nothing
emptyInterior = refl

emptyAtEnd : firstByte (span 8 0) (span 0 8) ≡ nothing
emptyAtEnd = refl

sameEmpty : firstByte (span 4 0) (span 4 0) ≡ nothing
sameEmpty = refl

sameNonempty : firstByte (span 4 2) (span 4 2) ≡ just 4
sameNonempty = refl

adjacent : firstByte (span 1 3) (span 4 2) ≡ nothing
adjacent = refl

oneShared : firstByte (span 1 4) (span 4 2) ≡ just 4
oneShared = refl

reverseViews : firstByte (span 4 2) (span 1 4) ≡ just 4
reverseViews = refl

-- Views based at 3 and 5 each lend their byte at absolute offset 7.
differentOrigins : firstByte (span (3 + 4) 1) (span (5 + 2) 1) ≡ just 7
differentOrigins = refl

pastItself : ∀ n → suc n ≤ n → Empty
pastItself zero ()
pastItself (suc n) (s≤ p) = pastItself n p

noEmptyByte : ∀ s i → Member (span s 0) i → Empty
noEmptyByte s i (inside lo hi) = pastItself s (transitive (s≤ lo) hi)

endFits : Within (span 8 0) (span 0 8)
endFits = subrange z≤ (reflexive 8)

outsideEmpty : Within (span 9 0) (span 0 8) → Empty
outsideEmpty (subrange _ fits) = pastItself 8 fits

-- All three ranges use one origin. The record contains only arithmetic evidence.
record FitsPair (parent left right : Range) : Set where
  constructor fitsPair
  pattern
  field
    leftFits : Within left parent
    rightFits : Within right parent
    apart : Common left right → Empty

within? : (child parent : Range) → Decide (Within child parent)
within? child parent with decide≤ (start parent) (start child) | decide≤ (end child) (end parent)
... | yes lo | yes hi = yes (subrange lo hi)
... | no miss | _ = no (λ p → miss (Within.begins p))
... | yes _ | no miss = no (λ p → miss (Within.ends p))

fitsPair? : (p a b : Range) → Decide (FitsPair p a b)
fitsPair? p a b with within? a p | within? b p | findCommon a b
... | no miss | _ | _ = no (λ pair → miss (FitsPair.leftFits pair))
... | yes _ | no miss | _ = no (λ pair → miss (FitsPair.rightFits pair))
... | yes _ | yes _ | yes common = no (λ pair → FitsPair.apart pair common)
... | yes left | yes right | no apart = yes (fitsPair left right apart)

-- A caller can prove the obligations for two smaller ranges even at unknown offsets.
nested : ∀ {x a p} → Within x a → Within a p → Within x p
nested (subrange ab ae) (subrange pb pe) = subrange (transitive pb ab) (transitive ae pe)

narrowPair : ∀ {p a b x y} → FitsPair p a b → Within x a → Within y b → FitsPair p x y
narrowPair (fitsPair left right apart) x y =
  fitsPair (nested x left) (nested y right) (childrenApart x y apart)

fits? : Range → Range → Range → Bool
fits? p a b with fitsPair? p a b
... | yes _ = true
... | no _ = false
... | incomplete ()

-- A view's origin in the parent has already been established by the caller.
fromView : Nat → Range → Range
fromView base r = span (base + start r) (length r)

parent = span 2 8
firstView = fromView 3 (span 4 1)
secondView = fromView 5 (span 2 1)

relative-only : fits? parent (span 4 1) (span 2 1) ≡ true
relative-only = refl

same-storage-byte : fits? parent firstView secondView ≡ false
same-storage-byte = refl

gap : fits? parent (span 2 2) (span 7 1) ≡ true
gap = refl

empty-inside : fits? parent (span 4 0) (span 3 3) ≡ true
empty-inside = refl

empty-at-end : fits? parent (span 2 8) (span 10 0) ≡ true
empty-at-end = refl

empty-too-low : fits? parent (span 1 0) (span 7 1) ≡ false
empty-too-low = refl

empty-too-high : fits? parent (span 2 2) (span 11 0) ≡ false
empty-too-high = refl
