{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ViewOffsets where

open import WellFounded using (N; zero; suc; _≤_; z≤; s≤; predecessors; reflexive; transitive; _≡_; refl)
open WellFounded.DivisionEquation using (_+_)
open import FunctionConversion using (Empty; Both; both)
open import FunctionChecking using (Decide; yes; no)
open import IntegerTails using (left-bound; add-bound)
open import SignedResidues using (assoc; zeroLeft; succLeft)
open import ByteRanges using (Range; span; Within; subrange; fromView; decide≤; lengthFits;
                              Member; inside; Common; byte; module ReturnedView)
open Range
open ReturnedView
open View

-- A local interval starts at zero or later. Only its end needs a check.
Fits : Range → View → Set
Fits r v = end r ≤ length (extent v)

slice : View → Range → View
slice (view o g p) r = view o g (fromView (start p) r)

child : ∀ v r → Fits r v → From (slice v r) v
child (view o g p) r fits = subview (subrange (left-bound (start p) (start r)) upper)
  where
  upper : ((start p + start r) + length r) ≤ end p
  upper rewrite assoc (start p) (start r) (length r) = add-bound (start p) fits

-- The offset is relative to the actual returned view. Its base need
-- not be the base of either interval in the contract.
reborrow : ∀ {a b v} r → ResultFrom a b v → Fits r v → ResultFrom a b (slice v r)
reborrow {v = v} r source fits = through-either (child v r fits) source

protected : ∀ {a b v w} r → Both (Apart w a) (Apart w b) →
            ResultFrom a b v → Fits r v → Apart w (slice v r)
protected r clear source fits = sufficient clear (reborrow r source fits)

-- Two successive offsets and their sum locate the same storage.
compose : ∀ v r t → slice (slice v r) t ≡ slice v (fromView (start r) t)
compose (view o g p) r t rewrite assoc (start p) (start r) (start t) = refl

-- Checking the local end is also necessary. Cancel the common base by
-- comparing the lengths of the two ranges that begin there.
localBound : ∀ b n r → Within (fromView b r) (span b n) → end r ≤ n
localBound b n r (subrange _ hi) rewrite assoc b (start r) (length r) =
  lengthFits {b} {end r} {b} {n} (subrange (reflexive b) hi)

shiftMember : ∀ b {r i} → Member r i → Member (fromView b r) (b + i)
shiftMember b {r} {i} (inside lo hi) = inside (add-bound b lo) upper
  where
  upper : suc (b + i) ≤ ((b + start r) + length r)
  upper rewrite assoc b (start r) (length r) = add-bound b hi

shift : ∀ b {r s} → Common r s → Common (fromView b r) (fromView b s)
shift b (byte i x y) = byte (b + i) (shiftMember b x) (shiftMember b y)

-- Move both ranges and their common byte back one place together.
back : ∀ b r i → Member (fromView (suc b) r) (suc i) → Member (fromView b r) i
back b r i (inside lo hi) rewrite succLeft b (start r) | succLeft (b + start r) (length r) =
  inside (predecessors lo) (predecessors hi)

unshift : ∀ b r s → Common (fromView b r) (fromView b s) → Common r s
unshift zero r s (byte i (inside a b) (inside c d)) rewrite zeroLeft (start r) | zeroLeft (start s) =
  byte i (inside a b) (inside c d)
unshift (suc b) r s (byte zero (inside lo _) _) with transitive (left-bound (suc b) (start r)) lo
... | ()
unshift (suc b) r s (byte (suc i) x y) =
  unshift b r s (byte i (back b r i x) (back b s i y))

sameBase : ∀ {r s} → (Common r s → Empty) →
           ∀ b → Common (fromView b r) (fromView b s) → Empty
sameBase {r} {s} apart b c = apart (unshift b r s c)

-- The contract permits any one subview of either source with length at
-- least n. A single possible result suffices to rule out a vacuous claim.
AtLeast : N → View → Set
AtLeast n v = n ≤ length (extent v)

AllFit : View → View → N → Range → Set
AllFit a b n r = ∀ {v} → ResultFrom a b v → AtLeast n v → Fits r v

enough : ∀ {a b n r} → end r ≤ n → AllFit a b n r
enough p _ = transitive p

-- Shorten the witness to exactly n bytes without changing its source.
prefix : View → N → View
prefix (view o g p) n = view o g (span (start p) n)

shorten : ∀ v n → AtLeast n v → From (prefix v n) v
shorten (view o g p) n ok = subview (subrange (reflexive (start p)) (add-bound (start p) ok))

required : ∀ {a b v n r} → ResultFrom a b v → AtLeast n v → AllFit a b n r → end r ≤ n
required {v = v@(view o g p)} {n} source ok fits =
  fits (through-either (shorten v n ok) source) (reflexive n)

check : ∀ {a b v} n r → ResultFrom a b v → AtLeast n v → Decide (AllFit a b n r)
check n r source ok with decide≤ (end r) n
... | yes fits = yes (enough {r = r} fits)
... | no fails = no λ all → fails (required {n = n} {r = r} source ok all)

-- With no positive guarantee, even an empty view at a later offset
-- can lie beyond the returned view.
onlyZero : ∀ a b r → AllFit a b 0 r → end r ≤ 0
onlyZero a b r = required {b = b} {n = 0} {r = r} (left (itself a)) z≤

zeroFits : ∀ a b → AllFit a b 0 (span 0 0)
zeroFits a b _ _ = z≤

-- An answer can be shorter than either input, at a nonzero local offset.
first = view 0 7 (span 1 4)
second = view 1 7 (span 6 4)
answer = view 1 7 (span 8 2)
source : ResultFrom first second answer
source = right (subview (subrange (left-bound 6 2) (reflexive 10)))

lastByte : ResultFrom first second (view 1 7 (span 9 1))
lastByte = reborrow (span 1 1) source (reflexive 2)

bothLongEnough : Both (Fits (span 2 1) first) (Fits (span 2 1) second)
bothLongEnough = both (s≤ (s≤ (s≤ z≤))) (s≤ (s≤ (s≤ z≤)))

knownMinimum : AllFit first second 2 (span 1 1)
knownMinimum = enough {r = span 1 1} (reflexive 2)

noThirdByte : AllFit first second 2 (span 2 1) → Empty
noThirdByte fits with required {n = 2} {r = span 2 1} source (reflexive 2) fits
... | s≤ (s≤ ())

tooShort : Fits (span 2 1) answer → Empty
tooShort (s≤ (s≤ ()))
