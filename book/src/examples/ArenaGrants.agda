{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArenaGrants where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (_,_)
open import WellFounded using (N; zero; suc; _≤_; _<_; s≤; z≤; reflexive; transitive; predecessors;
                               _≡_; refl; remainder; module Remainder)
open WellFounded.DivisionEquation using (_+_; multiple; quotient)
open import IntegerTails using (left-bound; add-bound)
open import ResidueWidths using (weaken-bound)
open import FunctionTerms using (sym)
open import FunctionConversion using (Empty)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (absurd)
open import ByteRanges using (Range; span; Within; subrange; Common; decide≤; pastItself; firstByte)
open import GreatestDivisor using (_∣_; add-divisible; scale; assoc)
open import RecordKeyReplay using (Member; here; later)
open Range
open Common
open ByteRanges.Member

-- Adding the same byte count preserves and reflects the endpoint comparison.
addRight : ∀ n {a b} → a ≤ b → (a + n) ≤ (b + n)
addRight zero p = p
addRight (suc n) p = s≤ (addRight n p)

cancelRight : ∀ n {a b} → (a + n) ≤ (b + n) → a ≤ b
cancelRight zero p = p
cancelRight (suc n) p = cancelRight n (predecessors p)

monotone : ∀ size {a b} → a ≤ b → multiple size a ≤ multiple size b
monotone size z≤ = z≤
monotone size (s≤ p) = addRight size (monotone size p)

reflects : ∀ k a b → multiple (suc k) a ≤ multiple (suc k) b → a ≤ b
reflects k zero b _ = z≤
reflects k (suc a) zero ()
reflects k (suc a) (suc b) p = s≤ (reflects k a b (cancelRight (suc k) p))

opposite : ∀ a b → (suc a ≤ b → Empty) → b ≤ a
opposite a zero _ = z≤
opposite zero (suc b) miss = absurd (miss (s≤ z≤))
opposite (suc a) (suc b) miss = s≤ (opposite a b (λ p → miss (s≤ p)))

record Ceiling (cursor alignment : N) : Set where
  constructor ceil
  field
    units : N
    reaches : cursor ≤ multiple alignment units
    least : ∀ j → cursor ≤ multiple alignment j → units ≤ j
  address = multiple alignment units
open Ceiling

roundFrom : ∀ k q r → r < suc k → Ceiling (multiple (suc k) q + r) (suc k)
roundFrom k q zero _ = ceil q (reflexive _) (reflects k q)
roundFrom k q (suc r) bound = ceil (suc q) (add-bound base (weaken-bound bound)) minimal
  where
    base = multiple (suc k) q
    minimal : ∀ j → (base + suc r) ≤ multiple (suc k) j → suc q ≤ j
    minimal j fits with decide≤ (suc q) j
    ... | yes enough = enough
    ... | no small = absurd (pastItself base (transitive (s≤ (left-bound base r))
        (transitive fits (monotone (suc k) (opposite q j small)))))

roundUp : ∀ cursor k → Ceiling cursor (suc k)
roundUp cursor k with remainder cursor k | quotient cursor k
... | r | q , eq rewrite sym eq = roundFrom k q (Remainder.value r) (Remainder.smaller r)

-- A later aligned start cannot make a fixed positive-length request fit.
firstFits : ∀ {c a} (p : Ceiling c a) width limit j → c ≤ multiple a j →
            (multiple a j + width) ≤ limit → (address p + width) ≤ limit
firstFits {a = a} p width limit j begins fits =
  transitive (addRight width (monotone a (least p j begins))) fits

slotAligned : ∀ {c a} (p : Ceiling c a) u i → a ∣ (address p + multiple (multiple a u) i)
slotAligned p u i = add-divisible (units p , refl) (scale i (u , refl))

slotWithin : ∀ base stride count i → i < count →
             Within (span (base + multiple stride i) stride) (span base (multiple stride count))
slotWithin base stride count i fits = subrange (left-bound base (multiple stride i)) upperBound
  where
    upperBound : ((base + multiple stride i) + stride) ≤ (base + multiple stride count)
    upperBound rewrite assoc base (multiple stride i) stride = add-bound base (monotone stride fits)

-- The layout supplies a stride in whole alignment units. All three inputs
-- must be positive for this allocator.
data Request : Set where
  slots : (alignment strideUnits count : N) → Request

data Allocation (cursor limit : N) : Set where
  refused : Allocation cursor limit
  issued  : (r : Range) → cursor ≤ start r → start r < end r → end r ≤ limit →
            Allocation cursor limit

checkEnd : ∀ {cursor} limit (r : Range) → cursor ≤ start r → start r < end r → Allocation cursor limit
checkEnd limit r begins positive with decide≤ (end r) limit
... | no _ = refused
... | yes fits = issued r begins positive fits

allocate : ∀ cursor limit → Request → Allocation cursor limit
allocate cursor limit (slots zero _ _) = refused
allocate cursor limit (slots _ zero _) = refused
allocate cursor limit (slots _ _ zero) = refused
allocate cursor limit (slots (suc a) (suc u) (suc n)) =
  checkEnd limit r (reaches p) (s≤ (left-bound (address p) _))
  where
    p = roundUp cursor a
    stride = multiple (suc a) (suc u)
    r = span (address p) (multiple stride (suc n))

data Trace (limit : N) : N → List (Maybe Range) → N → Set where
  stop : ∀ {c} → Trace limit c [] c
  miss : ∀ {c xs final} → Trace limit c xs final → Trace limit c (nothing ∷ xs) final
  take : ∀ {c xs final r} → c ≤ start r → start r < end r → end r ≤ limit →
         Trace limit (end r) xs final → Trace limit c (just r ∷ xs) final

record Run (c limit : N) : Set where
  constructor report
  pattern
  field
    final : N
    events : List (Maybe Range)
    checked : Trace limit c events final
open Run

run : ∀ cursor limit → List Request → Run cursor limit
run cursor limit [] = report cursor [] stop
run cursor limit (q ∷ qs) with allocate cursor limit q
... | refused with run cursor limit qs
...   | report d xs t = report d (nothing ∷ xs) (miss t)
run cursor limit (q ∷ qs) | issued r begins positive fits with run (end r) limit qs
... | report d xs t = report d (just r ∷ xs) (take begins positive fits t)

startsAfter : ∀ {limit c xs d r} → Trace limit c xs d → Member (just r) xs → c ≤ start r
startsAfter (miss tail) (later pos) = startsAfter tail pos
startsAfter (take begins _ _ _) here = begins
startsAfter (take begins positive _ tail) (later pos) =
  transitive begins (transitive (weaken-bound positive) (startsAfter tail pos))

endsWithin : ∀ {limit c xs d r} → Trace limit c xs d → Member (just r) xs → end r ≤ limit
endsWithin (miss t) (later pos) = endsWithin t pos
endsWithin (take _ _ fits _) here = fits
endsWithin (take _ _ _ t) (later pos) = endsWithin t pos

apart : ∀ {r s} → end r ≤ start s → Common r s → Empty
apart before sharedByte = pastItself (position sharedByte)
  (transitive (upper (inLeft sharedByte)) (transitive before (lower (inRight sharedByte))))

data Pairwise : List (Maybe Range) → Set where
  empty : Pairwise []
  skip : ∀ {xs} → Pairwise xs → Pairwise (nothing ∷ xs)
  add : ∀ {r xs} → (∀ {s} → Member (just s) xs → Common r s → Empty) →
        Pairwise xs → Pairwise (just r ∷ xs)

separate : ∀ {limit c xs d} → Trace limit c xs d → Pairwise xs
separate stop = empty
separate (miss t) = skip (separate t)
separate (take _ _ _ t) = add (λ pos → apart (startsAfter t pos)) (separate t)

one two three : Request
one = slots 4 1 1
two = slots 4 1 2
three = slots 4 1 3

retry : events (run 1 12 (three ∷ one ∷ one ∷ [])) ≡
        nothing ∷ just (span 4 4) ∷ just (span 8 4) ∷ []
retry = refl

atEnd : final (run 1 12 (three ∷ one ∷ one ∷ [])) ≡ 12
atEnd = refl

short : events (run 1 11 (two ∷ [])) ≡ nothing ∷ []
short = refl

shared : ∀ {c d limit} → Allocation c limit → Allocation d limit → Maybe N
shared (issued r _ _ _) (issued s _ _ _) = firstByte r s
shared _ _ = nothing

-- Two computations from the very same cursor describe the very same bytes.
copied : shared (allocate 1 12 one) (allocate 1 12 one) ≡ just 4
copied = refl

-- Both ranges count whole slots from the same origin.
module SlotRanges where
  open import Agda.Builtin.Bool using (true; false)
  open import ByteRanges using (FitsPair; fitsPair; fits?; inside; byte; leastMax; nested)
  open import FunctionTyping using (maxN)
  open import ReplayBudget using (leftBound; rightBound)
  open import GreatestDivisor using (mult-add)

  bytes : N → Range → Range
  bytes d r = span (multiple d (start r)) (multiple d (length r))

  endBytes : ∀ d a → end (bytes d a) ≡ multiple d (end a)
  endBytes d a = sym (mult-add d (start a) (length a))

  contain : ∀ d a p → Within a p → Within (bytes d a) (bytes d p)
  contain d a p (subrange lo hi) = subrange (monotone d lo) bound
    where
      bound : end (bytes d a) ≤ end (bytes d p)
      bound rewrite endBytes d a | endBytes d p = monotone d hi

  -- A shared byte puts both starts strictly before each end, even for padded slots.
  before : ∀ d a b i → multiple d a ≤ i → i < multiple d b → a < b
  before d a b i lo hi with decide≤ (suc a) b
  ... | yes ok = ok
  ... | no fails = absurd (pastItself i (transitive hi (transitive (monotone d (opposite a b fails)) lo)))

  sameSlot : ∀ d a b → Common (bytes d a) (bytes d b) → Common a b
  sameSlot d a b (byte i (inside x₀ x₁) (inside y₀ y₁))
    rewrite endBytes d a | endBytes d b =
    let x = start a; y = start b in
    byte (maxN x y)
      (inside (leftBound x y) (leastMax (before d x _ i x₀ x₁) (before d y _ i y₀ x₁)))
      (inside (rightBound x y) (leastMax (before d x _ i x₀ y₁) (before d y _ i y₀ y₁)))

  toBytes : ∀ d p a b {grant} → Within (bytes d p) grant → FitsPair p a b →
            FitsPair grant (bytes d a) (bytes d b)
  toBytes d p a b covers (fitsPair x y disjoint) =
    fitsPair (nested (contain d a p x) covers) (nested (contain d b p y) covers)
      (λ c → disjoint (sameSlot d a b c))

  reflectWithin : ∀ k a p → Within (bytes (suc k) a) (bytes (suc k) p) → Within a p
  reflectWithin k a p (subrange lo hi)
    rewrite endBytes (suc k) a | endBytes (suc k) p =
    subrange (reflects k (start p) (start a) lo) (reflects k (end a) (end p) hi)

  -- At positive stride each slot has a first byte.
  atStart : ∀ k r i → ByteRanges.Member r i →
            ByteRanges.Member (bytes (suc k) r) (multiple (suc k) i)
  atStart k a i (inside lo hi) = inside (monotone (suc k) lo) bound
    where
      bound : multiple (suc k) i < end (bytes (suc k) a)
      bound rewrite endBytes (suc k) a =
        transitive (s≤ (left-bound (multiple (suc k) i) k)) (monotone (suc k) hi)

  toSlots : ∀ k p a b → FitsPair (bytes (suc k) p) (bytes (suc k) a) (bytes (suc k) b) →
            FitsPair p a b
  toSlots k p a b (fitsPair x y disjoint) =
    fitsPair (reflectWithin k a p x) (reflectWithin k b p y)
      (λ c → disjoint (byte _ (atStart k a _ (inLeft c)) (atStart k b _ (inRight c))))

  parent = span 0 3
  middle = span 1 1
  spare = span 3 1

  overlaps : fits? parent parent middle ≡ false
  overlaps = refl

  outside : fits? parent parent spare ≡ false
  outside = refl

  -- A fourth slot fits the grant but lies outside the initialized prefix.
  fits-capacity : fits? (span 0 16) (bytes 4 parent) (bytes 4 spare) ≡ true
  fits-capacity = refl

  beyond-length : fits? (bytes 4 parent) (bytes 4 parent) (bytes 4 spare) ≡ false
  beyond-length = refl

  lost-overlap : fits? (bytes 0 parent) (bytes 0 parent) (bytes 0 middle) ≡ true
  lost-overlap = refl

  lost-endpoint : fits? (bytes 0 parent) (bytes 0 parent) (bytes 0 spare) ≡ true
  lost-endpoint = refl
