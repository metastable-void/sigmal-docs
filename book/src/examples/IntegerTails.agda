{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module IntegerTails where

open import Agda.Builtin.Int using (Int; pos; negsuc)
open import WellFounded using (N; zero; suc; _≤_; z≤; s≤; _<_; predecessors;
                               reflexive; transitive; Remainder; remainder; _≡_; refl)
open WellFounded.DivisionEquation using (_+_)
open import FunctionTerms using (cong)
open import OptionWire using (Fin; first)
open import IntegerConversions using (magnitude; Empty; absurd)
open import VectorLookup using (module CheckedPositions)
open CheckedPositions using (beforeEnd)
open import GreatestDivisor using (cancel; sym; _∙_)
open import SignedResidues using (residue; lowBits; mask; powerOfTwo; boundedIndex;
                                 indexValue; complement; fills; assoc; succLeft)
open import ResidueWidths using (positive-value; in-range; same-index; comm; weaken-bound)

data Tail : Set where
  zeros ones : Tail

bound : ∀ {k} (r : Fin (suc k)) → magnitude r ≤ k
bound r = predecessors (beforeEnd r)

gap : ∀ {k} → Fin (suc k) → N
gap r = magnitude (complement (bound r))

fill : ∀ {k} (r : Fin (suc k)) → magnitude r + gap r ≡ k
fill r = fills (bound r)

decode : ∀ {k} → Tail → Fin (suc k) → Int
decode zeros r = pos (magnitude r)
decode ones  r = negsuc (gap r)

cancel-left : ∀ a {b c} → a + b ≡ a + c → b ≡ c
cancel-left a {b} {c} eq = cancel a (comm b a ∙ eq ∙ comm a c)

positive-in-range : ∀ {n k} → n ≤ k → magnitude (residue (pos n) k) ≡ n
positive-in-range {n} {k} p = positive-value k n ∙ in-range k n p

negative-in-range : ∀ {n k} → n ≤ k → n + magnitude (residue (negsuc n) k) ≡ k
negative-in-range {n} {k} p =
  cong (_+ magnitude (residue (negsuc n) k)) (sym (in-range k n p)) ∙
  fills (predecessors (Remainder.smaller (remainder n k)))

-- Reading the low part of a decoded cut reproduces its exact finite index.
recover-low : ∀ {k} t (r : Fin (suc k)) → residue (decode t r) k ≡ r
recover-low zeros r = same-index _ r (positive-in-range (bound r))
recover-low ones r = same-index _ r (cancel-left (gap r)
  (negative-in-range (bound (complement (bound r))) ∙ sym (fill r) ∙ comm (magnitude r) (gap r)))

tail : Int → Tail
tail (pos _) = zeros
tail (negsuc _) = ones

payload : Int → N
payload (pos n) = n
payload (negsuc n) = n

recover-integer : ∀ z {k} → payload z ≤ k → decode (tail z) (residue z k) ≡ z
recover-integer (pos n) p = cong pos (positive-in-range p)
recover-integer (negsuc n) {k} p = cong negsuc (cancel-left (magnitude r)
  (fill r ∙ sym (negative-in-range p) ∙ comm n (magnitude r)))
  where r = residue (negsuc n) k

weaken-right : ∀ {a b} → a ≤ b → a ≤ suc b
weaken-right z≤ = z≤
weaken-right (s≤ p) = s≤ (weaken-right p)

left-bound : ∀ a b → a ≤ (a + b)
left-bound a zero = reflexive a
left-bound a (suc b) = weaken-right (left-bound a b)

add-bound : ∀ a {b c} → b ≤ c → (a + b) ≤ (a + c)
add-bound a (z≤ {n}) = left-bound a n
add-bound a (s≤ p) = s≤ (add-bound a p)

wide-enough : ∀ n → n ≤ mask n
wide-enough zero = z≤
wide-enough (suc n) = s≤ (transitive (wide-enough n) (left-bound (mask n) (mask n)))

-- This witness chooses a width from the payload. It need not be minimal.
represent : ∀ z → decode (tail z) (residue z (mask (payload z))) ≡ z
represent z = recover-integer z (wide-enough (payload z))

-- Move the cut one bit to the left. The old tail bit joins the low word.
extend : ∀ w → Tail → Fin (powerOfTwo w) → Fin (powerOfTwo (suc w))
extend w zeros r = boundedIndex (weaken-right (transitive (bound r) (left-bound (mask w) (mask w))))
extend w ones  r = boundedIndex (s≤ (add-bound (mask w) (bound r)))

same-integer : ∀ w t r → decode t (extend w t r) ≡ decode t r
same-integer w zeros r = cong pos (indexValue _)
same-integer w ones r = cong negsuc (cancel-left (magnitude next)
  (fill next ∙ sym full))
  where
    k = mask w
    next = extend w ones r
    next-value : magnitude next ≡ suc (k + magnitude r)
    next-value = indexValue _
    full : magnitude next + gap r ≡ suc (k + k)
    full = cong (_+ gap r) next-value ∙ succLeft (k + magnitude r) (gap r) ∙
           cong suc (assoc k (magnitude r) (gap r) ∙ cong (k +_) (fill r))

-- Two descriptions can be compared at a common width.
data Cut (w : N) : Set where
  cut : Tail → Fin (powerOfTwo w) → Cut w

integer : ∀ {w} → Cut w → Int
integer (cut t r) = decode t r

describe : (w : N) → Int → Cut w
describe w z = cut (tail z) (residue z (mask w))

recover-cut : ∀ w (c : Cut w) → describe w (integer c) ≡ c
recover-cut w (cut zeros r) = cong (cut zeros) (recover-low zeros r)
recover-cut w (cut ones r)  = cong (cut ones) (recover-low ones r)

step : ∀ w → Cut w → Cut (suc w)
step w (cut t r) = cut t (extend w t r)

step-value : ∀ w (c : Cut w) → integer (step w c) ≡ integer c
step-value w (cut t r) = same-integer w t r

extend-by : ∀ w extra → Cut w → Cut (w + extra)
extend-by w zero c = c
extend-by w (suc extra) c = step (w + extra) (extend-by w extra c)

extend-value : ∀ w extra (c : Cut w) → integer (extend-by w extra c) ≡ integer c
extend-value w zero c = refl
extend-value w (suc extra) c = step-value (w + extra) (extend-by w extra c) ∙ extend-value w extra c

agree-at-width : ∀ w extra (a : Cut w) (b : Cut (w + extra)) →
                 integer a ≡ integer b → extend-by w extra a ≡ b
agree-at-width w extra a b eq = sym (recover-cut (w + extra) (extend-by w extra a)) ∙
  cong (describe (w + extra)) (extend-value w extra a ∙ eq) ∙ recover-cut (w + extra) b

agree-as-integers : ∀ w extra (a : Cut w) (b : Cut (w + extra)) →
                    extend-by w extra a ≡ b → integer a ≡ integer b
agree-as-integers w extra a b eq = sym (extend-value w extra a) ∙ cong integer eq

along-right : ∀ {n a b} → n ≤ a → a ≡ b → n ≤ b
along-right p refl = p

fits-left : ∀ a b {k} → (a + b) < k → a ≤ k
fits-left a b room = transitive (left-bound a b) (weaken-bound room)

fits-right : ∀ a b {k} → (a + b) < k → b ≤ k
fits-right a b room = transitive (along-right (left-bound b a) (comm b a)) (weaken-bound room)

no-room : ∀ {n} → suc n ≤ n → Empty
no-room {zero} ()
no-room {suc n} (s≤ p) = no-room p

-- A large enough common modulus separates the low parts of opposite signs.
mixed : ∀ n m {k} → (n + m) < k → residue (pos n) k ≡ residue (negsuc m) k → Empty
mixed n m {k} room eq = no-room (along-right room (sym fills-modulus))
  where
    n-is-negative-residue : n ≡ magnitude (residue (negsuc m) k)
    n-is-negative-residue = sym (positive-in-range (fits-left n m room)) ∙ cong magnitude eq

    fills-modulus : n + m ≡ k
    fills-modulus = comm n m ∙ cong (m +_) n-is-negative-residue ∙
                    negative-in-range (fits-right n m room)

same-tail : ∀ z y {k} → tail z ≡ tail y → (payload z + payload y) < k →
            residue z k ≡ residue y k → z ≡ y
same-tail z y {k} agree room eq =
  sym (recover-integer z (fits-left (payload z) (payload y) room)) ∙
  cong (decode (tail z)) eq ∙ cong (λ t → decode t (residue y k)) agree ∙
  recover-integer y (fits-right (payload z) (payload y) room)

separate : ∀ z y {k} → (payload z + payload y) < k → residue z k ≡ residue y k → z ≡ y
separate (pos n) (pos m) = same-tail (pos n) (pos m) refl
separate (negsuc n) (negsuc m) = same-tail (negsuc n) (negsuc m) refl
separate (pos n) (negsuc m) room eq = absurd (mixed n m room eq)
separate (negsuc m) (pos n) room eq = absurd (mixed n m (swap room) (sym eq))
  where
    swap : ∀ {k} → (m + n) < k → (n + m) < k
    swap {k} p rewrite comm n m = p

width : Int → Int → N
width z y = suc (payload z + payload y)

finite-comparison : ∀ z y →
  lowBits (width z y) (s≤ z≤) z ≡ lowBits (width z y) (s≤ z≤) y → z ≡ y
finite-comparison z y = separate z y (wide-enough (width z y))

all-widths : ∀ z y → (∀ w (p : 0 < w) → lowBits w p z ≡ lowBits w p y) → z ≡ y
all-widths z y agree = finite-comparison z y (agree (width z y) (s≤ z≤))

different-signs : ∀ {n m} → pos n ≡ negsuc m → Empty
different-signs ()

no-fixed-width : ∀ w (p : 0 < w) →
                 (∀ x y → lowBits w p x ≡ lowBits w p y → x ≡ y) → Empty
no-fixed-width w p decide = different-signs
  (decide (decode zeros r) (decode ones r) (recover-low zeros r ∙ sym (recover-low ones r)))
  where r : Fin (powerOfTwo w)
        r = first

empty-zeros : decode zeros (first {0}) ≡ pos 0
empty-zeros = refl

empty-ones : decode ones (first {0}) ≡ negsuc 0
empty-ones = refl

one-bit-zeros : decode zeros (first {1}) ≡ pos 0
one-bit-zeros = refl

one-bit-ones : decode ones (first {1}) ≡ negsuc 1
one-bit-ones = refl

shared-bit : lowBits 1 (s≤ z≤) (pos 0) ≡ lowBits 1 (s≤ z≤) (negsuc 1)
shared-bit = refl

next-bit-distinguishes : lowBits 2 (s≤ z≤) (pos 0) ≡ lowBits 2 (s≤ z≤) (negsuc 1) → Empty
next-bit-distinguishes ()
