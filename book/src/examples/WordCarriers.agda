{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WordCarriers where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import WellFounded using (_≤_; _<_; z≤; s≤; predecessors)
open import DependentReductions using (nil; cons)
open import TargetWord using (Word; value; fill; double; add-suc; double-suc; prepend; bits;
                              replay; round-trip; exact-bits; extend; same-number)
open import IntegerConversions using (Empty; absurd; impossible; justValue)

digit : Bool → Nat → Nat
digit false q = double q
digit true q = suc (double q)

digit-step : ∀ b q → digit b (suc q) ≡ suc (suc (digit b q))
digit-step false q = double-suc q
digit-step true q = cong suc (double-suc q)

record Half : Set where
  constructor half
  pattern
  field bit : Bool
        quotient : Nat

split : Nat → Half
split zero = half false zero
split (suc zero) = half true zero
split (suc (suc n)) with split n
... | half b q = half b (suc q)

split-digit : ∀ b q → split (digit b q) ≡ half b q
split-digit false zero = refl
split-digit true zero = refl
split-digit b (suc q) rewrite digit-step b q | split-digit b q = refl

restore : ∀ n → digit (Half.bit (split n)) (Half.quotient (split n)) ≡ n
restore zero = refl
restore (suc zero) = refl
restore (suc (suc n)) with split n | restore n
... | half b q | eq = digit-step b q ∙ cong (λ x → suc (suc x)) eq

pack : (w n : Nat) → Maybe (Word w)
pack zero zero = just nil
pack zero (suc n) = nothing
pack (suc w) n with split n
... | half b q = prepend w b (pack w q)

packed-value : ∀ {w} (x : Word w) → pack w (value x) ≡ just x
packed-value nil = refl
packed-value (cons w false hi) rewrite split-digit false (value hi) | packed-value hi = refl
packed-value (cons w true hi) rewrite split-digit true (value hi) | packed-value hi = refl

low-digit : ∀ w b x → value (cons w b x) ≡ digit b (value x)
low-digit w false x = refl
low-digit w true x = refl

pack-exact : ∀ w n {x} → pack w n ≡ just x → value x ≡ n
pack-exact zero zero refl = refl
pack-exact zero (suc n) ()
pack-exact (suc w) n p with split n | restore n
... | half b q | eq with pack w q in child
...   | nothing = absurd (impossible p)
...   | just hi with justValue p
...     | refl = low-digit w b hi ∙ (cong (digit b) (pack-exact w q child) ∙ eq)

-- The bound at width w is 2^w, including bound one at width zero.
limit : Nat → Nat
limit zero = 1
limit (suc w) = double (limit w)

grow-bound : ∀ b q k → q < k → digit b q < double k
grow-bound b q zero ()
grow-bound false zero (suc k) _ rewrite double-suc k = s≤ z≤
grow-bound true zero (suc k) _ rewrite double-suc k = s≤ (s≤ z≤)
grow-bound b (suc q) (suc k) (s≤ p) rewrite digit-step b q | double-suc k =
  s≤ (s≤ (grow-bound b q k p))

shrink-bound : ∀ b q k → digit b q < double k → q < k
shrink-bound b q zero ()
shrink-bound b zero (suc k) _ = s≤ z≤
shrink-bound b (suc q) (suc k) p rewrite digit-step b q | double-suc k =
  s≤ (shrink-bound b q k (predecessors (predecessors p)))

value-in-range : ∀ {w} (x : Word w) → value x < limit w
value-in-range nil = s≤ z≤
value-in-range (cons w b hi) rewrite low-digit w b hi =
  grow-bound b (value hi) (limit w) (value-in-range hi)

packs-in-range : ∀ w n → n < limit w → Σ (Word w) (λ x → pack w n ≡ just x)
packs-in-range zero zero _ = nil , refl
packs-in-range zero (suc n) (s≤ ())
packs-in-range (suc w) n bound with split n | restore n
... | half b q | refl with packs-in-range w q (shrink-bound b q (limit w) bound)
...   | x , ok rewrite ok = cons w b x , refl

-- At signed width w+1 the final bit selects the interpretation of the low w.
invert : ∀ {w} → Word w → Word w
invert nil = nil
invert (cons w false x) = cons w true (invert x)
invert (cons w true x) = cons w false (invert x)

twice : ∀ {w} (x : Word w) → invert (invert x) ≡ x
twice nil = refl
twice (cons w false x) = cong (cons w false) (twice x)
twice (cons w true x) = cong (cons w true) (twice x)

join : ∀ {w} → Bool → Word w → Word (suc w)
join sign nil = cons 0 sign nil
join sign (cons w b lo) = cons (suc w) b (join sign lo)

record Parts (w : Nat) : Set where
  constructor parts
  pattern
  field sign : Bool
        low : Word w

separate : ∀ w → Word (suc w) → Parts w
separate zero (cons .zero sign nil) = parts sign nil
separate (suc w) (cons .(suc w) b rest) with separate w rest
... | parts sign lo = parts sign (cons w b lo)

separate-join : ∀ {w} sign (lo : Word w) → separate w (join sign lo) ≡ parts sign lo
separate-join sign nil = refl
separate-join sign (cons w b lo) rewrite separate-join sign lo = refl

join-separate : ∀ w (x : Word (suc w)) →
                join (Parts.sign (separate w x)) (Parts.low (separate w x)) ≡ x
join-separate zero (cons .zero sign nil) = refl
join-separate (suc w) (cons .(suc w) b rest) with separate w rest | join-separate w rest
... | parts sign lo | eq = cong (cons (suc w) b) eq

-- Check the mathematical meaning of these patterns independently of asInt.
positive-pattern : ∀ {w} (x : Word w) → value (join false x) ≡ value x
positive-pattern nil = refl
positive-pattern (cons w false x) = cong double (positive-pattern x)
positive-pattern (cons w true x) = cong (digit true) (positive-pattern x)

double-add : ∀ m n → double (m + n) ≡ double m + double n
double-add zero n = refl
double-add (suc m) n = double-suc (m + n) ∙
  (cong (λ x → suc (suc x)) (double-add m n) ∙ sym (cong (_+ double n) (double-suc m)))

opposite : Bool → Bool
opposite false = true
opposite true = false

opposite-digits : ∀ b m n → digit b m + digit (opposite b) n ≡ suc (double (m + n))
opposite-digits false m n = add-suc (double m) (double n) ∙ cong suc (sym (double-add m n))
opposite-digits true m n = cong suc (sym (double-add m n))

next-width : ∀ b m n k → suc (m + n) ≡ k →
             suc (digit b m + digit (opposite b) n) ≡ double k
next-width b m n k eq = cong suc (opposite-digits b m n) ∙
                         (sym (double-suc (m + n)) ∙ cong double eq)

negative-pattern : ∀ {w} (x : Word w) → suc (value x + value (join true (invert x))) ≡ limit (suc w)
negative-pattern nil = refl
negative-pattern (cons w false x) = next-width false (value x) (value (join true (invert x))) _ (negative-pattern x)
negative-pattern (cons w true x) = next-width true (value x) (value (join true (invert x))) _ (negative-pattern x)

-- The profile uses one wrapper family, fixing both its tag and its width.
data Format : Nat → Set where
  unsigned signed : ∀ {w} → Format (suc w)
  binary32 : Format 32
  binary64 : Format 64

data Scalar {w : Nat} (f : Format w) : Set where
  wrap : Word w → Scalar f

map : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
map f nothing = nothing
map f (just x) = just (f x)

readU : ∀ w → Int → Maybe (Scalar (unsigned {w}))
readU w (pos n) = map wrap (pack (suc w) n)
readU w (negsuc n) = nothing

asUnsigned : ∀ {w} → Scalar (unsigned {w}) → Nat
asUnsigned (wrap x) = value x

readU-exact : ∀ w n {x} → readU w n ≡ just x → pos (asUnsigned x) ≡ n
readU-exact w (negsuc n) ()
readU-exact w (pos n) p with pack (suc w) n in packed
... | nothing = absurd (impossible p)
... | just word with justValue p
...   | refl = cong pos (pack-exact (suc w) n packed)

readU-value : ∀ {w} (x : Scalar (unsigned {w})) → readU w (pos (asUnsigned x)) ≡ just x
readU-value (wrap word) rewrite packed-value word = refl

readS : ∀ w → Int → Maybe (Scalar (signed {w}))
readS w (pos n) = map (λ x → wrap (join false x)) (pack w n)
readS w (negsuc n) = map (λ x → wrap (join true (invert x))) (pack w n)

asInt : ∀ {w} → Scalar (signed {w}) → Int
asInt {w} (wrap x) with separate w x
... | parts false low = pos (value low)
... | parts true low = negsuc (value (invert low))

positive-exact : ∀ {w} (lo : Word w) → asInt (wrap (join false lo)) ≡ pos (value lo)
positive-exact lo rewrite separate-join false lo = refl

negative-exact : ∀ {w} (lo : Word w) → asInt (wrap (join true (invert lo))) ≡ negsuc (value lo)
negative-exact lo rewrite separate-join true (invert lo) | twice lo = refl

readS-exact : ∀ w n {x} → readS w n ≡ just x → asInt x ≡ n
readS-exact w (pos n) p with pack w n in packed
... | nothing = absurd (impossible p)
... | just lo with justValue p
...   | refl = positive-exact lo ∙ cong pos (pack-exact w n packed)
readS-exact w (negsuc n) p with pack w n in packed
... | nothing = absurd (impossible p)
... | just lo with justValue p
...   | refl = negative-exact lo ∙ cong negsuc (pack-exact w n packed)

readS-value : ∀ {w} (v : Scalar (signed {w})) → readS w (asInt v) ≡ just v
readS-value {w} (wrap x) with separate w x | join-separate w x
... | parts false lo | eq rewrite packed-value lo = cong (λ y → just (wrap y)) eq
... | parts true lo | eq rewrite packed-value (invert lo) | twice lo =
  cong (λ y → just (wrap y)) eq

module Conversions where
  -- Unsigned words use all bits for a nonnegative payload. Each sign tag of
  -- a signed word uses one fewer bit for its natural payload.
  Includes : Nat → Nat → Set
  Includes s d = ∀ n → n < limit s → n < limit d

  zero-fits : ∀ d → 0 < limit d
  zero-fits zero = s≤ z≤
  zero-fits (suc d) = grow-bound false 0 (limit d) (zero-fits d)

  from-widths : ∀ {s d} → s ≤ d → Includes s d
  from-widths {d = d} z≤ zero _ = zero-fits d
  from-widths z≤ (suc n) (s≤ ())
  from-widths {suc s} {suc d} (s≤ le) n bound with split n | restore n
  ... | half b q | refl = grow-bound b q (limit d) (from-widths le q (shrink-bound b q (limit s) bound))

  to-widths : ∀ s d → Includes s d → s ≤ d
  to-widths zero d fits = z≤
  to-widths (suc s) zero fits with fits 1 (grow-bound true 0 (limit s) (zero-fits s))
  ... | s≤ ()
  to-widths (suc s) (suc d) fits = s≤ (to-widths s d λ n bound →
    shrink-bound false n (limit d) (fits (double n) (grow-bound false n (limit s) bound)))

  record Codec (A : Set) : Set where
    constructor codec
    field
      integer : A → Int
      fromInt : Int → Maybe A
      preserves : ∀ n {x} → fromInt n ≡ just x → integer x ≡ n
      recovers : ∀ x → fromInt (integer x) ≡ just x
  open Codec

  unsignedAt : ∀ w → Codec (Scalar (unsigned {w}))
  unsignedAt w = codec (λ x → pos (asUnsigned x)) (readU w) (readU-exact w) readU-value

  signedAt : ∀ w → Codec (Scalar (signed {w}))
  signedAt w = codec asInt (readS w) (readS-exact w) readS-value

  check : ∀ {A B} → Codec A → Codec B → A → Maybe B
  check src dst x = fromInt dst (integer src x)

  negative-fails : ∀ s d (lo : Word s) →
                   check (signedAt s) (unsignedAt d) (wrap (join true (invert lo))) ≡ nothing
  negative-fails s d lo rewrite negative-exact lo = refl

  sound : ∀ {A B} (src : Codec A) (dst : Codec B) x {y} →
          check src dst x ≡ just y → integer dst y ≡ integer src x
  sound src dst x = preserves dst (integer src x)

  complete : ∀ {A B} (src : Codec A) (dst : Codec B) x y →
             integer dst y ≡ integer src x → check src dst x ≡ just y
  complete src dst x y eq = cong (fromInt dst) (sym eq) ∙ recovers dst y

  unique : ∀ {A} (dst : Codec A) x y → integer dst x ≡ integer dst y → x ≡ y
  unique dst x y eq = justValue (sym (recovers dst x) ∙ (cong (fromInt dst) eq ∙ recovers dst y))

  through : ∀ {A B C} (src : Codec A) (mid : Codec B) (dst : Codec C) x {y} →
            check src mid x ≡ just y → check mid dst y ≡ check src dst x
  through src mid dst x ok = cong (fromInt dst) (sound src mid x ok)

  -- Keep every unsigned bit and supply a clear sign bit in the wider destination.
  widen : ∀ {w} extra → Scalar (unsigned {w}) → Scalar (signed {suc w + extra})
  widen extra (wrap lo) = wrap (join false (extend extra lo))

  widened-value : ∀ {w} extra (x : Scalar (unsigned {w})) →
                  asInt (widen extra x) ≡ pos (asUnsigned x)
  widened-value extra (wrap lo) = positive-exact (extend extra lo) ∙ cong pos (same-number extra lo)

  ff = fill 8 true

  negative-to-unsigned : check (signedAt 7) (unsignedAt 15) (wrap ff) ≡ nothing
  negative-to-unsigned = refl

  unsigned-through-signed-byte : check (unsignedAt 7) (signedAt 7) (wrap ff) ≡ nothing
  unsigned-through-signed-byte = refl

  unsigned-to-signed-sixteen : check (unsignedAt 7) (signedAt 15) (wrap ff) ≡ just (widen 7 (wrap ff))
  unsigned-to-signed-sixteen =
    complete (unsignedAt 7) (signedAt 15) (wrap ff) (widen 7 (wrap ff)) (widened-value 7 (wrap ff))

-- Floating-point interface inputs are already bit patterns in the stated format.
readBits : ∀ {w} (f : Format w) → List Bool → Maybe (Scalar f)
readBits {w} f bs = map wrap (replay w bs)

serialized : ∀ {w} {f : Format w} → Scalar f → List Bool
serialized (wrap x) = bits x

bits-round : ∀ {w} {f : Format w} (v : Scalar f) → readBits f (serialized v) ≡ just v
bits-round (wrap x) rewrite round-trip x = refl

bits-exact : ∀ {w} (f : Format w) bs {v} → readBits f bs ≡ just v → serialized v ≡ bs
bits-exact {w} f bs p with replay w bs in decoded
... | nothing = absurd (impossible p)
... | just x with justValue p
...   | refl = exact-bits w bs decoded

lowEightSigned : readS 7 (negsuc 127) ≡ just (wrap (join true (fill 7 false)))
lowEightSigned = refl

aboveSigned : readS 7 (pos 128) ≡ nothing
aboveSigned = refl

belowSigned : readS 7 (negsuc 128) ≡ nothing
belowSigned = refl

aboveUnsigned : readU 7 (pos 256) ≡ nothing
aboveUnsigned = refl

append : ∀ {m n} → Word m → Word n → Word (m + n)
append nil ys = ys
append (cons m b xs) ys = cons _ b (append xs ys)

-- Quiet bit and exponent bits set, sign clear. Vary just the low payload bit.
nan-word : Bool → Word 32
nan-word b = cons 31 b (append (fill 21 false) (join false (fill 9 true)))

nan-magnitude : value (nan-word true) ≡ 0x7fc00001
nan-magnitude = refl

nan-replays : readBits binary32 (bits (nan-word true)) ≡ just (wrap (nan-word true))
nan-replays = bits-round (wrap (nan-word true))

different-payloads : wrap {f = binary32} (nan-word true) ≡ wrap (nan-word false) → Empty
different-payloads ()

different-zeros : wrap {f = binary32} (fill 32 false) ≡ wrap (join true (fill 31 false)) → Empty
different-zeros ()
