{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PackageWords where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; _==_)
open import Agda.Builtin.Int using (pos)
open import FunctionTerms using (_≡_; refl; cong)
import SequenceLiterals
open SequenceLiterals.Lists using (_++_)
open import TargetWord using (bits; value; fill)
open import WordCarriers

-- The input starts with the most significant byte. Each new byte supplies
-- the low bits of the prefix read so far.
fromBytes : ∀ {w} (f : Format w) → List Nat → Maybe (Scalar f)
fromBytes {w} f ns = collect ns []
  where
    collect : List Nat → List Bool → Maybe (Scalar f)
    collect [] acc = readBits f acc
    collect (n ∷ ns) acc with pack 8 n
    ... | nothing = nothing
    ... | just byte = collect ns (bits byte ++ acc)

unsignedBits : ∀ {w} {f : Format w} → Maybe (Scalar f) → Maybe Nat
unsignedBits nothing = nothing
unsignedBits (just (wrap x)) = just (value x)

hasBits : ∀ {w} {f : Format w} → Maybe (Scalar f) → Nat → Bool
hasBits x n with unsignedBits x
... | nothing = false
... | just m = m == n

payload : fromBytes binary32 (127 ∷ 192 ∷ 0 ∷ 1 ∷ []) ≡ just (wrap (nan-word true))
payload = refl

reversed : unsignedBits (fromBytes binary32 (1 ∷ 0 ∷ 192 ∷ 127 ∷ [])) ≡ just 0x0100c07f
reversed = refl

negative-zero : fromBytes binary64 (128 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) ≡
                just (wrap (join true (fill 63 false)))
negative-zero = refl

-- Avoid reducing split on a 64-bit magnitude in unary. The round trip
-- proves acceptance at the value of each word, including the all-ones word.
isJust : ∀ {A : Set} → Maybe A → Bool
isJust nothing = false
isJust (just _) = true

abstract
  accepts : Nat → Nat → Bool
  accepts w n = isJust (readU w (pos n))

  accepts-value : ∀ w (x : Scalar (unsigned {w})) → accepts w (asUnsigned x) ≡ true
  accepts-value w x = cong isJust (readU-value x)

all-ones : accepts 63 0xffffffffffffffff ≡ true
all-ones = accepts-value 63 (wrap (fill 64 true))
