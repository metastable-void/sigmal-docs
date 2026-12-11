{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CStringLiteral where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import OptionWire using (Byte; Fin; first; next)

-- 'next n' ranges over precisely the nonzero octets.
data CString : Set where
  end : CString
  more : Fin 255 → CString → CString

extend : Fin 255 → Maybe CString → Maybe CString
extend n (just s) = just (more n s)
extend n nothing = nothing

-- The source decoder has processed escapes and UTF-8. Its bytes are the payload.
source : List Byte → Maybe CString
source [] = just end
source (first ∷ rest) = nothing
source (next n ∷ rest) = extend n (source rest)

-- A checked-interface payload includes the terminator.
replay : List Byte → Maybe CString
replay [] = nothing
replay (first ∷ []) = just end
replay (first ∷ _ ∷ _) = nothing
replay (next n ∷ rest) = extend n (replay rest)

bytes : CString → List Byte
bytes end = first ∷ []
bytes (more n s) = next n ∷ bytes s

roundTrip : ∀ s → replay (bytes s) ≡ just s
roundTrip end = refl
roundTrip (more n s) rewrite roundTrip s = refl

exact : ∀ bs s → replay bs ≡ just s → bytes s ≡ bs
exact [] s ()
exact (first ∷ []) .end refl = refl
exact (first ∷ _ ∷ _) s ()
exact (next n ∷ rest) s eq with replay rest in parsed
... | nothing with eq
...   | ()
exact (next n ∷ rest) s eq | just tail with eq
... | refl rewrite exact rest tail parsed = refl

terminate : List Byte → List Byte
terminate [] = first ∷ []
terminate (b ∷ rest) = b ∷ terminate rest

sourceAgreement : ∀ payload → replay (terminate payload) ≡ source payload
sourceAgreement [] = refl
sourceAgreement (first ∷ []) = refl
sourceAgreement (first ∷ _ ∷ _) = refl
sourceAgreement (next n ∷ rest) rewrite sourceAgreement rest = refl

twoThenOne : CString
twoThenOne = more (next {254} (first {253})) (more (first {254}) end)

sourceOrder : source (next (next first) ∷ next first ∷ []) ≡ just twoThenOne
sourceOrder = refl

wireOrder : bytes twoThenOne ≡ next (next first) ∷ next first ∷ first ∷ []
wireOrder = refl

emptyPayload : source [] ≡ just end
emptyPayload = refl

zeroPayload : source (first ∷ []) ≡ nothing
zeroPayload = refl

twoZeros : replay (first ∷ first ∷ []) ≡ nothing
twoZeros = refl

missingTerminator : ∀ n → replay (next n ∷ []) ≡ nothing
missingTerminator n = refl

-- A foreign buffer can contain more initialized bytes after its first string.
data Scan : Set where
  missing : Scan
  found : CString → List Byte → Scan

scan : List Byte → Scan
scan [] = missing
scan (first ∷ rest) = found end rest
scan (next n ∷ rest) with scan rest
... | missing = missing
... | found s suffix = found (more n s) suffix

_++_ : List Byte → List Byte → List Byte
[] ++ ys = ys
(b ∷ bs) ++ ys = b ∷ (bs ++ ys)

scanEncoded : ∀ s suffix → scan (bytes s ++ suffix) ≡ found s suffix
scanEncoded end suffix = refl
scanEncoded (more n s) suffix rewrite scanEncoded s suffix = refl

splitExact : ∀ bs s suffix → scan bs ≡ found s suffix → bytes s ++ suffix ≡ bs
splitExact [] s suffix ()
splitExact (first ∷ bs) .end .bs refl = refl
splitExact (next n ∷ bs) s suffix eq with scan bs in scanned
... | missing with eq
...   | ()
splitExact (next n ∷ bs) s suffix eq | found tail rest with eq
... | refl rewrite splitExact bs tail rest scanned = refl

whole : Scan → Maybe CString
whole missing = nothing
whole (found s []) = just s
whole (found s (_ ∷ _)) = nothing

wholeAgreement : ∀ bs → whole (scan bs) ≡ replay bs
wholeAgreement [] = refl
wholeAgreement (first ∷ []) = refl
wholeAgreement (first ∷ _ ∷ _) = refl
wholeAgreement (next n ∷ bs) with scan bs | replay bs | wholeAgreement bs
... | missing | .nothing | refl = refl
... | found s [] | .(just s) | refl = refl
... | found s (_ ∷ _) | .nothing | refl = refl

data NoZero : List Byte → Set where
  empty : NoZero []
  prepend : ∀ n {rest} → NoZero rest → NoZero (next n ∷ rest)

noZeroMisses : ∀ {bs} → NoZero bs → scan bs ≡ missing
noZeroMisses empty = refl
noZeroMisses (prepend n p) rewrite noZeroMisses p = refl

missHasNoZero : ∀ bs → scan bs ≡ missing → NoZero bs
missHasNoZero [] eq = empty
missHasNoZero (first ∷ bs) ()
missHasNoZero (next n ∷ bs) eq with scan bs in scanned
... | missing = prepend n (missHasNoZero bs scanned)
... | found s suffix with eq
...   | ()
