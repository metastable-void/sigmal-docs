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

twoZeros : replay (first ∷ first ∷ []) ≡ nothing
twoZeros = refl

missingTerminator : ∀ n → replay (next n ∷ []) ≡ nothing
missingTerminator n = refl
