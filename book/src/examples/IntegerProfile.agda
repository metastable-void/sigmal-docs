{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module IntegerProfile where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; suc; List; []; _∷_; Term; Pi; App; Let; var; ren; _≡_; refl)
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param)
open import RecordKeyReplay using (Entry) renaming (fieldAt to at)
open import NominalWrapperReplay using (acceptsType; _and_)
open import RecordFieldComparison using (Attempt; done; pending; invalid)
open import ClosedSymbols using (Input; local; module Compare)
open import FunctionChecking using (Decide)
open import FunctionNormalization using (natEq)
open import RationalLiteral using (Signed; nonnegative; negative; Rational; rational; decode)

-- The outer context contains the profile's checked carriers, newest first.
data Carrier : Set where natural signed : Carrier

outer : Carrier → Context
outer natural = param nil (U 0)                    -- Sym
outer signed = param (outer natural) (U 0)         -- Nat, Sym

kind : Carrier → Term
kind natural = Pi (var 0) (U 0)
kind signed = Pi (var 1) (U 0)

-- These signatures are checked in the outer context extended by self.
zeroType succType intCase : Term
zeroType = Pi (var 1) (App (var 1) (var 0))
succType = Pi (var 1) (Pi (App (var 1) (var 0)) (App (var 2) (var 1)))
intCase  = Pi (var 2) (Pi (var 2) (App (var 2) (var 1)))

-- The four distinguished keys have already been compared with the profile.
-- An arbitrary other key cannot match any of them.
data Key : Set where zeroK succK nonnegK negativeK otherK : Key

checkPair : Nat → Carrier → Context → Entry Key → Entry Key → Attempt Bool
checkPair fuel natural Γ (at zeroK a) (at succK b) = acceptsType fuel Γ a zeroType and acceptsType fuel Γ b succType
checkPair fuel natural Γ (at succK a) (at zeroK b) = acceptsType fuel Γ a succType and acceptsType fuel Γ b zeroType
checkPair fuel signed Γ (at nonnegK a) (at negativeK b) = acceptsType fuel Γ a intCase and acceptsType fuel Γ b intCase
checkPair fuel signed Γ (at negativeK a) (at nonnegK b) = acceptsType fuel Γ a intCase and acceptsType fuel Γ b intCase
checkPair _ _ _ _ _ = done false

-- After checking the family, compare its applied brand with the profile's site.
-- One uniform parameter is required. A single index has the same kind.
module FromInterface {Site Ref : Set} (same : (x y : Site) → Decide (x ≡ y))
                     (standard : Carrier → Site) (resolve : Ref → Attempt Site) where
  matches : Nat → Carrier → Input Ref → Nat → Term → List (Entry Key) → Attempt Bool
  matches fuel c brand 1 actual (a ∷ b ∷ []) =
    Compare.compareInputs same done resolve (local (standard c)) brand and
    acceptsType fuel (outer c) actual (kind c) and
    checkPair fuel c (param (outer c) actual) a b
  matches _ _ _ _ _ _ = done false

-- Slots 1 and 2 re-export the same site. Slot 0 refers to a fresh copy.
site : Carrier → Nat
site natural = 7
site signed = 11

load : Nat → Attempt Nat
load 0 = done 9
load 1 = done 7
load 2 = done 7
load 3 = pending
load 4 = done 11
load _ = invalid

open FromInterface natEq site load
naturals integers fresh : Input Nat
naturals = local 1
integers = local 4
fresh = local 0

natRows intRows : List (Entry Key)
natRows = at zeroK zeroType ∷ at succK succType ∷ []
intRows = at negativeK intCase ∷ at nonnegK intCase ∷ []

accept-nat : matches 0 natural naturals 1 (kind natural) natRows ≡ done true
accept-nat = refl

candidate : Input Nat → Attempt Bool
candidate k = matches 0 natural k 1 (kind natural) natRows

same-site : candidate (local 2) ≡ done true
same-site = refl

other-site : candidate fresh ≡ done false
other-site = refl

missing-evidence : candidate (local 3) ≡ pending
missing-evidence = refl

past-end : candidate (local 5) ≡ invalid
past-end = refl

reordered : matches 0 natural naturals 1 (kind natural)
  (at succK succType ∷ at zeroK zeroType ∷ []) ≡ done true
reordered = refl

renamed : matches 0 natural naturals 1 (kind natural)
  (at zeroK zeroType ∷ at otherK succType ∷ []) ≡ done false
renamed = refl

accept-int : matches 0 signed integers 1 (kind signed) intRows ≡ done true
accept-int = refl

fresh-copy : matches 0 signed fresh 1 (kind signed) intRows ≡ done false
fresh-copy = refl

brand-as-index : matches 0 signed integers 0 (kind signed) intRows ≡ done false
brand-as-index = refl

wrong-successor : matches 0 natural naturals 1 (kind natural)
  (at succK zeroType ∷ at zeroK succType ∷ []) ≡ done false
wrong-successor = refl

-- Here the signed constructor stores Sym rather than the profile's Nat.
wrongPayload : Term
wrongPayload = Pi (var 2) (Pi (var 3) (App (var 2) (var 1)))

wrong-payload : matches 0 signed integers 1 (kind signed)
  (at negativeK wrongPayload ∷ at nonnegK intCase ∷ []) ≡ done false
wrong-payload = refl

-- The alias has the same type signature after its let reduces.
alias : Term
alias = Let (U 1) (U 0) (ren suc intCase)

openAlias = at nonnegK alias ∷ at negativeK intCase ∷ []

needs-reduction : matches 0 signed integers 1 (kind signed) openAlias ≡ pending
needs-reduction = refl

alias-checks : matches 1 signed integers 1 (kind signed) openAlias ≡ done true
alias-checks = refl

-- Recover a constructor in the standard carrier after validating the family.
applyKey : Key → Nat → Maybe Signed
applyKey nonnegK n = just (nonnegative n)
applyKey negativeK n = just (negative n)
applyKey _ _ = nothing

-- A producer may serialize ordinary constructor references in its own order.
-- These arguments describe that producer; the reference meaning is fixed above.
module Across {Ref : Set} (resolve : Ref → Key) (positiveRef negativeRef : Ref) where
  observe : Signed → Maybe Signed
  observe (nonnegative n) = applyKey (resolve positiveRef) n
  observe (negative n) = applyKey (resolve negativeRef) n

  all-values : resolve positiveRef ≡ nonnegK → resolve negativeRef ≡ negativeK →
               (i : Signed) → observe i ≡ just i
  all-values p q (nonnegative n) rewrite p = refl
  all-values p q (negative n) rewrite q = refl

  -- The two observations already determine both constructor roles for this encoding.
  nonnegative-key : ∀ k → applyKey k 0 ≡ just (nonnegative 0) → k ≡ nonnegK
  nonnegative-key nonnegK _ = refl
  nonnegative-key negativeK ()
  nonnegative-key zeroK ()
  nonnegative-key succK ()
  nonnegative-key otherK ()

  negative-key : ∀ k → applyKey k 0 ≡ just (negative 0) → k ≡ negativeK
  negative-key nonnegK ()
  negative-key negativeK _ = refl
  negative-key zeroK ()
  negative-key succK ()
  negative-key otherK ()

  from-zero-and-minus-one : observe (nonnegative 0) ≡ just (nonnegative 0) →
                            observe (negative 0) ≡ just (negative 0) →
                            (i : Signed) → observe i ≡ just i
  from-zero-and-minus-one p q =
    all-values (nonnegative-key (resolve positiveRef) p) (negative-key (resolve negativeRef) q)

data Ref : Set where first second : Ref
keyAt : Ref → Key
keyAt first = negativeK
keyAt second = nonnegK

module Correct = Across keyAt second first
module Exchanged = Across keyAt first second

roundtrip : (i : Signed) → Correct.observe i ≡ just i
roundtrip = Correct.from-zero-and-minus-one refl refl

-- Both references in the exchanged producer still name well-typed constructors.
wrong-zero : Exchanged.observe (nonnegative 0) ≡ just (negative 0)
wrong-zero = refl

wrong-minus-one : Exchanged.observe (negative 0) ≡ just (nonnegative 0)
wrong-minus-one = refl

overTwo : Maybe Signed → Maybe Rational
overTwo nothing = nothing
overTwo (just p) = decode p 2

negative-half : overTwo (Correct.observe (negative 0)) ≡ just (rational (negative 0) 2 refl)
negative-half = refl

-- Exchanging the constructors supplies 0/2, which fails rational literal validation.
exchanged-numerator : overTwo (Exchanged.observe (negative 0)) ≡ nothing
exchanged-numerator = refl

caseInt : ∀ {ℓ} (P : Signed → Set ℓ) → ((n : Nat) → P (nonnegative n)) →
          ((n : Nat) → P (negative n)) → (i : Signed) → P i
caseInt P p q (nonnegative n) = p n
caseInt P p q (negative n) = q n

at-negative : ∀ {ℓ} (P : Signed → Set ℓ) p q n → caseInt P p q (negative n) ≡ q n
at-negative P p q n = refl

-- Deterministic CBOR decoding has already distinguished uint from bstr.
module Payload where
  open import Agda.Builtin.Nat using (_<_; _+_; _*_)
  open import IntegerConversions using (magnitude)
  open import OptionWire using (Byte)
  open import SequenceLiterals using (module Bytes)

  small : Nat → Maybe Nat
  small n with n < 0x10000000000000000
  ... | true = just n
  ... | false = nothing

  digits : Nat → List Byte → Nat
  digits n [] = n
  digits n (b ∷ bs) = digits (256 * n + magnitude b) bs

  large : List Nat → Maybe Nat
  large [] = nothing
  large (0 ∷ _) = nothing
  large ns with Bytes.replay ns
  ... | nothing = nothing
  ... | just bs with digits 0 bs
  ...   | n with small n
  ...     | nothing = just n
  ...     | just _ = nothing

  signedCase : Nat → Maybe Nat → Maybe Signed
  signedCase 0 (just n) = applyKey nonnegK n
  signedCase 1 (just n) = applyKey negativeK n
  signedCase _ _ = nothing

  boundary = 1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []

  first-large : large boundary ≡ just 0x10000000000000000
  first-large = refl

  negative-boundary : signedCase 1 (small 0xffffffffffffffff) ≡ just (negative 0xffffffffffffffff)
  negative-boundary = refl

  next-negative : signedCase 1 (large boundary) ≡ just (negative 0x10000000000000000)
  next-negative = refl
