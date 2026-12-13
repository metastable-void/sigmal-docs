{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module IntegerProfile where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; suc; List; []; _∷_; Term; Pi; App; Let; var; ren; _≡_; refl)
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param)
open import RecordKeyReplay using (Entry) renaming (fieldAt to at)
open import NominalWrapperReplay using (acceptsType; _and_)
open import RecordFieldComparison using (Attempt; done; pending; invalid; andThen)
open import ClosedSymbols using (Input; Key; local; text; bytes; replay; module Compare)
open import FunctionChecking using (Decide; yes; no)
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

-- A role is relative to one profile family. Recover it from the resolved key.
data Role : Set where zeroK succK nonnegK negativeK otherK : Role

checkPair : Nat → Carrier → Context → Entry Role → Entry Role → Attempt Bool
checkPair fuel natural Γ (at zeroK a) (at succK b) = acceptsType fuel Γ a zeroType and acceptsType fuel Γ b succType
checkPair fuel natural Γ (at succK a) (at zeroK b) = acceptsType fuel Γ a succType and acceptsType fuel Γ b zeroType
checkPair fuel signed Γ (at nonnegK a) (at negativeK b) = acceptsType fuel Γ a intCase and acceptsType fuel Γ b intCase
checkPair fuel signed Γ (at negativeK a) (at nonnegK b) = acceptsType fuel Γ a intCase and acceptsType fuel Γ b intCase
checkPair _ _ _ _ _ = done false

record Names (Site : Set) : Set where
  constructor names
  field
    left right : Input Site

module FromInterface {Site Ref : Set} (same : (x y : Site) → Decide (x ≡ y))
                     (standard : Carrier → Site) (keys : Carrier → Names Site)
                     (resolve : Ref → Attempt Site) where
  module K = Compare same

  -- Match exactly one key. A profile that assigns both roles to one key fails too.
  classify : Carrier → Key Site → Key Site → Key Site → Role
  classify c l r k with K.equal k l | K.equal k r
  classify natural l r k | yes _ | no _ = zeroK
  classify natural l r k | no _ | yes _ = succK
  classify signed l r k | yes _ | no _ = nonnegK
  classify signed l r k | no _ | yes _ = negativeK
  ... | _ | _ = otherK

  role : Carrier → Input Ref → Attempt Role
  role c raw =
    andThen (replay done (Names.left (keys c))) λ l →
    andThen (replay done (Names.right (keys c))) λ r →
    andThen (replay resolve raw) λ k → done (classify c l r k)

  -- One uniform parameter is required. A single index has the same kind.
  matches : Nat → Carrier → Input Ref → Nat → Term → List (Entry (Input Ref)) → Attempt Bool
  matches fuel c brand 1 actual (at i a ∷ at j b ∷ []) =
    K.compareInputs done resolve (local (standard c)) brand and
    acceptsType fuel (outer c) actual (kind c) and
    (andThen (role c i) λ x → andThen (role c j) λ y →
      checkPair fuel c (param (outer c) actual) (at x a) (at y b))
  matches _ _ _ _ _ _ = done false

  -- Successful recognition always recovers the profile's own site.
  recognized : ∀ fuel c brand n actual rows → matches fuel c brand n actual rows ≡ done true →
               replay resolve brand ≡ done (local (standard c))
  recognized fuel c brand 1 actual (at i a ∷ at j b ∷ []) p with replay resolve brand | p
  ... | invalid | ()
  ... | pending | ()
  ... | done k | q with K.equal (local (standard c)) k | q
  ...   | yes refl | _ = refl
  ...   | no _ | ()
  recognized fuel c brand 0 actual rows ()
  recognized fuel c brand (suc (suc n)) actual rows ()
  recognized fuel c brand 1 actual [] ()
  recognized fuel c brand 1 actual (at _ _ ∷ []) ()
  recognized fuel c brand 1 actual (at _ _ ∷ at _ _ ∷ _ ∷ _) ()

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

-- These spellings belong to the example profile.
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.Char using (primCharToNat)
open import FamilyConstructors using (mapList)

spell : ∀ {A} → String → Input A
spell s = text (mapList primCharToNat (primStringToList s))

profile : ∀ {A} → Carrier → Names A
profile natural = names (spell "Zero") (spell "S")
profile signed = names (spell "Nonnegative") (spell "NegativeStep")

open FromInterface natEq site profile load
naturals integers fresh : Input Nat
naturals = local 1
integers = local 4
fresh = local 0

-- Private table order in this producer.
data Ref : Set where first second : Ref
entry : Ref → Input Nat
entry first = spell "NegativeStep"
entry second = spell "Nonnegative"

natRows intRows : List (Entry (Input Nat))
natRows = at (spell "Zero") zeroType ∷ at (spell "S") succType ∷ []
intRows = at (entry first) intCase ∷ at (entry second) intCase ∷ []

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
  (at (spell "S") succType ∷ at (spell "Zero") zeroType ∷ []) ≡ done true
reordered = refl

renamed : matches 0 natural naturals 1 (kind natural)
  (at (spell "Zero") zeroType ∷ at (spell "Succ") succType ∷ []) ≡ done false
renamed = refl

text-brand : candidate (spell "Nat") ≡ done false
text-brand = refl

same-byte : matches 0 natural naturals 1 (kind natural)
  (at (spell "Zero") zeroType ∷ at (bytes (83 ∷ [])) succType ∷ []) ≡ done false
same-byte = refl

duplicate : matches 0 signed integers 1 (kind signed)
  (at (spell "Nonnegative") intCase ∷ at (spell "Nonnegative") intCase ∷ []) ≡ done false
duplicate = refl

wrong-carrier : matches 0 natural naturals 1 (kind natural)
  (at (spell "Nonnegative") zeroType ∷ at (spell "NegativeStep") succType ∷ []) ≡ done false
wrong-carrier = refl

ambiguous-profile : FromInterface.role natEq site (λ _ → names (spell "S") (spell "S"))
  load natural (spell "S") ≡ done otherK
ambiguous-profile = refl

pending-key : matches 0 natural naturals 1 (kind natural)
  (at (spell "Zero") zeroType ∷ at (local 3) succType ∷ []) ≡ pending
pending-key = refl

accept-int : matches 0 signed integers 1 (kind signed) intRows ≡ done true
accept-int = refl

fresh-copy : matches 0 signed fresh 1 (kind signed) intRows ≡ done false
fresh-copy = refl

brand-as-index : matches 0 signed integers 0 (kind signed) intRows ≡ done false
brand-as-index = refl

wrong-successor : matches 0 natural naturals 1 (kind natural)
  (at (spell "S") zeroType ∷ at (spell "Zero") succType ∷ []) ≡ done false
wrong-successor = refl

-- Here the signed constructor stores Sym rather than the profile's Nat.
wrongPayload : Term
wrongPayload = Pi (var 2) (Pi (var 3) (App (var 2) (var 1)))

wrong-payload : matches 0 signed integers 1 (kind signed)
  (at (spell "NegativeStep") wrongPayload ∷ at (spell "Nonnegative") intCase ∷ []) ≡ done false
wrong-payload = refl

-- The alias has the same type signature after its let reduces.
alias : Term
alias = Let (U 1) (U 0) (ren suc intCase)

openAlias : List (Entry (Input Nat))
openAlias = at (spell "Nonnegative") alias ∷ at (spell "NegativeStep") intCase ∷ []

needs-reduction : matches 0 signed integers 1 (kind signed) openAlias ≡ pending
needs-reduction = refl

alias-checks : matches 1 signed integers 1 (kind signed) openAlias ≡ done true
alias-checks = refl

-- Recover a constructor in the standard carrier after validating the family.
applyKey : Role → Nat → Maybe Signed
applyKey nonnegK n = just (nonnegative n)
applyKey negativeK n = just (negative n)
applyKey _ _ = nothing

-- A producer may serialize ordinary constructor references in its own order.
-- These arguments describe that producer; the reference meaning is fixed above.
module Across {Ref : Set} (resolve : Ref → Role) (positiveRef negativeRef : Ref) where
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

keyAt : Ref → Role
keyAt first = negativeK
keyAt second = nonnegK

resolved : ∀ r → role signed (entry r) ≡ done (keyAt r)
resolved first = refl
resolved second = refl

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
