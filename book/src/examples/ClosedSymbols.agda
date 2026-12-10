{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ClosedSymbols where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionConversion using (Both; both)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; suc; List; []; _∷_; _≡_; refl; cong; cong₂; sym; _∙_)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (natEq)
open import JointLevelComparison using (mapDecision)
open import RecordFieldComparison using (Result; invalid; stopped; done; andThen)
open import IntegerConversions using (justValue)
open import SequenceLiterals using (Scalar; module Text; module Bytes)
open import OptionWire using (Byte)

-- The local case carries a reference before replay and a checked site afterwards.
data Symbol (T B S : Set) : Set where
  text    : T → Symbol T B S
  natural : Nat → Symbol T B S
  bytes   : B → Symbol T B S
  local   : S → Symbol T B S

Input Key : Set → Set
Input = Symbol (List Nat) (List Nat)
Key = Symbol (List Scalar) (List Byte)

validated : ∀ {A B E : Set} → (A → B) → Maybe A → Result E B
validated f nothing = invalid
validated f (just a) = done (f a)

replay : ∀ {E R S} → (R → Result E S) → Input R → Result E (Key S)
replay load (text t) = validated text (Text.replay t)
replay load (natural n) = done (natural n)
replay load (bytes b) = validated bytes (Bytes.replay b)
replay load (local r) = andThen (load r) (λ s → done (local s))

-- Each producer need only account for the local references this key uses.
data Represents {E R S : Set} (load : R → Result E S) : Input R → Key S → Set where
  textValue : ∀ {ns t} → Text.encode t ≡ ns → Represents load (text ns) (text t)
  natValue  : ∀ n → Represents load (natural n) (natural n)
  byteValue : ∀ {ns b} → Bytes.encode b ≡ ns → Represents load (bytes ns) (bytes b)
  siteValue : ∀ {r s} → load r ≡ done s → Represents load (local r) (local s)

readBack : ∀ {E R S} {load : R → Result E S} {a x} →
           Represents load a x → replay load a ≡ done x
readBack (textValue {t = t} refl) rewrite Text.roundTrip t = refl
readBack (natValue n) = refl
readBack (byteValue {b = b} refl) rewrite Bytes.roundTrip b = refl
readBack (siteValue p) rewrite p = refl

doneValue : ∀ {E A} {x y : A} → done {E} x ≡ done y → x ≡ y
doneValue refl = refl

readEvidence : ∀ {E R S} (load : R → Result E S) a {x} →
               replay load a ≡ done x → Represents load a x
readEvidence load (text ns) p with Text.replay ns in checked
... | nothing with p
...   | ()
readEvidence load (text ns) p | just t with doneValue p
... | refl = textValue (Text.exact ns checked)
readEvidence load (natural n) refl = natValue n
readEvidence load (bytes ns) p with Bytes.replay ns in checked
... | nothing with p
...   | ()
readEvidence load (bytes ns) p | just b with doneValue p
... | refl = byteValue (Bytes.exact ns checked)
readEvidence load (local r) p with load r in checked
... | invalid with p
...   | ()
readEvidence load (local r) p | stopped _ with p
... | ()
readEvidence load (local r) p | done s with doneValue p
... | refl = siteValue checked

numbersEqual : ∀ (xs ys : List Nat) → Decide (xs ≡ ys)
numbersEqual [] [] = yes refl
numbersEqual [] (_ ∷ _) = no (λ ())
numbersEqual (_ ∷ _) [] = no (λ ())
numbersEqual (x ∷ xs) (y ∷ ys) with natEq x y | numbersEqual xs ys
... | yes p | yes q = yes (cong₂ _∷_ p q)
... | no miss | _ = no (λ { refl → miss refl })
... | yes _ | no miss = no (λ { refl → miss refl })

-- Round-trip validation reflects equality of encoded lists back to their checked values.
sequenceEqual : ∀ {A : Set} (write : A → List Nat) (read : List Nat → Maybe A) →
                (∀ x → read (write x) ≡ just x) → ∀ x y → Decide (x ≡ y)
sequenceEqual write read law x y =
  mapDecision (λ eq → justValue (sym (law x) ∙ (cong read eq ∙ law y))) (cong write)
              (numbersEqual (write x) (write y))

Extends : ∀ {R S E} → (R → Result E S) → (R → Result E S) → Set
Extends old new = ∀ r {s} → old r ≡ done s → new r ≡ done s

preserve : ∀ {R S E} {old new : R → Result E S} {a x} →
           Extends old new → Represents old a x → Represents new a x
preserve more (textValue p) = textValue p
preserve more (natValue n) = natValue n
preserve more (byteValue p) = byteValue p
preserve more (siteValue {r} p) = siteValue (more r p)

unpack : ∀ {A B E} (r : Result E A) (f : A → Result E B) {b} →
         andThen r f ≡ done b → Σ A (λ a → Both (r ≡ done a) (f a ≡ done b))
unpack invalid f ()
unpack (stopped _) f ()
unpack (done a) f eq = a , both refl eq

module Compare {S : Set} (siteEqual : (x y : S) → Decide (x ≡ y)) where
  equal : (x y : Key S) → Decide (x ≡ y)
  equal (text x) (text y) = mapDecision (cong text) (λ { refl → refl })
    (sequenceEqual Text.encode Text.replay Text.roundTrip x y)
  equal (natural x) (natural y) = mapDecision (cong natural) (λ { refl → refl }) (natEq x y)
  equal (bytes x) (bytes y) = mapDecision (cong bytes) (λ { refl → refl })
    (sequenceEqual Bytes.encode Bytes.replay Bytes.roundTrip x y)
  equal (local x) (local y) = mapDecision (cong local) (λ { refl → refl }) (siteEqual x y)
  equal (text _) (natural _) = no (λ ())
  equal (text _) (bytes _) = no (λ ())
  equal (text _) (local _) = no (λ ())
  equal (natural _) (text _) = no (λ ())
  equal (natural _) (bytes _) = no (λ ())
  equal (natural _) (local _) = no (λ ())
  equal (bytes _) (text _) = no (λ ())
  equal (bytes _) (natural _) = no (λ ())
  equal (bytes _) (local _) = no (λ ())
  equal (local _) (text _) = no (λ ())
  equal (local _) (natural _) = no (λ ())
  equal (local _) (bytes _) = no (λ ())

  answer : ∀ {P} → Decide P → Bool
  answer (yes _) = true
  answer (no _) = false

  compareInputs : ∀ {L R E} → (L → Result E S) → (R → Result E S) →
                  Input L → Input R → Result E Bool
  compareInputs left right a b = andThen (replay left a) λ x →
    andThen (replay right b) λ y → done (answer (equal x y))

  acrossTables : ∀ {E L R} {left : L → Result E S} {right : R → Result E S}
                 {a b x y} → Represents left a x → Represents right b y →
                 compareInputs left right a b ≡ done (answer (equal x y))
  acrossTables p q rewrite readBack p | readBack q = refl

  stable : ∀ {L R E} {l l′ : L → Result E S} {r r′ : R → Result E S} a b {v} →
           Extends l l′ → Extends r r′ → compareInputs l r a b ≡ done v →
           compareInputs l′ r′ a b ≡ done v
  stable {l = l} {r = r} a b moreL moreR eq with
    unpack (replay l a) (λ x → andThen (replay r b) (λ y → done (answer (equal x y)))) eq
  ... | x , both left tail with unpack (replay r b) (λ y → done (answer (equal x y))) tail
  ...   | y , both right result = acrossTables
    (preserve moreL (readEvidence l a left)) (preserve moreR (readEvidence r b right)) ∙ result

module Examples where
  -- In this fixture 7 and 9 name sites after their producer evidence has been checked.
  -- The interface's private references 0 and 1 have different meanings in the two tables.
  data Failure : Set where unavailable : Failure

  left right : Nat → Result Failure Nat
  left 0 = done 7
  left 1 = done 9
  left _ = invalid
  right 0 = done 9
  right 1 = done 7
  right 2 = stopped unavailable
  right _ = invalid

  check = Compare.compareInputs natEq left right

  alias : check (local 0) (local 1) ≡ done true
  alias = refl

  sameSlot : check (local 0) (local 0) ≡ done false
  sameSlot = refl

  pending : check (local 0) (local 2) ≡ stopped unavailable
  pending = refl

  malformedRef : check (local 0) (local 3) ≡ invalid
  malformedRef = refl

  wrongTag : check (local 0) (natural 7) ≡ done false
  wrongTag = refl

  emptyPayloads : check (text []) (bytes []) ≡ done false
  emptyPayloads = refl

  spelling : check (text (0xe9 ∷ [])) (text (0x65 ∷ 0x301 ∷ [])) ≡ done false
  spelling = refl

  sameScalar : check (text (0xe9 ∷ [])) (text (0xe9 ∷ [])) ≡ done true
  sameScalar = refl

  finalZero : check (bytes (65 ∷ 0 ∷ [])) (bytes (65 ∷ [])) ≡ done false
  finalZero = refl

  surrogate : check (text (0xd800 ∷ [])) (natural 0) ≡ invalid
  surrogate = refl

  oversizedOctet : check (bytes (256 ∷ [])) (bytes (0 ∷ [])) ≡ invalid
  oversizedOctet = refl

  filled : Nat → Result Failure Nat
  filled 2 = done 7
  filled r = right r

  keepsResolved : Extends right filled
  keepsResolved 0 p = p
  keepsResolved 1 p = p
  keepsResolved 2 ()
  keepsResolved (suc (suc (suc r))) ()

  afterRecovery : Compare.compareInputs natEq left filled (local 0) (local 2) ≡ done true
  afterRecovery = refl

  stillDistinct : Compare.compareInputs natEq left filled (local 0) (local 0) ≡ done false
  stillDistinct = Compare.stable natEq {l = left} {l′ = left} (local 0) (local 0)
    (λ _ p → p) keepsResolved sameSlot
