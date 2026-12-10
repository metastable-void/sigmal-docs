{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PacketLookup where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤)
open import FunctionTerms using (Nat; []; _∷_; _≡_; refl; cong)
open import FunctionChecking using (yes; no)
open import ClosedSymbols using (Key; text; natural; sequenceEqual)
open import SequenceLiterals using (scalar; module Text) renaming (yes to valid)
open import FieldSelection using (Packet; countKey; itemKey; Select; Count; Item; numbers; flag; readField)
open import ComparisonEvidence using (Sound; Empty; rules-out-at)
open Sound

data Lookup (A : Set) (k : Key ⊤) : Set₁ where
  found : (T : Set) → Select A k T → Lookup A k
  missing : ((T : Set) → Select A k T → Empty) → Lookup A k

-- Matching the identity proof changes the key at which the selector is typed.
atKey : ∀ {A k j T} → k ≡ j → Select A j T → Select A k T
atKey refl s = s

read-at-key : ∀ p {k j T} (e : k ≡ j) (s : Select (Packet.A p) j T) →
              readField p k T (atKey e s) ≡ readField p j T s
read-at-key p refl s = refl

noSelector : ∀ {A k} → (k ≡ countKey → Empty) → (k ≡ itemKey → Empty) →
             (T : Set) → Select A k T → Empty
noSelector nc ni _ Count = nc refl
noSelector nc ni _ Item = ni refl

module Search (d : Sound (Key ⊤)) (countHit : equal d countKey countKey ≡ true)
              (itemHit : equal d itemKey itemKey ≡ true) where

  lookup : (A : Set) (k : Key ⊤) → Lookup A k
  lookup A k with equal d k countKey in c
  ... | true = found Nat (atKey (sound d k countKey c) Count)
  ... | false with equal d k itemKey in i
  ...   | true = found A (atKey (sound d k itemKey i) Item)
  ...   | false = missing (noSelector (rules-out-at d countHit c) (rules-out-at d itemHit i))

-- Recognizing equal text keys suffices for both selectors, including when
-- the comparison reports false for equal keys with a different tag.
observeText : (x y : Key ⊤) → Maybe (x ≡ y)
observeText (text x) (text y) with sequenceEqual Text.encode Text.replay Text.roundTrip x y
... | yes eq = just (cong text eq)
... | no _ = nothing
observeText _ _ = nothing

hit : ∀ {P : Set} → Maybe P → Bool
hit (just _) = true
hit nothing = false

evidence : ∀ {P : Set} (m : Maybe P) → hit m ≡ true → P
evidence (just p) _ = p
evidence nothing ()

textKeys : Sound (Key ⊤)
equal textKeys x y = hit (observeText x y)
sound textKeys x y = evidence (observeText x y)

open Search textKeys refl refl

-- The type of a successful result travels with the value.
data Answer : Set₁ where
  value : (T : Set) → T → Answer
  absent : Answer

read : Packet → Key ⊤ → Answer
read p k with lookup (Packet.A p) k
... | found T s = value T (readField p k T s)
... | missing _ = absent

count-result : read numbers countKey ≡ value Nat 3
count-result = refl

item-result : read numbers itemKey ≡ value Nat 17
item-result = refl

dependent-result : read flag itemKey ≡ value Bool true
dependent-result = refl

-- The packet's type field exists, but Select exposes only count and item.
carrier-result : ∀ p → read p (text (scalar 65 valid ∷ [])) ≡ absent
carrier-result p = refl

missing-result : ∀ p → read p (natural 0) ≡ absent
missing-result p = refl

misses-other-reflexivity : equal textKeys (natural 0) (natural 0) ≡ false
misses-other-reflexivity = refl
