{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PacketLookup where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (Nat; List; []; _∷_; _≡_; refl; cong)
open import FunctionChecking using (yes; no)
open import ClosedSymbols using (Key; text; natural; bytes; local; sequenceEqual; module Compare)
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

module Single {K : Set} where
  data At (k : K) (A : Set) : Set where
    put : A → At k A

  get : ∀ {k A} → At k A → A
  get (put x) = x

  readAt : (P : K → Set) → ∀ {j k} → j ≡ k → At j (P j) → P k
  readAt P refl v = get v

  read-put : ∀ (P : K → Set) j (x : P j) → readAt P {j} refl (put x) ≡ x
  read-put P j x = refl

  rebuild : ∀ {j A} (v : At j A) → put (get v) ≡ v
  rebuild (put x) = refl

  constant : ∀ {j k A} (e : j ≡ k) (v : At j A) → readAt (λ _ → A) e v ≡ get v
  constant refl v = refl

-- An association list stores rows as data. Only the row's two fixed fields
-- are projected; evidence from the supplied comparison changes the index.
module Table {K : Set} (P : K → Set) (test : (j k : K) → Maybe (j ≡ k)) where
  cast : ∀ {j k} → j ≡ k → P j → P k
  cast refl v = v

  find : (k : K) → List (Σ K P) → Maybe (P k)
  find k [] = nothing
  find k ((j , v) ∷ tail) with test j k
  ... | just e = just (cast e v)
  ... | nothing = find k tail

  data HasKey (k : K) : List (Σ K P) → Set where
    first : ∀ {v tail} → HasKey k ((k , v) ∷ tail)
    later : ∀ {j v tail} → HasKey k tail → HasKey k ((j , v) ∷ tail)

  -- Recognizing this queried key at itself suffices to certify a miss.
  absent-key : ∀ k → (test k k ≡ nothing → Empty) →
               ∀ rows → find k rows ≡ nothing → HasKey k rows → Empty
  absent-key k self [] _ ()
  absent-key k self ((j , v) ∷ tail) miss member with test j k in answer
  ... | just e with miss
  ...   | ()
  absent-key k self ((j , v) ∷ tail) miss member | nothing with member
  ...   | first = self answer
  ...   | later inTail = absent-key k self tail miss inTail

module ConstantPayload {K A : Set} (test : (j k : K) → Maybe (j ≡ k)) where
  module Typed = Table (λ _ → A) test

  -- The second endpoint varies in equality elimination, even for a loop.
  cast-value : ∀ {j k} (e : j ≡ k) (v : A) → Typed.cast e v ≡ v
  cast-value refl v = refl

  scan : (matches : K → K → Bool) → K → List (Σ K (λ _ → A)) → Maybe A
  scan matches k [] = nothing
  scan matches k ((j , v) ∷ tail) with matches j k
  ... | true = just v
  ... | false = scan matches k tail

  matches : K → K → Bool
  matches j k = hit (test j k)

  same-result : ∀ k rows → Typed.find k rows ≡ scan matches k rows
  same-result k [] = refl
  same-result k ((j , v) ∷ tail) with test j k
  ... | just e = cong just (cast-value e v)
  ... | nothing = same-result k tail

module TableExample where
  Payload : Key ⊤ → Set
  Payload (text _) = Nat
  Payload (natural _) = Bool
  Payload (bytes _) = Bool
  Payload (local _) = Bool

  rows : List (Σ (Key ⊤) Payload)
  rows = (countKey , 17) ∷ (natural 0 , true) ∷ (countKey , 42) ∷ []

  module All = Compare {S = ⊤} (λ { tt tt → yes refl })
  compareKeys : (j k : Key ⊤) → Maybe (j ≡ k)
  compareKeys j k with All.equal j k
  ... | yes eq = just eq
  ... | no _ = nothing

  first-match : Table.find Payload compareKeys countKey rows ≡ just 17
  first-match = refl
  dependent-hit : Table.find Payload compareKeys (natural 0) rows ≡ just true
  dependent-hit = refl
  no-row : Table.find Payload compareKeys itemKey rows ≡ nothing
  no-row = refl
  unrecognized : Table.find Payload observeText (natural 0) rows ≡ nothing
  unrecognized = refl

  oneNumber : List (Σ (Key ⊤) (λ _ → Nat))
  oneNumber = (natural 0 , 17) ∷ []

  module Exact = ConstantPayload {A = Nat} compareKeys
  module TextOnly = ConstantPayload {A = Nat} observeText
  exact-scan : Exact.scan Exact.matches (natural 0) oneNumber ≡ just 17
  exact-scan = refl
  text-scan : TextOnly.scan TextOnly.matches (natural 0) oneNumber ≡ nothing
  text-scan = refl
