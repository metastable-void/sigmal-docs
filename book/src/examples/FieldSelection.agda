{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FieldSelection where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Unit using (⊤)
open import FunctionTerms using (Nat; []; _∷_; _≡_; refl)
open import ClosedSymbols using (Key; text; natural)
open import SequenceLiterals using (scalar; yes)
open import FunctionConversion using (Empty)

countKey itemKey : Key ⊤
countKey = text (scalar 99 yes ∷ scalar 111 yes ∷ scalar 117 yes ∷ scalar 110 yes ∷ scalar 116 yes ∷ [])
itemKey  = text (scalar 105 yes ∷ scalar 116 yes ∷ scalar 101 yes ∷ scalar 109 yes ∷ [])

record Packet : Set₁ where
  constructor packet
  field
    A : Set
    count : Nat
    item : A
open Packet

data Select (A : Set) : Key ⊤ → Set → Set₁ where
  Count : Select A countKey Nat
  Item  : Select A itemKey A

-- The carrier parameter stays fixed while both indices vary in the motive.
eliminate : ∀ {A} (P : (k : Key ⊤) (T : Set) → Select A k T → Set) →
            P countKey Nat Count → P itemKey A Item →
            ∀ {k T} (s : Select A k T) → P k T s
eliminate P atCount atItem Count = atCount
eliminate P atCount atItem Item = atItem

readField : (p : Packet) (k : Key ⊤) (T : Set) → Select (A p) k T → T
readField p k T s = eliminate (λ _ B _ → B) (count p) (item p) s

record Request (A : Set) : Set₁ where
  constructor request
  field
    key : Key ⊤
    resultType : Set
    which : Select A key resultType

run : (p : Packet) (q : Request (A p)) → Request.resultType q
run p q = readField p (Request.key q) (Request.resultType q) (Request.which q)

reads-count : ∀ p → readField p countKey Nat Count ≡ count p
reads-count p = refl

reads-item : ∀ p → readField p itemKey (A p) Item ≡ item p
reads-item p = refl

numbers = packet Nat 3 17
flag = packet Bool 3 true

count-of-numbers : readField numbers countKey Nat Count ≡ 3
count-of-numbers = refl

item-of-numbers : readField numbers itemKey Nat Item ≡ 17
item-of-numbers = refl

item-of-flag : run flag (request itemKey Bool Item) ≡ true
item-of-flag = refl

absent-key : ∀ {A T} → Select A (natural 0) T → Empty
absent-key ()

item-carrier : ∀ {A k T} → Select A k T → k ≡ itemKey → T ≡ A
item-carrier Count ()
item-carrier Item p = refl
