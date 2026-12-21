{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module JointLevelComparison where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import FunctionTerms using (cong; sym; _∙_)
open import FunctionConversion using (Empty; Both; both)
open import FunctionChecking using (Judgment; yes; no; incomplete)
open import FunctionNormalization using (absurd; Budget; limit; Outcome; outcome; accepted; rejected; unfinished)
open import OptionWire using (Fin; first; next)

-- Choose a position in the remaining right-hand list for each left-hand binder.
-- Removing that position makes it unavailable to all subsequent choices.
data Pairing : Nat → Nat → Set where
  end : Pairing 0 0
  pair : ∀ {m n} → Fin (suc n) → Pairing m n → Pairing (suc m) (suc n)

data Either (A B : Set) : Set where
  left : A → Either A B
  right : B → Either A B

-- Interpret an index in the remaining list by skipping the paired position.
skip : ∀ {n} → Fin (suc n) → Fin n → Fin (suc n)
skip first j = next j
skip (next i) first = first
skip (next i) (next j) = next (skip i j)

atRight : ∀ {m n} → Pairing m n → Fin m → Fin n
atRight (pair i p) first = i
atRight (pair i p) (next j) = skip i (atRight p j)

-- If one variable can stand for every selector, all pairings induce the
-- same renaming. A conversion must survive that renaming.
module Diagonal {m n : Nat} {Var Term : Set}
  (converts : Term → Term → Set)
  (lhs : (Fin m → Var) → Term) (rhs : (Fin n → Var) → Term) where

  agrees : Pairing m n → Set
  agrees p = (ρ : Fin n → Var) → converts (lhs (λ i → ρ (atRight p i))) (rhs ρ)

  ruleOut : (v : Var) → (converts (lhs (λ _ → v)) (rhs (λ _ → v)) → Empty) →
            Σ (Pairing m n) agrees → Empty
  ruleOut v mismatch (p , same) = mismatch (same (λ _ → v))

unNext : ∀ {n} {x y : Fin n} → next x ≡ next y → x ≡ y
unNext refl = refl

skipsChosen : ∀ {n} (i : Fin (suc n)) j → i ≡ skip i j → Empty
skipsChosen first _ ()
skipsChosen (next i) first ()
skipsChosen (next i) (next j) eq = skipsChosen i j (unNext eq)

skipInjective : ∀ {n} (i : Fin (suc n)) (x y : Fin n) → skip i x ≡ skip i y → x ≡ y
skipInjective first x y eq = unNext eq
skipInjective (next i) first first eq = refl
skipInjective (next i) first (next y) ()
skipInjective (next i) (next x) first ()
skipInjective (next i) (next x) (next y) eq = cong next (skipInjective i x y (unNext eq))

injective : ∀ {m n} (p : Pairing m n) x y → atRight p x ≡ atRight p y → x ≡ y
injective (pair i p) first first _ = refl
injective (pair i p) first (next y) eq = absurd (skipsChosen i (atRight p y) eq)
injective (pair i p) (next x) first eq = absurd (skipsChosen i (atRight p x) (sym eq))
injective (pair i p) (next x) (next y) eq =
  cong next (injective p x y (skipInjective i (atRight p x) (atRight p y) eq))

-- Marking the image of i marks exactly i on the other side of a pairing.
module Mark {Var : Set} (special common : Var) where
  record Only {n : Nat} (ρ : Fin n → Var) (i : Fin n) : Set where
    field
      here : ρ i ≡ special
      elsewhere : (j : Fin n) → (j ≡ i → Empty) → ρ j ≡ common

  pullback : ∀ {m n} (p : Pairing m n) (ρ : Fin n → Var) (i : Fin m) →
             Only ρ (atRight p i) → Only (λ j → ρ (atRight p j)) i
  pullback p ρ i marked = record
    { here = Only.here marked
    ; elsewhere = λ j different → Only.elsewhere marked (atRight p j)
        (λ eq → different (injective p j i eq))
    }

locate : ∀ {n} (i j : Fin (suc n)) → Either (i ≡ j) (Σ (Fin n) (λ k → skip i k ≡ j))
locate first first = left refl
locate first (next j) = right (j , refl)
locate {suc n} (next i) first = right (first , refl)
locate {suc n} (next i) (next j) with locate i j
... | left eq = left (cong next eq)
... | right (k , eq) = right (next k , cong next eq)

onto : ∀ {m n} (p : Pairing m n) j → Σ (Fin m) (λ x → atRight p x ≡ j)
onto (pair i p) j with locate i j
... | left eq = first , eq
... | right (k , eq) with onto p k
...   | x , hit = next x , (cong (skip i) hit ∙ eq)

-- Every bijection of the two finite position sets has a choice sequence.
record Bijection (m n : Nat) : Set where
  constructor bijection
  field
    image : Fin m → Fin n
    distinct : ∀ x y → image x ≡ image y → x ≡ y
    covers : ∀ j → Σ (Fin m) (λ x → image x ≡ j)
open Bijection

firstDistinct : ∀ {n} {i : Fin n} → first ≡ next i → Empty
firstDistinct ()

omit : ∀ {m n} (f : Bijection (suc m) (suc n)) x →
       Σ (Fin n) (λ j → skip (image f first) j ≡ image f (next x))
omit f x with locate (image f first) (image f (next x))
... | left eq = absurd (firstDistinct (distinct f first (next x) eq))
... | right hit = hit

remaining : ∀ {m n} → Bijection (suc m) (suc n) → Bijection m n
image (remaining f) x = fst (omit f x)
distinct (remaining f) x y eq = unNext (distinct f (next x) (next y)
  (sym (snd (omit f x)) ∙ (cong (skip (image f first)) eq ∙ snd (omit f y))))
covers (remaining f) j with covers f (skip (image f first) j)
... | first , hit = absurd (skipsChosen (image f first) j hit)
... | next x , hit = x , skipInjective (image f first) (fst (omit f x)) j (snd (omit f x) ∙ hit)

represent : ∀ m n (f : Bijection m n) → Σ (Pairing m n) (λ p → ∀ x → atRight p x ≡ image f x)
represent zero zero f = end , λ ()
represent zero (suc n) f with covers f first
... | () , _
represent (suc m) zero f with image f first
... | ()
represent (suc m) (suc n) f with represent m n (remaining f)
... | p , agrees = pair (image f first) p , λ
  { first → refl
  ; (next x) → cong (skip (image f first)) (agrees x) ∙ snd (omit f x)
  }

alternatives : ∀ {E A B} → Judgment E A → Judgment E B → Judgment E (Either A B)
alternatives (yes a) _ = yes (left a)
alternatives (no _) (yes b) = yes (right b)
alternatives (no missingA) (no missingB) = no (λ { (left a) → missingA a; (right b) → missingB b })
alternatives (no _) (incomplete e) = incomplete e
alternatives (incomplete _) (yes b) = yes (right b)
alternatives (incomplete e) (no _) = incomplete e
alternatives (incomplete e) (incomplete _) = incomplete e

mapDecision : ∀ {E A B} → (A → B) → (B → A) → Judgment E A → Judgment E B
mapDecision f back (yes a) = yes (f a)
mapDecision f back (no missing) = no (λ b → missing (back b))
mapDecision f back (incomplete e) = incomplete e

choose : ∀ {E} n (P : Fin n → Set) → ((i : Fin n) → Judgment E (P i)) → Judgment E (Σ (Fin n) P)
choose zero P test = no (λ { (() , _) })
choose (suc n) P test = mapDecision pack unpack
  (alternatives (test first) (choose n (λ i → P (next i)) (λ i → test (next i))))
  where
    Rest = Σ (Fin n) (λ i → P (next i))
    pack : Either (P first) Rest → Σ (Fin (suc n)) P
    pack (left a) = first , a
    pack (right (i , a)) = next i , a
    unpack : Σ (Fin (suc n)) P → Either (P first) Rest
    unpack (first , a) = left a
    unpack (next i , a) = right (i , a)

-- The callback checks all paired domains and the bodies under this pairing.
-- A negative result of the search refutes every possible checked pairing.
search : ∀ {E} m n (P : Pairing m n → Set) → ((p : Pairing m n) → Judgment E (P p)) →
         Judgment E (Σ (Pairing m n) P)
search zero zero P test = mapDecision (λ a → end , a) (λ { (end , a) → a }) (test end)
search zero (suc n) P test = no (λ { (() , _) })
search (suc m) zero P test = no (λ { (() , _) })
search (suc m) (suc n) P test = mapDecision pack unpack
  (choose (suc n) Rest (λ i → search m n (λ p → P (pair i p)) (λ p → test (pair i p))))
  where
    Rest : Fin (suc n) → Set
    Rest i = Σ (Pairing m n) (λ p → P (pair i p))
    pack : Σ (Fin (suc n)) Rest → Σ (Pairing (suc m) (suc n)) P
    pack (i , p , a) = pair i p , a
    unpack : Σ (Pairing (suc m) (suc n)) P → Σ (Fin (suc n)) Rest
    unpack (pair i p , a) = i , p , a

-- The first candidate can run out of steps even when another one settles the result.
module TwoBinders where
  pattern written = pair first (pair first end)
  pattern exchanged = pair (next first) (pair first end)

  checkedSwap : (p : Pairing 2 2) → Judgment Budget (p ≡ exchanged)
  checkedSwap written = incomplete limit
  checkedSwap exchanged = yes refl

  checkedWitness : outcome (search 2 2 (λ p → p ≡ exchanged) checkedSwap) ≡ accepted
  checkedWitness = refl

  onlyUnfinished : (p : Pairing 2 2) → Judgment Budget (p ≡ written)
  onlyUnfinished written = incomplete limit
  onlyUnfinished exchanged = no (λ ())

  pending : outcome (search 2 2 (λ p → p ≡ written) onlyUnfinished) ≡ unfinished
  pending = refl

  Repeated : Pairing 2 2 → Set
  Repeated p = Both (atRight p first ≡ first) (atRight p (next first) ≡ first)

  noRepeated : (p : Pairing 2 2) → Repeated p → Empty
  noRepeated p (both x y) = firstDistinct (injective p first (next first) (x ∙ sym y))

  bothRefuted : outcome (search {Budget} 2 2 Repeated (λ p → no (noRepeated p))) ≡ rejected
  bothRefuted = refl
