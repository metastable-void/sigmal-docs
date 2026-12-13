{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CandidateUniverses where

open import Agda.Primitive using (lzero; lsuc)
open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; equal)
open import RawExchange true using (Converts; reduces)
open import LevelModel using (_≤_; s≤; ≤-refl; weaken)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import CandidateRows using (Rows; add; empty)
open import IndexedLevelProposal using (level)
open import RecordAccessibility using (passive; sort; noneLeft)
open import RecordCandidates
open import ComputableTypes

-- S n interprets exactly the universe constants with indices below n.
data Zero : Sorts lzero where

data Next {i} (n : Nat) (S : Sorts i) : Sorts (lsuc i) where
  earlier : ∀ {k D} → S k D → Next n S k (up (lsuc i) D)
  newest : Next n S n (types S)

S : ∀ n → Sorts (level n)
S zero = Zero
S (suc n) = Next n (S n)

below : ∀ n {k D} → S n k D → suc k ≤ n
below zero ()
below (suc n) (earlier d) = weaken (below n d)
below (suc n) newest = s≤ (≤-refl n)

agree : ∀ n m → Agree (S n) (S m)
agree zero m ()
agree (suc n) zero _ ()
agree (suc n) (suc m) (earlier d) e = iff
  (λ p → to (agree n (suc m) d e) (lower p))
  (λ p → lift (from (agree n (suc m) d e) p))
agree (suc n) (suc m) newest (earlier e) = iff
  (λ p → lift (to (agree (suc n) m newest e) p))
  (λ p → from (agree (suc n) m newest e) (lower p))
agree (suc n) (suc .n) newest newest = iff (λ p → p) (λ p → p)

coherent : ∀ n m {A B D E} → Meaning (S n) A D → Meaning (S m) B E →
           Converts A B → Equivalent D E
coherent n m a b = Comparison.agree (agree n m) a b

atSuccessor : ∀ n → Meaning (S (suc n)) (U n) (types (S n))
atSuccessor n = form (passive sort noneLeft) (reduces equal) (sortAt newest)

open Interpreted

-- Rebuild a derivation at the next Agda level. The raw type and
-- every universe index in it stay unchanged.
module Raise (n : Nat) where
  i = level (suc n)

  mutual
    meaning : ∀ {A D} → Meaning (S n) A D → Interpreted (S (suc n)) A
    meaning (form sn p v) with view v
    ... | E , w = has E (form sn p w)

    view : ∀ {k A D} → View (S n) k A D → Σ (Candidate i) (View (S (suc n)) k A)
    view (stuck h) = _ , stuck h
    view (sortAt a) = _ , sortAt (earlier a)
    view (piAt a f) with meaning a
    ... | has E e = _ , piAt {F = λ x q → predicate (nextBody x q)} e
      (λ x q → evidence (nextBody x q))
      where
        nextBody = λ x (q : Holds E x) →
          meaning (f x (from (coherent n (suc n) a e (reduces equal)) q))
    view (rowAt d) with rows d
    ... | _ , e = _ , rowAt e

    rows : ∀ {ks xs D} → Rows (Meaning (S n)) ks xs D →
           Σ (Candidate i) (Rows (Meaning (S (suc n))) ks xs)
    rows empty = _ , empty
    rows (add {ks = ks} {xs} absent _ a tail) with meaning a
    ... | has E e = _ , add {B = B} absent (tailTransport {ks = ks} {xs} {D = E} B (agree (suc n) (suc n)) build) e build
      where
        nextTail = λ x (q : Holds E x) →
          rows (tail x (from (coherent n (suc n) a e (reduces equal)) q))
        B = λ x q → fst (nextTail x q)
        build = λ x q → snd (nextTail x q)

  raise : ∀ {A} → Interpreted (S n) A → Interpreted (S (suc n)) A
  raise (has _ a) = meaning a
