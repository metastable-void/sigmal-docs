{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module VectorLookup where

open import DependentReductions using (N; zero; succ; _≡_; refl; Vec; nil; cons; module VectorElimination)
open import OptionWire using (Fin; first; next)
open import Agda.Builtin.Unit using (⊤; tt)

finElim : (P : (n : N) → Fin n → Set) →
          ((k : N) → P (succ k) first) →
          ((k : N) (i : Fin k) → P k i → P (succ k) (next i)) →
          (n : N) (i : Fin n) → P n i
finElim P base step (succ k) first = base k
finElim P base step (succ k) (next i) = step k i (finElim P base step k i)

module BoundedLookup (A : Set) where
  emptyResult : N → Set
  emptyResult zero = A
  emptyResult (succ _) = ⊤

  empty : Fin zero → A
  empty = finElim (λ n _ → emptyResult n) (λ _ → tt) (λ _ _ _ → tt) zero

  stepResult : N → Set
  stepResult zero = ⊤
  stepResult (succ k) = A → (Fin k → A) → A

  choose : (k : N) → Fin (succ k) → A → (Fin k → A) → A
  choose k = finElim (λ n _ → stepResult n)
                     (λ _ head rest → head)
                     (λ _ i _ head rest → rest i) (succ k)

  lookup : (n : N) → Vec A n → Fin n → A
  lookup = VectorElimination.elim A (λ n _ → Fin n → A) empty
                                  (λ k head tail rest i → choose k i head rest)

  firstIsHead : ∀ k x xs → lookup (succ k) (cons k x xs) first ≡ x
  firstIsHead k x xs = refl

  nextUsesTail : ∀ k x xs i → lookup (succ k) (cons k x xs) (next i) ≡ lookup k xs i
  nextUsesTail k x xs i = refl

open import Agda.Builtin.Int using (pos; negsuc)
open import Agda.Builtin.Maybe using (nothing)
open import IntegerConversions using (within)
open import SignedResidues using (lowBits)
open import WellFounded using (s≤; z≤)

table : Vec N 2
table = cons 1 17 (cons 0 42 nil)

evenSlot : BoundedLookup.lookup N 2 table (lowBits 1 (s≤ z≤) (pos 2)) ≡ 17
evenSlot = refl

negativeOddSlot : BoundedLookup.lookup N 2 table (lowBits 1 (s≤ z≤) (negsuc 0)) ≡ 42
negativeOddSlot = refl

pastEnd : within 2 2 ≡ nothing
pastEnd = refl
