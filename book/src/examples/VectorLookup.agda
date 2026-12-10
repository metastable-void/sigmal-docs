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

module CheckedPositions where
  open import Agda.Builtin.Equality renaming (_≡_ to _≡′_; refl to refl′)
  open import Agda.Builtin.Maybe using (just)
  open import Agda.Builtin.Nat using (_+_)
  open import ErrorContinuation using (Result; ok; err)
  open import IntegerConversions using (magnitude; recognize; pastBound)
  open import SignedResidues using (last; lastValue; boundedIndex; indexValue)
  open import WellFounded using (_≤_; _<_)

  data BoundsError : Set where
    outOfBounds : BoundsError

  -- Passing the identity function to this operation checks a number into Fin n.
  checked : ∀ {B : Set} (n requested : N) → (Fin n → B) → Result B BoundsError
  checked n requested use with within n requested
  ... | nothing = err outOfBounds
  ... | just i = ok (use i)

  atPosition : ∀ {B : Set} {n requested} (use : Fin n → B) (i : Fin n) →
               magnitude i ≡′ requested → checked n requested use ≡′ ok (use i)
  atPosition use i refl′ rewrite recognize i = refl′

  inBounds : ∀ {B : Set} {n requested} (use : Fin (succ n) → B) (p : requested ≤ n) →
             checked (succ n) requested use ≡′ ok (use (boundedIndex p))
  inBounds use p = atPosition use (boundedIndex p) (indexValue p)

  outOfRange : ∀ {B : Set} n extra (use : Fin n → B) →
               checked n (n + extra) use ≡′ err outOfBounds
  outOfRange n extra use rewrite pastBound n extra = refl′

  -- No element, including the last one, has the numeric value of the length.
  beforeEnd : ∀ {n} (i : Fin n) → magnitude i < n
  beforeEnd first = s≤ z≤
  beforeEnd (next i) = s≤ (beforeEnd i)

  finalCut : ∀ {B : Set} n (use : Fin (succ n) → B) →
             checked (succ n) n use ≡′ ok (use (last n))
  finalCut n use = atPosition use (last n) (lastValue n)

  readTable : N → Result N BoundsError
  readTable requested = checked 2 requested (BoundedLookup.lookup N 2 table)

  lastElement : readTable 1 ≡′ ok 42
  lastElement = refl′

  endIsNotAnElement : readTable 2 ≡′ err outOfBounds
  endIsNotAnElement = refl′
