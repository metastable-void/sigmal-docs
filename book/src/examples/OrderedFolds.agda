{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module OrderedFolds where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import DependentReductions using (Vec; nil; cons; module VectorElimination)
open import ErrorContinuation using (Result; ok; err)
open import FunctionTerms using (cong)

elements : ∀ {A n} → Vec A n → List A
elements nil = []
elements (cons _ a xs) = a ∷ elements xs

module Fold {A B : Set} (step : B → A → B) where
  listFold : List A → B → B
  listFold [] seed = seed
  listFold (a ∷ xs) seed = listFold xs (step seed a)

  vecFold : (n : Nat) → Vec A n → B → B
  vecFold = VectorElimination.elim A (λ _ _ → B → B)
              (λ seed → seed) (λ _ a _ rest seed → rest (step seed a))

  vector-agrees : ∀ {n} (xs : Vec A n) seed →
                  vecFold n xs seed ≡ listFold (elements xs) seed
  vector-agrees nil seed = refl
  vector-agrees (cons _ a xs) seed = vector-agrees xs (step seed a)

  module Slice {State Error : Set}
               (read : Nat → State → Σ State (λ _ → Result A Error)) where
    data Run : Set where
      returned : State → B → Run
      failed : State → Error → Run
      request : Nat → Run → Run

    run : Nat → Nat → State → B → Run
    run zero i s seed = returned s seed
    run (suc n) i s seed with read i s
    ... | s′ , err e = request i (failed s′ e)
    ... | s′ , ok a = request i (run n (suc i) s′ (step seed a))

    -- Each observation is evidence about an actual call to the supplied reader.
    data Supplies : ∀ {n} → Nat → State → Vec A n → Nat → State → Set where
      empty : ∀ {i s} → Supplies i s nil i s
      next : ∀ {n i s s′ a j t} {xs : Vec A n} →
             read i s ≡ (s′ , ok a) → Supplies (suc i) s′ xs j t →
             Supplies i s (cons n a xs) j t

    requests : Nat → Nat → Run → Run
    requests i zero rest = rest
    requests i (suc n) rest = request i (requests (suc i) n rest)

    success : ∀ {n i s j t} {xs : Vec A n} → Supplies i s xs j t → ∀ seed →
              run n i s seed ≡ requests i n (returned t (listFold (elements xs) seed))
    success empty seed = refl
    success (next {i = i} {a = a} seen tail) seed rewrite seen =
      cong (request i) (success tail (step seed a))

    -- A failed read may change the reader's state. It is the last request,
    -- whatever the number of remaining elements in the declared slice.
    failure : ∀ {n i s j t u e} {xs : Vec A n} → Supplies i s xs j t →
              read j t ≡ (u , err e) → ∀ remaining seed →
              run (n + suc remaining) i s seed ≡ requests i n (request j (failed u e))
    failure empty miss remaining seed rewrite miss = refl
    failure (next {i = i} {a = a} seen tail) miss remaining seed rewrite seen =
      cong (request i) (failure tail miss remaining (step seed a))

-- A stateful reader counts attempts and returns an error at any other index.
sample : Nat → Nat → Σ Nat (λ _ → Result Nat Nat)
sample 4 s = suc s , ok 17
sample 5 s = suc s , ok 42
sample i s = suc s , err i

module Check = Fold (λ acc byte → acc * 256 + byte)
module Reader = Check.Slice sample
open Reader

contents : Vec Nat 2
contents = cons 1 17 (cons 0 42 nil)

supplied : Supplies 4 0 contents 6 2
supplied = next refl (next refl empty)

two-elements : run 2 4 0 0 ≡ request 4 (request 5 (returned 2 4394))
two-elements = success supplied 0

stops-at-index-six : run 8 4 0 0 ≡ request 4 (request 5 (request 6 (failed 3 6)))
stops-at-index-six = failure supplied refl 5 0

empty-at-unreadable-index : run 0 9 0 23 ≡ returned 0 23
empty-at-unreadable-index = refl

-- Materialize the observations of one traversal, preserving the read trace
-- and the state left by the last successful or failed read.
module Snapshot {A State Error : Set}
                (read : Nat → State → Σ State (λ _ → Result A Error)) where
  record Observed (n : Nat) : Set where
    pattern
    constructor observed
    field
      indices : List Nat
      final : State
      value : Result (Vec A n) Error

  collect : (n i : Nat) → State → Observed n
  collect zero i s = observed [] s (ok nil)
  collect (suc n) i s with read i s
  ... | t , err e = observed (i ∷ []) t (err e)
  ... | t , ok a with collect n (suc i) t
  ...   | observed visits u (err e) = observed (i ∷ visits) u (err e)
  ...   | observed visits u (ok tail) = observed (i ∷ visits) u (ok (cons n a tail))

  module Compare {B : Set} (step : B → A → B) where
    module Pure = Fold step
    module Live = Pure.Slice read

    record-requests : List Nat → Live.Run → Live.Run
    record-requests [] rest = rest
    record-requests (i ∷ indices) rest = Live.request i (record-requests indices rest)

    fold-observed : ∀ {n} → Observed n → B → Live.Run
    fold-observed (observed visits s (err e)) _ = record-requests visits (Live.failed s e)
    fold-observed (observed visits s (ok xs)) seed =
      record-requests visits (Live.returned s (Pure.vecFold _ xs seed))

    agrees : ∀ n i s seed → fold-observed (collect n i s) seed ≡ Live.run n i s seed
    agrees zero i s seed = refl
    agrees (suc n) i s seed with read i s
    ... | t , err e = refl
    ... | t , ok a with collect n (suc i) t | agrees n (suc i) t (step seed a)
    ...   | observed visits u (err e) | rest = cong (Live.request i) rest
    ...   | observed visits u (ok tail) | rest = cong (Live.request i) rest

module Snapshots where
  module Bytes = Snapshot sample

  captures-both : Bytes.collect 2 4 0 ≡ Bytes.observed (4 ∷ 5 ∷ []) 2 (ok contents)
  captures-both = refl

  preserves-error : Bytes.collect 8 4 0 ≡ Bytes.observed (4 ∷ 5 ∷ 6 ∷ []) 3 (err 6)
  preserves-error = refl

  -- This device returns its next value and advances on every read.
  counter : Nat → Nat → Σ Nat (λ _ → Result Nat Nat)
  counter _ s = suc s , ok s

  module Counter = Snapshot counter
  module Compare = Counter.Compare (λ acc byte → acc * 256 + byte)

  first = cons 1 0 (cons 0 1 nil)
  second = cons 1 2 (cons 0 3 nil)

  first-read : Counter.collect 2 4 0 ≡ Counter.observed (4 ∷ 5 ∷ []) 2 (ok first)
  first-read = refl

  next-read : Counter.collect 2 4 2 ≡ Counter.observed (4 ∷ 5 ∷ []) 4 (ok second)
  next-read = refl

  pure-first : Compare.Pure.vecFold 2 first 0 ≡ 1
  pure-first = refl

  pure-next : Compare.Pure.vecFold 2 second 0 ≡ 515
  pure-next = refl
