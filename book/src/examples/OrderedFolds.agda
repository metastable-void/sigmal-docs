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
