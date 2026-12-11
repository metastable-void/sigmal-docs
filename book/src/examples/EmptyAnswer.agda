{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EmptyAnswer where

open import Agda.Builtin.Equality using (_≡_; refl)
open import ErrorContinuation using (Result; ok; err)
open import NaturalCoverage using (Empty; Unit; unit)

-- The Step arguments are the three fields of the Sigmal request frame.
data Free (Op : Set → Set) (A : Set) : Set₁ where
  pure : A → Free Op A
  step : (X : Set) → Op X → (X → Free Op A) → Free Op A

module Requests (Op : Set → Set) where
  ask : (X : Set) → Op X → Free Op X
  ask X op = step X op pure

  stopAt : Op Empty → (A : Set) → Free Op A
  stopAt stop A = step Empty stop (λ ())

  Answers Extract : Set₁
  Answers = (X : Set) → Op X → X
  Extract = (A : Set) → Free Op A → A

  fromExtract : Extract → Answers
  fromExtract run X op = run X (ask X op)

  fromAnswers : Answers → Extract
  fromAnswers answer A (pure a) = a
  fromAnswers answer A (step X op k) = fromAnswers answer A (k (answer X op))

  one-request : (answer : Answers) (X : Set) (op : Op X) →
                fromExtract (fromAnswers answer) X op ≡ answer X op
  one-request answer X op = refl

  impossible-extract : Op Empty → Extract → Empty
  impossible-extract stop run = run Empty (stopAt stop Empty)

  bind : {A B : Set} → Free Op A → (A → Free Op B) → Free Op B
  bind (pure a) next = next a
  bind (step X op k) next = step X op (λ x → bind (k x) next)

-- This model has two terminal outcomes and no pending requests.
module Terminal (Reason : Set) where
  data Outcome (A : Set) : Set where
    returned : A → Outcome A
    halted : Reason → Outcome A

  open Requests Outcome using (ask; stopAt; bind)

  run : {A : Set} → Free Outcome A → Outcome A
  run (pure a) = returned a
  run (step _ (returned x) k) = run (k x)
  run (step _ (halted why) k) = halted why

  after-abort : {A B : Set} (why : Reason) (next : A → Free Outcome B) →
                run (bind (stopAt (halted why) A) next) ≡ halted why
  after-abort why next = refl

  after-error : {A E B : Set} (e : E) (next : Result A E → Free Outcome B) →
                run (bind (ask (Result A E) (returned (err e))) next) ≡ run (next (err e))
  after-error e next = refl

  first-abort : (first later : Reason) →
                run (step Unit (halted first) (λ _ → stopAt (halted later) Unit)) ≡ halted first
  first-abort first later = refl

module NoReason where
  module T = Terminal Empty

  answer : Requests.Answers T.Outcome
  answer X (T.returned x) = x
  answer X (T.halted ())

  extract : Requests.Extract T.Outcome
  extract = Requests.fromAnswers T.Outcome answer

-- Extractors need not handle later requests as they would the first one.
module TwoChoices where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Sigma using (Σ; _,_)

  Pair : Set → Set
  Pair X = Σ X (λ _ → X)
  open Requests Pair

  right : Answers
  right X (l , r) = r

  firstThenRight : Extract
  firstThenRight A (pure a) = a
  firstThenRight A (step _ (l , r) k) = fromAnswers right A (k l)

  two : Free Pair Bool
  two = step Unit (unit , unit) (λ _ → ask Bool (false , true))

  second-is-right : firstThenRight Bool two ≡ true
  second-is-right = refl

  each-is-first : fromAnswers (fromExtract firstThenRight) Bool two ≡ false
  each-is-first = refl
