{-# OPTIONS --safe --without-K --no-cumulativity #-}

module ErrorContinuation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import OptionWire using (Byte)

data Result (A E : Set) : Set where
  ok : A → Result A E
  err : E → Result A E

module Pipeline (ReadError AppError : Set) (fromRead : ReadError → AppError) where
  Input = Result Byte ReadError
  Output = Result ⊤ AppError

  data Event : Set where
    read : Event
    store : Byte → Event
    audit : Output → Event

  Run : Set → Set
  Run A = Σ (List Event) (λ _ → A)

  _++_ : List Event → List Event → List Event
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  bind : ∀ {A B} → Run A → (A → Run B) → Run B
  bind (xs , a) next with next a
  ... | ys , b = (xs ++ ys) , b

  run : Input → (Byte → Output) → Run Output
  run input storeResult = bind (bind ((read ∷ []) , input) continue) finish
    where
      continue : Input → Run Output
      continue (ok b) = (store b ∷ []) , storeResult b
      continue (err e) = [] , err (fromRead e)
      finish : Output → Run Output
      finish out = (audit out ∷ []) , out

  readFailed : ∀ e storeResult → run (err e) storeResult ≡
               ((read ∷ audit (err (fromRead e)) ∷ []) , err (fromRead e))
  readFailed e storeResult = refl

  readSucceeded : ∀ b storeResult → run (ok b) storeResult ≡
                  ((read ∷ store b ∷ audit (storeResult b) ∷ []) , storeResult b)
  readSucceeded b storeResult = refl
