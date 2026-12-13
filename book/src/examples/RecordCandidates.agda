{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordCandidates where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RecordAccessibility using (SN; beforeSub; passive; function; _and_; noneLeft)
open import WellFounded using (intro)
open import HeadExpansion using (Head; call; bind; operator; receiver; Rigid; fresh; apply; projectFrom;
  expand; rigid)

record Candidate (ℓ : Level) : Set (lsuc ℓ) where
  constructor candidate
  field
    Holds : Term → Set ℓ
    terminates : ∀ {t} → Holds t → SN t
    neutral : ∀ {t} → Rigid t → SN t → Holds t
    back : ∀ {t u} → Head t u → SN t → Holds u → Holds t

open Candidate public

base : Candidate lzero
base = candidate SN (λ p → p) (λ _ p → p) (λ _ p _ → p)

-- A predicate can be used at a larger Agda level without changing
-- which raw terms it accepts.
record Lift {i} (j : Level) (P : Set i) : Set (i ⊔ j) where
  constructor lift
  field lower : P

open Lift public

up : ∀ {i} (j : Level) → Candidate i → Candidate (i ⊔ j)
Holds (up j D) t = Lift j (Holds D t)
terminates (up j D) p = terminates D (lower p)
neutral (up j D) h n = lift (neutral D h n)
back (up j D) h n q = lift (back D h n (lower q))

variableAt : ∀ {ℓ} (D : Candidate ℓ) i → Holds D (var i)
variableAt D i = neutral D fresh (intro _ (λ _ ()))

-- The body may use the equation for the definition. Termination
-- of its instance suffices to recover termination before substitution.
local : ∀ {ℓ} (P : Candidate ℓ) {A v t} → SN A → SN v → Holds P (t [ v ]) → Holds P (Let A v t)
local P {v = v} {t} a x h = back P bind (expand bind
  (a and x and beforeSub (single v) {t} result and noneLeft) result) h
  where
    result = terminates P h

module Dependent {i j} (D : Candidate i) (B : ∀ x → Holds D x → Candidate j) where
  record Function (f : Term) : Set (i ⊔ j) where
    constructor maps
    field
      normal : SN f
      at : ∀ {x} (p : Holds D x) → Holds (B x p) (App f x)

  open Function

  arrows : Candidate (i ⊔ j)
  Holds arrows = Function
  terminates arrows = normal
  neutral arrows h n = maps n λ {x} p →
    neutral (B x p) (apply h) (rigid (apply h) (n and terminates D p and noneLeft))
  back arrows h n g = maps n λ {x} p →
    back (B x p) (operator h)
      (expand (operator h) (n and terminates D p and noneLeft) (terminates (B x p) (at g p))) (at g p)

  introduce : ∀ {A T t} → SN A → SN T →
              (∀ {x} (p : Holds D x) → Holds (B x p) (t [ x ])) → Function (Lam A T t)
  introduce {t = t} a b acts = maps fn λ {x} p →
    back (B x p) call (expand call (fn and terminates D p and noneLeft)
      (terminates (B x p) (acts p))) (acts p)
    where
      arg = variableAt D 0
      body = beforeSub (single (var 0)) {t} (terminates (B (var 0) arg) (acts arg))
      fn = passive function (a and b and body and noneLeft)

  -- The tail may depend on the first value. A step in that value
  -- can change both its syntax and the evidence supplied to B.
  Transport : Set (i ⊔ j)
  Transport = ∀ {x y r} (p : Holds D x) (q : Holds D y) → Head x y →
              Holds (B y q) r → Holds (B x p) r

  module Field (k : Nat) (move : Transport) where
    record Row (r : Term) : Set (i ⊔ j) where
      constructor row
      pattern
      field
        first : Holds D (Get on k r)
        rest : Holds (B (Get on k r) first) r

    open Row

    rows : Candidate (i ⊔ j)
    Holds rows = Row
    terminates rows (row p q) = terminates (B _ p) q
    neutral rows h n = row p (neutral (B _ p) h n)
      where p = neutral D (projectFrom h) (rigid (projectFrom h) (n and noneLeft))
    back rows h n (row q w) = row p (move p q (receiver h) (back (B _ q) h n w))
      where p = back D (receiver h) (expand (receiver h) (n and noneLeft) (terminates D q)) q
