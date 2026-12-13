{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyBranches where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionTyping using (Context; param)
open import FunctionBinders using (Header; signature)
open import RecordFieldComparison using (done; pending; invalid; andThen)
open import ConstructorBranches using (rigid; module Branch)
open import LocalUnfolding using (plusZero; plusSuccessor)
import FamilyConstructors as C
open C using (Prefix; suffix; retain; scope; indices; Result; ready; unfinished; unavailable; _>>=_)

-- Opening the prefix inserts only fresh parameters, even under outer definitions.
through : ∀ {p} (q : Prefix p) Γ k → rigid (p + k) (scope q Γ) ≡ rigid k Γ
through (suffix _) Γ k = refl
through {suc p} (retain A q) Γ k with through q (param Γ A) (suc k)
... | e rewrite plusSuccessor p k = e

fresh : ∀ {p} (q : Prefix p) Γ F → rigid (suc p) (scope q (param Γ F)) ≡ true
fresh {p} q Γ F with through q (param Γ F) 1
... | e rewrite plusSuccessor p 0 | plusZero p = e

-- One method per constructor, in the order supplied by the key checker.
module All (Γ : Context) (family : Header) {p} (q : Prefix p) (j : Nat) where
  base = scope q (param Γ (signature family))
  module B c = Branch base p (indices q) c j

  data Methods : List Header → Set where
    empty : Methods []
    add : ∀ {c cs} → B.Method c → Methods cs → Methods (c ∷ cs)

  types : ∀ {cs} → Methods cs → List Term
  types empty = []
  types (add {c} m ms) = B.Method.type c m ∷ types ms

  check : ∀ k cs → Result (Methods cs)
  check k [] = ready empty
  check k (c ∷ cs) with andThen (B.prepare c k (fresh q Γ (signature family))) (B.assemble c k)
  ... | invalid = C.invalid
  ... | pending = unfinished
  ... | done m = check k cs >>= λ ms → ready (add m ms)

module Replay (fuel : Nat) (Γ : Context) (family : Header) (p : Nat) (ctors : List Header) (j : Nat) where
  record Checked : Set where
    constructor checked
    field
      layout : Prefix p
      accepted : C.openCore fuel Γ family p ctors ≡ ready layout
      methods : All.Methods Γ family layout j ctors

    exported : C.replayCore fuel Γ family p ctors ≡ ready (C.callables layout ctors)
    exported rewrite accepted = refl

  check : Result Checked
  check with C.openCore fuel Γ family p ctors in eq
  ... | C.invalid = C.invalid
  ... | unavailable = unavailable
  ... | unfinished = unfinished
  ... | ready q = All.check Γ family q j fuel ctors >>= λ ms → ready (checked q eq ms)

  types : Result (List Term)
  types = check >>= λ a →
    ready (All.types Γ family (Checked.layout a) j (Checked.methods a))
