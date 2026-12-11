{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NominalWrapperReplay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (Nat; List; []; _∷_; Term; Pi; App; Let; var; ren; suc; _≡_; refl)
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param)
open import FunctionNormalization using (module WithBudget; outcome; accepted; rejected; unfinished; natEq)
open import RecordFieldComparison using (Attempt; done; invalid; stopped; pending)
open import ClosedSymbols using (Input; text; bytes; local; module Compare)
open import RecordKeyReplay using (Entry; fieldAt; records; module Cases)

-- The outer parameter stands for the checked Sym type. In the constructor
-- result the de Bruijn indices refer to [payload value, R, brand, self, Sym].
outerContext = param nil (U 0)

kind : Nat → Term
kind level = Pi (var 0) (Pi (U level) (U level))

signature : Nat → Term → Term
signature level stored = Pi (var 1) (Pi (U level)
  (Pi stored (App (App (var 3) (var 2)) (var 1))))

wrapKey : Input Nat
wrapKey = text (87 ∷ 114 ∷ 97 ∷ 112 ∷ [])

-- Formation and conversion of the two types are delegated to the finite kernel.
acceptsType : Nat → Context → Term → Term → Attempt Bool
acceptsType fuel Γ actual expected
  with outcome (WithBudget.replay fuel (param Γ actual) (ren suc expected) (var 0))
... | accepted = done true
... | rejected = done false
... | unfinished = pending

_and_ : Attempt Bool → Attempt Bool → Attempt Bool
done true and rhs = rhs
done false and _ = done false
invalid and _ = invalid
stopped e and _ = stopped e
infixr 3 _and_

-- Recognize the schema of an already checked family at a finite level.
-- The kind includes its parameters and indices; the split is recorded separately.
recognize : Nat → Nat → Nat → Term → List (Entry (Input Nat)) → Attempt Bool
recognize fuel level 2 actual (fieldAt k ctor ∷ []) =
  Compare.compareInputs natEq done done k wrapKey and
  acceptsType fuel outerContext actual (kind level) and
  acceptsType fuel (param outerContext actual) ctor (signature level (var 0))
recognize _ _ _ _ _ = done false

single : Input Nat → Term → List (Entry (Input Nat))
single k t = fieldAt k t ∷ []

standard : Nat → List (Entry (Input Nat))
standard l = single wrapKey (signature l (var 0))

at-zero : recognize 0 0 2 (kind 0) (standard 0) ≡ done true
at-zero = refl

at-one : recognize 0 1 2 (kind 1) (standard 1) ≡ done true
at-one = refl

wrong-level : recognize 0 0 2 (kind 1) (standard 1) ≡ done false
wrong-level = refl

-- Bind W at level one and a key. The nearest slots are key, W, Sym.
withWrapper = param (param outerContext (kind 1)) (var 1)
atPayload : Term → Term
atPayload R = App (App (var 1) (var 0)) R

type-as-payload : outcome (WithBudget.replay 0 withWrapper (U 1) (atPayload (U 0))) ≡ accepted
type-as-payload = refl

small-at-level-one : outcome (WithBudget.replay 0 withWrapper (U 1) (atPayload (var 2))) ≡ rejected
small-at-level-one = refl

one-index : recognize 0 0 1 (kind 0) (standard 0) ≡ done false
one-index = refl

same-bytes : recognize 0 0 2 (kind 0)
  (single (bytes (87 ∷ 114 ∷ 97 ∷ 112 ∷ [])) (signature 0 (var 0))) ≡ done false
same-bytes = refl

lowercase : recognize 0 0 2 (kind 0)
  (single (text (119 ∷ 114 ∷ 97 ∷ 112 ∷ [])) (signature 0 (var 0))) ≡ done false
lowercase = refl

second-constructor : recognize 0 0 2 (kind 0)
  (fieldAt (text []) (signature 0 (var 0)) ∷ standard 0) ≡ done false
second-constructor = refl

-- This well-formed constructor stores a function R -> R in place of an R.
changed-field : recognize 0 0 2 (kind 0)
  (single wrapKey (signature 0 (Pi (var 0) (var 1)))) ≡ done false
changed-field = refl

-- The two stored types agree if specialized at R = Sym, but the families differ.
fixed-field : recognize 0 0 2 (kind 0)
  (single wrapKey (signature 0 (var 3))) ≡ done false
fixed-field = refl

alias = Let (U 1) (U 0) (ren suc (signature 0 (var 0)))
needs-reduction : recognize 0 0 2 (kind 0) (single wrapKey alias) ≡ pending
needs-reduction = refl

through-alias : recognize 1 0 2 (kind 0) (single wrapKey alias) ≡ done true
through-alias = refl

-- The source uses the standard family. The imported record payload has
-- two type-valued fields, so its wrapper is at level one.
applied : List (Entry (Input Nat)) → Input Nat → List (Entry (Input Nat)) → Attempt Bool
applied ctors brand fields =
  recognize 0 1 2 (kind 1) ctors and
  Compare.compareInputs natEq Cases.left Cases.right (local 0) brand and
  records natEq 0 nil Cases.left Cases.right Cases.original fields

across-units : applied (standard 1) (local 1) Cases.exchanged ≡ done true
across-units = refl

changed-brand : applied (standard 1) (local 0) Cases.exchanged ≡ done false
changed-brand = refl

changed-payload : applied (standard 1) (local 1) Cases.wrong ≡ done false
changed-payload = refl
