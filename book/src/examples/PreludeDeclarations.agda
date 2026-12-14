{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeDeclarations where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context)
open import RecordFieldComparison using (Field; labelled)
open import ClosedSymbols using (Key; local)
open import OptionWire using (first; next)
open import ResolvedKeyConversion using (up; module Read)
open import FirstLabels using (module Initial)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import FamilyComparison using (module Declarations)
open import KeyedElimination using (extend; fromAttempt)
open import IntegerProfile using (spell)
open import NumberDeclarations using (natKey; intKey; signed)
import NumericKeys as N
import RationalFamily as R
open import KeyPayloads using (instanceAt)
open import PreludeReplay using (arrow; reference; replace; module ExportValues)
open ExportValues using (inspectAgainst)
open Declarations (Key Empty) using (module Using)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b)) using (contextAfter)

nat = App (var 3) (up 10 natKey)
natSym = sub N.σ N.adapter

-- The natural eliminator occupies slot 0, followed by S, Zero and their family.
-- Each signed payload is under self and the uniform brand.
integers : Result Context
integers = N.At.context (fst N.prefix) N.targetBrand >>= λ Γ →
  fromAttempt (Initial.label (spell "Nonnegative")) >>= λ p →
  fromAttempt (Initial.label (spell "NegativeStep")) >>= λ q →
  contextAfter 6 Γ (signed (up 2 nat) p q ∷ [])

boolKey = Read.term 4 (local first)
unitKey = Read.term 4 (local (next first))

-- In the integer context Sym is at 12 and the type of sites at 17.
signedType = App (var 2) (up 13 intKey)
flagType = App (var 11) (up 13 boolKey)
yes = App (var 9) (up 13 boolKey)
testType = Pi signedType (Pi (up 4 nat) (up 2 flagType))

integerContext : Σ Context λ Γ → integers ≡ ready Γ
integerContext = _ , refl

-- Introduce a fifth site and the predicate, then Eq, Refl, Rat and Make.
ratKey = App (up 18 (instanceAt 12)) (var 0)
numbers : Result Context
numbers = contextAfter 6 (extend (fst integerContext) (var 17 ∷ ren suc testType ∷ []))
  (R.equality ∷ R.rationals (var 16) (up 4 signedType) (up 7 nat) (up 4 flagType)
    (up 4 yes) (var 2) (var 1) ∷ [])

numberContext : Σ Context λ Γ → numbers ≡ ready Γ
numberContext = _ , refl

-- The remaining inputs are Text, ByteString, CString, TextSym and BytesSym.
inputs : Context → Context
inputs Γ = extend Γ (U 0 ∷ U 0 ∷ U 0 ∷ arrow 2 21 ∷ arrow 2 22 ∷ [])

exports : Term → Term → Term → List Field
exports flag single value =
  labelled 0 (up 14 nat) ∷ labelled 1 (up 11 signedType) ∷ labelled 2 (App (var 6) (up 10 ratKey)) ∷
  labelled 3 (App (var 22) (up 24 flag)) ∷ labelled 4 (App (var 19) (up 24 single)) ∷
  labelled 5 (App (var 18) (up 24 value)) ∷ reference 6 23 ∷ reference 7 4 ∷
  reference 8 3 ∷ reference 9 2 ∷ reference 10 1 ∷ labelled 11 (up 14 natSym) ∷ reference 12 0 ∷ []

official = exports boolKey unitKey unitKey

inspect : List Field → Result (List Bool)
inspect row = fromAttempt (inspectAgainst (inputs (fst numberContext)) official 6 row)

verdicts : Bool → Bool → Bool → List Bool
verdicts b u v = true ∷ true ∷ true ∷ b ∷ u ∷ v ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []

-- Calling the transparent adapter exposes its body under the new binder.
forward = Lam (up 14 nat) (var 24) (App (up 15 natSym) (var 0))

forwarded : inspect (replace 11 forward official) ≡ ready (verdicts true true true)
forwarded = refl

-- The family heads and their constructor declarations stay fixed in every row.
otherFlag : inspect (exports unitKey unitKey unitKey) ≡ ready (verdicts false true true)
otherFlag = refl

staleUnit : inspect (exports unitKey boolKey unitKey) ≡ invalid
staleUnit = refl

exchanged : inspect (exports unitKey boolKey boolKey) ≡ ready (verdicts false false false)
exchanged = refl
