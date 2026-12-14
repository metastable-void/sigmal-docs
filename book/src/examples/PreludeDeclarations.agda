{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeDeclarations where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (fst)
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

-- The six premises, oldest first, are Rat, Text, ByteString, CString, TextSym and BytesSym.
inputs : Context → Context
inputs Γ = extend Γ (U 0 ∷ U 0 ∷ U 0 ∷ U 0 ∷ arrow 2 16 ∷ arrow 2 17 ∷ [])

boolKey = Read.term 4 (local first)
unitKey = Read.term 4 (local (next first))

-- After these six and the three signed declarations, Bool is at 17 and Sym at 18.
exports : Term → Term → Term → List Field
exports flag single value =
  labelled 0 (up 9 nat) ∷ labelled 1 (App (var 8) (up 19 intKey)) ∷ reference 2 5 ∷
  labelled 3 (App (var 17) (up 19 flag)) ∷ labelled 4 (App (var 14) (up 19 single)) ∷
  labelled 5 (App (var 13) (up 19 value)) ∷ reference 6 18 ∷ reference 7 4 ∷
  reference 8 3 ∷ reference 9 2 ∷ reference 10 1 ∷ labelled 11 (up 9 natSym) ∷ reference 12 0 ∷ []

official = exports boolKey unitKey unitKey

inspect : List Field → Result (List Bool)
inspect row = integers >>= λ Γ → fromAttempt (inspectAgainst (inputs Γ) official 6 row)

verdicts : Bool → Bool → Bool → List Bool
verdicts b u v = true ∷ true ∷ true ∷ b ∷ u ∷ v ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []

-- Calling the transparent adapter exposes its body under the new binder.
forward = Lam (up 9 nat) (var 19) (App (up 10 natSym) (var 0))

forwarded : inspect (replace 11 forward official) ≡ ready (verdicts true true true)
forwarded = refl

-- The family heads and their constructor declarations stay fixed in every row.
otherFlag : inspect (exports unitKey unitKey unitKey) ≡ ready (verdicts false true true)
otherFlag = refl

staleUnit : inspect (exports unitKey boolKey unitKey) ≡ invalid
staleUnit = refl

exchanged : inspect (exports unitKey boolKey boolKey) ≡ ready (verdicts false false false)
exchanged = refl
