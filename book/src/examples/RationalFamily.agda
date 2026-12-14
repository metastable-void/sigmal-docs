{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalFamily where

open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; nil; param)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
open import FunctionBinders using (bind; result)
open import RecordFieldComparison using (done)
open import ClosedSymbols using (Key)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import FamilyComparison using (module Declarations)
open import FamilyConstructors using (Result; ready; _>>=_)
open import KeyedElimination using (extend)
open import ResolvedKeyConversion using (up)
open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
open import ScalarConstructor using () renaming (label to makeKey)
open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

reflKey : Σ (Key Empty) λ k → Initial.label (spell "Refl") ≡ done k
reflKey = _ , refl
equality = coreDecl UnitReplay.sameHeader 2
  (keyed (fst reflKey) (result UnitReplay.constructorResult) ∷ [])

-- The witness sees q, p, the uniform brand and the family itself, nearest first.
declaration : Term → Term → Term → Term → Declaration
declaration symbol int nat witness = coreDecl (bind symbol (result (U 0))) 1
  (keyed (fst makeKey) make ∷ [])
  where
    make = bind (up 2 int) (bind (up 3 nat) (bind witness (result (App (var 4) (var 3)))))

testAt : Term → Term
testAt test = App (App (up 4 test) (var 1)) (var 0)

rationals : Term → Term → Term → Term → Term → Term → Term → Declaration
rationals symbol int nat flag yes test eq = declaration symbol int nat
  (atEndpoints (up 4 eq) (up 4 flag) (testAt test) (up 4 yes))

-- Sym, Int, Nat, Bool, True and the predicate, followed by Eq and Refl.
testType = Pi (var 3) (Pi (var 3) (var 3))
inputs = extend nil (U 0 ∷ U 0 ∷ U 0 ∷ U 0 ∷ var 0 ∷ testType ∷ [])
before = contextAfter 2 inputs (equality ∷ [])
official = rationals (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1)

-- Both endpoints now compute the same test. The right endpoint should be True.
testResult = testAt (var 2)
weaker = declaration (var 7) (var 6) (var 5) (atEndpoints (var 5) (var 8) testResult testResult)

differs : (before >>= λ Γ → compare 4 Γ official weaker) ≡ ready false
differs = refl

-- In the client, q, p and the brand are the three nearest variables.
claim = App (var 4) (var 2)
ctor = App (App (App (var 3) (var 2)) (var 1)) (var 0)
test = App (App (var 7) (var 1)) (var 0)
proof = atEndpoints (var 6) (var 9) test (var 8)
trivial = App (App (var 5) (var 9)) test

client : Declaration → Result Context
client d = before >>= λ Γ → contextAfter 4 Γ (d ∷ []) >>= λ Δ →
  ready (extend Δ (var 9 ∷ var 9 ∷ var 9 ∷ []))

fromWitness : (client official >>= λ Γ → ready (outcome (WithBudget.replay 4 (param Γ proof)
  (ren suc claim) (App (ren suc ctor) (var 0))))) ≡ ready accepted
fromWitness = refl

tryRefl : Declaration → Result Outcome
tryRefl d = client d >>= λ Γ → ready (outcome (WithBudget.replay 4 Γ claim (App ctor trivial)))

cannotAssume : tryRefl official ≡ ready rejected
cannotAssume = refl
uncheckedPair : tryRefl weaker ≡ ready accepted
uncheckedPair = refl

-- The ordinary validator supplies a separate arithmetic theorem.
module Arithmetic where
  open import RationalLiteral using (Rational; module Rational; Canonical;
    valid; valid-sound; valid-complete; nonnegative)
  open Rational

  invariant : ∀ r → Canonical (numerator r) (denominator r)
  invariant r = valid-sound _ _ (canonical r)

  twoFour : valid (nonnegative 2) 4 ≡ false
  twoFour = refl

  counterexample : (∀ p q → valid p q ≡ valid p q → Canonical p q) → Empty
  counterexample sound with sym twoFour ∙ valid-complete _ _ (sound (nonnegative 2) 4 refl)
  ... | ()
