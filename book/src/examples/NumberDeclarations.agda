{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NumberDeclarations where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (Nat; List; _≡_; refl; Term; var; App; []; _∷_)
open import FunctionTyping using (Context) renaming (local to define)
open import FunctionConversion using (U; Empty)
open import FunctionBinders using (Header; bind; result)
open import ClosedSymbols using (Key; local)
open import RecordFieldComparison using (Attempt; andThen; done)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import FamilyConstructors using (Result; ready; _>>=_)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
open import FamilyComparison using (module Declarations)
open import NullaryProfile using (family; nullary; module WithKeys)
open import ResolvedKeyConversion using (up; module Read)
open import OptionWire using (first; next)
open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

-- The first two site variables are available to Bool and Unit.
natKey = Read.term 4 (local (next (next first)))
intKey = Read.term 4 (local (next (next (next first))))

constructors : Key Empty → Key Empty → List (Named Header)
constructors z s = keyed z nullary ∷ keyed s step ∷ []
  where
    step = bind (App (var 1) (var 0)) (result (App (var 2) (var 1)))

-- After Bool and Unit the symbol type is at 5. Adding the three natural
-- declarations puts the natural family at 2, Zero at 1 and S at 0.
numbers : Attempt (Result Context)
numbers = andThen (WithKeys.declarations 4) λ ds →
  andThen (Initial.label (spell "Zero")) λ z →
  andThen (Initial.label (spell "S")) λ s →
  done (ds >>= λ Γ → contextAfter 1 Γ (coreDecl (family 5) 1
    (constructors z s) ∷ []) >>= λ Δ →
      ready (define Δ (U 0) (App (var 2) (up 9 natKey))))

-- The field sees the signed brand at 0, the Nat alias at 2 and the natural family at 5.
signed : Term → Key Empty → Key Empty → Declaration
signed fieldType a b = coreDecl (family 9) 1 (keyed a branch ∷ keyed b branch ∷ [])
  where
    branch = bind fieldType (result (App (var 2) (var 1)))

fixed = var 2
byBrand = App (var 5) (var 0)

-- Two signed constructors, Int's family, Nat, S, Zero, Nat's family.
n = up 13 natKey
i = up 13 intKey

one : Term → Term
one b = App (App (var 4) b) (App (var 5) b)

value : Nat → Term → Term → Term
value k b m = App (App (var k) b) (one m)

ty : Term → Term
ty b = App (var 2) b

-- Both tables come from the same outer declarations. The producer
-- puts NegativeStep first, so the requested value has slot 1 there.
request : Nat → Key Empty → Key Empty → Context → Result Bool
request k p q Γ = compareExports 2 Γ
  (signed fixed p q) (value 0 i n) (ty i) (signed fixed q p) (value k i n) (ty i)

check : Term → Term → Key Empty → Key Empty → Context → Result Outcome
check fieldType v p q Γ = contextAfter 1 Γ (signed fieldType q p ∷ []) >>= λ Δ →
  ready (outcome (WithBudget.replay 2 Δ (ty i) v))

run : ∀ {A : Set} → (Key Empty → Key Empty → Context → Result A) → Attempt (Result A)
run test = andThen numbers λ ds →
  andThen (Initial.label (spell "Nonnegative")) λ p →
  andThen (Initial.label (spell "NegativeStep")) λ q →
  done (ds >>= test p q)

minusTwo : run (request 1) ≡ done (ready true)
minusTwo = refl

plusOne : run (request 0) ≡ done (ready false)
plusOne = refl

otherSigned : run (check fixed (value 1 n n)) ≡ done (ready rejected)
otherSigned = refl

otherNatural : run (check fixed (value 1 i i)) ≡ done (ready rejected)
otherNatural = refl

-- Changing both payload types makes this value check locally.
-- Comparing the declarations still catches the change.
changed : run (check byBrand (value 1 i i)) ≡ done (ready accepted)
changed = refl

mismatch : run (λ p q Γ → compare 2 Γ (signed fixed p q) (signed byBrand q p)) ≡ done (ready false)
mismatch = refl
