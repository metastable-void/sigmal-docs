{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionTyping where

open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions

open import Agda.Builtin.Bool using (false)
open import RawTyping false public hiding (Covers; Field; head; next; renameField; subField; Row; emptyRow;
                                          column; Entries; complete; value; table′; literal′; get′;
                                          renameRow; renameEntries; subRow; subEntries; fieldFormed;
                                          absentField; uniqueField; uniqueLevel)
open import RawPreservation false public hiding
  (Action; contract; rearrange; Move; swapR; exchangeEntries;
   projectR; receiverR; annotationR; entryR; columnR; tailR; Change; atEntry; pastEntry; getEq;
   entriesEq; retarget; follow; changeRow; MaybeStep; same; changed; atKey;
   preserveRow; preserveEntries; update; liftEntry)

-- Under A : U 0, instantiate a dependent result and retain its outer A.
smallIdentityType : Term
smallIdentityType = Pi (var 0) (var 1)

poly : Term
poly = Lam (U 0) smallIdentityType (Lam (var 0) (var 1) (var 0))

polyChecked : ∀ {Γ} → Γ ⊢ poly ∶ Pi (U 0) smallIdentityType
polyChecked = lambda (universe′ 0) (product (variable′ hereP) (variable′ (skipP hereP)))
  (lambda (variable′ hereP) (variable′ (skipP hereP)) (variable′ hereP))

oneType : Context
oneType = param nil (U 0)

oneType✓ : Valid oneType
oneType✓ = param✓ nil✓ (universe′ 0)

specialized : oneType ⊢ Lam (var 0) (var 1) (var 0) ∶ Pi (var 0) (var 1)
specialized = preserve oneType✓ (apply′ polyChecked (variable′ hereP)) betaR

-- let T : U 0 = (let S : U 0 = A in S) in (λ z : T. z), with result annotation A.
innerAlias : Term
innerAlias = Let (U 0) (var 0) (var 0)

innerChecked : oneType ⊢ innerAlias ∶ U 0
innerChecked = let′ (universe′ 0) (variable′ hereP) (variable′ hereD)

aliasedBody : Term
aliasedBody = Lam (var 0) (var 2) (var 0)

oldResult : Term
oldResult = Pi innerAlias (var 1)

original : oneType ⊢ Let (U 0) innerAlias aliasedBody ∶ oldResult
original = let′ (universe′ 0) innerChecked
  (lambda (variable′ hereD) (variable′ (skipP (skipD hereP)))
    (convert (variable′ hereP) (variable′ (skipP (skipD hereP)))
             (trans (unfold (pastVar newest)) (asEquation letR))))

newInitializer : oneType ⊢ Let (U 0) (var 0) aliasedBody ∶ oldResult
newInitializer = preserve oneType✓ original (letValue letR)

dischargedAlias : oneType ⊢ Lam (var 0) (var 1) (var 0) ∶ oldResult
dischargedAlias = preserve oneType✓ newInitializer letR
