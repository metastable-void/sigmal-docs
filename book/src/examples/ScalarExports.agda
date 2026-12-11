{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarExports where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param)
open import FunctionNormalization using (module WithBudget)
open import RecordFieldComparison using (Field; labelled; Attempt; done; invalid; pending;
                                         andThen; decision; contains)
open import RecordLiteralChecking using (project; Projection)

-- Inputs from checked declarations: I32, W = U32, zero : W, Eq at W, refl at W.
withWord = param (param nil (U 0)) (U 0)
withZero = param withWord (var 0)
withEquality = param withZero (Pi (var 1) (Pi (var 2) (U 0)))
Γ = param withEquality (Pi (var 2) (App (App (var 1) (var 0)) (var 0)))

signedWord = var 4
word = var 3
wordResult = ren suc word
wordFunction = Pi word wordResult
evidenceResult = App (App (var 2) (var 0)) (var 0)

identityType = Pi (U 0) (Pi (var 0) (var 1))
identity = Lam (U 0) (Pi (var 0) (var 1)) (Lam (var 0) (var 1) (var 0))
alwaysZero = Lam word wordResult (var 3)
certify = Lam word evidenceResult (App (var 1) (var 0))
zeroProofType = App (App (var 1) (var 2)) (var 2)
zeroProof = App (var 0) (var 2)

-- One telescope binder is introduced by each preceding field of the schema.
-- Initializers all live in Γ.
schema values : List Field
schema = labelled 0 identityType ∷ labelled 1 (ren suc wordFunction) ∷
         labelled 2 (ren suc (ren suc (Pi word evidenceResult))) ∷
         labelled 3 (ren suc (ren suc (ren suc zeroProofType))) ∷ []
values = labelled 0 identity ∷ labelled 1 alwaysZero ∷ labelled 2 certify ∷ labelled 3 zeroProof ∷ []

-- Field keys and external names have already been resolved in their respective
-- namespaces. Every entry below requests the same one-word ABI signature.
data Entry : Set where
  export : (selector : Nat) → List Term → (externalName : Nat) → Entry

applyStatic : Term → List Term → Term
applyStatic t [] = t
applyStatic t (a ∷ rest) = applyStatic (App t a) rest

plan : Nat → List Nat → List Entry → Attempt (List Field)
plan fuel occupied [] = done []
plan fuel occupied (export selector args name ∷ rest) =
  andThen (project fuel Γ schema values selector) λ p →
  let t = applyStatic (Projection.value p) args in
  andThen (decision (WithBudget.replay fuel Γ wordFunction t)) λ _ →
  reserve t (contains name occupied)
  where
    reserve : Term → Bool → Attempt (List Field)
    reserve t true = invalid
    reserve t false = andThen (plan fuel (name ∷ occupied) rest) λ checked →
                      done (labelled name t ∷ checked)

-- External names 0 and 1 denote id32 and zero32. Name 2 denotes memory.
id32    = export 0 (word ∷ []) 0
zero32  = export 1 [] 1
idTerm  = App identity word

two-exports : plan 4 [] (id32 ∷ zero32 ∷ []) ≡
              done (labelled 0 idTerm ∷ labelled 1 alwaysZero ∷ [])
two-exports = refl

misspelled-key : plan 4 [] (export 4 [] 0 ∷ []) ≡ invalid
misspelled-key = refl

missing-static-argument : plan 4 [] (export 0 [] 0 ∷ []) ≡ invalid
missing-static-argument = refl

proof-result-is-not-a-word : plan 4 [] (export 2 [] 0 ∷ []) ≡ invalid
proof-result-is-not-a-word = refl

proof-is-not-a-function : plan 4 [] (export 3 [] 0 ∷ []) ≡ invalid
proof-is-not-a-function = refl

same-width-different-type : plan 4 [] (export 0 (signedWord ∷ []) 0 ∷ []) ≡ invalid
same-width-different-type = refl

two-names-one-endpoint : plan 4 [] (id32 ∷ export 0 (word ∷ []) 1 ∷ []) ≡
                         done (labelled 0 idTerm ∷ labelled 1 idTerm ∷ [])
two-names-one-endpoint = refl

competing-definitions : plan 4 [] (id32 ∷ export 1 [] 0 ∷ []) ≡ invalid
competing-definitions = refl

repeated-wasm-export : plan 4 [] (id32 ∷ id32 ∷ []) ≡ invalid
repeated-wasm-export = refl

occupied-by-memory : plan 4 (2 ∷ []) (export 1 [] 2 ∷ []) ≡ invalid
occupied-by-memory = refl

ill-typed-static-argument : plan 4 [] (export 0 (var 2 ∷ []) 0 ∷ []) ≡ invalid
ill-typed-static-argument = refl

wordAlias = Let (U 0) word (var 0)
viaAlias = export 0 (wordAlias ∷ []) 0

direct-at-zero : plan 0 [] (id32 ∷ []) ≡ done (labelled 0 idTerm ∷ [])
direct-at-zero = refl

alias-incomplete : plan 0 [] (viaAlias ∷ []) ≡ pending
alias-incomplete = refl

alias-accepted : plan 4 [] (viaAlias ∷ []) ≡ done (labelled 0 (App identity wordAlias) ∷ [])
alias-accepted = refl
