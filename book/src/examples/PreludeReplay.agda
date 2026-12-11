{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeReplay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (natEq)
open import RecordFieldComparison using (Field; labelled; Attempt; done; invalid; pending; andThen)
open import RecordLiteralChecking using (project; Projection)
open import NominalWrapperReplay using (acceptsType)

-- Labels 0 through 12 stand for the already resolved ASCII keys in Prelude.
-- Under a function binder its result refers one slot further out.
arrow : Nat → Nat → Term
arrow domain codomain = Pi (var domain) (var (suc codomain))

carrier : Nat → Field
carrier k = labelled k (U 0)

schema : List Field
schema =
  carrier 0 ∷ carrier 1 ∷ carrier 2 ∷ carrier 3 ∷ carrier 4 ∷ -- Nat, Int, Rat, Bool, Unit
  labelled 5 (var 0) ∷                                     -- unit : Unit
  carrier 6 ∷ carrier 7 ∷ carrier 8 ∷ carrier 9 ∷            -- Sym, Text, ByteString, CString
  labelled 10 (arrow 2 3) ∷                                 -- TextSym : Text -> Sym
  labelled 11 (arrow 10 4) ∷                                -- NatSym : Nat -> Sym
  labelled 12 (arrow 3 5) ∷ []                              -- BytesSym : ByteString -> Sym

-- The profile supplies its checked declarations independently of the row.
-- Its eight carrier parameters, oldest first, are Nat, Int, Rat, Unit,
-- Sym, Text, ByteString and CString. Bool is an applied family below.
smallTypes : Nat → Context
smallTypes zero = nil
smallTypes (suc n) = param (smallTypes n) (U 0)

withBytes = param (smallTypes 8) (arrow 1 3)
withNat   = param withBytes (arrow 8 4)
withText  = param withNat (arrow 4 5)
withUnit  = param withText (var 7)

-- D : Sym -> U 0 and two distinct resolved brand keys are the nearest slots.
withFamily = param withUnit (Pi (var 7) (U 0))
withStandardKey = param withFamily (var 8)
Γ = param withStandardKey (var 9)
standardBool = App (var 2) (var 1)
otherBool = App (var 2) (var 0)

reference : Nat → Nat → Field
reference k i = labelled k (var i)

official : List Field
official = reference 0 14 ∷ reference 1 13 ∷ reference 2 12 ∷ labelled 3 standardBool ∷
           reference 4 11 ∷ reference 5 3 ∷ reference 6 10 ∷ reference 7 9 ∷
           reference 8 8 ∷ reference 9 7 ∷ reference 10 4 ∷ reference 11 5 ∷ reference 12 6 ∷ []

replace : Nat → Term → List Field → List Field
replace k v [] = []
replace k v (f@(labelled j _) ∷ fs) with natEq k j
... | yes _ = labelled j v ∷ fs
... | no _ = f ∷ replace k v fs

-- Projecting Bool checks the schema, exact keys and every initializer first.
boolField : List Field → Attempt Term
boolField fs = andThen (project 4 Γ schema fs 3) (λ p → done (Projection.value p))

-- A separate client expects the profile's Bool. Its parameter type stays
-- fixed when the resolver supplies another record.
client : Nat → List Field → Attempt Bool
client fuel fs = andThen (boolField fs) (λ B → acceptsType fuel Γ B standardBool)

alias = replace 3 (Let (U 0) standardBool (var 0)) official
copy = replace 3 otherBool official

standard-checks : client 0 official ≡ done true
standard-checks = refl

alias-needs-reduction : client 0 alias ≡ pending
alias-needs-reduction = refl

alias-checks : client 1 alias ≡ done true
alias-checks = refl

copy-fits-schema : boolField copy ≡ done otherBool
copy-fits-schema = refl

copy-fails-client : client 1 copy ≡ done false
copy-fails-client = refl

-- Putting TextSym in the NatSym slot violates the dependent signature.
wrong-constructor : boolField (replace 11 (var 4) official) ≡ invalid
wrong-constructor = refl

-- Substituting CString for ByteString also fails at the existing BytesSym.
wrong-byte-carrier : boolField (replace 8 (var 7) official) ≡ invalid
wrong-byte-carrier = refl

extra-field : boolField (labelled 13 standardBool ∷ official) ≡ invalid
extra-field = refl

-- A client that constructs and matches its own family's True observes 23
-- with either brand. Only the independently typed client above distinguishes them.
module SameBranches where
  open import DependentReductions using (module StandardFlags)
  open StandardFlags using (Site; FlagAt)

  readFlag : (s : Site) → FlagAt s → Nat
  readFlag s FlagAt.False = 0
  readFlag s FlagAt.True = 23

  both-brands : (s : Site) → readFlag s FlagAt.True ≡ 23
  both-brands s = refl
