{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordPremise where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (Both; both)
open import FunctionTyping using (Context; Formed; _⊢_∶_)
open import RecordFieldComparison using (labelled; bind; end)
open import RecordLiteralChecking using (Layout; empty; entry; first; Checked; checked; finished;
                                         Member; selected; preserves; head)

-- A caller substitutes its own arguments for the producer's parameters.
module Single {Γ Δ : Context} (σ : Sub) (k : Nat) {A : Term} (a : Formed Γ A) where
  fields = bind k a end

  fromFacts : ∀ {xs} {layout : Layout fields xs} → Checked Δ σ fields layout →
              Σ Term (λ v → Both (Member k v xs) (Δ ⊢ v ∶ sub σ A))
  fromFacts {layout = entry {v = v} path empty} evidence =
    v , both (selected path) (preserves evidence head)

  supply : ∀ {v} → Δ ⊢ v ∶ sub σ A →
           Checked Δ σ fields (entry {v = v} first empty)
  supply value = checked value finished

  returned : ∀ {v} (value : Δ ⊢ v ∶ sub σ A) → fst (fromFacts (supply value)) ≡ v
  returned value = refl

module Example where
  open import FunctionConversion using (U)
  open import FunctionTyping using (nil; param)
  open import FunctionBinders using (result) renaming (bind to arg)
  open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
  open UnitReplay using (coreDecl; keyed; sameHeader; constructorResult; contextAfter)
  import FamilyConstructors as Families
  open import RecordFieldComparison using (Attempt; Field; done; invalid)
  open import RecordLiteralChecking using (project; module Cases)

  -- Assume Sym and its resolved natural-number brand, then check both families.
  profile = param (param nil (U 0)) (var 0)
  numbers = coreDecl (arg (var 1) (result (U 0))) 1
    (keyed "Zero" (result (App (var 1) (var 0))) ∷
     keyed "S" (arg (App (var 1) (var 0)) (result (App (var 2) (var 1)))) ∷ [])
  equality = coreDecl sameHeader 2 (keyed "Refl" (result constructorResult) ∷ [])

  -- Nearest first: Refl, Eq, S, Zero, D, brand, Sym.
  N = App (var 4) (var 5)
  z = App (var 3) (var 5)
  one = App (App (var 2) (var 5)) z
  claim = atEndpoints (var 1) N z
  witness = App (App (var 0) N) z

  dependencies = contextAfter 0 profile (numbers ∷ equality ∷ [])

  -- The resolved text key zero occupies field slot 0.
  check : Term → List Field → Families.Result (Attempt (Σ Term (λ _ → Term)))
  check n xs = dependencies Families.>>= λ Γ →
    Families.ready (Cases.observe (project 0 Γ (labelled 0 (claim n) ∷ []) xs 0))

  supplied = labelled 0 witness ∷ []
  atZero : check z supplied ≡ Families.ready (done (claim z , witness))
  atZero = refl

  atOne : check one supplied ≡ Families.ready invalid
  atOne = refl

  extra : check z (labelled 1 witness ∷ supplied) ≡ Families.ready invalid
  extra = refl

  wrong-key : check z (labelled 1 witness ∷ []) ≡ Families.ready invalid
  wrong-key = refl

  -- A bare reference has no derivation, even when its claimed type is known.
  unbound : check one (labelled 0 (node (constant 0) end) ∷ []) ≡ Families.ready invalid
  unbound = refl

  ignored : check z (labelled 0 (Let (claim one) witness (ren suc witness)) ∷ []) ≡
            Families.ready invalid
  ignored = refl

  -- Under n and p : Eq Nat 0 n the caller can pass p on through the record.
  atVariable = atEndpoints (var 2) (ren suc N) (ren suc z) (var 0)
  forwarded = dependencies Families.>>= λ Γ →
    Families.ready (Cases.observe (project 0 (param (param Γ N) atVariable)
      (labelled 0 (ren suc atVariable) ∷ []) (labelled 0 (var 0) ∷ []) 0))

  keeps-witness : forwarded ≡ Families.ready (done (ren suc atVariable , var 0))
  keeps-witness = refl
