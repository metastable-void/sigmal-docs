{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperStep where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (Maybe; just)
open import FunctionTerms
open import FunctionTyping using (Context; param)
open import FunctionConversion using (U; Empty)
open import FunctionBinders using (bind; result; signature)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import RecordFieldComparison using (done)
open import ClosedSymbols using (Key; replay)
open import NominalWrapperReplay using (outerContext; wrapKey; kind) renaming (signature to wrapper)
import KeyedElimination as E
import ConstructorStep as C

module Step = C.Using {Empty} (λ { () })
module K = E.Using {Empty} (λ { () })
open K.D using (keyed)

wrap : Σ (Key Empty) λ w → replay {E = Empty} (λ _ → RecordFieldComparison.invalid) wrapKey ≡ done w
wrap = _ , refl

module At (level : Nat) where
  family = bind (var 0) (bind (U level) (result (U level)))
  constructorType = bind (var 0) (result (App (App (var 3) (var 2)) (var 1)))

  familyType : signature family ≡ kind level
  familyType = refl

  callable : Pi (var 1) (Pi (U level) (signature constructorType)) ≡ wrapper level (var 0)
  callable = refl

  cs = keyed (fst wrap) constructorType ∷ []

  -- Client variables, nearest first, are r, R, b, c, Wrap, W, Sym.
  locals = var 2 ∷ var 3 ∷ U level ∷ var 0 ∷ []
  ps = var 2 ∷ var 1 ∷ []

  use : Term → Term
  use b = App (App (App (var 4) b) (var 1)) (var 0)

  Id = App (App (var 5) (var 2)) (var 1)
  motive = Lam Id (U level) (var 2)
  identity = Lam (var 1) (var 2) (var 0)
  arms = keyed (fst wrap) identity ∷ []

  module R = K.Replay 6 outerContext family 2 cs level
  module Client = R.Client locals ps
  module Check = Step.Run 6 outerContext family 2 cs level locals ps motive []
  module Call = Client.Call motive [] (use (var 2))

  prefix = E.extend (param (param outerContext (kind level)) (wrapper level (var 0))) (var 2 ∷ var 3 ∷ [])
  Γ = param (param prefix (U level)) (var 0)
  method = Pi (var 2) (App (var 1) (App (App (App (var 6) (var 4)) (var 3)) (var 0)))
  elim = Pi (Pi Id (U level)) (Pi method (Pi (ren suc (ren suc Id)) (App (var 2) (var 0))))

  lhs = Call.term (identity ∷ [])
  rhs = App (ren suc identity) (var 1)

  -- Check the exact context and caller term used for the record instance.
  actual : Result (Σ Context λ _ → Term)
  actual = Call.check arms >>= λ a → ready
    (Client.Instance.context (Call.Application.client a) ,
     Call.term (K.arguments (Call.Application.order a)))

  run : Term → Result (Maybe Term)
  run v = Check.run v arms

  record Checked : Set where
    constructor tested
    field
      generated : actual ≡ ready (param Γ elim , lhs)
      atWrap : run (use (var 2)) ≡ ready (just rhs)
      wrongBrand : run (use (var 3)) ≡ invalid

small : At.Checked 0
small = At.tested refl refl refl

large : At.Checked 1
large = At.tested refl refl refl
