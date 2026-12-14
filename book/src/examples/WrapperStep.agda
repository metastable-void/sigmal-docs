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

family = bind (var 0) (bind (U 0) (result (U 0)))
constructorType = bind (var 0) (result (App (App (var 3) (var 2)) (var 1)))

familyType : signature family ≡ kind 0
familyType = refl

callable : Pi (var 1) (Pi (U 0) (signature constructorType)) ≡ wrapper 0 (var 0)
callable = refl

cs = keyed (fst wrap) constructorType ∷ []

-- Client variables, nearest first, are r, R, b, c, Wrap, W, Sym.
locals = var 2 ∷ var 3 ∷ U 0 ∷ var 0 ∷ []
ps = var 2 ∷ var 1 ∷ []

use : Term → Term
use b = App (App (App (var 4) b) (var 1)) (var 0)

Id = App (App (var 5) (var 2)) (var 1)
motive = Lam Id (U 0) (var 2)
identity = Lam (var 1) (var 2) (var 0)
arms = keyed (fst wrap) identity ∷ []

module R = K.Replay 6 outerContext family 2 cs 0
module Client = R.Client locals ps
module Check = Step.Run 6 outerContext family 2 cs 0 locals ps motive []
module Call = Client.Call motive [] (use (var 2))

Γ = E.extend (param (param outerContext (kind 0)) (wrapper 0 (var 0))) locals
method = Pi (var 2) (App (var 1) (App (App (App (var 6) (var 4)) (var 3)) (var 0)))
elim = Pi (Pi Id (U 0)) (Pi method (Pi (ren suc (ren suc Id)) (App (var 2) (var 0))))

lhs = Call.term (identity ∷ [])
rhs = App (ren suc identity) (var 1)

-- Check the exact context and caller term used for the record instance.
actual : Result (Σ Context λ _ → Term)
actual = Call.check arms >>= λ a → ready
  (Client.Instance.context (Call.Application.client a) ,
   Call.term (K.arguments (Call.Application.order a)))

generated : actual ≡ ready (param Γ elim , lhs)
generated = refl

run : Term → Result (Maybe Term)
run v = Check.run v arms

atWrap : run (use (var 2)) ≡ ready (just rhs)
atWrap = refl

wrongBrand : run (use (var 3)) ≡ invalid
wrongBrand = refl
