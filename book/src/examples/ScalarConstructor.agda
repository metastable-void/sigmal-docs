{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarConstructor where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (just)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (nil; param; _⊢_∶_)
open import FunctionBinders using (bind; result; signature)
open import FunctionNormalization using (module WithBudget)
open import ClosedSymbols using (Key)
open import FamilyConstructors using (ready; _>>=_)
open import RecordFieldComparison using (done)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import NumericKeys using (module K; module Steps)
open import OctetKeys using (term)
open import KeyedElimination using (extend)
open import ResolvedKeyConversion using (up)
open K.D using (keyed)

label : Σ (Key Empty) λ k → Initial.label (spell "Make") ≡ done k
label = _ , refl

-- The context supplies Nat, Bool, Holds and the predicate, in that order.
inputs = extend nil (U 0 ∷ U 0 ∷ Pi (var 0) (U 0) ∷ Pi (var 2) (var 2) ∷ [])
scalar = result (U 0)
requires : Nat → Term
requires i = App (var (suc i)) (App (var i) (var 0))
make = bind (var 4) (bind (requires 2) (result (var 2)))
cs = keyed (fst label) make ∷ []

module R = K.Replay 6 inputs scalar 0 cs 0
module C = R.Client [] []
family = param (param inputs (U 0)) (signature make)
prepared = R.prepare >>= C.instantiate

-- Read the number without inspecting its witness.
motive = Lam (var 1) (U 0) (var 6)
method = Lam (var 5) (Pi (requires 3) (var 7)) (Lam (requires 3) (var 7) (var 1))
read = App (App (var 0) (ren suc motive)) (ren suc method)
decoder = Pi (var 2) (var 7)

-- Keep the eliminator the family checker generated.
generated : Σ Term λ e → (prepared >>= λ a → ready (C.Instance.context a)) ≡ ready (param family e)
generated = _ , refl
elim = fst generated
source = param family elim

typed : source ⊢ read ∶ decoder
typed = term (WithBudget.replay 8 source decoder read) refl

module Projection where
  locals = var 5 ∷ requires 3 ∷ []
  arms = keyed (fst label) (up 2 method) ∷ []
  module Inspect = Steps.Run 6 inputs scalar 0 cs 0 locals [] (up 2 motive) []
  made = App (App (var 2) (var 1)) (var 0)
  body = App (App (up 3 method) (var 2)) (var 1)

  step : Inspect.run made arms ≡ ready (just body)
  step = refl

  module Client = R.Client locals []
  context = param (extend family locals) (ren suc (ren suc elim))

  order : Σ (K.Ordered cs arms) λ o → K.align cs arms ≡ ready o
  order = _ , refl
  lhs = Client.Call.term (up 2 motive) [] made (K.arguments (fst order))

  actual : (R.prepare >>= Client.instantiate >>= λ a → ready (Client.Instance.context a)) ≡ ready context
  actual = refl

  callOK : context ⊢ lhs ∶ var 8
  callOK = term (WithBudget.replay 8 context (var 8) lhs) refl

  branchOK : context ⊢ body ∶ var 8
  branchOK = term (WithBudget.replay 8 context (var 8) body) refl
