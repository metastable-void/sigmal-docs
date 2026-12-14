{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DigitCases where

open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (nil; param)
open import FunctionBinders using (bind; result)
open import FamilyConstructors using (Result; ready; _>>=_)
open import NumericKeys using (module K) renaming (module Steps to CheckStep)
open K.D using (keyed; coreDecl)
open import ResolvedKeyConversion using (up)
open import ClosedSymbols using (text)
open import SequenceLiterals using (scalar; yes)
open import KeyPayloads using (double; carrier; value)
open import KeyPayloadTyping using (Γ)
open import FiniteSums using (bits)
open import OctetEncoding using (Digits)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
import InterfaceSubstitution as I

lo hi : K.Key
lo = text (scalar 48 yes ∷ [])
hi = text (scalar 49 yes ∷ [])
kind = bind (U 0) (result (U 0))
side = bind (var 0) (result (App (var 2) (var 1)))
cs = keyed lo side ∷ keyed hi side ∷ []

declaration : coreDecl kind 1 cs ≡ double
declaration = refl

module R = K.Replay 6 nil kind 1 cs 0
module At = R.Client (U 0 ∷ []) (var 0 ∷ [])

-- Abstract exactly the element type A. Only A and the three family slots
-- are in scope when the checker derives the eliminator type.
generated : Result Term
generated = R.prepare >>= At.instantiate >>= λ a → ready (Pi (U 0) (At.Instance.type a))

source = App (var 3) (var 0)
motiveType = Pi source (U 0)
method : Nat → Term
method k = Pi (var 1) (App (var 1) (App (App (var k) (var 2)) (var 0)))
elim = Pi (U 0) (Pi motiveType (Pi (method 4) (Pi (ren suc (method 3))
  (Pi (up 3 source) (App (var 3) (var 0))))))

signature : generated ≡ ready elim
signature = refl

-- A, B, f : A → B, g : A → B, x : A.
locals = U 0 ∷ U 0 ∷ Pi (var 1) (var 1) ∷ Pi (var 2) (var 2) ∷ var 3 ∷ []
ps = var 4 ∷ []
motive = Lam (App (var 7) (var 4)) (U 0) (var 4)
arms = keyed hi (var 1) ∷ keyed lo (var 2) ∷ []

order : Σ (K.Ordered cs arms) λ o → K.align cs arms ≡ ready o
order = _ , refl

module Check = CheckStep.Run 6 nil kind 1 cs 0 locals ps motive []

input : Nat → Term
input j = App (App (var j) (var 4)) (var 0)

call : Nat → Term
call j = R.Client.Call.term locals ps motive [] (input j) (K.arguments (fst order))

onLow : Check.run (input 6) arms ≡ ready (just (App (var 3) (var 1)))
onLow = refl

onHigh : Check.run (input 5) arms ≡ ready (just (App (var 2) (var 1)))
onHigh = refl

-- An unknown scrutinee cannot select a branch.
stuck : CheckStep.Run.run 6 nil kind 1 cs 0
  (U 0 ∷ U 0 ∷ Pi (var 1) (var 1) ∷ Pi (var 2) (var 2) ∷ App (var 6) (var 3) ∷ []) (var 4 ∷ []) motive [] (var 0)
  arms ≡ ready nothing
stuck = refl

-- Use the checked family, with the same three slots in every application.
slots = var 7 ∷ var 8 ∷ var 9 ∷ []
Δ = param Γ (sub (I.images slots) elim)

type : Nat → Term
type w = ren suc (carrier (bits w))

literal : ∀ w → Digits w → Term
literal w x = ren suc (value (bits w) x)

L H : Nat → Term
L w = App (var 9) (type w)
H w = App (var 8) (type w)

arrow : Nat → Nat → Term
arrow w v = Pi (type w) (ren suc (type v))

cases : Nat → Nat → Term
cases w v = App (App (var 0) (type w)) (Lam (type (suc w)) (U 0) (ren suc (type v)))

choose : Nat → Nat → Term → Term → Term
choose w v f g = App (App (cases w v) f) g

identity : Nat → Term
identity w = Lam (type w) (ren suc (type w)) (var 0)

compose : Nat → Nat → Term → Term → Term
compose w v f g = Lam (type w) (ren suc (type v))
  (App (ren suc f) (App (ren suc g) (var 0)))

keepLow : Nat → Term
keepLow w = choose w w (identity w) (identity w)

addHigh : Nat → Term
addHigh w = choose w (suc (suc w))
  (compose w (suc (suc w)) (L (suc w)) (H w))
  (compose w (suc (suc w)) (H (suc w)) (L w))

-- The shorter increment occurs once, bound outside both branches.
continueWith : Nat → Term → Term
continueWith w f = Lam (ren suc (type w)) (up 2 (type (suc (suc w))))
  (App (up 2 f) (App (var 1) (var 0)))

grow : Nat → Term
grow w = Lam (arrow w (suc w)) (ren suc (arrow (suc w) (suc (suc w))))
  (App (App (ren suc (cases w (suc (suc w)))) (continueWith w (L (suc w))))
    (continueWith w (addHigh w)))

increment : Nat → Term
increment zero = H 0
increment (suc w) = App (grow w) (increment w)

bump : Nat → Term
bump w = compose w w (keepLow w) (increment w)

check : Term → Term → Outcome
check A t = outcome (WithBudget.replay 4 Δ A t)

typed : check (arrow 8 8) (bump 8) ≡ accepted
typed = refl

wrongWidth : check (arrow 8 8) (increment 8) ≡ rejected
wrongWidth = refl
