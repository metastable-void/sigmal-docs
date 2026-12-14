{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CStringFamily where

open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (U; Empty; both)
open import KeyPayloadConversion using (one; two)
open import NeutralConversion using (argument; lastArgument; decompose; module FreshFamily)
open import LocalDefinitions using (Env; assume; In; expanded; localPiInjective)
open import FunctionTyping using (param; nil; env; variable′; Valid; param✓;
  _⊢_∶_; apply′; substitute; underP; Assigns; assignParam; unique)
open import Agda.Builtin.Maybe using (just)
open import FunctionChecking using (lookup; module ReplayEvidence)
open import KeyedElimination using (extend)
open import FunctionNormalization using (outcome; accepted; rejected; module WithBudget)
open import FunctionBinders using (bind; result)
open import RecordFieldComparison using (done)
open import ClosedSymbols using (Key)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import FamilyComparison using (module Declarations)
open import FamilyConstructors using (ready)
open import NullaryProfile using (family; nullary)
open import ResolvedKeyConversion using (up)
open import KeyPayloads using (instanceAt)
open import OptionWire using (Fin)
import FinEncoding as F
import CStringLiteral as C
import ByteListInputs as I
import InterfaceSubstitution as D
import OctetKeys as O
import ByteArguments as B
open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

endKey : Σ (Key Empty) λ k → Initial.label (spell "End") ≡ done k
endKey = _ , refl
moreKey : Σ (Key Empty) λ k → Initial.label (spell "More") ≡ done k
moreKey = _ , refl

-- Sym, two brands and a payload type.
inputs = extend nil (U 0 ∷ var 0 ∷ var 1 ∷ U 0 ∷ [])
strings = coreDecl (family 3) 1
  (keyed (fst endKey) nullary ∷ keyed (fst moreKey) more ∷ [])
  where
    more = bind (var 2) (bind (App (var 2) (var 1)) (result (App (var 3) (var 2))))

kind = Pi (var 3) (U 0)
emptyType = Pi (var 4) (App (var 1) (var 0))
moreType = Pi (var 5) (Pi (var 3) (Pi (App (var 3) (var 1)) (App (var 4) (var 2))))
src = extend inputs (kind ∷ emptyType ∷ moreType ∷ [])

derived : contextAfter 2 inputs (strings ∷ []) ≡ ready src
derived = refl

-- More, End, the family, the payload type and two brands.
carrier = App (var 2) (var 5)
finish = App (var 1) (var 5)
more = App (var 0) (var 5)
signature = Pi (var 3) (Pi (ren suc carrier) (up 2 carrier))
base : outcome (WithBudget.replay 2 src carrier finish) ≡ accepted
base = refl
step : outcome (WithBudget.replay 2 src signature more) ≡ accepted
step = refl

changedBrand : compareExports 2 inputs strings carrier (U 0) strings (App (var 2) (var 4)) (U 0) ≡ ready false
changedBrand = refl

wrongBrand : outcome (WithBudget.replay 2 src carrier (App (var 1) (var 4))) ≡ rejected
wrongBrand = refl

-- Use the byte encoder’s Sym, Nat and Fin. Site 1 supplies CString, site 0 tests a copy.
keySlot : B.found (lookup O.client 15) ≡ just (U 0)
keySlot = refl
symType : O.client ⊢ var 15 ∶ U 0
symType = variable′ (B.witness (lookup O.client 15) keySlot)

Γ = param (param O.client (var 20)) (var 21)
brand : Nat → Term
brand i = App (up 22 (instanceAt 12)) (var i)
original = O.evidence (WithBudget.replay 8 Γ (var 17) (brand 1)) refl
initial : Valid Γ
initial = ReplayEvidence.Interface.contextOK original
designated : Γ ⊢ brand 1 ∶ var 17
designated = ReplayEvidence.Interface.resultTerm original
other : Γ ⊢ brand 0 ∶ var 17
other = O.term (WithBudget.replay 8 Γ (var 17) (brand 0)) refl

module Install (n : Nat) where
  σ = D.images (up 2 (B.fin n) ∷ brand 0 ∷ brand 1 ∷ var 17 ∷ [])
  args : Assigns inputs Γ σ
  args = assignParam (assignParam (assignParam (assignParam D.emptyAssignment
    (B.raise 2 Γ {O.client} refl symType)) designated) other)
    (B.raise 2 Γ {O.client} refl (B.bounded n))

  σ₁ = liftS inner σ
  σ₂ = liftS inner σ₁
  σ₃ = liftS inner σ₂
  Δ = extend Γ (sub σ kind ∷ sub σ₁ emptyType ∷ sub σ₂ moreType ∷ [])
  loaded : Assigns src Δ σ₃
  loaded = underP moreType (underP emptyType (underP kind args))

  extendValid : Valid src → Valid Δ
  extendValid (param✓ (param✓ (param✓ _ p) q) r) =
    param✓ (param✓ (param✓ initial (substitute args p)) (substitute (underP kind args) q))
      (substitute (underP emptyType (underP kind args)) r)
  valid = extendValid (ReplayEvidence.Interface.contextOK
    (O.evidence (WithBudget.replay 2 src carrier finish) base))

  unit : Δ ⊢ sub σ₃ finish ∶ sub σ₃ carrier
  unit = substitute loaded (O.term (WithBudget.replay 2 src carrier finish) base)
  moreAt = sub σ₃ signature
  cons : Δ ⊢ sub σ₃ more ∶ moreAt
  cons = substitute loaded (O.term (WithBudget.replay 2 src signature more) step)

  position : Fin n → Term
  position i = up 5 (F.Calculation.position O.σ O.zeroNat i)
  positionTyped : ∀ i → Δ ⊢ position i ∶ up 5 (B.fin n)
  positionTyped i = B.raise 5 Δ {O.client} refl (I.Check.typed i)
  A = sub σ₃ carrier
  prepend : ∀ i → Δ ⊢ App (sub σ₃ more) (position i) ∶ Pi A (ren suc A)
  prepend i = apply′ cons (positionTyped i)

module Standard = Install 255
open Standard using (position; Δ; A; σ₃)

encode : C.CString → Term
encode C.end = sub σ₃ finish
encode (C.more i t) = App (App (sub σ₃ more) (position i)) (encode t)

typed : ∀ s → Δ ⊢ encode s ∶ A
typed C.end = Standard.unit
typed (C.more i t) = apply′ (Standard.prepend i) (typed t)

-- Check the bound after instantiation, when both payloads have the same family head.
open B.N using (numeral)

sameNumber : ∀ n m → In (env O.client) (numeral n) (numeral m) → n ≡ m
sameNumber zero zero _ = refl
sameNumber zero (suc m) e with decompose (one 8) (two 7) (expanded e)
... | argument () _
sameNumber (suc n) zero e with decompose (two 7) (one 8) (expanded e)
... | argument () _
sameNumber (suc n) (suc m) e =
  cong suc (sameNumber n m (lastArgument (one 7) (one 7) e))

sameBound : ∀ n m → In (env O.client) (B.fin n) (B.fin m) → n ≡ m
sameBound n m e = sameNumber n m (lastArgument (one 3) (one 3) e)

-- A caller's existing payload fixes the same bound before the call.
sameArgument : ∀ n m t → O.client ⊢ t ∶ B.fin n → O.client ⊢ t ∶ B.fin m → n ≡ m
sameArgument n m t p q = sameBound n m
  (unique {Γ = O.client} {t = t} {A = B.fin n} {B = B.fin m} p q)

under : Nat → Env
under zero = env O.client
under (suc k) = assume (under k)

lower : ∀ k {t u} → In (under k) (up k t) (up k u) → In (env O.client) t u
lower zero p = p
lower (suc k) {t} {u} p = lower k {t} {u} (FreshFamily.lower {a = up k t} {up k u} p)

-- Comparing More at a fixed brand compares its first argument type.
sameSignature : ∀ n m → In (env (Install.Δ n)) (Install.moreAt n) (Install.moreAt m) → n ≡ m
sameSignature n m e with localPiInjective e
... | both domains _ = sameBound n m (lower 5 {B.fin n} {B.fin m} domains)
