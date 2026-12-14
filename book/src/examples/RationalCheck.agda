{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalCheck where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionTyping using (nil; param; _⊢_∶_; Assigns)
open import FunctionConversion using (U; Empty)
open import ClosedSymbols using (Key)
open import IntegerProfile using (spell)
open import FirstLabels using (module Initial)
open import RecordFieldComparison using (done)
open import NumberDeclarations using (signed; natKey; intKey)
open import FamilyConstructors using (ready; _>>=_)
open import ResolvedKeyConversion using (up)
open import NullaryProfile using (family)
open import ScalarInstall using (_⇒_)
import NumericKeys as M
import InterfaceSubstitution as Subst
import OctetKeys as O
import PreludeDeclarations as P
import ScalarInstall as S

-- Derive the Int eliminator with an abstract Nat, then install it in the prelude.
pos : Σ (Key Empty) λ k → Initial.label (spell "Nonnegative") ≡ done k
pos = _ , refl
neg : Σ (Key Empty) λ k → Initial.label (spell "NegativeStep") ≡ done k
neg = _ , refl

open M.K.D using (Declaration; Named; keyed; decl; coreDecl)
open import FunctionBinders using (Header)
cases : Declaration → List (Named Header)
cases (decl _ cs) = cs
cases (coreDecl _ _ cs) = cs

prefix = param (param (param nil (U 0)) (var 0)) (U 0)
cs = cases (signed (var 2) (fst pos) (fst neg))
module H = M.K.Replay 6 prefix (family 2) 1 cs 0
module Elim = H.Client [] (var 4 ∷ [])
applied = H.prepare >>= Elim.instantiate
built = applied >>= λ c → ready (Elim.Instance.context c)
builtOK : O.present built ≡ ready Subst.passes
builtOK = refl
type = S.lastType (O.get built)

Δ = O.get (applied >>= λ c → ready (Elim.Instance.Δ c))
integers = fst P.integerContext
values = var 0 ∷ var 1 ∷ var 2 ∷ up 3 P.nat ∷ up 13 intKey ∷ var 12 ∷ []
σ = Subst.images values
installed : Assigns Δ integers σ
installed = O.obtain (Subst.assignment 6 Δ integers values) refl

-- In Γ the three nearest binders are gcd, the Int eliminator and NegativeStep.
gcdType = up 4 P.nat ⇒ up 4 P.nat ⇒ up 4 P.nat
Γ = param (param integers (sub σ type)) gcdType
N = up 5 P.nat
I = up 2 P.signedType
B = up 2 P.flagType
yes = up 2 P.yes
no = App (var 12) (up 15 P.boolKey)
next = App (var 6) (up 15 natKey)

toNat = App (var 1) (Lam I (U 0) (ren suc N))
toBool = App (var 5) (Lam N (U 0) (ren suc B))

module Body where
  open import KeyedElimination using (extend)
  -- Nat, Int, Bool, True, False, S, the two folds with constant motives and gcd.
  inputs = extend nil (U 0 ∷ U 0 ∷ U 0 ∷ var 0 ∷ var 1 ∷ (var 4 ⇒ var 4) ∷
    (var 3 ⇒ (var 5 ⇒ var 3 ⇒ var 3) ⇒ var 5 ⇒ var 3) ∷
    ((var 6 ⇒ var 6) ⇒ (var 6 ⇒ var 6) ⇒ var 5 ⇒ var 6) ∷
    (var 7 ⇒ var 7 ⇒ var 7) ∷ [])

  keep = Lam (var 8) (var 9) (var 0)
  increase = Lam (var 8) (var 9) (App (var 4) (var 0))
  magnitude = App (App (var 1) keep) increase

  -- The branches have the same type. Their keys determine which adds one.
  arms = keyed (fst neg) increase ∷ keyed (fst pos) keep ∷ []
  order : (M.K.align cs arms >>= λ o → ready (M.K.arguments o)) ≡ ready (keep ∷ increase ∷ [])
  order = refl

  -- The successor arm sees its predecessor. It ignores the recursive answer.
  inspect : Nat → Term → Term → Term → Term
  inspect k z s n = App (App (App (var (2 + k)) z) branch) n
    where
      branch = Lam (var (8 + k)) (var (7 + k) ⇒ var (7 + k))
        (Lam (var (7 + k)) (var (8 + k)) (ren suc s))

  isOne = Lam (var 8) (var 7)
    (inspect 1 (var 5) (inspect 2 (var 7) (var 7) (var 0)) (var 0))

  -- Under p, q and q's predecessor, use q itself as the second gcd argument.
  positive = App (up 3 isOne) (App (App (var 3) (App (up 3 magnitude) (var 2))) (var 1))
  test = Lam (var 7) (var 9 ⇒ var 7) (Lam (var 9) (var 8)
    (inspect 2 (var 6) positive (var 0)))
  claim = var 7 ⇒ var 8 ⇒ var 6

args = var 0 ∷ toNat ∷ toBool ∷ next ∷ no ∷ yes ∷ B ∷ I ∷ N ∷ []
test = sub (Subst.images args) Body.test

checked : Γ ⊢ test ∶ up 2 P.testType
checked = O.obtain (Subst.replay 6 Body.inputs Γ Body.claim Body.test args) refl
