{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticAssignments where

open import Agda.Builtin.Maybe using (just)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Assigns; assignParam; param; variable′; hereP; skipP;
  lambdaParts; module LambdaParts; argument; substitute)
open import FunctionConversion using (U)
open import FunctionChecking using (module Applied; callParts)
open import FunctionNormalization using (module WithBudget)
open import FamilyConstructors using (ready; _>>=_)
open import ResolvedKeyConversion using (up)
open import ScalarInstall using (_⇒_; lastType; cast; raiseArrow)
open import NumberDeclarations using (natKey; intKey)
open import OctetKeys using (obtain; term)
open import ArithmeticSteps using (Γ; contextOK; S; Z; natArgs; signArgs; FoldAt; module Steps; module F; module Sign)
open import ArithmeticPreservation using (module Natural; successorOK; absOK)
open import LocalDefinitions using (dropRaised)
open import IndexedChildren using (first)
import ScalarInstall as Base
import ScalarSteps as NatStep
import ScalarBranch as Branch
import RationalCheck as Q
open Q using (N; I)
import InterfaceSubstitution as Subst
open import KeyedElimination using (extend)
open Steps using (fold; abs)

-- Recover the universe of the result type from the checked constant motive.
resultType : ∀ {T} → FoldAt T → ∀ {n} → Γ ⊢ n ∶ N → Γ ⊢ T ∶ U 0
resultType {T} m {n} x = close (dropRaised n T)
  (substitute (argument x) (LambdaParts.term (lambdaParts (Applied.operand′ (callParts m)))))
  where
    close : ∀ {a b} → a ≡ b → Γ ⊢ a ∶ U 0 → Γ ⊢ b ∶ U 0
    close refl p = p

module Naturals where
  inputs = var 6 ∷ var 7 ∷ var 8 ∷ up 15 natKey ∷ var 14 ∷ []
  packed : Assigns Base.minimal Γ (Subst.images inputs)
  packed = obtain (Subst.assignment 6 Base.minimal Γ inputs) refl

  install : ∀ {T z h n} → FoldAt T → Γ ⊢ z ∶ T → Γ ⊢ h ∶ N ⇒ T ⇒ T → Γ ⊢ n ∶ N →
    Assigns NatStep.Δ Γ (natArgs T z h n)
  install {T} m z h n =
    let l = assignParam {A = U 0} packed (resultType m n)
        b = assignParam {A = var 0} l z
        c = assignParam {A = Pi (up 2 Branch.A) (Pi (var 2) (var 3))} b (cast (cong (Pi N) (raiseArrow T T)) h)
        d = assignParam {A = up 3 Branch.A} c n
    in assignParam {A = lastType NatStep.Δ} d (variable′ (skipP (skipP (skipP (skipP (skipP hereP))))))

  initial : ∀ {T z h A} → FoldAt T → Γ ⊢ App (fold T z h) Z ∶ A → Assigns NatStep.Δ Γ (natArgs T z h Z)
  initial {z = z} {h} m p = install m C.base C.step C.input
    where module C = Natural m z h Z p

  advance : ∀ {T z h n A} → FoldAt T → Γ ⊢ App (fold T z h) (App S n) ∶ A → Assigns NatStep.Δ Γ (natArgs T z h n)
  advance {z = z} {h} {n} m p = install m C.base C.step (first contextOK successorOK C.input)
    where module C = Natural m z h (App S n) p

module Integers where
  Δ = param (extend Q.Δ Sign.locals) (up 2 Q.type)
  built : (Q.H.prepare >>= Sign.C.instantiate >>= λ c → ready (Sign.C.Instance.context c)) ≡ ready Δ
  built = refl

  check = WithBudget.replay 8 Δ (var 6)
  positive : Δ ⊢ Sign.call Sign.pos ∶ var 6
  positive = term (check (Sign.call Sign.pos)) refl
  negative : Δ ⊢ Sign.call Sign.neg ∶ var 6
  negative = term (check (Sign.call Sign.neg)) refl

  keep : Δ ⊢ App (ren suc Sign.keep) (var 1) ∶ var 6
  keep = term (check (App (ren suc Sign.keep) (var 1))) refl
  increase : Δ ⊢ App (ren suc Sign.increase) (var 1) ∶ var 6
  increase = term (check (App (ren suc Sign.increase) (var 1))) refl

  inputs = var 2 ∷ var 3 ∷ var 4 ∷ N ∷ up 15 intKey ∷ var 14 ∷ []
  packed : Assigns Q.Δ Γ (Subst.images inputs)
  packed = obtain (Subst.assignment 6 Q.Δ Γ inputs) refl

  install : ∀ {n} → Γ ⊢ n ∶ N → Assigns Δ Γ (signArgs n)
  install n =
    let l = assignParam {A = Pi (var 3) (var 4)} packed successorOK
        b = assignParam {A = var 4} l n
    in assignParam {A = lastType Δ} b (variable′ (skipP hereP))

  signed : ∀ {tag n A} → Γ ⊢ tag ∶ N ⇒ I → Γ ⊢ App abs (App tag n) ∶ A → Assigns Δ Γ (signArgs n)
  signed tag p = install (first contextOK tag (first contextOK absOK p))
