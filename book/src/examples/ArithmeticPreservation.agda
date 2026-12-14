{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticPreservation where

open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Context; Valid; convert; typeFormed; module Formed;
  apply′; betaTyped; unique; Assigns; variable′; hereP; skipP; lambda; renameTyped; weakenP)
open import FunctionChecking using (module Applied; callParts)
open import KeyPayloadTyping using (call)
open import IndexedChildren using (first)
open import ScalarInstall using (_⇒_)
open import OctetKeys using (term)
open import ArithmeticSteps using (Γ; contextOK; checkAt; FoldAt; S; Z; module F; module Sign; module Steps)
open Steps
open import ScalarPreservation using (same)
import RationalCheck as Q
open Q using (N; I)

-- Start from any derivation of the call, including one ending in conversion.
module Calls {Δ : Context} (g : Valid Δ) where
  Preserves : Term → Term → Set
  Preserves v w = ∀ {A} → Δ ⊢ v ∶ A → Δ ⊢ w ∶ A

  atType : ∀ {v w T} → Δ ⊢ v ∶ T → Δ ⊢ w ∶ T → Preserves v w
  atType left right p = convert right (Formed.formation (typeFormed g p)) (unique left p)

  operator : ∀ {f h x} → Preserves f h → Preserves (App f x) (App h x)
  operator e (apply′ f a) = apply′ (e f) a
  operator e (convert p t eq) = convert (operator e p) t eq

  operand : ∀ {f x y A} B → Δ ⊢ f ∶ A ⇒ B → Preserves x y → Preserves (App f x) (App f y)
  operand B f e p = let x = first g f p in atType (call B f x) (call B f (e x)) p

open Calls contextOK public

open import PreludeLink using (include)
import ScalarInstall as Base

successorOK : Γ ⊢ S ∶ N ⇒ N
successorOK = renameTyped (include 5 Γ {Base.Γ} refl) (apply′ (Assigns.typed Base.packed hereP) Base.brand)

-- The recursor fixes the types of both branches and the scrutinee.
module Natural {T} (m : FoldAt T) (z h n : Term) {A} (p : Γ ⊢ App (fold T z h) n ∶ A) where
  branch = N ⇒ T ⇒ T
  branches = Applied.operator (callParts p)
  base : Γ ⊢ z ∶ T
  base = first contextOK m (Applied.operator (callParts branches))
  partial : Γ ⊢ App (ArithmeticSteps.rec T) z ∶ branch ⇒ N ⇒ T
  partial = call (branch ⇒ N ⇒ T) m base
  step : Γ ⊢ h ∶ branch
  step = first contextOK partial branches
  run : Γ ⊢ fold T z h ∶ N ⇒ T
  run = call (N ⇒ T) partial step
  input : Γ ⊢ n ∶ N
  input = first contextOK run p
  output : Γ ⊢ App (fold T z h) n ∶ T
  output = call T run input

zeroStep : ∀ {T} → FoldAt T → ∀ z h → Preserves (App (fold T z h) Z) z
zeroStep m z h p = atType C.output C.base p
  where module C = Natural m z h Z p

nextStep : ∀ {T} → FoldAt T → ∀ z h n →
  Preserves (App (fold T z h) (App S n)) (App (App h n) (App (fold T z h) n))
nextStep {T} m z h n p = atType C.output
  (call T (call (T ⇒ T) C.step k) (call T C.run k)) p
  where
    module C = Natural m z h (App S n) p
    k = first contextOK successorOK C.input

-- The two Int cases choose different branches with the same argument type.
open import NumberDeclarations using (intKey)
open import ResolvedKeyConversion using (up)
open import EuclidEvaluation using (brand)
open import FunctionConversion using (U)

plus = App (var 3) (up 15 intKey)
minus = App (var 2) (up 15 intKey)
keep = Lam N (ren suc N) (var 0)
increase = Lam N (ren suc N) (App (ren suc S) (var 0))

natural : Γ ⊢ N ∶ U 0
natural = renameTyped (include 5 Γ {Base.Γ} refl) Base.natural
plusOK : Γ ⊢ plus ∶ N ⇒ I
plusOK = apply′ (variable′ (skipP (skipP (skipP hereP)))) brand
minusOK : Γ ⊢ minus ∶ N ⇒ I
minusOK = apply′ (variable′ (skipP (skipP hereP))) brand
keepOK : Γ ⊢ keep ∶ N ⇒ N
keepOK = lambda natural (renameTyped weakenP natural) (variable′ hereP)
increaseOK : Γ ⊢ increase ∶ N ⇒ N
increaseOK = lambda natural (renameTyped weakenP natural)
  (apply′ (renameTyped weakenP successorOK) (variable′ hereP))
absOK : Γ ⊢ abs ∶ I ⇒ N
absOK = term (checkAt (I ⇒ N) abs) refl

signStep : ∀ {tag branch} → Γ ⊢ tag ∶ N ⇒ I → Γ ⊢ branch ∶ N ⇒ N →
  ∀ n → Preserves (App abs (App tag n)) (App branch n)
signStep tag arm n p = atType (call N absOK v) (call N arm (first contextOK tag v)) p
  where v = first contextOK absOK p

-- Follow the generated right side in every case. Transitivity passes the
-- typing of the intermediate term to the rest of the trace.
preserves : ∀ {t u} → t ↝ u → Preserves t u
preserves (atZero m z h e) rewrite same (sym e ∙ F.atZero) = zeroStep m z h
preserves (atNext m z h n e) rewrite same (sym e ∙ F.atNext) = nextStep m z h n
preserves (atPos n e) rewrite same (sym e ∙ Sign.same) = signStep plusOK keepOK n
preserves (atNeg n e) rewrite same (sym e ∙ Sign.more) = signStep minusOK increaseOK n
preserves beta = betaTyped contextOK
preserves (head p) = operator (preserves p)
preserves (arg B f p) = operand B f (preserves p)
preserves (p then q) d = preserves q (preserves p d)
