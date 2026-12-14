{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticConversion where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Assigns; substitute)
open import FunctionChecking using (module Applied; callParts)
open import FunctionConversion using (_≈_; step; beta; stay; Both; both)
open import LocalDefinitions using (renConv)
open import ArithmeticSteps using (Γ; S; Z; FoldAt; natArgs; signArgs; module F; module Sign; module Steps)
open import ArithmeticPreservation using (preserves; plusOK; minusOK; plus; minus; keep; increase)
open import ArithmeticAssignments using (module Naturals; module Integers)
open import ResolvedKeyConversion using (up)
open import TargetEmbedding using (embed)
import ScalarSteps as NatStep
import FunctionEmbedding as Emb
import RawTerms true as R
import RawTyping true as T
import RawConversion true as C
import RawDefinitions true as D
import RationalWitness as W
open Steps using (_↝_)

-- The four rules refer to the generator's actual result and use the same
-- checked substitution on both sides. The gcd calculation needs no special rule.
module Rules (NatCase : Term → Term → Term → Term → Set) (IntCase : Term → Set) where
  open Steps using (fold; abs)
  data Rule : Term → Term → Set where
    atZero : ∀ {T z h} → NatCase T z h Z → Rule (App (fold T z h) Z) z
    atNext : ∀ {T z h n} → NatCase T z h n → Rule (App (fold T z h) (App S n))
      (App (App h n) (App (fold T z h) n))
    atPos : ∀ {n} → IntCase n → Rule (App abs (App plus n)) (App keep n)
    atNeg : ∀ {n} → IntCase n → Rule (App abs (App minus n)) (App increase n)

open Rules (λ T z h n → Both (FoldAt T) (Assigns NatStep.Δ Γ (natArgs T z h n)))
           (λ n → Assigns Integers.Δ Γ (signArgs n)) public renaming (Rule to Equation)

-- Recover a generated step and typings for both sides of every equation.
origin : ∀ {t u} → Equation t u → t ↝ u
origin (atZero {z = z} {h} (both m _)) = Steps.atZero m z h F.atZero
origin (atNext {z = z} {h} {n} (both m _)) = Steps.atNext m z h n F.atNext
origin (atPos {n} _) = Steps.atPos n Sign.same
origin (atNeg {n} _) = Steps.atNeg n Sign.more

typed : ∀ {t u} → Equation t u → Σ Term λ A → Both (Γ ⊢ t ∶ A) (Γ ⊢ u ∶ A)
typed (atZero (both _ a)) = _ , both (substitute a NatStep.baseCall) (substitute a NatStep.baseResult)
typed (atNext (both _ a)) = _ , both (substitute a NatStep.stepCall) (substitute a NatStep.stepResult)
typed (atPos a) = _ , both (substitute a Integers.positive) (substitute a Integers.keep)
typed (atNeg a) = _ , both (substitute a Integers.negative) (substitute a Integers.increase)

-- Work in the prelude through Make. Lift each equation past Eq, Refl, Rat and Make.
site = T.env (Emb.context (W.At.Δ W.Standard.Eval.fn))
here : Term → R.Term
here t = embed (up 4 t)

module Closure (Root : Term → Term → Set) (base : D.Env) (place : Term → R.Term) where
  data Compare : D.Env → R.Term → R.Term → Set where
    ordinary : ∀ {e x y} → D.In e x y → Compare e x y
    generated : ∀ {x y} → Root x y → Compare base (place x) (place y)
    app : ∀ {e f g x y} → Compare e f g → Compare e x y → Compare e (R.App f x) (R.App g y)
    reverse : ∀ {e x y} → Compare e x y → Compare e y x
    trans : ∀ {e x y z} → Compare e x y → Compare e y z → Compare e x z

open Closure Equation site here public

same : ∀ {x} → Compare site x x
same = ordinary (D.raw C.equal)

weaken : ∀ {x y} → x ≈ y → Compare site (here x) (here y)
weaken p = ordinary (D.raw (Emb.convertible (renConv suc (renConv suc (renConv suc (renConv suc p))))))

open import ScalarPreservation using () renaming (same to uniqueResult)
replay : ∀ {x y A} → x ↝ y → Γ ⊢ x ∶ A → Compare site (here x) (here y)
replay (Steps.atZero {T} m z h e) a rewrite uniqueResult (sym e ∙ F.atZero) = generated
  (atZero {T} {z} {h} (both m (Naturals.initial {T} {z} {h} m a)))
replay (Steps.atNext {T} m z h n e) a rewrite uniqueResult (sym e ∙ F.atNext) = generated
  (atNext {T} {z} {h} {n} (both m (Naturals.advance {T} {z} {h} {n} m a)))
replay (Steps.atPos n e) a rewrite uniqueResult (sym e ∙ Sign.same) = generated
  (atPos {n} (Integers.signed plusOK a))
replay (Steps.atNeg n e) a rewrite uniqueResult (sym e ∙ Sign.more) = generated
  (atNeg {n} (Integers.signed minusOK a))
replay (Steps.beta {A} {B} {t} {x}) _ = weaken {App (Lam A B t) x} {t [ x ]} (step (beta {A} {B} (stay t) (stay x)))
replay (Steps.head p) a = app (replay p (Applied.operator (callParts a))) same
replay (Steps.arg B f p) a = app same (replay p (Applied.operand′ (callParts a)))
replay (Steps._then_ p q) a = trans (replay p a) (replay q (preserves p a))

open W.Standard
under : ∀ {A B} → TypeReplay A B → Compare site B A
under (underEq a tr) = reverse (app (app same (replay tr a)) same)

open import RationalLiteral using (Canonical)
module J = T.Judgments Compare
module At = W.At Eval.fn
Δ = Emb.context At.Δ

build : ∀ p q → Canonical p q → Δ J.⊢ R.App (embed (ctor p q)) (embed At.w) ∶ embed W.rat
build p q c = Call.finish p q {Compare} ordinary under (accepts p q c)
