{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperProjection where

open import Agda.Builtin.Bool using (true)
open import FamilyConstructors using (mapList)
open import RawTerms true
open import RawTyping true using (param; env)
open import RecordImports using (images; plan)
open import NestedChecking using (limited; module Requests)
open import RecordReplay using (Verdict; outcome; replay; accepted; rejected)
open import RecordConversion using () renaming (check to compare)
open import TargetEmbedding using (embed)
open import FunctionEmbedding using (context)
import WrapperStep as W

-- Read the last two parameters as A and x : A, then add y : A.
-- Supply the source R and r with the row and the literal containing x.
Γ = context W.Γ
Δ = param Γ (var 1)
R = RCons on 10 (var 2) (RNil on)
recordOf : Term → Term
recordOf x = Rec on (10 ∷ []) R (x ▹ end)
inputs = recordOf (var 1) ∷ R ∷ var 3 ∷ var 4 ∷ var 5 ∷ var 6 ∷ var 7 ∷ []
σ = images Γ inputs

-- Reserve the same eliminator slot on both sides of the assignment.
source = param Γ (embed W.elim)
target = param Δ (sub σ (embed W.elim))
args = var 0 ∷ mapList (ren suc) inputs
row = ren suc R

imported : Term → Verdict
imported t = outcome (Requests.run (limited 4) (plan source (var 2) t target args row))

before : imported (embed W.lhs) ≡ accepted
before = refl

after : imported (embed W.rhs) ≡ accepted
after = refl

read : Term → Term
read t = Get on 10 (sub (images source args) t)

typedBefore : replay 3 target (var 3) (read (embed W.lhs)) ≡ accepted
typedBefore = refl

typedAfter : replay 3 target (var 3) (read (embed W.rhs)) ≡ accepted
typedAfter = refl

-- Only the separate constructor checker can supply the missing step.
stuck : outcome (compare 2 (env target) (read (embed W.lhs)) (var 2)) ≡ rejected
stuck = refl

returnsX : outcome (compare 2 (env target) (read (embed W.rhs)) (var 2)) ≡ accepted
returnsX = refl

notY : outcome (compare 2 (env target) (read (embed W.rhs)) (var 1)) ≡ rejected
notY = refl
