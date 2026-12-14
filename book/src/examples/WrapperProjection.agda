{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperProjection where

open import Agda.Builtin.Bool using (true)
open import FamilyConstructors using (mapList)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (param; env)
open import RecordImports using (images; plan)
open import NestedChecking using (limited; module Requests)
open import RecordReplay using (Verdict; outcome; replay; accepted; rejected)
open import RecordConversion using () renaming (check to compare)
open import TargetEmbedding using (embed)
open import FunctionEmbedding using (context)
open import WrapperStep using (module At; small; large)

module Instance {i : Nat} (_ : At.Checked i) (R r : Term) where
  module W = At i

  -- Add A, x : A and y : A to the same wrapper and brand declarations.
  Γ = context W.Γ
  Δ = param (param (param (context W.prefix) (U 0)) (var 0)) (var 1)
  inputs = r ∷ R ∷ var 3 ∷ var 4 ∷ var 5 ∷ var 6 ∷ var 7 ∷ []
  σ = images Γ inputs

  -- Reserve the same eliminator slot on both sides of the assignment.
  source = param Γ (embed W.elim)
  target = param Δ (sub σ (embed W.elim))
  args = var 0 ∷ mapList (ren suc) inputs
  row = ren suc R

  imported : Term → Verdict
  imported t = outcome (Requests.run (limited 4) (plan source (var 2) t target args row))

  call = sub (images source args) (embed W.lhs)
  branch = sub (images source args) (embed W.rhs)

  same : Term → Term → Verdict
  same t u = outcome (compare 3 (env target) t u)

  A = var 3
  x = var 2
  y = var 1

module Simple where
  R = RCons on 10 (var 2) (RNil on)
  r = Rec on (10 ∷ []) R (var 1 ▹ end)
  open Instance small R r

  before : imported (embed W.lhs) ≡ accepted
  before = refl

  after : imported (embed W.rhs) ≡ accepted
  after = refl

  read : Term → Term
  read t = Get on 10 t

  typedBefore : replay 3 target A (read call) ≡ accepted
  typedBefore = refl

  typedAfter : replay 3 target A (read branch) ≡ accepted
  typedAfter = refl

  -- Only the separate constructor checker can supply the missing step.
  stuck : same (read call) x ≡ rejected
  stuck = refl

  returnsX : same (read branch) x ≡ accepted
  returnsX = refl

  notY : same (read branch) y ≡ rejected
  notY = refl

module Dependent where
  R = RCons on 10 (U 0) (RCons on 20 (var 0) (RNil on))
  r = Rec on (10 ∷ 20 ∷ []) R (var 2 ▹ var 1 ▹ end)
  open Instance large R r

  before : imported (embed W.lhs) ≡ accepted
  before = refl

  after : imported (embed W.rhs) ≡ accepted
  after = refl

  carrier : Term → Term
  carrier t = Get on 10 t

  item : Term → Term
  item t = Get on 20 t

  original : replay 3 target (carrier call) (item call) ≡ accepted
  original = refl

  hidden : replay 3 target A (item call) ≡ rejected
  hidden = refl

  branchType : replay 3 target (carrier branch) (item branch) ≡ accepted
  branchType = refl

  revealed : replay 3 target A (item branch) ≡ accepted
  revealed = refl

  staleType : replay 3 target (carrier call) (item branch) ≡ rejected
  staleType = refl

  value : same (item branch) x ≡ accepted
  value = refl

  -- The same row can hold a function with a different carrier.
  other = Rec on (10 ∷ 20 ∷ []) R
    (Pi (var 2) (var 3) ▹ Lam (var 2) (var 3) (var 0) ▹ end)
  module Other = Instance large R other

  sameRow : Other.imported (embed W.rhs) ≡ accepted
  sameRow = refl

  function : replay 3 target (Pi A (ren suc A)) (item Other.branch) ≡ accepted
  function = refl

  differentCarrier : replay 3 target A (item Other.branch) ≡ rejected
  differentCarrier = refl
