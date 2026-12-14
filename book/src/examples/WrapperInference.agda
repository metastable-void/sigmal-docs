{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperInference where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import RawTerms true
open import RawTyping true using (param)
open import RawConversion true using (U)
open import RawEquality true using (yes)
open import RawChecking true using (module Using)
open import NestedChecking using (module Requests; byKey)
open import RecordDecisions using (module Rules)
open import NestedApplications using (In)
open import NestedTyping using (unique)
open import NestedReduction using (validType)
open import WrapperBudget using (Check; immediate; sequence; prepared; test)
open import WrapperStep using (module At; large)
open import WrapperProjection using (module Instance; module Dependent)
open import WrapperConversion using (module Through)
open Using.ReplayEvidence In byKey using (Interface; checked)
open Interface using (contextOK; resultTerm)
open Requests using (Plan; require; prove)

infer : ∀ Γ t → Plan (Σ Term λ B → Interface Γ B t)
infer Γ t =
  require (Rules.validateContext Γ) (λ p → contextOK (snd p)) λ g →
  require (Rules.infer g t) (λ p → fst p , resultTerm (snd p)) λ where
    (B , a) → prove (B , checked g (validType g a) a)

module AtStep {i} (step : At.Checked i) (R r : Term) where
  open Instance step R r using (target; row)
  open Through step R r
  open Inputs
  open Trace

  -- Both typings specialize to the same branch term in the same context.
  replaceType : ∀ {e B C t T u} → Interface (param target row) C t →
                Trace e B t T u → Trace e C t T u
  replaceType b p =
    let a = inputs p
        a′ = given (frame (left a) (right a) b) (answer a)
    in via (subject p) a′ (unique (valid a′) (reduced a′) (Replay.atRequest p)) (values p)

  HasTrace : Term → Term → Term → Term → Set
  HasTrace e t T u = Σ Term λ B → Trace e B t T u

  checkBody : ∀ e t T u → Check (HasTrace e t T u)
  checkBody e t T u =
    sequence (prepared (infer (param target row) t)) (λ p → fst p , body (inputs (snd p))) λ q →
    sequence (replayTrace e (fst q) t T u) (λ p → replaceType (snd q) (snd p)) λ ok →
    immediate (yes (fst q , ok))

module Example where
  open import RecordReplay using (outcome; accepted; rejected)
  open Dependent using (R; r; item; carrier)
  open Instance large R r using (call; A; x; y)
  open AtStep large R r

  -- A producer can supply a type alias even when inference returns a projection.
  alias = Let (U 0) (carrier (var 0)) (var 0)
  module Explicit = Through large R r
  givenType : outcome (Explicit.check 5 (item call) alias (item (var 0)) A x) ≡ accepted
  givenType = refl

  correct : outcome (test (checkBody (item call) (item (var 0)) A x) 4) ≡ accepted
  correct = refl

  wrong : outcome (test (checkBody (item call) (item (var 0)) A y) 4) ≡ rejected
  wrong = refl
