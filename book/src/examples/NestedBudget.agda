{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedBudget where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import NestedApplications using (In)
open import NestedTyping using (atLevel)
open import NestedExpansion using (assignment)
open import NestedTransport using (substitute)
open import RecordHeads using (sort; arrow; recordType)
open import NestedHeads using (inspected)
open import RawChecking true using (module Using)
open import NestedChecking using
  (limited; query-stable; module Persistence; module Requests; byKey; module Run)
open import NestedConversion using (module Compare)
open import RecordBudget using (module Bounds; module Reduction; adapted)
open import ReplayBudget using (Eventually; bothAt; mapAt)
open Persistence using (Settled)
open Requests
open Bounds limited query-stable
open Reduction {In} (λ { g (atLevel i a) → atLevel i (substitute (assignment g) a) }) public

questions : Halts → QueriesFinish
questions h (compareTypes g a@(atLevel _ x) b@(atLevel _ y)) =
  bothAt (expanded h g a) (expanded h g b) (Compare.complete g x y)
questions h (exposeRecord on g a) = mapAt (expanded h g a) λ k → inspected k g a recordType
questions h (exposeSort g a) = mapAt (expanded h g a) λ k done →
  adapted _ _ (inspected k g a sort done)
questions h (exposeProduct g a) = mapAt (expanded h g a) λ k done →
  adapted _ _ (inspected k g a arrow done)

replay : Halts → ∀ Γ T t → Eventually (λ k → Settled (Run.replay k Γ T t))
replay h Γ T t = plans (questions h) (Using.Rules.replay In byKey Γ T t)
