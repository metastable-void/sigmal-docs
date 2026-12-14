{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperSearch where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import RawTerms true
open import RawEquality true using (Judgment; yes; no; incomplete)
open import InverseSubstitution using (Choices; one; either; Has; here; left; right; start; bodies; covers)
open import WrapperBudget using (Check; immediate; consider; sequence; test)
open import WrapperStep using (module At; large)
open import WrapperProjection using (module Instance; module Dependent)
open import WrapperConversion using (module Through)
import WrapperConversion as W
open import WrapperInference using (module AtStep)

data Found {A : Set} (P : A → Set) (xs : Choices A) : Set where
  found : ∀ x → Has x xs → P x → Found P xs

-- Search the second subtree only after a completed refutation of the first.
search : ∀ {A} (P : A → Set) → (∀ x → Check (P x)) → ∀ xs → Check (Found P xs)
search P check (one x) =
  sequence (check x) (λ { (found .x here p) → p }) λ p →
  immediate (yes (found x here p))
search P check (either a b) =
  consider (search P check a)
    (λ { (found x h p) → immediate (yes (found x (left h) p)) })
    λ first → consider (search P check b)
      (λ { (found x h p) → immediate (yes (found x (right h) p)) })
      λ second → immediate (no λ where
        (found x (left h) p) → first (found x h p)
        (found x (right h) p) → second (found x h p))

module Using {i} (step : At.Checked i) (R r : Term) where
  open Instance step R r using (call)
  open Through step R r using (Trace)
  open AtStep step R r

  Solution : Term → Term → Term → Set
  Solution e T u = Σ Term λ t → HasTrace e t T u

  choices : Term → Choices Term
  choices e = bodies (start call) e

  complete : ∀ {e B t T u} → Trace e B t T u → Has t (choices e)
  complete {t = t} p rewrite Trace.subject p = covers (start call) t

  find : ∀ e T u → Check (Solution e T u)
  find e T u =
    sequence (search (λ t → HasTrace e t T u) (λ t → checkBody e t T u) (choices e))
      (λ { (t , p) → found t (complete (snd p)) p }) λ where
      (found t _ p) → immediate (yes (t , p))

module Test where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  open import RecordReplay using (outcome; accepted; rejected; pending)
  open Dependent using (R; r; carrier; item)
  open Instance large R r using (call; row; A; x; y)
  open Using large R r

  chosen : ∀ {E e T u} → Judgment E (Solution e T u) → Maybe Term
  chosen (yes (t , _)) = just t
  chosen (no _) = nothing
  chosen (incomplete _) = nothing

  inferred : outcome (test (find (item call) A x) 4) ≡ accepted
  inferred = refl

  different : outcome (test (find (item call) A y) 4) ≡ rejected
  different = refl

  atOne : outcome (test (find (item call) A x) 1) ≡ pending
  atOne = refl

  named : outcome (test (find (Let row call (item (var 0))) A x) 4) ≡ accepted
  named = refl

  -- Change the result annotation and body while keeping the domain fixed.
  domain = carrier call
  T = Pi domain (ren suc A)
  u = Lam domain (ren suc A) (ren suc x)
  e = W.Test.choose call

  expected = Lam (ren suc domain) (carrier (var 1)) (item (var 1))
  selected : chosen (test (find e T u) 6) ≡ just expected
  selected = refl

  -- The unchanged expression already converts at its own type.
  kept : chosen (test (find (item call) domain (item call)) 4) ≡ just (ren suc (item call))
  kept = refl
