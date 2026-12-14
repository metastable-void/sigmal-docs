{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperCall where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawTyping true using (param; env)
open import NestedChecking using (module Requests; byKey)
open import NestedApplications using (In; compose)
open import NestedTyping using (Formed; convert; atLevel)
open import NestedExpansion using (resultEq)
open import RawChecking true using (module Using)
open import RecordNormalForms using (Result; normalize)
open import WrapperConversion using (module Through)
open import WrapperInference using (infer)
open Using.ReplayEvidence In byKey using (Interface; checked)
open Requests using (Plan; prove; refute; require)
open import RawDefinitions true using (dropRaised)
open import RawEquality true using (termEq; yes; no; Judgment; incomplete)
open import WrapperStep using (module At; small; large)
open import WrapperProjection using (module Instance; module Dependent; module Simple)

-- Undo the shift past the eliminator. Only an exact reconstruction can
-- establish that the last argument really was a shifted payload.
candidate : Term → Term
candidate (App _ (App _ a)) = a [ var 0 ]
candidate c = c

fieldOf : Nat → Term → Term
fieldOf k c = Get on k c

receiver : ∀ {k j c r} → fieldOf k c ≡ fieldOf j r → c ≡ r
receiver refl = refl

module Installed {i} (step : At.Checked i) (R : Term) where
  call : Term → Term
  call r = Instance.call step R r

  fixed : ∀ r s → Instance.target step R r ≡ Instance.target step R s
  fixed r s = refl

  recover : ∀ r → candidate (call r) ≡ r
  recover r = dropRaised (var 0) r

  unique : ∀ {c r} → c ≡ call r → candidate c ≡ r
  unique {r = r} p = cong candidate p ∙ recover r

  record Direct (k : Nat) (c : Term) : Set where
    constructor direct
    field
      exact : c ≡ call (candidate c)
      B : Term
      basis : Through.Frame step R (candidate c) B (fieldOf k (var 0))

  open Direct

  -- Even a replay with a separately supplied payload has to use this one.
  covers : ∀ {k c r B T u} →
           Through.Trace step R r (fieldOf k c) B (fieldOf k (var 0)) T u → Direct k c
  covers {r = r} {B} q with unique {r = r} (receiver (Through.Trace.subject q))
  ... | refl = direct (receiver (Through.Trace.subject q)) B (Through.Inputs.start (Through.Trace.inputs q))

  projection : ∀ k c → Plan (Direct k c)
  projection k c with termEq c (call (candidate c))
  ... | no n = refute (λ d → n (exact d))
  ... | yes p =
    let open Instance step R (candidate c) using (target; row)
        open Through step R (candidate c) using (Frame; frame; install)
    in require (infer (param target row) (fieldOf k (var 0)))
         (λ d → B d , Frame.body (basis d)) λ where
         (b , a) → require (install (prove a))
           (λ d → frame (Frame.left (basis d)) (Frame.right (basis d)) a)
           λ f → prove (direct p b f)

  module Answer {k c} (d : Direct k c) where
    open Instance step R (candidate c) using (target)
    open Through step R (candidate c)
    open Frame (basis d)
    open Result
    open Formed using (formation)

    typeOf = formation reducedType
    typeNF = normalize valid typeOf
    T = value typeNF
    change = resultEq valid typeOf (path typeNF)
    atT = convert reduced (typed typeNF) change
    termNF = normalize valid atT
    u = value termNF

    ReplayAt : Term → Term → Term → Set
    ReplayAt C V v = Trace (fieldOf k c) C (fieldOf k (var 0)) V v

    result : ReplayAt (B d) T u
    result = via (cong (fieldOf k) (exact d))
      (given (basis d) (checked valid (atLevel _ (typed typeNF)) (typed termNF)))
      change (resultEq valid atT (path termNF))

    -- Every checked request in the same two conversion classes works.
    accept : ∀ {V v} → Interface target V v → In (env target) T V → In (env target) u v →
             ReplayAt (B d) V v
    accept a types values = via (Trace.subject result) (given (basis d) a)
      (compose change types) (compose (Trace.values result) values)

    typeRequired : ∀ {C V v} → ReplayAt C V v → In (env target) T V
    typeRequired = sameType result

    termRequired : ∀ {C V v} → ReplayAt C V v → In (env target) u v
    termRequired = sameResult result

module Test where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  open import RecordReplay using (outcome; rejected)
  open import NestedChecking using (limited)
  open import RecordConversion using (Limit)
  open Dependent using (R; r; other)
  open Instance large R r using (call; A; x)
  module D = Installed large R

  read : ∀ {E k c} → Judgment E (D.Direct k c) → Maybe (Σ Term λ _ → Term)
  read (yes d) = just (D.Answer.T d , D.Answer.u d)
  read (no _) = nothing
  read (incomplete _) = nothing

  run : ∀ {P} → Plan P → Judgment Limit P
  run = Requests.run (limited 4)

  item : read (run (D.projection 20 call)) ≡ just (A , x)
  item = refl

  function : read (run (D.projection 20 (Instance.call large R other))) ≡
             just (Pi A (ren suc A) , Lam A (ren suc A) (var 0))
  function = refl

  missing : outcome (run (D.projection 30 call)) ≡ rejected
  missing = refl

  -- The carrier projects cleanly even when the item has the wrong type.
  badItem : outcome (run (D.projection 10 WrapperConversion.Test.I.call)) ≡ rejected
  badItem = refl

  otherRow : outcome (run (D.projection 10 (Instance.call large Simple.R Simple.r))) ≡ rejected
  otherRow = refl

  wrongLevel : outcome (run (Installed.projection small R 20 (Instance.call small R r))) ≡ rejected
  wrongLevel = refl

  replace : Term → Term → Term → Term
  replace (App f (App (App (App w _) a) _)) b x′ = App f (App (App (App w b) a) x′)
  replace c _ _ = c

  resetHead : Term → Term
  resetHead (App (App (App _ m) h) w) = App (App (App (var 1) m) h) w
  resetHead c = c

  wrongHead : outcome (run (D.projection 20 (resetHead call))) ≡ rejected
  wrongHead = refl

  wrongBrand : outcome (run (D.projection 20 (replace call (var 5) (ren suc r)))) ≡ rejected
  wrongBrand = refl

  captured : outcome (run (D.projection 20 (replace call (var 4) (var 0)))) ≡ rejected
  captured = refl
