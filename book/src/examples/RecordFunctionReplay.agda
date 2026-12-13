{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordFunctionReplay where

open import FunctionTerms

module Model where
  record Frame (D : Nat → Set) : Set where
    constructor frame
    field
      index : Nat
      left : D index
      right : D (suc index)
  open Frame

  data Tree : Nat → Set where
    tip : (k : Nat) → Tree k
    fork : (Nat → Frame Tree) → Tree 0

  module Elim (P : (i : Nat) → Tree i → Set) (base : (k : Nat) → P k (tip k)) where
    record Answers (f : Frame Tree) : Set where
      constructor answers
      field
        atLeft : P (index f) (left f)
        atRight : P (suc (index f)) (right f)

    Branch = (f : Nat → Frame Tree) → ((a : Nat) → Answers (f a)) → P 0 (fork f)

    rec : Branch → ∀ {i} (t : Tree i) → P i t
    rec b (tip k) = base k
    rec b (fork f) = b f (λ a → answers (rec b (left (f a))) (rec b (right (f a))))

    step : ∀ b f → rec b (fork f) ≡ b f (λ a → answers (rec b (left (f a))) (rec b (right (f a))))
    step b f = refl

  module Score = Elim (λ _ _ → Nat) (λ i → i)
  open Score.Answers

  follow : Score.Branch
  follow f ih = atRight (ih 3)

  children : Nat → Frame Tree
  children i = frame i (tip i) (tip (suc i))

  right-at-three : Score.rec follow (fork children) ≡ 4
  right-at-three = refl
  left-at-three : Score.rec (λ f ih → atLeft (ih 3)) (fork children) ≡ 3
  left-at-three = refl
  right-at-zero : Score.rec (λ f ih → atRight (ih 0)) (fork children) ≡ 1
  right-at-zero = refl

module Raw where
  open import Agda.Builtin.Maybe using (Maybe; just)
  open import Agda.Builtin.Sigma using (_,_)
  open import FunctionTyping using (nil; param; argument; Assigns; variable′; hereP; skipP)
  open import FunctionConversion using (U)
  open import FunctionBinders using (result; bind)
  open import FunctionNormalization using (module WithBudget)
  open import RecordFieldComparison using (Attempt; done; invalid; decision; andThen)
  open import PositiveFields using (left; right; tag)
  open import RecordChildren using (Frame; leaf; row; apply; select; module Open)
  open import FunctionChildren using (wrap)

  -- N : U 0, s : N → N, D : N → U 0, then the three fields in declaration order.
  base = param (param (param nil (U 0)) (Pi (var 0) (var 1))) (Pi (var 1) (U 0))
  fields : Frame
  fields = row ((tag , leaf (var 2)) ∷ (left , leaf (App (var 1) (var 0))) ∷
                (right , leaf (App (var 2) (App (var 3) (var 1)))) ∷ [])
  module B = Open base 0 (bind (var 2) (result (U 0))) 0 fields

  call : Term → Term → Term → Term
  call g n t = App (App g n) t

  -- F : N → U 0 is opaque. Derive all three selectors from the field types.
  motive = param base B.motive
  rec = param motive (Pi (var 3) (Pi (App (var 2) (var 0)) (call (var 2) (var 1) (var 0))))
  frame = param rec (Pi (var 4) (U 0))
  header = bind (var 5) (result (App (var 1) (var 0)))
  answers = Pi (var 8) (Pi (App (var 4) (var 0)) (U 0))

  -- The independently written introduction type sees a : N and q : F a.
  n = call (var 5) (var 1) (var 0)
  L = call (var 8) n (call (var 4) (var 1) (var 0))
  R = call (var 8) (App (var 10) n) (call (var 3) (var 1) (var 0))
  intro = Pi (var 9) (Pi (App (var 5) (var 0))
            (Pi L (Pi (ren suc R) (call (var 4) (var 3) (var 2)))))

  -- Fork takes g : (a : N) → F a. The branch takes g and (a : N) → Answers a (g a).
  fork = Pi (Pi (var 11) (App (var 7) (var 0))) (App (var 10) (var 1))
  q = App (var 1) (var 0)
  branch = Pi (Pi (var 12) (App (var 8) (var 0)))
             (Pi (Pi (var 13) (call (var 5) (var 0) q))
                 (call (var 11) (var 3) (App (var 2) (var 1))))
  -- Client scope, newest first: f, b, fork, z, intro, Answers, right, left, index, F, rec, P, D, s, N.
  client = bind answers (bind intro (bind (var 10) (bind fork (bind branch
           (bind (Pi (var 13) (App (var 9) (var 0))) (result (U 0)))))))
  module C = B.Under frame header (var 3 ∷ var 4 ∷ var 5 ∷ []) client (var 0)

  replay : Term → Term → Attempt Term
  replay T t = andThen (decision (WithBudget.replay 0 C.Δ T t)) λ _ → done t

  goal : Term → Term
  goal f = call (var 11) (var 3) (App (var 2) f)
  -- Write the expected calls by hand under a : N.
  index = call (var 9) (var 0) q
  left-call = call (var 11) index (call (var 8) (var 0) q)
  right-call = call (var 11) (App (var 14) index) (call (var 7) (var 0) q)
  step = call (var 1) (var 0) (Lam (var 14) (call (var 6) (var 0) q)
           (call (call (var 5) (var 0) q) left-call right-call))

  -- In declaration order the contributing keys are left (1) and right (2).
  assemble : Maybe Frame → Attempt Term
  assemble (just (row ((1 , leaf x) ∷ (2 , leaf y) ∷ []))) =
    let intro-at = call (var 5) (var 0) C.receiver
        T = call (var 6) (var 0) C.receiver
    in done (call (var 1) (var 0) (wrap C.args T (call intro-at x y)))
  assemble _ = invalid

  generate = andThen (C.run 0 (var 11) (var 10)) λ a → assemble (C.Projected.Results.terms a)

  exact-step : generate ≡ done step
  exact-step = refl
  typed : replay (goal (var 0)) step ≡ done step
  typed = refl

  swapped : andThen (assemble (just (row ((left , leaf right-call) ∷ (right , leaf left-call) ∷ []))))
                    (replay (goal (var 0))) ≡ invalid
  swapped = refl
  next = App (var 14) (var 0)
  use-index : Term → Attempt Term
  use-index i =
    let values = row ((tag , leaf i) ∷ (left , leaf (call (var 8) (var 0) q)) ∷
                      (right , leaf (call (var 7) (var 0) q)) ∷ [])
    in andThen (B.check 0 C.body values (C.tail (var 11)) (var 11)) λ a →
       assemble (B.Instance.Applied.terms a)

  same-input : use-index index ≡ done step
  same-input = refl
  other-input : use-index (call (var 9) next (App (var 1) next)) ≡ invalid
  other-input = refl

  -- Substitute z throughout the literal before reading its right answer.
  at-z : Assigns C.body C.Δ (single (var 3))
  at-z = argument (variable′ (skipP (skipP (skipP hereP))))

  read-right : ∀ {τ} → Assigns C.body C.Δ τ → Attempt (Maybe Term)
  read-right {τ} a = andThen (C.run 0 (var 11) (var 10)) λ p →
    done (select (apply (sub τ) (C.Projected.Results.terms p)) (right ∷ []))

  receiver-at-z = App (var 0) (var 3)
  right-at-z = call (var 10) (App (var 13) (call (var 8) (var 3) receiver-at-z))
                             (call (var 6) (var 3) receiver-at-z)
  computes : read-right at-z ≡ done (just right-at-z)
  computes = refl

  expanded = Lam (var 14) (App (var 10) (var 0)) q
  expansion-checks : replay (Pi (var 14) (App (var 10) (var 0))) expanded ≡ done expanded
  expansion-checks = refl
  changed-parent : replay (goal expanded) step ≡ invalid
  changed-parent = refl

  module SameType where
    -- A : U 0, B : A → U 0, D : U 0. Both children have type D.
    types = param (param (param nil (U 0)) (Pi (var 0) (U 0))) (U 0)
    pair : Frame
    pair = row ((left , leaf (var 0)) ∷ (right , leaf (var 1)) ∷ [])
    kind = result (U 0)
    module G = Open types 0 kind 0 pair
    -- F : (a : A) → B a → U 0, f : (a : A) → (b : B a) → F a b.
    before = param (param (param types G.motive) (Pi (var 1) (App (var 1) (var 0))))
                  (Pi (var 4) (Pi (App (var 4) (var 0)) (U 0)))
    at-args : Nat → Term
    at-args i = call (var i) (var 1) (var 0)
    h = bind (var 5) (bind (App (var 5) (var 0)) (result (at-args 2)))
    bind-f = bind (Pi (var 7) (Pi (App (var 7) (var 0)) (at-args 4))) kind
    module V = G.Under before h (var 3 ∷ var 4 ∷ var 5 ∷ []) bind-f (var 0)
    run = V.run 0 (var 5) (var 4)

    -- Under a, b, newest first: b, a, f, right, left, F, rec, P, D, B, A.
    child : Nat → Term
    child i = App (at-args i) (at-args 2)
    answer : Nat → Term
    answer i = App (var 6) (child i)
    exact-calls : andThen run (λ a → done (V.Projected.Results.terms a)) ≡
      done (just (row ((left , leaf (answer 4)) ∷ (right , leaf (answer 3)) ∷ [])))
    exact-calls = refl

    at-left : Term → Attempt Term
    at-left t = andThen (decision (WithBudget.replay 0 V.body (App (var 7) (child 4)) t))
                        λ _ → done t
    correct : at-left (answer 4) ≡ done (answer 4)
    correct = refl
    other-key : at-left (answer 3) ≡ invalid
    other-key = refl
